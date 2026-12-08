#!/usr/bin/env python3
"""Verification & modeling script for BLINCS_COMPARISON.tex (run with `python3 -B`, NOT `-O`).

Explicitly separates five categories of verified quantities (note: external benchmark
TSVs, hardware-wallet timings, and zk.golf records are transcribed constants, not ingested raw):
  1. EXACT IDENTITIES: wire/key/cache sizes (BLINCS-128 0x60, SLH-DSA-128s/f, Bonsai,
     leanSPHINCS, HSS/LMS), 64 B compression/permutation counts, pooled-R1CS worst-case
     hash calls, WOTS+C slice size and grinding expectation, and Appendix A virtual-tree
     target counts.
  2. ZKGOLF F2-R1CS HASH-CORE MODEL: Lean-4-verified pure R1CS-over-GF(2)
     per-compression counts from https://zk.golf/ (BLAKE3=10,298; SHA-256=22,187),
     derived Keccak-f[1600] chi-gate count (38,400), and modeled BLAKE2s/BLAKE2b/SHA-512
     counts multiplied by verification calls.
  3. EXACT-RATIONAL CERTIFICATES: exact-rational averaged-ITSR FORS occupancy floors
     and complete Theorem 2 classical & Theorem 5 QROM bounds for BLINCS-128 (0x60)
     (imported directly from the companion exact-rational ledger check_qrom_ledger_0x60.py).
  4. NUMERICAL APPROXIMATIONS & MONTE CARLO ESTIMATES: Poisson average-slot FORS
     estimates (BLINCS-128, Bonsai Custody/Regular, leanSPHINCS, SLH-DSA, sketches)
     and exact-image 5,000-pair Monte Carlo post-reuse WOTS diagnostic for BLINCS-128
     WOTS+C (w=4, L=64, Sigma=68), Bonsai WOTS+C (w=8, L=53, Sigma=232), WOTS+, and WOTS+CS.
  5. BENCHMARK & MCU MODELS: tab:m33 Cortex-M33 cycle models and tab:snark R1CS formulas,
     plus tab:bench7 Panels A and B (bench-sigs @ 9c11cb9, dataset 2026-12-07-blincs-0x60),
     which are structurally parsed directly from BLINCS_COMPARISON.tex against transcribed
     measurements.
"""

import decimal
import math
import random
import statistics
from fractions import Fraction


def b3_comps(n_bytes: int) -> int:
    if n_bytes == 0:
        return 1
    chunks = (n_bytes + 1023) // 1024
    leaves = (n_bytes + 63) // 64
    return leaves + (chunks - 1)


def sha256_comps(n_bytes: int) -> int:
    return (n_bytes + 9 + 63) // 64


def sha512_comps(n_bytes: int) -> int:
    return (n_bytes + 17 + 127) // 128


def shake_perms(n_bytes: int, rate: int) -> int:
    return (n_bytes + 1 + rate - 1) // rate


def wots_dp_stats(n_bits: int, w: int):
    lg = int(round(math.log2(w)))
    assert (1 << lg) == w
    L1 = (n_bits + lg - 1) // lg
    top_bits = n_bits - (L1 - 1) * lg
    top_max = (1 << top_bits) - 1
    max_s = L1 * (w - 1)
    L2 = int(math.floor(math.log(max_s, w))) + 1
    dp = {0: 1}
    for c in range(L1):
        dmax = top_max if c == L1 - 1 else (w - 1)
        ndp = {}
        for s, cnt in dp.items():
            for d in range(dmax + 1):
                ns = s + ((w - 1) - d)
                ndp[ns] = ndp.get(ns, 0) + cnt
        dp = ndp
    tot = sum(dp.values())
    assert tot == (1 << n_bits)
    vf_num, vf_max = 0, -1
    for s, cnt in dp.items():
        rem, csum = s, []
        for _ in range(L2):
            csum.append(rem % w)
            rem //= w
        vf = s + sum((w - 1) - d for d in csum)
        vf_num += cnt * vf
        if vf > vf_max:
            vf_max = vf
    return L1, L2, L1 + L2, Fraction(vf_num, tot), vf_max


def lm_ots_w8_256_stats():
    """Exact DP for RFC 8554 LM-OTS (n=32 B, w=8 bits/digit -> radix 256, L=34)."""
    dp = {0: 1}
    for _ in range(32):
        ndp = {}
        for s, cnt in dp.items():
            for b in range(256):
                ns = s + (255 - b)
                ndp[ns] = ndp.get(ns, 0) + cnt
        dp = ndp
    tot = sum(dp.values())
    assert tot == (1 << 256)
    num, vmax = 0, -1
    for s, cnt in dp.items():
        v = s + (255 - (s >> 8)) + (255 - (s & 255))
        num += cnt * v
        if v > vmax:
            vmax = v
    return Fraction(num, tot), vmax


def build_hc_table(L: int, w: int, S: int):
    T = [[0] * (S + 1) for _ in range(L + 1)]
    T[0][0] = 1
    for m in range(1, L + 1):
        for s in range(S + 1):
            T[m][s] = sum(T[m - 1][s - d] for d in range(min(w, s + 1)))
    return T


def build_q_table(T, L: int, S: int):
    """Cumulative prefix-sum table Q[m][s] = sum_{j=0}^{s} T[m][j] for m in 0..L-2."""
    Q = []
    for m in range(L - 1):
        row, acc = [], 0
        for s in range(S + 1):
            acc += T[m][s]
            row.append(acc)
        Q.append(row)
    return Q


def unrank_hc(T, L: int, w: int, S: int, y: int):
    s, out = S, []
    for c in range(L):
        m = L - 1 - c
        for d in range(min(w, s + 1)):
            cnt = T[m][s - d]
            if y < cnt:
                out.append(d)
                s -= d
                break
            y -= cnt
    assert s == 0 and len(out) == L
    return out


def count_dom_hc_exact_image(u, vmax, S: int) -> int:
    """EXACT count of vectors v in encoder image I = {Unrank(y) : 0 <= y < M}
    satisfying 0 <= v_c <= u_c for all c and sum(v_c) == S, where vmax = Unrank(M - 1).
    """
    dp0 = [0] * (S + 1)
    dp1 = [0] * (S + 1)
    dp1[0] = 1
    for uc, mc in zip(u, vmax):
        ndp0 = [0] * (S + 1)
        ndp1 = [0] * (S + 1)
        win = 0
        for s in range(S + 1):
            win += dp0[s]
            if s > uc:
                win -= dp0[s - uc - 1]
            ndp0[s] = win
        lim = min(uc, mc)
        for s in range(S + 1):
            v = dp1[s]
            if v == 0:
                continue
            for d in range(lim + 1):
                ns = s + d
                if ns > S:
                    break
                if d == mc:
                    ndp1[ns] += v
                else:
                    ndp0[ns] += v
        dp0, dp1 = ndp0, ndp1
    return dp0[S] + dp1[S]


def test_exact_image_dp_exhaustive():
    """Exhaustively validate count_dom_hc_exact_image against brute-force enumeration
    on a small truncated lexicographic slice with nontrivial coordinate caps.
    """
    L, w, S = 5, 4, 7
    T = build_hc_table(L, w, S)
    total_slice = T[L][S]
    all_vecs = [unrank_hc(T, L, w, S, y) for y in range(total_slice)]
    # Test multiple partial image truncations M < total_slice and nontrivial caps u
    for M in [1, 7, 31, total_slice // 2, total_slice - 5, total_slice]:
        image = all_vecs[:M]
        vmax = image[-1]
        for u in ([3, 3, 3, 3, 3], [2, 3, 1, 2, 3], [1, 2, 3, 2, 1], [3, 1, 2, 2, 2], vmax):
            bf = sum(1 for v in image if all(vc <= uc for vc, uc in zip(v, u)))
            got = count_dom_hc_exact_image(u, vmax, S)
            assert got == bf, f"Mismatch M={M} u={u}: got {got} != bf {bf}"


def wots_digits(y: int, nbits: int, w: int):
    lg = int(round(math.log2(w)))
    L1 = (nbits + lg - 1) // lg
    L2 = int(math.floor(math.log(L1 * (w - 1), w))) + 1
    md = []
    for _ in range(L1):
        md.append(y & (w - 1))
        y >>= lg
    csum = sum((w - 1) - d for d in md)
    cd = []
    for _ in range(L2):
        cd.append(csum % w)
        csum //= w
    return md + cd


def count_wots_forge_1seg(b, nbits: int, w: int) -> int:
    lg = int(round(math.log2(w)))
    L1 = (nbits + lg - 1) // lg
    L2 = len(b) - L1
    Delta = sum((w - 1) - b[i] for i in range(L1)) - sum(b[L1 + j] * (w ** j) for j in range(L2))
    max_d = max(0, Delta)
    dp = [0] * (max_d + 1)
    dp[0] = 1
    for i in range(L1):
        cap = (w - 1) - b[i]
        ndp = [0] * (max_d + 1)
        win = 0
        for s in range(max_d + 1):
            win += dp[s]
            if s > cap:
                win -= dp[s - cap - 1]
            ndp[s] = win
        dp = ndp
    tot = 0

    def rec(j, rem):
        nonlocal tot
        if rem < 0:
            return
        if j == L2:
            tot += dp[rem]
            return
        step = w ** j
        for d in range((w - 1) - b[L1 + j] + 1):
            r = rem - d * step
            if r < 0:
                break
            rec(j + 1, r)

    rec(0, Delta)
    return tot


def exact_floor_neg_log2_x100(frac: Fraction) -> int:
    num, den = frac.numerator, frac.denominator
    if num <= 0 or den <= 0 or num > den:
        raise ValueError(f"exact_floor_neg_log2_x100 requires 0 < frac <= 1, got {frac}")
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while k > 0 and num * (1 << k) > den:
        k -= 1
    rem_num, rem_den = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rem_num ** 100) >= (rem_den ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    return 100 * k + lo


def fmt_x100(e: int) -> str:
    return f"{e // 100}.{e % 100:02d}"


def fors_avg_slot_poisson(h_live: int, h_total: int, q_s: int, k: int, a: int, r_cap: int | None = None) -> float:
    lam_f = q_s / (1 << h_live)
    if r_cap is None:
        r_cap = max(80, int(lam_f + 18.0 * math.sqrt(max(lam_f, 1.0)) + 80))
    t = 1 << a
    # Log-sum-exp for numerical stability even at large lambda (e.g. lambda=256)
    terms = []
    tail_bound = 0.0
    for r in range(1, r_cap + 1):
        lp = -lam_f + r * math.log(lam_f) - math.lgamma(r + 1)
        p_cov = (1.0 - (1.0 - 1.0 / t) ** r) ** k
        if p_cov > 0.0:
            terms.append(lp + math.log(p_cov))
        if r == r_cap:
            # Chernoff/ratio tail check: next term / (1 - lam/(r_cap+1))
            ratio = lam_f / (r_cap + 1)
            assert ratio < 0.5, f"r_cap={r_cap} too small for lam={lam_f}"
            tail_bound = math.exp(lp) * ratio / (1.0 - ratio)
    m = max(terms)
    log_sum = m + math.log(sum(math.exp(x - m) for x in terms))
    assert tail_bound < math.exp(log_sum) * 1e-12, f"Poisson tail too large: {tail_bound}"
    log_p_live = -(h_total - h_live) * math.log(2.0)
    return -(log_sum + log_p_live) / math.log(2.0)


def peel_work_stats(T, L: int, S: int, w: int = 16, n_bits: int = 128):
    def count_iters(r_val: int) -> int:
        s_rem, tot = S, 0
        for c in range(L):
            m = L - 1 - c
            for d in range(min(w, s_rem + 1)):
                cnt = T[m][s_rem - d]
                if r_val < cnt:
                    s_rem -= d
                    break
                r_val -= cnt
            if m > 0:
                tot += s_rem + 1
        return tot

    rng = random.Random(42)
    avg_it = sum(count_iters(rng.randrange(1 << n_bits)) for _ in range(500)) / 500.0
    max_it = count_iters(0)
    return avg_it, max_it


def main():
    if not __debug__:
        raise RuntimeError("check_comparison_counts.py must be run WITHOUT -O so all assertions execute!")
    test_exact_image_dp_exhaustive()

    print("=" * 78)
    print("1. EXACT IDENTITIES: BLINCS-128 (PID = 0x60, WOTS+C w=4 L=64, FORS 16x2^9, [7,8,16])")
    print("=" * 78)
    T60 = build_hc_table(64, 4, 68)
    slice60 = T60[64][68]
    assert slice60 == 108926741326539620103616120868672544
    wots60_expected_trials = (1 << 128) / slice60
    assert abs(wots60_expected_trials - 3123.96) < 0.01

    # Wire & VK sizes across Table 1 hash-based schemes (0x60)
    # 0x60: 32 (R) + 4 (ctr_f) + 12 (3*ctr_w) + 64 (4 checkpoints) + 16*16 (FORS leaves)
    #       + 3*64*16 (WOTS+C) + (16*9 + 7 + 8 + 16)*16 (175 wave-major siblings) = 6,240 B
    vk60, sig60 = 32, 32 + 4 + 12 + 64 + 16 * 16 + 3 * 64 * 16 + (16 * 9 + 7 + 8 + 16) * 16
    vk_slh, sig_slh_s = 32, 16 * (1 + 14 * 13 + 7 * 35 + 63)
    sig_slh_f = 16 * (1 + 33 * 7 + 22 * 35 + 66)
    vk_bon, sig_bon = 40, 20 + 18 * 220 + 3 * 1064 + 32 * 20
    vk_hss, sig_hss_32 = 60, 4 + 2 * (4 + 4 + 32 + 34 * 32 + 4 + 20 * 32) + 56
    sig_hss_24 = 4 + 2 * (4 + 4 + 24 + 26 * 24 + 4 + 20 * 24) + 48
    assert (vk60, sig60, vk60 + sig60) == (32, 6240, 6272)
    assert round((1 - sig60 / sig_slh_s) * 100, 1) == 20.6
    assert (vk_slh, sig_slh_s, sig_slh_f) == (32, 7856, 17088)
    assert (vk_bon, sig_bon, vk_bon + sig_bon) == (40, 7812, 7852)
    assert (vk_hss, sig_hss_32, vk_hss + sig_hss_32, sig_hss_24) == (60, 3604, 3664, 2332)
    assert (1 << 16) * 16 == 1048576 and (1 << 10) * 16 == 16384  # 1 MiB host / 16 KiB embedded caches

    # Every internal domain 0x1..0xD in 0x60 is strictly <= 64 B (1 BLAKE3 compression at counter t < 2^58)
    assert all(b3_comps(n) == 1 for n in (0, 16, 32, 64))
    c_m64 = b3_comps(64)
    assert c_m64 == 1
    pre60_sign = 3 + 2 * c_m64   # 5 (K_V + KDF_SALT + H_SALT + K_1 + H_MSG; H_SUBSET counted in FORS grind)
    pre60_ver = 3 + c_m64        # 4 (K_V + K_1 + H_MSG + H_SUBSET; 3 with cached K_v)
    wots60_leaf = 32 + 64 * 3 + 21
    kg60 = (1 << 16) * wots60_leaf + ((1 << 16) - 1)
    fors60 = 16 * (256 + 512 + 511) + 5
    low60 = (128 * wots60_leaf + 127) + (256 * wots60_leaf + 255)
    l2_act60 = 32 + (64 * 3 - 68)  # 156
    ver60 = pre60_ver + (16 + 16 * 9 + 5) + 3 * (1 + 68 + 21) + (7 + 8 + 16)
    sign60_ng = pre60_sign + fors60 + low60 + wots60_leaf + l2_act60
    grind60_mean = (1 << 14) + round(3 * wots60_expected_trials)
    sign60_mean = sign60_ng + grind60_mean
    sign60_sv = sign60_mean + ver60
    sign60_16k = sign60_mean - (wots60_leaf + l2_act60) + (128 * wots60_leaf + 127)
    unc60_mean = sign60_mean - (wots60_leaf + l2_act60) + kg60
    assert (wots60_leaf, fors60, low60, kg60, ver60, sign60_ng, grind60_mean, sign60_mean, sign60_sv, sign60_16k, unc60_mean) == (
        245, 20469, 94462, 16121855, 470, 115337, 25756, 141093, 141563, 172179, 16262547
    )
    assert round(ver60 / sign60_mean * 100, 2) == 0.33
    assert round(unc60_mean / sign60_mean, 1) == 115.3
    print(f"BLINCS-128 0x60: Sig={sig60} KG={kg60:,} SignMean={sign60_mean:,} Sign16K={sign60_16k:,} Ver={ver60}")

    # Guard check on exact_floor_neg_log2_x100 for frac > 1
    try:
        exact_floor_neg_log2_x100(Fraction(3, 2))
        raise AssertionError("exact_floor_neg_log2_x100 accepted frac > 1")
    except ValueError:
        pass

    print("\n" + "=" * 78)
    print("2. EXACT IDENTITIES: COMPETITOR COUNTS & ZKGOLF F2-R1CS HASH MODEL")
    print("=" * 78)
    L1, L2, L16, m16f, fmax16 = wots_dp_stats(128, 16)
    assert (L1, L2, L16, fmax16) == (32, 3, 35, 510)

    # SHA-256 SLH-DSA assumes precomputed public-seed midstate AND HMAC inner/outer keyed states (+3)
    tlen_s2, tk_s2 = sha256_comps(22 + 16 * 35), sha256_comps(22 + 16 * 14)
    hmsg_s2 = sha256_comps(48 + 64) + sha256_comps(16 + 16 + 32 + 4)
    wots_s2 = 35 + 35 * 15 + tlen_s2
    kg_s2 = 512 * wots_s2 + 511
    fors_s2 = 14 * (2 * 4096 + 4095) + tk_s2
    unc_s2 = 7 * kg_s2 + fors_s2 + hmsg_s2 + 3
    cac_s2_full = Fraction(6 * kg_s2 + fors_s2 + hmsg_s2 + 3) + Fraction(35 + 35 * 15) - m16f
    ver_s2_mean = hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (m16f + tlen_s2) + 63
    ver_s2_pool = hmsg_s2 + 14 + 14 * 12 + tk_s2 + 7 * (fmax16 + tlen_s2) + 63
    assert (kg_s2, unc_s2, ver_s2_pool, wots_s2) == (292351, 2218486, 3893, 570)
    assert round(float(cac_s2_full) / 1e6, 2) == 1.93 and round(float(ver_s2_mean)) == 2193

    tlen_k, tk_k = shake_perms(48 + 16 * 35, 136), shake_perms(48 + 16 * 14, 136)
    wots_k = 35 + 35 * 15 + tlen_k
    kg_k = 512 * wots_k + 511
    fors_k = 14 * (2 * 4096 + 4095) + tk_k
    unc_k = 7 * kg_k + fors_k + 2
    cac_k_full = Fraction(6 * kg_k + fors_k + 2) + Fraction(35 + 35 * 15) - m16f
    ver_k_mean = 1 + 14 + 14 * 12 + tk_k + 7 * (m16f + tlen_k) + 63
    ver_k_pool = 1 + 14 + 14 * 12 + tk_k + 7 * (fmax16 + tlen_k) + 63
    assert (kg_k, unc_k, ver_k_pool, wots_k) == (289791, 2200560, 3854, 565)
    assert round(float(cac_k_full) / 1e6, 2) == 1.91 and round(float(ver_k_mean)) == 2154

    # Bonsai ZPQ-B2SB-160 (commit 6e6450d, 64 B msg): BLAKE2s-256 (64 B blocks, no MD padding) & BLAKE2b-512 (128 B blocks)
    def b2s_comps(n: int) -> int:
        return max(1, (n + 63) // 64)

    def b2b_comps(n: int) -> int:
        return max(1, (n + 127) // 128)

    bon_sig = sig_bon
    bon_b2s_mid = 18 + 18 * 10 + 3 * b2s_comps(86) + 3 * 139 + 32
    bon_b2b_mid = b2b_comps(80 + 64) + b2b_comps(128) + (b2b_comps(510) - 1) + 3 * (b2b_comps(1210) - 1)
    bon_b2s_raw = 2 * (18 + 18 * 10 + 3 * 139 + 32) + 3 * b2s_comps(86)
    bon_b2b_raw = b2b_comps(80 + 64) + b2b_comps(128) + b2b_comps(510) + 3 * b2b_comps(1210)
    assert (bon_sig, bon_b2s_mid, bon_b2b_mid, bon_b2s_mid + bon_b2b_mid) == (7812, 653, 33, 686)
    assert (bon_b2s_mid + 1, bon_b2b_mid + 1, bon_b2s_raw, bon_b2b_raw, bon_b2s_raw + bon_b2b_raw) == (654, 34, 1300, 37, 1337)
    # 32 B msg check matching valargroup/bonsai CHANGELOG.md v0.4.0 ("654 BLAKE2s and 33 BLAKE2b")
    assert (bon_b2s_mid + 1, b2b_comps(80 + 32) + b2b_comps(128) + (b2b_comps(510) - 1) + 3 * (b2b_comps(1210) - 1) + 1) == (654, 33)
    # Bonsai ZPQ-B2SB-160 KeyGen & cached/uncached Sign expected counts (64 B msg, midstate cached)
    # Full leaf+internal top-tree cache omits the height-0 top-leaf sibling (424 B2s + 9 B2b = 433 comps);
    # internal-only top-tree cache (10 KiB Reg / 1.25 MiB Cust, matching BLINCS's internal-only convention) adds +433.
    bon_kg_reg = (512 * 424 + 511 + 7) + (512 * 9 + 7 * 2 + 6)
    bon_kg_cus = (65536 * 424 + 65535) + (65536 * 9 + 6)
    bon_sign_reg_b2s_full = 18 * 3071 + 3 * 285 + 3 * (1 + 4141) + 2 * (128 * 424 + 128)
    bon_sign_reg_b2b_full = 3 + 2 * (128 * 9 + 2) + 1 + 512 * 4
    bon_sign_cus_b2s_full = 18 * 3071 + 3 * 285 + 3 * (1 + 4141) + 2 * (256 * 424 + 255)
    bon_sign_cus_b2b_full = 3 + 2 * (256 * 9) + 1 + 1 * 4
    bon_sign_reg_b2s = bon_sign_reg_b2s_full + 424
    bon_sign_reg_b2b = bon_sign_reg_b2b_full + 9
    bon_sign_cus_b2s = bon_sign_cus_b2s_full + 424
    bon_sign_cus_b2b = bon_sign_cus_b2b_full + 9
    assert (round(bon_kg_reg / 1e3, 1), round(bon_kg_cus / 1e6, 2)) == (222.2, 28.44)
    assert (round((bon_sign_reg_b2s + bon_sign_reg_b2b) / 1e3, 1), round((bon_sign_cus_b2s + bon_sign_cus_b2b) / 1e3, 1)) == (182.2, 291.2)
    assert (round((bon_kg_reg + bon_sign_reg_b2s_full + bon_sign_reg_b2b_full) / 1e3, 1), round((bon_kg_cus + bon_sign_cus_b2s_full + bon_sign_cus_b2b_full) / 1e6, 2)) == (404.0, 28.73)
    # Historical SHA-2 Bonsai (for Table 11 footnote & M33 sensitivity illustration)
    bon_v256_mid = 18 + 3 * sha256_comps(86) + 3 * 139
    bon_v512_mid = sha512_comps(144) + sha512_comps(128) + 180 + sha512_comps(382) + 3 * sha512_comps(1082) + 32
    bon_v256_raw = 36 + 3 * sha256_comps(86) + 3 * 139 * 2
    bon_v512_raw = sha512_comps(144) + sha512_comps(128) + 360 + sha512_comps(510) + 3 * sha512_comps(1210) + 64
    assert (bon_v256_mid, bon_v512_mid, bon_v256_mid + bon_v512_mid) == (441, 247, 688)
    assert (bon_v256_raw, bon_v512_raw, bon_v256_raw + bon_v512_raw) == (876, 463, 1339)

    lm_mean, lm_max = lm_ots_w8_256_stats()
    assert abs(float(lm_mean) - 4447.1) < 0.1 and lm_max == 8415
    hss_fixed_lvl = sha256_comps(54 + 64) + sha256_comps(22 + 34 * 32) + sha256_comps(54) + 20 * sha256_comps(86)
    hss_ver_mean = 2 * (hss_fixed_lvl + lm_mean)
    hss_ver_pool = 2 * (hss_fixed_lvl + lm_max)
    # RFC 8554 HSS/LMS (20+20, w=8 b/digit, 32 B): 2 initial height-20 trees
    # Per LM-OTS leaf: 34 seed PRF + 34*255 chain + T_pk(22+34*32) + leaf(54) = 34 + 8670 + 18 + 1 = 8723 comps
    hss_kg_2trees = 2 * ((1 << 20) * (34 + 34 * 255 + sha256_comps(22 + 34 * 32) + 1) + ((1 << 20) - 1) * 2)
    assert abs(float(hss_ver_mean) - 9016.1) < 0.1 and hss_ver_pool == 16952
    assert round(hss_kg_2trees / 1e9, 1) == 18.3

    # R1CS-over-GF(2) per-call costs:
    # - Lean-4-verified zk.golf records: BLAKE3=10,298 (sleepdefic1t), SHA-256=22,187 (remix7531)
    # - Derived over F_2: Keccak-f[1600] = 24 * 1,600 = 38,400 chi AND gates (matches gf2-k12's 19,200)
    # - Modeled over F_2: BLAKE2s (10r 32-bit G) = 10/7 * 10,298 = 14,711;
    #   BLAKE2b (12r 64-bit G) = (12/7)*(63/31) * 10,298 = 35,877;
    #   SHA-512 (historical Bonsai footnote) = 22,187 * 58,120 / 22,696 = 56,817
    r1cs_b3 = 10298
    r1cs_s256 = 22187
    r1cs_b2s = round(r1cs_b3 * 10 / 7)
    r1cs_b2b = round(r1cs_b3 * (12 * 63) / (7 * 31))
    s256_ands = 600 * 31 + 128 * 32   # 22,696
    s512_ands = 760 * 63 + 160 * 64   # 58,120
    r1cs_s512 = round(r1cs_s256 * s512_ands / s256_ands)
    r1cs_keccak = 24 * 1600           # 38,400
    assert (r1cs_b3, r1cs_b2s, r1cs_b2b, r1cs_s256, r1cs_s512, r1cs_keccak) == (10298, 14711, 35877, 22187, 56817, 38400)

    c60 = ver60 * r1cs_b3
    c_bon_mid = bon_b2s_mid * r1cs_b2s + bon_b2b_mid * r1cs_b2b
    c_bon_setup = (bon_b2s_mid + 1) * r1cs_b2s + (bon_b2b_mid + 1) * r1cs_b2b
    c_bon_raw = bon_b2s_raw * r1cs_b2s + bon_b2b_raw * r1cs_b2b
    c_bon_s2_mid = bon_v256_mid * r1cs_s256 + bon_v512_mid * r1cs_s512
    c_bon_s2_raw = bon_v256_raw * r1cs_s256 + bon_v512_raw * r1cs_s512
    c_s2 = ver_s2_pool * r1cs_s256
    c_s2_mean = float(ver_s2_mean) * r1cs_s256
    c_sk = ver_k_pool * r1cs_keccak
    c_sk_mean = float(ver_k_mean) * r1cs_keccak
    c_hss = hss_ver_pool * r1cs_s256
    c_hss_mean = float(hss_ver_mean) * r1cs_s256
    assert round(c60 / 1e6, 2) == 4.84
    assert round(c_bon_mid / 1e6, 1) == 10.8 and round(c_bon_setup / 1e6, 2) == 10.84 and round(c_bon_raw / 1e6, 1) == 20.5
    assert round(c_bon_s2_mid / 1e6, 1) == 23.8 and round(c_bon_s2_raw / 1e6, 1) == 45.7
    assert round(c_s2 / 1e6, 1) == 86.4 and round(c_s2_mean / 1e6, 1) == 48.7
    assert round(c_sk / 1e6, 1) == 148.0 and round(c_sk_mean / 1e6, 1) == 82.7
    assert round(c_hss / 1e6, 1) == 376.1 and round(c_hss_mean / 1e6, 1) == 200.0
    assert (round(c_bon_mid / c60, 2), round(c_bon_setup / c60, 2), round(c_bon_raw / c60, 2),
            round(c_s2 / c60, 2), round(c_s2_mean / c60, 2),
            round(c_sk / c60, 2), round(c_sk_mean / c60, 2),
            round(c_hss / c60, 2), round(c_hss_mean / c60, 2)) == (
        2.23, 2.24, 4.23, 17.85, 10.05, 30.58, 17.09, 77.71, 41.33
    )
    # Bonsai WOTS+C expected grinding trials & virtual-tree + ideal-G expected total (~2^47.3)
    T_bon = build_hc_table(53, 8, 232)
    bon_expected_trials = (1 << 160) / T_bon[53][232]
    assert abs(bon_expected_trials - 4141) < 5
    bon_n_wots = (1 << 32) + (1 << 24) + (1 << 16)
    bon_q2 = ((1 << 32) * 18 * 1024 + bon_n_wots * 53 * 7
              + (1 << 32) * (18 * 1023 + 1) + bon_n_wots
              + (1 << 24) * 255 + (1 << 16) * 255 + 65535)
    assert abs(math.log2(bon_q2) - 47.2) < 0.06
    assert abs(math.log2(bon_q2 + bon_expected_trials * bon_n_wots) - 47.3) < 0.06
    print(f"zk.golf F2-R1CS/call: B3={r1cs_b3:,}, B2s~{r1cs_b2s:,} ({r1cs_b2s/r1cs_b3:.2f}x), B2b~{r1cs_b2b:,} ({r1cs_b2b/r1cs_b3:.2f}x), S256={r1cs_s256:,} ({r1cs_s256/r1cs_b3:.2f}x), Keccak={r1cs_keccak:,} ({r1cs_keccak/r1cs_b3:.2f}x)")
    print(f"Hash-core F2-R1CS (M): 0x60={c60/1e6:.2f}, Bonsai-mid={c_bon_mid/1e6:.1f} ({c_bon_mid/c60:.2f}x), Bonsai-raw={c_bon_raw/1e6:.1f} ({c_bon_raw/c60:.2f}x), SLH-SHA2={c_s2/1e6:.1f}/{c_s2_mean/1e6:.1f} ({c_s2/c60:.2f}x/{c_s2_mean/c60:.2f}x), SLH-SHAKE={c_sk/1e6:.1f}/{c_sk_mean/1e6:.1f} ({c_sk/c60:.2f}x/{c_sk_mean/c60:.2f}x), HSS={c_hss/1e6:.1f}/{c_hss_mean/1e6:.1f} ({c_hss/c60:.2f}x/{c_hss_mean/c60:.2f}x)")

    print("\n" + "=" * 78)
    print("3. PROOF TARGET COUNTS, AVERAGED-ITSR FLOORS, POISSON & APPENDIX B CONTROLS")
    print("=" * 78)
    for label, h, heights, a, k, w, L, exp in [
        ("BLINCS-128 0x60", 31, [7, 8, 16],    9, 16,  4, 64, (31.01, 44.00, 37.01, 38.60)),
        ("SLH-128s",        63, [9] * 7,      12, 14, 16, 35, (63.00, 78.81, 68.13, 72.04)),
        ("SLH-128f",        66, [3] * 22,      6, 33, 16, 35, (66.19, 77.04, 71.32, 75.23)),
        ("Bonsai Cust",     32, [8, 8, 16],   10, 18,  8, 53, (32.01, 46.17, 37.73, 40.54)),
    ]:
        N_wots, cum = 0, 0
        for hl in heights:
            N_wots += 1 << (h - cum)
            cum += hl
        vals = (math.log2(N_wots), math.log2((1 << h) * k * (1 << a)),
                math.log2(N_wots * L), math.log2(N_wots * L * (w - 1)))
        for g, e in zip(vals, exp):
            assert abs(g - e) < 0.01, f"{label}: {g} != {e}"

    # Import exact-rational averaged-ITSR / classical / QROM certificates directly from check_qrom_ledger_0x60
    import check_qrom_ledger_0x60 as l60

    Q_CAP = 10 ** 9
    assert fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_eff(1, Q_CAP))) == "131.83"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_eff(1 << 40, Q_CAP))) == "123.07"
    # Table 3 absolute signature counts: 10^7, 10^8, 10^9, 10^10, 10^11, 10^12 (1 trillion)
    assert (fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 7, Fraction(1, 1 << 31), 50, True) / l60.GF_INV)),
            fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 8, Fraction(1, 1 << 31), 60, True) / l60.GF_INV)),
            fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 9, Fraction(1, 1 << 31), 80, True) / l60.GF_INV)),
            fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 10, Fraction(1, 1 << 31), 140, True) / l60.GF_INV)),
            fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 11, Fraction(1, 1 << 31), 320, True) / l60.GF_INV)),
            fmt_x100(exact_floor_neg_log2_x100(l60.avg_itsr_u1_raw(10 ** 12, Fraction(1, 1 << 31), 1600, True) / l60.GF_INV))) == (
        "157.43", "147.19", "131.83", "106.57", "67.47", "25.64"
    )
    # Bonsai Custody & Regular exact finite-PGF Poisson average-slot estimates across Table 3 (10^7 .. 10^12)
    def fors_avg_slot_poisson_any(h_live: int, h_total: int, q_s: int, k: int, a: int) -> float:
        with decimal.localcontext() as ctx:
            ctx.prec = 80
            lam = decimal.Decimal(q_s) / decimal.Decimal(1 << h_live)
            one = decimal.Decimal(1)
            q_leaf = one - one / decimal.Decimal(1 << a)
            s_val, q_pow = decimal.Decimal(0), one
            for j in range(k + 1):
                term = decimal.Decimal(math.comb(k, j)) * (-lam * (one - q_pow)).exp()
                s_val = s_val + term if (j % 2 == 0) else s_val - term
                q_pow *= q_leaf
            assert s_val > 0
            return float(-(s_val.ln() / decimal.Decimal(2).ln()) + decimal.Decimal(h_total - h_live))

    assert [round(fors_avg_slot_poisson_any(32, 32, q, 18, 10), 1) for q in (10**7, 10**8, 10**9, 10**10, 10**11, 10**12)] == [
        179.3, 169.1, 154.3, 130.7, 91.9, 40.6
    ]
    assert [round(fors_avg_slot_poisson_any(23, 32, q, 18, 10), 1) for q in (10**7, 10**8, 10**9, 10**10, 10**11, 10**12)] == [
        147.8, 113.9, 64.8, 18.7, 9.0, 9.0
    ]

    # leanSPHINCS (EIP-8141; leanVM lean_sphincs @ f26be5b1: 2^30, FORS 24x2^10, WOTS+C w=4 v=64 T=128, layers 8+8+10)
    # and the sphincs.art exploration set shown only in Appendix B (sphincs.art @ 60e1821e: 2^32, FORS 21x2^11,
    # WOTS+C w=16 v=32 T=301, layers 8+8+12).
    # Keccak-256 with 136 B rate: an r-byte input costs r // 136 + 1 permutations; addressed inputs start with 48 B.
    def keccak256_perms(n_bytes: int) -> int:
        return n_bytes // 136 + 1

    def wotsc_codewords(v: int, w: int, target: int) -> int:
        poly = [1]
        for _ in range(v):
            nxt = [0] * (len(poly) + w - 1)
            for i, c in enumerate(poly):
                for j in range(w):
                    nxt[i + j] += c
            poly = nxt
        return poly[target]

    def lean_shape(k: int, a: int, layers, v: int, w: int, target: int):
        n, h, d = 16, sum(layers), len(layers)
        sig = n * (1 + k * (a + 1) + h) + d * (4 + v * n)
        digest_bytes = -(-k * a // 8) + -(-(h - layers[0]) // 8) + -(-layers[0] // 8)
        hmsg = -(-digest_bytes // 32) * keccak256_perms(84)
        t_k, t_v, enc = keccak256_perms(48 + k * n), keccak256_perms(48 + v * n), keccak256_perms(48 + n + 4)
        ver = hmsg + k * (1 + a) + t_k + d * (enc + (w - 1) * v - target + t_v) + h
        return sig, ver, t_k, t_v

    ls_sig, ls_ver, ls_tk, ls_tv = lean_shape(24, 10, [8, 8, 10], 64, 4, 128)
    lc_sig, lc_ver, lc_tk, lc_tv = lean_shape(21, 11, [8, 8, 12], 32, 16, 301)
    assert (ls_sig, 32 + ls_sig, ls_ver) == (7740, 7772, 515)
    assert (lc_sig, 32 + lc_sig, lc_ver) == (6044, 6076, 840)
    ls_code, lc_code = wotsc_codewords(64, 4, 128), wotsc_codewords(32, 16, 301)
    assert ls_code == 23195210617839120199658819909693679
    ls_tries, lc_tries = Fraction(1 << 128, ls_code), Fraction(1 << 128, lc_code)
    assert (round(float(ls_tries)), round(float(lc_tries))) == (14670, 1008)
    # leanVM set: one PRF call per chain start and per FORS secret
    ls_leaf = 64 + 3 * 64 + ls_tv
    ls_keygen = ls_leaf * 1024 + 1023 + 2
    ls_fors = 24 * (1024 + 1024 + 1023) + ls_tk
    ls_lower = 2 * (256 * ls_leaf + 255)
    ls_cached = 5 + ls_fors + ls_lower + 3 * (64 + 128 + ls_tries)
    assert (ls_leaf, ls_keygen, ls_fors, ls_lower) == (264, 271361, 73708, 135678)
    assert (round(float(ls_cached)), round(float(ls_cached + ls_keygen - 2))) == (253978, 525337)
    # compact set: one call derives two chain starts or two sibling FORS secrets
    lc_leaf = 16 + 15 * 32 + lc_tv
    lc_keygen = lc_leaf * 4096 + 4095 + 2
    lc_fors = 21 * (1024 + 2048 + 2047) + lc_tk
    lc_lower = 2 * (256 * lc_leaf + 255)
    lc_cached = 5 + lc_fors + lc_lower + 3 * (16 + 301 + lc_tries)
    assert (lc_leaf, lc_keygen, lc_fors, lc_lower) == (501, 2056193, 107502, 257022)
    assert (round(float(lc_cached)), round(float(lc_cached + lc_keygen - 2))) == (368505, 2424696)
    # full top-tree caches: (2^(h_top+1) - 1) 16 B nodes
    assert (round((2 ** 11 - 1) * 16 / 1024), round((2 ** 13 - 1) * 16 / 1024)) == (32, 128)
    # F_2-R1CS hash core at 38,400 constraints per Keccak-f[1600] vs. BLINCS-128's 470 * 10,298
    assert (515 * 38400, 840 * 38400) == (19776000, 32256000)
    assert (round(515 * 38400 / c60, 2), round(840 * 38400 / c60, 2)) == (4.09, 6.66)

    # leanSPHINCS Poisson average-slot estimates across Table 3 (120-digit finite PGF), at the caps, and at the
    # published Lean-proved signature limits (127 bits at 1.182e9 and 6.12e9)
    def fors_avg_slot_poisson_hp(h: int, q_s: int, k: int, a: int) -> float:
        with decimal.localcontext() as ctx:
            ctx.prec = 120
            lam = decimal.Decimal(q_s) / decimal.Decimal(1 << h)
            one = decimal.Decimal(1)
            q_leaf = one - one / decimal.Decimal(1 << a)
            s_val, q_pow = decimal.Decimal(0), one
            for j in range(k + 1):
                term = decimal.Decimal(math.comb(k, j)) * (-lam * (one - q_pow)).exp()
                s_val = s_val + term if (j % 2 == 0) else s_val - term
                q_pow *= q_leaf
            assert s_val > 0
            return float(-(s_val.ln() / decimal.Decimal(2).ln()))

    table3_counts = (10**7, 10**8, 10**9, 10**10, 10**11, 10**12)
    assert [round(fors_avg_slot_poisson_hp(26, q, 24, 10), 1) for q in table3_counts] == [202.7, 175.9, 131.5, 67.1, 9.1, 0.0]
    for q in table3_counts[:4]:
        assert abs(fors_avg_slot_poisson_hp(26, q, 24, 10) - fors_avg_slot_poisson(26, 26, q, 24, 10)) < 0.01
    assert abs(fors_avg_slot_poisson(26, 26, 1 << 30, 24, 10) - 129.81) < 0.02
    # SLH-DSA-128s (h = 63, k = 14, a = 12) and SLH-DSA-128f (h = 66, k = 33, a = 6), FIPS 205 Table 2
    assert [round(fors_avg_slot_poisson_hp(63, q, 14, 12), 1) for q in table3_counts] == [207.7, 204.4, 201.1, 197.8, 194.5, 191.1]
    assert [round(fors_avg_slot_poisson_hp(66, q, 33, 6), 1) for q in table3_counts] == [240.7, 237.4, 234.0, 230.2, 225.0, 218.6]
    assert abs(fors_avg_slot_poisson_hp(63, 1 << 64, 14, 12) - 133.75) < 0.01
    assert abs(fors_avg_slot_poisson_hp(66, 1 << 64, 33, 6) - 131.36) < 0.01
    assert abs(fors_avg_slot_poisson(28, 28, 1 << 32, 21, 11) - 135.50) < 0.02
    assert 127.0 < fors_avg_slot_poisson(26, 26, 1_182_000_000, 24, 10) < 127.5
    assert 127.0 < fors_avg_slot_poisson(28, 28, 6_120_000_000, 21, 11) < 127.5

    # Whole-scheme classical Thm 2 (through 1 MiB and 16 MiB), Cor 4 MU classical, & QROM Thm 5 checks
    cm_16m = b3_comps(16 << 20)
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm2_classical(1 << 64, Q_CAP, 17407)[3])) == "62.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm2_classical(1 << 126, Q_CAP, 17407)[3])) == "0.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm2_classical(1 << 64, Q_CAP, cm_16m)[3])) == "62.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm2_classical(1 << 126, Q_CAP, cm_16m)[3])) == "0.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.cor4_mu_classical(1 << 40, 1 << 64, (1 << 40) * Q_CAP, 17407)[4])) == "48.99"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_sharp(1, Q_CAP, Q_CAP, 1 << 40, 1))) == "44.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_sharp(1, Q_CAP, Q_CAP, 1 << 40, 17407))) == "44.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_sharp(1, Q_CAP, Q_CAP, 1 << 60, 1))) == "4.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_sharp(1, Q_CAP, Q_CAP, 1 << 60, 17407))) == "4.95"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_sharp(1 << 40, Q_CAP, (1 << 40) * Q_CAP, 1 << 40, 1))) == "40.97"
    assert fmt_x100(exact_floor_neg_log2_x100(l60.thm5_short(1 << 40, Q_CAP, (1 << 40) * Q_CAP, 1 << 40, 1))) == "40.65"

    # Poisson average-slot approximations (tab:matched & §1.2; BLINCS-128 0x60 includes 14-bit FORS grinding)
    assert abs((fors_avg_slot_poisson(31, 31, Q_CAP, 16, 9) + 14.0) - 131.83) < 0.02
    assert abs(fors_avg_slot_poisson(66, 66, 1 << 64, 16, 12) - 170.62) < 0.02
    assert abs(fors_avg_slot_poisson(35, 35, 1 << 32, 16, 11) - 159.38) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 21, 18, 10) - 162.76) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 22, 18, 10) - 156.76) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 23, 18, 10) - 149.78) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 25, 18, 10) - 132.11) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 28, 18, 10) - 94.26) < 0.05
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 28, 18, 10) - 163.52) < 0.02
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 29, 18, 10) - 158.97) < 0.02
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 30, 18, 10) - 153.76) < 0.02
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 32, 18, 10) - 140.78) < 0.02

    # Appendix B HC16 sketch capacity + virtual-tree target count for BLINCS-128 0x60 (~2^45.02 in tab:proof_compare)
    T_hc16 = build_hc_table(36, 16, 169)
    assert T_hc16[36][169] >= (1 << 128) and T_hc16[36][168] < (1 << 128)
    n_wots_60 = (1 << 31) + (1 << 24) + (1 << 16)
    q2_60 = (1 << 31) * (16 * 512 + 16 * 511 + 5) + n_wots_60 * (64 * 3 + 21) + (1 << 24) * 127 + (1 << 16) * 255 + 65535
    assert round(math.log2(q2_60), 2) == 45.02
    assert (32 + 16 * 16 * 13 + 7 * 36 * 16 + 66 * 16, 16 * (2048 + 4096 + 4095) + 15 + 6 * (512 * 593 + 511),
            3 + 16 + 16 * 12 + 15 + 7 * (169 + 35) + 66) == (8448, 1988601, 1720)
    assert (32 + 16 * 16 * 12 + 4 * 36 * 16 + 35 * 16, 16 * (1024 + 2048 + 2047) + 15 + 3 * (128 * 593 + 127),
            3 + 16 + 16 * 11 + 15 + 4 * (169 + 35) + 35) == (5968, 310012, 1061)
    print("All proof targets, exact averaged-ITSR floors, Poisson approximations, and Appendix B sketches PASSED.")

    print("\n" + "=" * 78)
    print("4. EXACT-IMAGE MONTE CARLO POST-REUSE DIAGNOSTIC (5,000 PAIRS)")
    print("=" * 78)
    N_mc = 5000
    def report_mc(label: str, ps, exp_triple: tuple[float, float, float]):
        mean_p = sum(ps) / len(ps)
        var_p = sum((p - mean_p) ** 2 for p in ps) / (len(ps) - 1)
        se_p = math.sqrt(var_p / len(ps))
        b_mid = -math.log2(mean_p)
        b_lo = -math.log2(mean_p + se_p)
        b_hi = -math.log2(max(mean_p - se_p, 1e-300))
        got = (round(b_mid, 1), round(b_lo, 1), round(b_hi, 1))
        assert got == exp_triple, f"{label}: got {got} != {exp_triple}"
        print(f"  {label:18s}: -log2(mean P_s) = {b_mid:.2f} b (1-SE: [{b_lo:.2f}, {b_hi:.2f}])")

    # BLINCS-128 WOTS+C (0x60: w=4, L=64, Sigma=68): exact-image 5,000-pair MC over slice
    rng_60 = random.Random(20261207)
    vmax_60 = unrank_hc(T60, 64, 4, 68, slice60 - 1)
    assert count_dom_hc_exact_image([3] * 64, vmax_60, 68) == slice60
    ps_60_slice = [count_dom_hc_exact_image(
        [max(a, b) for a, b in zip(unrank_hc(T60, 64, 4, 68, rng_60.randrange(slice60)),
                                   unrank_hc(T60, 64, 4, 68, rng_60.randrange(slice60)))],
        vmax_60, 68) / slice60 for _ in range(N_mc)]
    b60_mean_slice = sum(ps_60_slice) / len(ps_60_slice)
    b60_var_slice = sum((p - b60_mean_slice) ** 2 for p in ps_60_slice) / (len(ps_60_slice) - 1)
    b60_se_slice = math.sqrt(b60_var_slice / len(ps_60_slice))
    b60_bits_slice = -math.log2(b60_mean_slice)
    b60_lo_slice = -math.log2(b60_mean_slice + b60_se_slice)
    b60_hi_slice = -math.log2(max(b60_mean_slice - b60_se_slice, 1e-300))
    b60_grind_bits = math.log2(wots60_expected_trials)  # ~11.609 b
    b60_bits_raw = b60_bits_slice + b60_grind_bits
    b60_lo_raw = b60_lo_slice + b60_grind_bits
    b60_hi_raw = b60_hi_slice + b60_grind_bits
    b60_median_raw = -math.log2(statistics.median(ps_60_slice)) + b60_grind_bits
    assert (round(b60_bits_slice, 1), round(b60_lo_slice, 1), round(b60_hi_slice, 1)) == (39.6, 39.3, 40.0)
    assert (round(b60_bits_raw, 1), round(b60_lo_raw, 1), round(b60_hi_raw, 1)) == (51.2, 50.9, 51.6)
    assert round(b60_median_raw, 1) == 55.7
    print(f"  {'BLINCS WOTS+C 0x60':18s}: -log2(mean P_s) = {b60_bits_slice:.2f} b [{b60_lo_slice:.2f}, {b60_hi_slice:.2f}] in-slice (+{b60_grind_bits:.2f} b grind = {b60_bits_raw:.2f} b [{b60_lo_raw:.2f}, {b60_hi_raw:.2f}] raw; median = {b60_median_raw:.2f} b)")

    # Bonsai WOTS+C (w=8, L=53, Sigma=232): exact-image 5,000-pair MC over complement slice (sum = 53*7 - 232 = 139)
    T_bon_c = build_hc_table(53, 8, 53 * 7 - 232)
    assert T_bon_c[53][139] == T_bon[53][232]
    bon_slice = T_bon_c[53][139]
    vmax_bon = unrank_hc(T_bon_c, 53, 8, 139, bon_slice - 1)
    assert count_dom_hc_exact_image([7] * 53, vmax_bon, 139) == bon_slice
    rng_bon = random.Random(13061)
    ps_bon_slice = [count_dom_hc_exact_image(
        [max(a, b) for a, b in zip(unrank_hc(T_bon_c, 53, 8, 139, rng_bon.randrange(bon_slice)),
                                   unrank_hc(T_bon_c, 53, 8, 139, rng_bon.randrange(bon_slice)))],
        vmax_bon, 139) / bon_slice for _ in range(N_mc)]
    bon_mean_slice = sum(ps_bon_slice) / len(ps_bon_slice)
    bon_var_slice = sum((p - bon_mean_slice) ** 2 for p in ps_bon_slice) / (len(ps_bon_slice) - 1)
    bon_se_slice = math.sqrt(bon_var_slice / len(ps_bon_slice))
    bon_bits_slice = -math.log2(bon_mean_slice)
    bon_lo_slice = -math.log2(bon_mean_slice + bon_se_slice)
    bon_hi_slice = -math.log2(max(bon_mean_slice - bon_se_slice, 1e-300))
    bon_grind_bits = math.log2(bon_expected_trials)  # ~12.016 b
    bon_bits_raw = bon_bits_slice + bon_grind_bits
    bon_lo_raw = bon_lo_slice + bon_grind_bits
    bon_hi_raw = bon_hi_slice + bon_grind_bits
    assert (round(bon_bits_slice, 1), round(bon_lo_slice, 1), round(bon_hi_slice, 1)) == (44.1, 43.9, 44.3)
    assert (round(bon_bits_raw, 1), round(bon_lo_raw, 1), round(bon_hi_raw, 1)) == (56.1, 55.9, 56.3)
    bon_median_raw = -math.log2(statistics.median(ps_bon_slice)) + bon_grind_bits
    assert round(bon_median_raw, 1) == 61.4
    print(f"  {'Bonsai WOTS+C':18s}: -log2(mean P_s) = {bon_bits_slice:.2f} b [{bon_lo_slice:.2f}, {bon_hi_slice:.2f}] in-slice (+{bon_grind_bits:.2f} b grind = {bon_bits_raw:.2f} b [{bon_lo_raw:.2f}, {bon_hi_raw:.2f}] raw; median = {bon_median_raw:.2f} b)")

    # Classic 128-bit WOTS+ (L=35) and 2-segment WOTS+CS (L=36, 64+64b) on 5,000 pairs
    rng_w = random.Random(13073)
    ps_wots = [count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_w.randrange(1 << 128), 128, 16),
                                   wots_digits(rng_w.randrange(1 << 128), 128, 16))],
        128, 16) / (1 << 128) for _ in range(N_mc)]
    report_mc("WOTS+ 128b (L=35)", ps_wots, (18.4, 18.3, 18.5))

    rng_cs = random.Random(13074)
    ps_cs = [(count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_cs.randrange(1 << 64), 64, 16),
                                   wots_digits(rng_cs.randrange(1 << 64), 64, 16))],
        64, 16) * count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_cs.randrange(1 << 64), 64, 16),
                                   wots_digits(rng_cs.randrange(1 << 64), 64, 16))],
        64, 16)) / (1 << 128) for _ in range(N_mc)]
    report_mc("WOTS+CS 2x64b (36)", ps_cs, (25.2, 25.1, 25.4))

    print("\n" + "=" * 78)
    print("5. CORTEX-M33 & UNIFIED 7-HOST BENCHMARK CHECKS (bench-sigs @ a60a357)")
    print("=" * 78)
    assert (bon_v256_mid * 1150 + bon_v512_mid * 3600 + 30000) == 1426350
    assert (bon_v256_raw * 1150 + bon_v512_raw * 3600 + 30000) == 2704200
    b2s_m33 = round(757.1 * 10 / 7)  # 1,082 cyc/comp (10/7 scaling of the 757.1-cyc Thumb-2 BLAKE3 kernel)
    assert b2s_m33 == 1082
    assert round((bon_b2s_mid * b2s_m33 + bon_b2b_mid * 3600 + 30000) / 1e5, 1) == 8.6
    assert round((bon_b2s_raw * b2s_m33 + bon_b2b_raw * 3600 + 30000) / 1e5, 1) == 15.7
    assert round((bon_sign_reg_b2s * b2s_m33 + bon_sign_reg_b2b * 3600) / 1e8, 2) == 2.08

    # BLINCS-128 0x60 Cortex-M33 / M55 Thumb-2 & MVE model anchored to bench-sigs @ 9c11cb9
    assert round(371165 / 1e5, 2) == 3.71    # 3.71 ms @ 100 MHz
    assert round(371165 / 168e3, 2) == 2.21  # 2.21 ms @ 168 MHz
    assert round(317250 / 400e3, 2) == 0.79  # 0.79 ms @ 400 MHz M55 Helium MVE
    assert round(sign60_16k * 757.1 / 1e8, 2) == 1.30  # 16 KiB Flash cache @ 100 MHz
    assert round(sign60_mean * 757.1 / 1e8, 2) == 1.07  # 1 MiB cache @ 100 MHz
    assert round(kg60 * 757.1 / 1e9, 2) == 12.21 and round(kg60 * 757.1 / 1e8) == 122  # KeyGen @ 100 MHz
    assert round(2232 / 1024, 1) == 2.2                 # 2,232 B max Verify stack

    s2_ver_m33_ms = (float(ver_s2_mean) * 1150 + 30000) / 1e5
    s2_sign_m33_s = float(cac_s2_full) * 1150 / 1e8
    assert abs(s2_ver_m33_ms - 25.5) < 0.1 and abs(s2_sign_m33_s - 22.2) < 0.1

    # Exact analytical p99 checks for Tables 9, 10, 11, and 15 (where algorithmic variance makes p99 != mean)
    def cdf_exp_erlang3(x, a, b):
        c = b - a
        p_s3 = 1.0 - math.exp(-b * x) * (1.0 + b * x + 0.5 * (b * x) ** 2)
        term = (b / c) ** 3 * math.exp(-a * x) - 0.5 * (b ** 3) * math.exp(-b * x) * (x ** 2 / c + 2.0 * x / c ** 2 + 2.0 / c ** 3)
        return p_s3 - term
    def cdf_erlang3(x, b):
        return 1.0 - math.exp(-b * x) * (1.0 + b * x + 0.5 * (b * x) ** 2)
    def inv99(f, hi=1e10):
        lo = 0.0
        for _ in range(100):
            m = 0.5 * (lo + hi)
            if f(m) < 0.99: lo = m
            else: hi = m
        return hi

    # BLINCS-128 0x60 Sign p99 (Geom(2^-14) + Erlang-3(wots60_expected_trials))
    g60_p99 = inv99(lambda x: cdf_exp_erlang3(x, 1.0 / 16384.0, 1.0 / float(wots60_expected_trials)), 1e6)
    sign60_1m_p99 = round(115337 + g60_p99)
    sign60_16k_p99 = round(146423 + g60_p99)
    sign60_unc_p99 = round(16236791 + g60_p99)
    assert (sign60_1m_p99, sign60_16k_p99, sign60_unc_p99) == (201186, 232272, 16322640)
    assert (round(sign60_16k_p99 * 757.1 / 1e8, 2), round(sign60_1m_p99 * 757.1 / 1e8, 2)) == (1.76, 1.52)

    # Bonsai Regular & Custody Sign p99
    bon_w_p99 = inv99(lambda x: cdf_erlang3(x, 1.0 / 4141.0), 1e6)
    bon_cus_p99 = round((bon_sign_cus_b2s + bon_sign_cus_b2b) - 3 * 4141 + bon_w_p99)
    bon_reg_g_p99 = inv99(lambda x: cdf_exp_erlang3(x, 1.0 / (4 * 512.0), 1.0 / 4141.0), 1e6)
    bon_reg_p99 = round((bon_sign_reg_b2s + bon_sign_reg_b2b) - 3 * 4141 - 4 * 512 + bon_reg_g_p99)
    assert (round(bon_reg_p99 / 1e3, 1), round(bon_cus_p99 / 1e3, 1)) == (205.0, 313.6)
    bon_reg_cyc_fix = (bon_sign_reg_b2s - 3 * 4141) * b2s_m33 + (bon_sign_reg_b2b - 4 * 512) * 3600
    bon_reg_cyc_p99 = bon_reg_cyc_fix + inv99(lambda x: cdf_exp_erlang3(x, 1.0 / (4 * 512 * 3600.0), 1.0 / (4141.0 * b2s_m33)), 1e10)
    assert round(bon_reg_cyc_p99 / 1e8, 2) == 2.41

    # leanSPHINCS & sphincs.art Sign p99
    ls_p99 = round(float(ls_cached) - 3 * float(ls_tries) + inv99(lambda x: cdf_erlang3(x, 1.0 / float(ls_tries)), 1e6))
    lc_p99 = round(float(lc_cached) - 3 * float(lc_tries) + inv99(lambda x: cdf_erlang3(x, 1.0 / float(lc_tries)), 1e6))
    assert (round(ls_p99 / 1e3, 1), round(lc_p99 / 1e3, 1)) == (333.3, 374.0)

    # SLH-DSA-128s Verify exact DP p99 (7 layers) & M33 / R1CS
    dp_slh = [0] * (32 * 15 + 1); dp_slh[0] = 1
    for _ in range(32):
        ndp = [0] * len(dp_slh)
        for s_v, cnt in enumerate(dp_slh):
            if cnt:
                for dv in range(16): ndp[s_v + dv] += cnt
        dp_slh = ndp
    tot_slh = sum(dp_slh); lpmf = {}
    for s_v, cnt in enumerate(dp_slh):
        if cnt:
            C_v = 480 - s_v
            st = C_v + (15 - (C_v & 15)) + (15 - ((C_v >> 4) & 15)) + (15 - ((C_v >> 8) & 15))
            lpmf[st] = lpmf.get(st, 0.0) + cnt / tot_slh
    cur_slh = {0: 1.0}
    for _ in range(7):
        nxt = {}
        for k1, p1 in cur_slh.items():
            for k2, p2 in lpmf.items(): nxt[k1 + k2] = nxt.get(k1 + k2, 0.0) + p1 * p2
        cur_slh = nxt
    acc_slh, slh_w_p99 = 0.0, 0
    for kv in sorted(cur_slh):
        acc_slh += cur_slh[kv]
        if acc_slh >= 0.99: slh_w_p99 = kv; break
    slh_s2_ver_p99 = round(float(ver_s2_mean) - sum(k * p for k, p in cur_slh.items()) + slh_w_p99)
    slh_sk_ver_p99 = round(float(ver_k_mean) - sum(k * p for k, p in cur_slh.items()) + slh_w_p99)
    assert (slh_s2_ver_p99, slh_sk_ver_p99) == (2378, 2339)
    assert round((slh_s2_ver_p99 * 1150 + 30000) / 1e5, 1) == 27.6
    assert (round(slh_s2_ver_p99 * 22187 / 1e6, 1), round(slh_sk_ver_p99 * 38400 / 1e6, 1)) == (52.8, 89.8)

    # HSS/LMS (20+20) Verify exact DP p99
    dp_hss = [0.0] * (32 * 255 + 1); dp_hss[0] = 1.0
    for _ in range(32):
        ndp, run = [0.0] * len(dp_hss), 0.0
        for s_v in range(len(dp_hss)):
            run += dp_hss[s_v] - (dp_hss[s_v - 256] if s_v >= 256 else 0.0)
            ndp[s_v] = run / 256.0
        dp_hss = ndp
    hlvl = {}
    for s_v, pv in enumerate(dp_hss):
        if pv > 0:
            C_v = 32 * 255 - s_v
            st = C_v + (255 - (C_v & 255)) + (255 - ((C_v >> 8) & 255))
            hlvl[st] = hlvl.get(st, 0.0) + pv
    h2 = {}
    for k1, p1 in hlvl.items():
        for k2, p2 in hlvl.items(): h2[k1 + k2 + 122] = h2.get(k1 + k2 + 122, 0.0) + p1 * p2
    acc_h, hss_ver_p99 = 0.0, 0
    for kv in sorted(h2):
        acc_h += h2[kv]
        if acc_h >= 0.99: hss_ver_p99 = kv; break
    assert hss_ver_p99 == 10322 and round(hss_ver_p99 * 22187 / 1e6, 1) == 229.0
    # pqm4 commit 0dd10ee5 STM32F407 m4f/m4fstack cycle->100 MHz ms & stack KiB conversions
    assert (round(1421623 / 1e5, 1), round(3943121 / 1e5, 1)) == (14.2, 39.4)
    assert (round(3242333 / 1e5, 1), round(12134284 / 1e5, 1)) == (32.4, 121.3)
    assert (round(396949 / 1e5, 1), round(22469685 / 1e5)) == (4.0, 225)
    assert (round(8912 / 1024, 1), round(44816 / 1024, 1), round(2712 / 1024, 1), round(5080 / 1024, 1)) == (8.7, 43.8, 2.6, 5.0)
    assert (round(2976 / 1024, 1), round(41952 / 1024)) == (2.9, 41)

    # Guessing losses e*(k*q_s + 1) for reducing sm-ow-open back to non-adaptive sm-ow
    assert abs(math.log2(math.e * (16 * Q_CAP + 1)) - 35.34) < 0.01
    assert abs(math.log2(math.e * (14 * (1 << 64) + 1)) - 69.25) < 0.01

    # Dataset arrays: the exact raw-TSV pooled medians from devonjonte/bench-sigs @ a60a357
    # (results/2026-12-07-blincs-0x60/raw/*.tsv): 7 hosts x 16 Panel A medians and 7 hosts x 14 Panel B
    # medians (210 in all). They back the cross-host ratio bounds quoted in "Reading the benchmarks".
    panelA_expected = [
        # (BLINCS s64, BonR s64, BonC s64, SLHf s64, SLHs s64, FN s64, MLn s64, MLvg s64, FAEST s64,
        #  BLINCS v64, BonR v64, BonC v64, SLHs v64, FN v64, MLn v64, MLvg v64)
        (  405.9398, 11780.0556, 17967.9915,  3763.6873, 77125.9707,   100.7993,    37.0267,    21.9437,  1337.0973,     3.2231,    43.9495,    44.0462,   118.4523,    20.3646,    11.4462,     7.0055),  # Ryzen 9700X
        (  508.1808, 14851.7371, 22647.0403,  4719.6261, 97551.0425,   127.2688,    46.6567,    27.5558,  1682.7075,     4.0589,    55.5236,    55.5190,   150.4817,    25.7307,    14.4444,     8.7763),  # EPYC 9255
        ( 1686.9029, 43377.8663, 66261.0225, 10683.4268, 219052.1450,   323.2267,   115.7541,    70.9711,  4499.3228,    11.4338,   163.1473,   163.0442,   372.7579,    72.6213,    33.0380,    23.1538),  # Xeon 6330
        ( 1727.7481, 19535.0156, 29751.7809,  6677.0382, 136694.7840,   160.6607,    64.1943,    47.7652,  3039.8208,     8.4840,    74.1932,    74.6432,   207.6515,    34.9148,    19.1482,    17.4868),  # 2x EPYC 7443
        ( 1090.9547, 11550.2614, 17709.3691, 11870.6970, 246353.6040,    80.9625,    38.1640,    25.3841,  1817.3221,     6.5087,    43.3501,    43.3355,   246.8131,    11.8324,    12.6863,     8.7339),  # Apple M6
        ( 1224.2538, 12471.4813, 19060.8809, 13823.4699, 282496.5420,   101.0017,    42.4067,    28.5860,  2203.6750,     7.2997,    47.6236,    47.3679,   280.9406,    14.5671,    13.9229,     9.9328),  # Apple M4
        ( 4378.8370, 23423.8133, 35759.6225, 28466.0920, 590089.7700,   248.8478,   126.4140,    91.5383,  7238.3271,    19.8423,    90.3675,    90.2489,   585.9907,    35.7102,    41.8985,    32.7575),  # AmpereOne VM
    ]
    panelB_expected = [
        # (BLINCS v1m, BonR v1m, BonC v1m, SLHs v1m, FN v1m, MLn v1m, MLvg v1m,
        #  BLINCS s1m, FN s1m, MLn s1m, MLvg s1m,
        #  BLINCS s16m, MLn s16m, MLvg s16m)
        (   62.4454,   568.8888,   568.4301,  1720.7790,  1779.9958,  1476.5345,  1355.2892,   527.3754,  1858.4710,  1492.6818,  1370.4644,  2356.6428, 23496.3727, 21596.8813),  # Ryzen 9700X
        (   78.2888,   715.4468,   714.8878,  2175.2993,  2237.8312,  1864.7655,  1707.8094,   660.0253,  2337.4334,  1885.8481,  1727.5862,  2939.5766, 29670.2576, 27222.3634),  # EPYC 9255
        (  267.0042,  2312.3733,  2312.7766,  6315.4406,  5977.4897,  3752.4486,  4364.1962,  2212.4871,  6236.0919,  3807.5900,  4400.5259, 10162.5929, 59630.2690, 68781.8393),  # Xeon 6330
        (  218.5852,   952.2990,   955.6139,  2817.4935,  2987.2758,  1981.5293,  2088.9356,  2152.1188,  3109.6287,  2011.8446,  2119.6943,  8586.9745, 31452.2461, 33169.7418),  # 2x EPYC 7443
        (  144.3106,   625.0352,   625.1581,  1814.2198,  2185.8235,  1263.0134,   844.8873,  1367.3851,  2249.5058,  1279.5095,   862.1659,  5557.4089, 20135.7707, 13406.4768),  # Apple M6
        (  164.6417,   690.7262,   685.7737,  1965.2120,  2258.9456,  1336.8812,   944.4614,  1531.3452,  2344.0517,  1352.3310,   965.9602,  6640.1231, 21276.2918, 15007.0810),  # Apple M4
        (  674.5879,  1177.2499,  1172.5796,  3858.4600,  5059.1842,  3246.2546,  3147.5543,  5807.7253,  5277.8857,  3302.0541,  3211.0624, 29048.5900, 52768.4300, 50353.8833),  # AmpereOne VM
    ]

    # Verify all cross-host min/max speedup & slowdown bounds quoted in "Reading the benchmarks"
    def minmax_ratio(rows, i_num, i_den, idxs=range(7)):
        vals = [rows[i][i_num] / rows[i][i_den] for i in idxs]
        return min(vals), max(vals)

    def minmax_minpair_ratio(rows, i_a, i_b, i_den, idxs=range(7)):
        vals = [min(rows[i][i_a], rows[i][i_b]) / rows[i][i_den] for i in idxs]
        return min(vals), max(vals)

    # 64 B Verify: ALL 7 hosts (BLINCS-128 0x60 is fastest on every host!)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 15, 9)) == (1.34, 2.17)             # vs VG (all 7)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 15, 9, range(4))) == (2.03, 2.17)   # vs VG (x86)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 15, 9, range(4, 7))) == (1.34, 1.65) # vs VG (ARM)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 14, 9)) == (1.91, 3.56)             # vs mldsa-native (all 7)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 13, 9)) == (1.80, 6.35)             # vs FN-DSA (all 7)
    assert tuple(round(x, 2) for x in minmax_minpair_ratio(panelA_expected, 10, 11, 9)) == (4.55, 14.26) # vs faster Bonsai (all 7)
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 12, 9, range(4))) == (24.5, 37.1)   # vs SLH-128s (x86)
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 12, 9, range(4, 7))) == (29.5, 38.5) # vs SLH-128s (ARM64)
    # 64 B Sign: hash/FAEST speedups & lattice slowdowns across all 7 hosts
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 1, 0)) == (5.35, 29.23)             # vs Bonsai R
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 2, 0)) == (8.17, 44.56)             # vs Bonsai C
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 3, 0)) == (3.86, 11.29)             # vs SLH-128f
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 4, 0)) == (79.1, 230.7)             # vs SLH-128s
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 8, 0)) == (1.65, 3.31)              # vs FAEST
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 0, 6)) == (10.9, 34.6)              # slowdown vs ML-DSA n
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 0, 7)) == (18.4, 47.8)              # slowdown vs VG
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 0, 5)) == (3.99, 17.60)             # slowdown vs FN-DSA
    # 1 MiB Verify (all 7 hosts), 1 MiB Sign (3 AVX-512 hosts: 0..2), 16 MiB Sign (ALL 7 hosts!)
    assert tuple(round(x, 2) for x in minmax_minpair_ratio(panelB_expected, 1, 2, 0)) == (1.74, 9.13)   # 1 MiB Ver vs faster Bonsai
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 6, 0)) == (4.67, 21.81)             # 1 MiB Ver vs VG
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 5, 0)) == (4.81, 23.82)             # 1 MiB Ver vs ML-DSA n
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 4, 0)) == (7.50, 28.58)             # 1 MiB Ver vs FN-DSA
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 9, 7, range(3))) == (1.72, 2.86)    # 1 MiB Sign vs ML-DSA n (AVX-512)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 10, 7, range(3))) == (1.99, 2.62)   # 1 MiB Sign vs VG (AVX-512)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 12, 11)) == (1.82, 10.09)           # 16 MiB Sign vs ML-DSA n (all 7)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 13, 11)) == (1.73, 9.26)            # 16 MiB Sign vs VG (all 7)

    import os, re
    tex_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "BLINCS_COMPARISON.tex")
    tex_src = open(tex_path, encoding="utf-8").read()
    m_tab = re.search(r"\\label\{tab:bench7\}(.*?)\\end\{table\}", tex_src, re.S)
    assert m_tab is not None, "tab:bench7 not found in BLINCS_COMPARISON.tex"
    tab7 = m_tab.group(1)

    def strip_bf(s: str) -> str:
        return re.sub(r"\\textbf\{((?:\{[^{}]*\}|[^{}])*)\}", r"\1", s).strip()

    def parse_val_us(tok: str) -> tuple[float, float]:
        t = strip_bf(tok).replace(r"\,", " ").strip()
        m = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)\s*(\\textmu s|ms|s)", t)
        assert m, f"Cannot parse cell token: {tok!r}"
        num_s, unit = m.group(1), m.group(2)
        dec = len(num_s.split(".")[1]) if "." in num_s else 0
        mult = {r"\textmu s": 1.0, "ms": 1e3, "s": 1e6}[unit]
        tol = 0.51 * (10.0 ** (-dec)) * mult
        return float(num_s) * mult, tol

    def verify_tab7_tex(tab_src: str) -> None:
        host_labels = ["Ryzen 9700X", "Apple M6", "AmpereOne"]
        host_idx = [0, 4, 6]  # positions of the displayed hosts in the 7-host dataset arrays
        panA_headers, panA_rows = [], []
        panB_headers, panB_rows = [], []
        in_panel = None
        for line in tab_src.splitlines():
            if "Panel A:" in line:
                in_panel = "A"
                continue
            if "Panel B:" in line:
                in_panel = "B"
                continue
            if "Panel C:" in line:
                in_panel = "C"
                continue
            if "&" not in line:
                continue
            cols = [c.strip() for c in line.split(r"\\")[0].split("&")]
            if in_panel == "A":
                if "64\\,B Sign" in line or "Machine" in line:
                    panA_headers.append(cols)
                else:
                    assert len(cols) == 12, f"Panel A row arity != 12: {cols}"
                    panA_rows.append(cols)
            elif in_panel == "B":
                if "1\\,MiB Verify" in line or "Machine" in line:
                    panB_headers.append(cols)
                else:
                    assert len(cols) == 11, f"Panel B row arity != 11: {cols}"
                    panB_rows.append(cols)

        # Strict schema & column-order verification for Panel A headers
        assert len(panA_headers) == 2, f"Expected 2 Panel A header rows, got {len(panA_headers)}"
        assert [re.sub(r"\\multicolumn\{\d+\}\{[^}]*\}\{(.*)\}", r"\1", c) for c in panA_headers[0]] == [
            "", r"\textbf{64\,B Sign}", r"\textbf{64\,B Verify}",
        ], f"Panel A group header mismatch: {panA_headers[0]}"
        assert [strip_bf(c) for c in panA_headers[1]] == [
            "Machine", "BLINCS", "Bonsai", "SLH-f", "FN-DSA", "ML-DSA", "FAEST",
            "BLINCS", "Bonsai", "SLH-s", "FN-DSA", "ML-DSA",
        ], f"Panel A subheader mismatch: {panA_headers[1]}"

        # Strict schema & column-order verification for Panel B headers
        assert len(panB_headers) == 2, f"Expected 2 Panel B header rows, got {len(panB_headers)}"
        assert [re.sub(r"\\multicolumn\{\d+\}\{[^}]*\}\{(.*)\}", r"\1", c) for c in panB_headers[0]] == [
            "", r"\textbf{1\,MiB Verify}", r"\textbf{1\,MiB Sign}", r"\textbf{16\,MiB Sign}",
        ], f"Panel B group header mismatch: {panB_headers[0]}"
        assert [strip_bf(c) for c in panB_headers[1]] == [
            "Machine", "BLINCS", "Bonsai", "SLH-s", "FN-DSA", "ML-DSA",
            "BLINCS", "FN-DSA", "ML-DSA", "BLINCS", "ML-DSA",
        ], f"Panel B subheader mismatch: {panB_headers[1]}"

        # Panel A: 3 hosts x 11 displayed medians = 33 cells.
        # Dataset columns: 0 BLINCS s, 1 BonR s, 2 BonC s, 3 SLHf s, 4 SLHs s, 5 FN s, 6 MLn s, 7 MLvg s, 8 FAEST s,
        #                  9 BLINCS v, 10 BonR v, 11 BonC v, 12 SLHs v, 13 FN v, 14 MLn v, 15 MLvg v.
        assert len(panA_rows) == 3, f"Expected 3 Panel A rows, got {len(panA_rows)}"
        for label, di, rowA in zip(host_labels, host_idx, panA_rows):
            assert label in rowA[0], f"Panel A host mismatch: {rowA[0]} (expected {label})"
            e = panelA_expected[di]
            assert e[1] < e[2] and e[3] < e[4], "displayed Bonsai / SLH-DSA Sign variant is not the faster one"
            expA = [e[0], e[1], e[3], e[5], min(e[6], e[7]), e[8], e[9], min(e[10], e[11]), e[12], e[13], min(e[14], e[15])]
            for j, (tok, exp_us) in enumerate(zip(rowA[1:], expA)):
                got_us, tol = parse_val_us(tok)
                assert abs(got_us - exp_us) <= tol, f"Panel A {label} cell {j}: {got_us} vs {exp_us} (tol {tol})"

        # Panel B: 3 hosts x 10 displayed medians = 30 cells.
        # Dataset columns: 0 BLINCS v1m, 1 BonR v1m, 2 BonC v1m, 3 SLHs v1m, 4 FN v1m, 5 MLn v1m, 6 MLvg v1m,
        #                  7 BLINCS s1m, 8 FN s1m, 9 MLn s1m, 10 MLvg s1m, 11 BLINCS s16m, 12 MLn s16m, 13 MLvg s16m.
        assert len(panB_rows) == 3, f"Expected 3 Panel B rows, got {len(panB_rows)}"
        for label, di, rowB in zip(host_labels, host_idx, panB_rows):
            assert label in rowB[0], f"Panel B host mismatch: {rowB[0]} (expected {label})"
            e = panelB_expected[di]
            expB = [e[0], min(e[1], e[2]), e[3], e[4], min(e[5], e[6]), e[7], e[8], min(e[9], e[10]), e[11], min(e[12], e[13])]
            for j, (tok, exp_us) in enumerate(zip(rowB[1:], expB)):
                got_us, tol = parse_val_us(tok)
                assert abs(got_us - exp_us) <= tol, f"Panel B {label} cell {j}: {got_us} vs {exp_us} (tol {tol})"

    verify_tab7_tex(tab7)

    # Negative parser regression tests (confirming all 5 corruptions are rejected!)
    neg_cases = [
        ("swapped Panel A ML-DSA/FAEST headers",
         tab7.replace(r"\textbf{ML-DSA} & \textbf{FAEST}", r"\textbf{FAEST} & \textbf{ML-DSA}", 1)),
        ("mutated Panel B 16 MiB -> 8 MiB group header",
         tab7.replace(r"\textbf{16\,MiB Sign}", r"\textbf{8\,MiB Sign}", 1)),
        ("Panel A Bonsai Sign unit mismatch (us instead of ms)",
         tab7.replace(r"& 11.8\,ms &", r"& 11.8\,\textmu s &", 1)),
        ("Panel A ML-DSA Verify shows the slower build on Ryzen 9700X",
         tab7.replace(r"& 7.01\,\textmu s \\", r"& 11.4\,\textmu s \\", 1)),
        ("Panel B perturbed BLINCS 1 MiB Verify median",
         tab7.replace(r"\textbf{62.4\,\textmu s}", r"\textbf{69.9\,\textmu s}", 1)),
    ]
    for label, bad_tab in neg_cases:
        assert bad_tab != tab7, f"Negative test setup did not mutate tab7 for {label}"
        try:
            verify_tab7_tex(bad_tab)
            raise AssertionError(f"Negative parser test FAILED to reject: {label}")
        except AssertionError as exc:
            if "FAILED to reject" in str(exc):
                raise
    print("Structurally verified Panel A/B headers, the 3 displayed hosts, arity, units, all 33 Panel A cells & 30 Panel B cells (63 displayed medians against the 210-median dataset arrays, + 5 negative parser regressions PASSED).")

    print("ALL ASSERTIONS IN check_comparison_counts.py EXECUTED (NO -O) AND PASSED.")


if __name__ == "__main__":
    main()
