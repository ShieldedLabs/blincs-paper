#!/usr/bin/env python3
"""Verification & modeling script for BLINCS_COMPARISON.tex (v2.4, rev 2026-12-10-r2; run with `python3 -B`, NOT `-O`).

Explicitly separates five categories of verified quantities (external benchmark TSVs,
hardware-wallet timings, and zk.golf records are transcribed constants, not ingested raw):
  1. EXACT IDENTITIES: wire/key/cache sizes (BLINCS r2, SLH-DSA-128s/f, Bonsai 0.4.0-rc.2,
     ethereum/lean-sphincs @ 28e21de4, HSS/LMS), 64 B / 36 B compression & permutation counts,
     pooled-R1CS worst-case hash calls, WOTS-MT multiset capacity, and Appendix A virtual-tree
     target counts.
  2. ZKGOLF F2-R1CS HASH-CORE MODEL: Lean-4-verified pure R1CS-over-GF(2) per-compression
     counts from https://zk.golf/ (BLAKE3=10,298; SHA-256=22,187), derived Keccak-f[1600]
     chi-gate count (38,400), and modeled BLAKE2s/BLAKE2b/SHA-512 counts multiplied by
     verification calls.
  3. EXACT BINOMIAL & MULTI-USER NA FORS BOUNDS: exact finite Binomial single-user FORS
     occupancy for BLINCS (r2), Poisson average-slot estimates for alternatives, and
     uniform Multinomial Negative Association worst-user bounds at U = 10^15 keys plus
     PK.seed collision / preprocessing floors.
  4. EXACT-IMAGE MONTE CARLO POST-REUSE DIAGNOSTICS: WOTS-MT (full multinomial type, 20,000 pairs),
     WOTS+ w=4 (20,000 pairs), Bonsai WOTS+C, leanSPHINCS WOTS+C, classic WOTS+ w=16, and WOTS+CS (5,000 pairs each).
  5. BENCHMARK & MCU MODELS: tab:m33 Cortex-M33 cycle models for BLINCS (r2), SLH-DSA,
     and Bonsai (0.4.0-rc.2), plus tab:bench7 Panels A and B (bench-sigs @ 260838c4,
     dataset 2026-12-10-blincs-128 paired with locked baselines @ 4654fb7) structurally parsed
     directly from BLINCS_COMPARISON.tex with 5 negative parser regression tests.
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
        raise RuntimeError("check_comparison_counts.py must be run WITHOUT -O so all assertions execute.")
    test_exact_image_dp_exhaustive()

    print("=" * 78)
    print("1. EXACT IDENTITIES: BLINCS (rev 2026-12-10-r2, WOTS-MT w=5 L=64 S=89, FORS 16x2^11, [8,8,14])")
    print("=" * 78)
    # WOTS-MT multiset size: 64! / (23! 14! 12! 9! 6!) > 2^128 (deterministic fixed-weight)
    wots_mt_tot = math.factorial(64) // (
        math.factorial(23) * math.factorial(14) * math.factorial(12) * math.factorial(9) * math.factorial(6)
    )
    assert wots_mt_tot > (1 << 128) and abs(math.log2(wots_mt_tot) - 128.4028) < 0.001
    assert 0 * 23 + 1 * 14 + 2 * 12 + 3 * 9 + 4 * 6 == 89

    # Wire & VK sizes across Table 1 hash-based schemes (r2)
    vk_r2, sig_r2 = 48, 32 + 16 * (1 + 11) * 16 + 3 * 64 * 16 + (8 + 8 + 14) * 16
    vk_slh, sig_slh_s = 32, 16 * (1 + 14 * 13 + 7 * 35 + 63)
    sig_slh_f = 16 * (1 + 33 * 7 + 22 * 35 + 66)
    vk_bon, sig_bon = 40, 20 + 18 * 220 + 3 * 1064 + 32 * 20
    vk_hss, sig_hss_32 = 60, 4 + 2 * (4 + 4 + 32 + 34 * 32 + 4 + 20 * 32) + 56
    sig_hss_24 = 4 + 2 * (4 + 4 + 24 + 26 * 24 + 4 + 20 * 24) + 48
    assert (vk_r2, sig_r2, vk_r2 + sig_r2) == (48, 6656, 6704)
    assert round((1 - sig_r2 / sig_slh_s) * 100, 1) == 15.3
    assert (vk_slh, sig_slh_s, sig_slh_f) == (32, 7856, 17088)
    assert (vk_bon, sig_bon, vk_bon + sig_bon) == (40, 7812, 7852)
    assert (vk_hss, sig_hss_32, vk_hss + sig_hss_32, sig_hss_24) == (60, 3604, 3664, 2332)
    # Canonical r2 layer-2 binary-heap caches: 512 KiB (h=0..14), 256 KiB (h=1..14), 16 KiB (h=5..14), 4 KiB (h=7..14)
    assert ((1 << 15) * 16, (1 << 14) * 16, (1 << 10) * 16, (1 << 8) * 16) == (524288, 262144, 16384, 4096)

    # Every structured domain 0x1..0xC in r2 is strictly <= 64 B (1 BLAKE3 compression, 32 B folded out)
    assert all(b3_comps(n) == 1 for n in (0, 16, 32, 64))
    c_m64 = b3_comps(64)
    assert c_m64 == 1
    wots_r2_leaf = 32 + 64 * 4 + 21  # 309 (32 Dual PRF 0x8 + 256 chain steps + 21 QuadFold 0xA)
    kg_r2 = (1 << 14) * wots_r2_leaf + ((1 << 14) - 1)  # 5,079,039
    fors_r2 = 16 * (1024 + 2048 + 2047) + 5             # 81,909 (1024 Dual PRF 0x4 + 2048 leaves + 2047 parents + 5 QuadFold 0x7)
    l0_r2 = (1 << 8) * wots_r2_leaf + ((1 << 8) - 1)    # 79,359
    l2_act_r2 = 32 + (64 * 4 - 89)                      # 199 (active L2 WOTS-MT signing)
    pre_sign_r2 = (2 + c_m64) + (2 + c_m64)             # 6 (0xC + 0x3 + H_SALT + 0x1 + H_MSG + 0x2)
    sign_r2_512k = pre_sign_r2 + fors_r2 + 2 * l0_r2 + l2_act_r2
    sign_r2_256k = sign_r2_512k - l2_act_r2 + (2 * wots_r2_leaf + 1)
    sign_r2_16k = sign_r2_512k - l2_act_r2 + (32 * wots_r2_leaf + 31)
    sign_r2_4k = sign_r2_512k - l2_act_r2 + (128 * wots_r2_leaf + 127)
    sign_r2_unc = sign_r2_512k - l2_act_r2 + kg_r2
    ver_r2 = (2 + c_m64) + (16 * (1 + 11) + 5) + 3 * (89 + 21) + (8 + 8 + 14)
    assert (wots_r2_leaf, fors_r2, l0_r2, l2_act_r2, kg_r2, ver_r2) == (309, 81909, 79359, 199, 5079039, 560)
    assert (sign_r2_512k, sign_r2_256k, sign_r2_16k, sign_r2_4k, sign_r2_unc) == (240832, 241252, 250552, 280312, 5319672)
    assert round((ver_r2 - 3) / sign_r2_512k * 100, 2) == 0.23
    assert round(kg_r2 / sign_r2_512k, 1) == 21.1
    # Verify "where the calls go" breakdown (tab:call_breakdown) for BLINCS r2
    assert (2 + c_m64, 16 * (1 + 11), 3 * 89, 8 + 8 + 14, 5 + 3 * 21) == (3, 192, 267, 30, 68)
    assert 3 + 192 + 267 + 30 + 68 == ver_r2
    # Per-chain unpooled R1CS call count for BLINCS r2 (3*(64*4+21) + 197 + 30 + 3 = 1,061)
    ver_r2_per_chain = 3 * (64 * 4 + 21) + (16 * (1 + 11) + 5) + (8 + 8 + 14) + (2 + c_m64)
    assert ver_r2_per_chain == 1061
    print(f"BLINCS r2: VK={vk_r2} Sig={sig_r2} KG={kg_r2:,} Sign512K={sign_r2_512k:,} Sign16K={sign_r2_16k:,} Sign4K={sign_r2_4k:,} Ver={ver_r2} (per-chain={ver_r2_per_chain})")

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

    # Bonsai ZPQ-B2SB-160 (0.4.0-rc.2 @ 8b4c6d70, |M|=64 B, ctx=empty):
    # G = BLAKE2s-256[WOT](S || A || V || c) is 66 B (2 BLAKE2s blocks);
    # I = BLAKE2b-512[MSG](R || pk || M') is 62 + 0 + 64 = 126 B (1 BLAKE2b block);
    # D = BLAKE2b-512[DGS](R || S || I) is 104 B (1 BLAKE2b block).
    def b2s_comps(n: int) -> int:
        return max(1, (n + 63) // 64)

    def b2b_comps(n: int) -> int:
        return max(1, (n + 127) // 128)

    bon_sig = sig_bon
    bon_b2s_mid = 18 + 18 * 10 + 3 * b2s_comps(66) + 3 * 139 + 32
    bon_b2b_mid = b2b_comps(62 + 64) + b2b_comps(104) + (b2b_comps(510) - 1) + 3 * (b2b_comps(1210) - 1)
    bon_b2s_raw = 2 * (18 + 18 * 10 + 3 * 139 + 32) + 3 * b2s_comps(66)
    bon_b2b_raw = b2b_comps(62 + 64) + b2b_comps(104) + b2b_comps(510) + 3 * b2b_comps(1210)
    assert (bon_sig, bon_b2s_mid, bon_b2b_mid, bon_b2s_mid + bon_b2b_mid) == (7812, 653, 32, 685)
    assert (bon_b2s_mid + 1, bon_b2b_mid + 1, bon_b2s_raw, bon_b2b_raw, bon_b2s_raw + bon_b2b_raw) == (654, 33, 1300, 36, 1336)
    # Bonsai ZPQ-B2SB-160 KeyGen & cached/uncached Sign expected counts (64 B msg, ctx=empty, midstate cached)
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

    # NIST SP 800-230 IPD Cat 1 small (q=2^24: h=22, d=1, k=6, a=24, w=4, L=68, n=16 B)
    L1_4, L2_4, L4, m4f, fmax4 = wots_dp_stats(128, 4)
    assert (L1_4, L2_4, L4, fmax4) == (64, 4, 68, 201)
    sig_230 = 16 * (1 + 6 * (1 + 24) + 1 * 68 + 22)
    assert sig_230 == 3856 and 32 + sig_230 == 3888
    tlen_230 = sha256_comps(22 + 16 * 68)
    tk_230 = sha256_comps(22 + 16 * 6)
    hmsg_230 = sha256_comps(48 + 64) + sha256_comps(16 + 16 + 32 + 4)
    assert (hmsg_230, 6 * 25, tk_230 + tlen_230, 22) == (4, 150, 20, 22)
    dp_w4 = [0] * (64 * 3 + 1); dp_w4[0] = 1
    for _ in range(64):
        ndp = [0] * len(dp_w4)
        for sv, cnt in enumerate(dp_w4):
            if cnt:
                for dv in range(4): ndp[sv + dv] += cnt
        dp_w4 = ndp
    tot_w4 = sum(dp_w4); pmf_w4 = {}
    for sv, cnt in enumerate(dp_w4):
        if cnt:
            Cv = 192 - sv
            st = Cv + sum(3 - ((Cv >> (2 * j)) & 3) for j in range(4))
            pmf_w4[st] = pmf_w4.get(st, 0) + cnt
    acc_w4, p99_w4 = 0, 0
    for st in sorted(pmf_w4):
        acc_w4 += pmf_w4[st]
        if acc_w4 * 100 >= 99 * tot_w4:
            p99_w4 = st; break
    ver_230_p99 = hmsg_230 + 6 * 25 + tk_230 + p99_w4 + tlen_230 + 22
    ver_230_pool = hmsg_230 + 6 * 25 + tk_230 + fmax4 + tlen_230 + 22
    fors_230 = 6 * (2 * (1 << 24) + ((1 << 24) - 1)) + tk_230
    kg_230 = (1 << 22) * (68 + 68 * 3 + tlen_230) + ((1 << 22) - 1)
    assert (p99_w4, ver_230_p99, ver_230_pool) == (123, 319, 397)
    assert round(fors_230 / 1e6, 1) == 302.0 and round(kg_230 / 1e9, 2) == 1.22 and round((kg_230 + fors_230 + 7) / 1e9, 2) == 1.52

    # HSS/LMS (20+20, N32) at w=2 (p=133, ls=6) and w=4 (p=67, ls=4)
    hss_w_stats = {}
    for wb, u_w, v_w, p_w, ls_w, exp_sig, exp_kg, exp_p99, exp_pool in [
        (2, 128, 5, 133, 6, 9940, 1.26, 661, 1012),
        (4, 64, 3, 67, 4, 5716, 2.33, 1309, 2134),
    ]:
        rad = 1 << wb; mx = rad - 1
        dp_l = [0.0] * (u_w * mx + 1); dp_l[0] = 1.0
        for _ in range(u_w):
            ndp, run = [0.0] * len(dp_l), 0.0
            for sv in range(len(dp_l)):
                run += dp_l[sv] - (dp_l[sv - rad] if sv >= rad else 0.0)
                ndp[sv] = run / rad
            dp_l = ndp
        hlv = {}
        for sv, pv in enumerate(dp_l):
            if pv > 0:
                Cv = u_w * mx - sv
                csv = Cv << ls_w
                st = Cv + sum(mx - ((csv >> (16 - wb * (j + 1))) & mx) for j in range(v_w))
                hlv[st] = hlv.get(st, 0.0) + pv
        flvl = sha256_comps(54 + 64) + sha256_comps(22 + p_w * 32) + sha256_comps(54) + 20 * sha256_comps(86)
        h2w = {}
        for k1, p1 in hlv.items():
            for k2, p2 in hlv.items():
                tc = 2 * flvl + k1 + k2
                h2w[tc] = h2w.get(tc, 0.0) + p1 * p2
        acc_w, p99_w = 0.0, 0
        for kv in sorted(h2w):
            acc_w += h2w[kv]
            if acc_w >= 0.99: p99_w = kv; break
        pool_w = max(h2w)
        sig_w = 4 + 2 * (4 + 4 + 32 + p_w * 32 + 4 + 20 * 32) + 56
        leaf_w = p_w + p_w * mx + sha256_comps(22 + p_w * 32) + 1
        kg_w = 2 * ((1 << 20) * leaf_w + ((1 << 20) - 1) * 2)
        assert (sig_w, round(kg_w / 1e9, 2), p99_w, pool_w) == (exp_sig, exp_kg, exp_p99, exp_pool)
        hss_w_stats[wb] = (p99_w, pool_w)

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

    c_r2 = ver_r2 * r1cs_b3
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
    assert round(c_r2 / 1e6, 2) == 5.77
    assert round(c_bon_mid / 1e6, 2) == 10.75 and round(c_bon_setup / 1e6, 2) == 10.80 and round(c_bon_raw / 1e6, 2) == 20.42
    assert round(c_bon_s2_mid / 1e6, 1) == 23.8 and round(c_bon_s2_raw / 1e6, 1) == 45.7
    assert round(c_s2 / 1e6, 1) == 86.4 and round(c_s2_mean / 1e6, 1) == 48.7
    assert round(c_sk / 1e6, 1) == 148.0 and round(c_sk_mean / 1e6, 1) == 82.7
    assert round(c_hss / 1e6, 1) == 376.1 and round(c_hss_mean / 1e6, 1) == 200.0
    assert (round(c_bon_mid / c_r2, 2), round(c_bon_setup / c_r2, 2), round(c_bon_raw / c_r2, 2),
            round(c_s2 / c_r2, 2), round(c_sk / c_r2, 2), round(c_hss / c_r2, 2)) == (
        1.86, 1.87, 3.54, 14.98, 25.66, 65.22
    )
    # Per-chain BLINCS R1CS, SP 800-230 R1CS, and HSS/LMS w=2,4 R1CS assertions
    c_r2_pc = ver_r2_per_chain * r1cs_b3
    c_230_pool, c_230_p99 = ver_230_pool * r1cs_s256, ver_230_p99 * r1cs_s256
    c_hss2_p99, c_hss2_pool = hss_w_stats[2][0] * r1cs_s256, hss_w_stats[2][1] * r1cs_s256
    c_hss4_p99, c_hss4_pool = hss_w_stats[4][0] * r1cs_s256, hss_w_stats[4][1] * r1cs_s256
    assert round(c_r2_pc / 1e6, 2) == 10.93 and round(c_r2_pc / c_r2, 2) == 1.89
    assert round(c_s2 / c_r2_pc, 2) == 7.91 and round(c_r2 / c_s2 * 100, 2) == 6.68
    assert (round(c_230_pool / 1e6, 2), round(c_230_p99 / 1e6, 2), round(c_230_pool / c_r2, 2), round(c_230_p99 / c_r2, 2)) == (8.81, 7.08, 1.53, 1.23)
    assert (round(c_hss2_pool / 1e6, 1), round(c_hss2_p99 / 1e6, 1), round(c_hss2_pool / c_r2, 2), round(c_hss2_p99 / c_r2, 2)) == (22.5, 14.7, 3.89, 2.54)
    assert (round(c_hss4_pool / 1e6, 1), round(c_hss4_p99 / 1e6, 1), round(c_hss4_pool / c_r2, 2), round(c_hss4_p99 / c_r2, 2)) == (47.3, 29.0, 8.21, 5.04)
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
    print(f"Hash-core F2-R1CS (M): r2={c_r2/1e6:.2f}, Bonsai-mid={c_bon_mid/1e6:.2f} ({c_bon_mid/c_r2:.2f}x), Bonsai-raw={c_bon_raw/1e6:.2f} ({c_bon_raw/c_r2:.2f}x), SLH-SHA2={c_s2/1e6:.1f} ({c_s2/c_r2:.2f}x), SLH-SHAKE={c_sk/1e6:.1f} ({c_sk/c_r2:.2f}x), HSS={c_hss/1e6:.1f} ({c_hss/c_r2:.2f}x)")

    print("\n" + "=" * 78)
    print("3. PROOF TARGET COUNTS, EXACT BINOMIAL & MULTI-USER NA FORS BOUNDS (rev 2026-12-10-r2)")
    print("=" * 78)
    for label, h, heights, a, k, w, L, exp in [
        ("BLINCS r2",   30, [8, 8, 14],   11, 16,  5, 64, (30.01, 45.00, 36.01, 38.01)),
        ("SLH-128s",        63, [9] * 7,      12, 14, 16, 35, (63.00, 78.81, 68.13, 72.04)),
        ("SLH-128f",        66, [3] * 22,      6, 33, 16, 35, (66.19, 77.04, 71.32, 75.23)),
        ("Bonsai Cust",     32, [8, 8, 16],   10, 18,  8, 53, (32.01, 46.17, 37.73, 40.54)),
        ("leanSPHINCS Aut", 28, [5, 5, 18],   10, 16, 16, 36, (28.05, 42.00, 33.22, 37.12)),
    ]:
        N_wots, cum = 0, 0
        for hl in heights:
            N_wots += 1 << (h - cum)
            cum += hl
        vals = (math.log2(N_wots), math.log2((1 << h) * k * (1 << a)),
                math.log2(N_wots * L), math.log2(N_wots * L * (w - 1)))
        for g, e in zip(vals, exp):
            assert abs(g - e) < 0.01, f"{label}: {g} != {e}"

    Q_CAP = 10 ** 9
    # Exact finite Binomial single-user FORS occupancy for BLINCS r2 (H=30, k=16, a=11)
    # Uses 120-digit Decimal Stirling log-factorials to avoid float64 lgamma cancellation at q=10^12
    def fors_binom_bits(q_s: int, H: int, k: int, a: int) -> float:
        with decimal.localcontext() as ctx:
            ctx.prec = 120
            D = decimal.Decimal
            pi = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117068")
            def d_lgamma_int(n: int):
                if n <= 100:
                    s = D(0)
                    for i in range(2, n): s += D(i).ln()
                    return s
                x = D(n); inv = D(1) / x; inv2 = inv * inv
                ln_f = x * x.ln() - x + D("0.5") * (D(2) * pi * x).ln() + inv * (
                    D(1) / D(12) + inv2 * (D(-1) / D(360) + inv2 * (D(1) / D(1260) + inv2 * (D(-1) / D(1680) + inv2 * D(1) / D(1188))))
                )
                return ln_f - x.ln()
            one = D(1)
            pD = one / D(1 << H)
            lam = float(D(q_s) * pD)
            r_lo = max(1, int(lam - 20.0 * math.sqrt(max(lam, 1.0))) - 60)
            r_hi = min(q_s, max(int(lam + 20.0 * math.sqrt(max(lam, 1.0))) + 120, 140))
            lq = d_lgamma_int(q_s + 1)
            lp1, lp2 = pD.ln(), (one - pD).ln()
            ln1m2a = (one - one / D(1 << a)).ln()
            tot = D(0)
            for r in range(r_lo, r_hi + 1):
                lp = lq - d_lgamma_int(r + 1) - d_lgamma_int(q_s - r + 1) + D(r) * lp1 + D(q_s - r) * lp2
                pc = one - (D(r) * ln1m2a).exp()
                if pc > 0:
                    tot += lp.exp() * (pc ** k)
            return float(-(tot.ln() / D(2).ln()))

    assert [round(fors_binom_bits(q, 30, 16, 11), 2) for q in (10**9, 10**10, 10**11, 10**12)] == [
        143.45, 114.01, 70.25, 23.13
    ]

    # Uniform Multinomial Negative Association worst-user FORS bound at U = 10^15
    def fors_mu_na_bits(U: int, q_s: int, h_live: int, h_total: int, k: int, a: int, r0_hi_pad: int = 140) -> float:
        p = 2.0 ** (-h_live)
        lam0 = q_s * p
        lnU = math.log(U)
        N_slots = 2.0 ** h_live
        r_max = max(320, int(lam0 + 25.0 * math.sqrt(max(lam0, 1.0)) + 160))
        lq = math.lgamma(q_s + 1)
        lp1, lp2 = math.log(p), math.log1p(-p)
        lp_arr = [lq - math.lgamma(r + 1) - math.lgamma(q_s - r + 1) + r * lp1 + (q_s - r) * lp2
                  if r <= q_s else -1e300 for r in range(r_max + 1)]
        g_arr = [0.0 if r == 0 else min(1.0, (r / (2.0 ** a)) ** k) for r in range(r_max + 1)]
        best = 1.0
        for r0 in range(max(2, int(lam0) + 1), min(r_max - 5, int(lam0) + r0_hi_pad)):
            tail_term = U * sum(math.exp(lp_arr[r]) * g_arr[r] for r in range(r0 + 1, r_max + 1))
            if tail_term >= best:
                continue
            gr0 = max(g_arr[r0], 1e-300)
            lo, hi = math.log(lnU / gr0) - 8.0, math.log(lnU / gr0) + 10.0
            def eval_ll(ll):
                lam = math.exp(ll)
                s = 0.0
                for r in range(1, r_max + 1):
                    x = lam * g_arr[min(r, r0)]
                    if x > 700.0:
                        return 1e300
                    s += math.exp(lp_arr[r]) * math.expm1(x)
                return (lnU + N_slots * math.log1p(s)) / (lam * N_slots) + tail_term
            best_ll, best_v = lo, 1e300
            for i in range(60):
                ll = lo + (hi - lo) * i / 59.0
                v = eval_ll(ll)
                if v < best_v:
                    best_v, best_ll = v, ll
            a_l, b_l = best_ll - 0.5, best_ll + 0.5
            phi = (math.sqrt(5.0) - 1.0) / 2.0
            c_l, d_l = b_l - phi * (b_l - a_l), a_l + phi * (b_l - a_l)
            fc, fd = eval_ll(c_l), eval_ll(d_l)
            for _ in range(30):
                if fc < fd:
                    b_l, d_l, fd = d_l, c_l, fc
                    c_l = b_l - phi * (b_l - a_l); fc = eval_ll(c_l)
                else:
                    a_l, c_l, fc = c_l, d_l, fd
                    d_l = a_l + phi * (b_l - a_l); fd = eval_ll(d_l)
            v_opt = min(fc, fd)
            if v_opt < best:
                best = v_opt
        return -math.log2(best) + (h_total - h_live)

    U_15 = 10 ** 15
    assert abs(fors_mu_na_bits(U_15, 10**9, 30, 30, 16, 11) - 133.21) < 0.02
    assert abs(fors_mu_na_bits(U_15, 10**10, 30, 30, 16, 11) - 112.37) < 0.02
    assert abs(fors_mu_na_bits(U_15, 10**11, 30, 30, 16, 11) - 69.65) < 0.02
    assert abs(fors_mu_na_bits(U_15, 1 << 21, 23, 32, 18, 10) - 141.3) < 0.05
    assert abs(fors_mu_na_bits(U_15, 1 << 28, 32, 32, 18, 10) - 146.7) < 0.05
    assert abs(fors_mu_na_bits(U_15, 340_000, 20, 28, 16, 10) - 124.0) < 0.05
    assert abs(fors_mu_na_bits(U_15, 32_610_000, 28, 28, 16, 10) - 127.4) < 0.05
    for p_bits, exp_coll, exp_pre in [(256, 157.3, 206.2), (160, 61.3, 110.2), (144, 45.3, 94.2), (128, 29.3, 78.2)]:
        assert round(p_bits + 1 - 2 * math.log2(U_15), 1) == exp_coll
        assert round(p_bits - math.log2(U_15), 1) == exp_pre
    # Triple seed collision (omega=2) for 128-bit PK.seed at U=10^15: binom(U,3)/2^256
    assert abs(-(3 * math.log2(U_15) - math.log2(6) - 256) - 109.10) < 0.01

    # Full-tree virtual setup accounting bounds (BLINCS r2 vs SLH-DSA-128s, U=1 and U=10^15)
    # Includes +1 for 0xC SK_PRF derivation per user (exact C_all = 88,283,280,130,048)
    C_all_r2 = (1 + (1 << 30) * (16 * 3072 + 16 * 2047 + 5)
                + ((1 << 30) + (1 << 22) + (1 << 14)) * (32 + 64 * 4 + 21)
                + ((1 << 22) * 255 + (1 << 14) * 255 + 16383))
    assert C_all_r2 == 88283280130048
    N_wots_slhs = sum(1 << (63 - 9 * l) for l in range(7))
    C_all_slhs = ((1 << 63) * (14 * (2 * 4096 + 4095) + 1)
                  + N_wots_slhs * (35 + 35 * 15 + 1)
                  + sum((1 << (63 - 9 * (l + 1))) * 511 for l in range(7)))
    assert round(math.log2(C_all_r2), 2) == 46.33 and round(math.log2(U_15 * C_all_r2), 2) == 96.16
    assert round(math.log2(C_all_slhs), 2) == 80.40 and round(math.log2(U_15 * C_all_slhs), 2) == 130.23
    assert round(128 - math.log2(12 * C_all_r2), 2) == 78.09
    assert round(128 - math.log2(12 * U_15 * C_all_r2), 2) == 28.26
    assert round(128 - math.log2(12 * C_all_slhs), 1) == 44.0

    # High-precision Decimal Multinomial NA for large-slot SLH-DSA-128s (q=2^64, H=63) & SP 800-230 Cat 1 (q=2^24, H=22)
    def fors_mu_na_dec(U: int, q_s: int, h_live: int, h_total: int, k: int, a: int) -> float:
        with decimal.localcontext() as ctx:
            ctx.prec = 100
            D = decimal.Decimal
            qD, N_slots, one = D(q_s), D(1 << h_live), D(1)
            pD = one / N_slots
            lnp, ln1mp, lnU = pD.ln(), (one - pD).ln(), D(U).ln()
            lam0 = float(qD * pD)
            r_max = max(120, int(lam0 + 25.0 * math.sqrt(max(lam0, 1.0)) + 100))
            lp = [D(0)] * (r_max + 1)
            lp[0] = qD * ln1mp
            for r in range(1, r_max + 1):
                lp[r] = lp[r - 1] + (qD - D(r - 1)).ln() - D(r).ln() + lnp - ln1mp
            probs = [x.exp() for x in lp]
            tD = D(1 << a)
            g = [D(0)] + [min(one, (D(r) / tD) ** k) for r in range(1, r_max + 1)]
            best = one
            for r0 in range(max(2, int(lam0) + 1), min(r_max - 5, int(lam0) + 100)):
                tail = D(U) * sum(probs[r] * g[r] for r in range(r0 + 1, r_max + 1))
                if tail >= best: continue
                gr0 = max(g[r0], D("1e-90"))
                lo, hi = float((lnU / gr0).ln()) - 8.0, float((lnU / gr0).ln()) + 10.0
                def ev(ll):
                    lam = D(ll).exp(); s = D(0)
                    for r in range(1, r_max + 1):
                        x = lam * g[min(r, r0)]
                        if x > 200: return D("1e99")
                        s += probs[r] * (x.exp() - one)
                    return (lnU + N_slots * (one + s).ln()) / (lam * N_slots) + tail
                best_ll, best_v = lo, D("1e99")
                for i in range(36):
                    ll = lo + (hi - lo) * i / 35.0
                    v = ev(ll)
                    if v < best_v: best_v, best_ll = v, ll
                a_l, b_l = best_ll - 0.6, best_ll + 0.6
                phi = (math.sqrt(5.0) - 1.0) / 2.0
                c_l, d_l = b_l - phi * (b_l - a_l), a_l + phi * (b_l - a_l)
                fc, fd = ev(c_l), ev(d_l)
                for _ in range(22):
                    if fc < fd:
                        b_l, d_l, fd = d_l, c_l, fc
                        c_l = b_l - phi * (b_l - a_l); fc = ev(c_l)
                    else:
                        a_l, c_l, fc = c_l, d_l, fd
                        d_l = a_l + phi * (b_l - a_l); fd = ev(d_l)
                v_opt = min(fc, fd)
                if v_opt < best: best = v_opt
            return float(-(best.ln() / D(2).ln()) + D(h_total - h_live))

    assert round(fors_mu_na_dec(U_15, 1 << 64, 63, 63, 14, 12), 2) == 133.73
    assert round(fors_mu_na_dec(U_15, 1 << 24, 22, 22, 6, 24), 2) == 128.60
    # Bonsai Custody & Regular exact finite-PGF Poisson average-slot estimates across Table 3 (10^7 .. 10^12)
    def fors_avg_slot_poisson_any(h_live: int, h_total: int, q_s: int, k: int, a: int) -> float:
        with decimal.localcontext() as ctx:
            ctx.prec = 160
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

    # Official ethereum/lean-sphincs @ 28e21de4 (n=18 B, h=18+5+5=28, FORS 16x2^10, WOTS+C v=36 w=16 T=340, 36 B msg)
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

    ls_n, ls_layers, ls_k, ls_a, ls_v, ls_w, ls_T = 18, (18, 5, 5), 16, 10, 36, 16, 340
    ls_h = sum(ls_layers)
    ls_sig = ls_n + ls_k * (ls_a + 1) * ls_n + sum(4 + ls_v * ls_n + hl * ls_n for hl in ls_layers)
    ls_tk = keccak256_perms(ls_n + 22 + ls_k * ls_n)
    ls_tv = keccak256_perms(ls_n + 22 + ls_v * ls_n)
    ls_enc = keccak256_perms(ls_n + 22 + ls_n + 4)
    ls_dig = keccak256_perms(3 * ls_n + 42 + 36)
    ls_rnd = keccak256_perms(32 + ls_n + 42 + 36)
    ls_ver_steps = (ls_w - 1) * ls_v - ls_T
    ls_ver = ls_dig + ls_k * (1 + ls_a) + ls_tk + 3 * (ls_enc + ls_ver_steps + ls_tv) + ls_h
    ls_vcalls = 1 + ls_k * (1 + ls_a) + 1 + 3 * (2 + ls_ver_steps) + ls_h
    assert (ls_sig, 36 + ls_sig, ls_ver, ls_vcalls, ls_tk, ls_tv) == (5646, 5682, 829, 812, 3, 6)
    ls_code = wotsc_codewords(ls_v, ls_w, ls_T)
    ls_tries = Fraction(ls_w ** ls_v, ls_code)
    assert abs(float(ls_tries) - 1719.18) < 0.05
    def ls_derive(cnt: int) -> int:
        return 1 + -(-cnt * ls_n // 136) - 1
    ls_leaf = ls_derive(ls_v) + ls_v * (ls_w - 1) + ls_tv
    ls_fors = ls_k * (ls_derive(1 << ls_a) + (1 << ls_a) + ((1 << ls_a) - 1)) + ls_tk
    ls_lower = 2 * ((1 << 5) * ls_leaf + ((1 << 5) - 1))
    ls_kg_std = 1 + (1 << 10) * ls_leaf + ((1 << 10) - 1) + ls_derive(8) + 8
    ls_kg_auto = 1 + (1 << 18) * ls_leaf + ((1 << 18) - 1)
    ls_sign_fix = ls_rnd + ls_fors + ls_lower + 3 * (ls_derive(ls_v) + ls_T)
    ls_sign_auto_mean = ls_sign_fix + 1 + 3 * float(ls_tries)
    ls_sign_std_mean = ls_sign_fix + 256 + 3 * float(ls_tries)
    assert (ls_kg_std, ls_kg_auto, round(ls_sign_std_mean), round(ls_sign_auto_mean)) == (565258, 144703488, 76707, 76452)
    assert ((2**11 - 1 + 8) * 18, (2**19 - 1) * 18) == (36990, 9437166)
    assert (ls_ver * 38400, round(ls_ver * 38400 / c_r2, 2)) == (31833600, 5.52)

    assert [round(fors_avg_slot_poisson_any(28, 28, q, 16, 10), 1) for q in (32_610_000, 10**9, 10**10, 10**11, 10**12)] == [
        143.6, 111.6, 73.3, 27.1, 0.6
    ]
    assert [round(fors_avg_slot_poisson_any(20, 28, q, 16, 10), 1) for q in (340_000, 10**9, 10**10, 10**11, 10**12)] == [
        144.7, 19.5, 8.0, 8.0, 8.0
    ]
    table3_counts = (10**9, 10**10, 10**11, 10**12)
    assert [round(fors_avg_slot_poisson_any(63, 63, q, 14, 12), 1) for q in table3_counts] == [201.1, 197.8, 194.5, 191.1]
    assert [round(fors_avg_slot_poisson_any(66, 66, q, 33, 6), 1) for q in table3_counts] == [234.0, 230.2, 225.0, 218.6]
    assert round(fors_avg_slot_poisson_any(63, 63, 1 << 64, 14, 12), 2) == 133.75
    assert round(fors_avg_slot_poisson_any(63, 63, 1 << 64, 14, 12), 1) == 133.7
    assert round(fors_avg_slot_poisson_any(66, 66, 1 << 64, 33, 6), 2) == 131.36
    assert [round(fors_avg_slot_poisson_any(22, 22, q, 6, 24), 1) for q in (1 << 24, 10**9, 10**10, 10**11, 10**12)] == [
        128.6, 96.5, 76.7, 56.8, 36.9
    ]
    assert round(fors_avg_slot_poisson_any(22, 22, 1 << 24, 6, 24), 2) == 128.63
    print("All proof targets, exact Binomial & MU NA FORS bounds, setup floors, SP 800-230, and leanSPHINCS @ 28e21de4 identities PASSED.")

    print("\n" + "=" * 78)
    print("4. EXACT-IMAGE MONTE CARLO POST-REUSE DIAGNOSTIC (5,000 / 20,000 PAIRS)")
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

    # BLINCS WOTS-MT (r2: w=5, L=64, S=89, buckets (23,14,12,9,6)): 20,000 uniform pairs
    mt_base = [0] * 23 + [1] * 14 + [2] * 12 + [3] * 9 + [4] * 6
    rng_mt = random.Random(20261210)
    ps_mt = []
    for _ in range(20000):
        v1 = mt_base[:]; v2 = mt_base[:]
        rng_mt.shuffle(v1); rng_mt.shuffle(v2)
        cnt = [0] * 5
        for a_v, b_v in zip(v1, v2):
            cnt[max(a_v, b_v)] += 1
        c4 = cnt[4]; c3 = cnt[3] + c4 - 6; c2 = cnt[2] + c3 - 9; c1 = cnt[1] + c2 - 12
        ps_mt.append((math.comb(c4, 6) * math.comb(c3, 9) * math.comb(c2, 12) * math.comb(c1, 14)) / wots_mt_tot)
    mt_mean = sum(ps_mt) / len(ps_mt)
    mt_se = math.sqrt(sum((p - mt_mean) ** 2 for p in ps_mt) / (len(ps_mt) - 1) / len(ps_mt))
    mt_bits, mt_lo, mt_hi = -math.log2(mt_mean), -math.log2(mt_mean + mt_se), -math.log2(mt_mean - mt_se)
    mt_med = -math.log2(statistics.median(ps_mt))
    assert (round(mt_bits, 1), round(mt_lo, 1), round(mt_hi, 1), round(mt_med, 1)) == (47.4, 47.3, 47.4, 51.0)
    print(f"  {'BLINCS WOTS-MT r2':18s}: -log2(mean P_s) = {mt_bits:.2f} b [{mt_lo:.2f}, {mt_hi:.2f}] (0 grind; median = {mt_med:.2f} b)")

    # leanSPHINCS WOTS+C (v=36, w=16, T=340): exact-slice 5,000-pair MC (complement sum = 36*15 - 340 = 200)
    T_ls_c = build_hc_table(36, 16, 200)
    ls_slice = T_ls_c[36][200]
    assert ls_slice == ls_code
    vmax_ls = unrank_hc(T_ls_c, 36, 16, 200, ls_slice - 1)
    rng_ls = random.Random(20261210)
    ps_ls_slice = [count_dom_hc_exact_image(
        [max(a_v, b_v) for a_v, b_v in zip(unrank_hc(T_ls_c, 36, 16, 200, rng_ls.randrange(ls_slice)),
                                           unrank_hc(T_ls_c, 36, 16, 200, rng_ls.randrange(ls_slice)))],
        vmax_ls, 200) / ls_slice for _ in range(N_mc)]
    ls_mean_s = sum(ps_ls_slice) / len(ps_ls_slice)
    ls_se_s = math.sqrt(sum((p - ls_mean_s) ** 2 for p in ps_ls_slice) / (len(ps_ls_slice) - 1) / len(ps_ls_slice))
    ls_gb = math.log2(float(ls_tries))
    ls_b_s, ls_lo_s, ls_hi_s = -math.log2(ls_mean_s), -math.log2(ls_mean_s + ls_se_s), -math.log2(ls_mean_s - ls_se_s)
    ls_med_r = -math.log2(statistics.median(ps_ls_slice)) + ls_gb
    assert (round(ls_b_s, 1), round(ls_lo_s, 1), round(ls_hi_s, 1), round(ls_gb, 1), round(ls_b_s + ls_gb, 1), round(ls_med_r, 1)) == (35.1, 35.0, 35.2, 10.7, 45.8, 50.3)
    print(f"  {'leanSPHINCS WOTS+C':18s}: -log2(mean P_s) = {ls_b_s:.2f} b [{ls_lo_s:.2f}, {ls_hi_s:.2f}] in-slice (+{ls_gb:.2f} b = {ls_b_s+ls_gb:.2f} b raw; med = {ls_med_r:.2f} b)")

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

    rng_w4 = random.Random(20261210)
    ps_w4 = [count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_w4.randrange(1 << 128), 128, 4),
                                   wots_digits(rng_w4.randrange(1 << 128), 128, 4))],
        128, 4) / (1 << 128) for _ in range(20000)]
    report_mc("WOTS+ 128b (w=4)", ps_w4, (27.6, 26.9, 29.0))
    assert round(-math.log2(statistics.median(ps_w4)), 1) == 37.1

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
    print("5. CORTEX-M33 / M55+HELIUM & 7-HOST BENCHMARKS (bench-sigs @ 260838c4 + baselines @ 4654fb7)")
    print("=" * 78)
    assert (bon_v256_mid * 1150 + bon_v512_mid * 3600 + 30000) == 1426350
    assert (bon_v256_raw * 1150 + bon_v512_raw * 3600 + 30000) == 2704200
    b2s_m33 = round(757.1 * 10 / 7)  # 1,082 cyc/comp (10/7 scaling of the 757.1-cyc Thumb-2 BLAKE3 kernel)
    assert b2s_m33 == 1082
    assert round((bon_b2s_mid * b2s_m33 + bon_b2b_mid * 3600 + 30000) / 1e5, 1) == 8.5
    assert round((bon_b2s_raw * b2s_m33 + bon_b2b_raw * 3600 + 30000) / 1e5, 1) == 15.7
    assert round((bon_sign_reg_b2s * b2s_m33 + bon_sign_reg_b2b * 3600) / 1e8, 2) == 2.08

    # BLINCS r2 Cortex-M33 / M55 Thumb-2 & Helium MVE model (560 Ver, 250,552 Sign 16K, 280,312 Sign 4K, 5.08M KG)
    ver_r2_m33_cyc = round(ver_r2 * 757.1 + 15328)
    assert ver_r2_m33_cyc == 439304 and round(ver_r2_m33_cyc / 1e5, 2) == 4.39
    assert round(ver_r2_m33_cyc / 168e3, 2) == 2.61
    assert round((ver_r2 * 660 + 7050) / 400e3, 2) == 0.94
    assert (round(sign_r2_16k * 757.1 / 1e8, 2), round(sign_r2_4k * 757.1 / 1e8, 2),
            round(sign_r2_512k * 757.1 / 1e8, 2), round(kg_r2 * 757.1 / 1e8, 1)) == (1.90, 2.12, 1.82, 38.5)
    # Cortex-M55 + Helium MVE (400 MHz, bench-sigs @ 260838c4: pinned 378,000 Ver cyc vs 560*660+7050=376,650, both 0.94 ms)
    assert (round(378000 / 400e3, 2), round(sign_r2_16k * 650 / 400e6, 2),
            round(182249600 / 400e6, 2), round(3301375350 / 400e6, 2)) == (0.94, 0.41, 0.46, 8.25)
    assert (round(3113248 / 400e3, 2), round(2774477597 / 400e6, 2)) == (7.78, 6.94)
    assert (round(750000 / 400e3, 2), round(2100000 / 400e3, 2)) == (1.88, 5.25)
    assert (round(240000 / 400e3, 2), round(6500000 / 400e3, 2)) == (0.60, 16.25)
    assert (round(120000000 / 400e3), round(135000000 / 400e3)) == (300, 338)
    # Figure 2 (16 MiB Sign medians, us, Ryzen 9700X & Apple M6, bench-sigs @ 260838c4) + log-scale coords
    fig2_16m = {
        "BLINCS":        (2620.77,   6201.38,  2.781, 3.211),
        "ML-DSA-44 VG":  (21596.88, 13406.48,  3.835, 3.596),
        "ML-DSA-44 nat": (23496.37, 20135.77,  3.877, 3.800),
        "FN-DSA-512":    (28232.68, 34886.28,  3.968, 4.074),
        "FAEST-EM-128s": (24418.98, 13964.69,  3.896, 3.617),
        "SLH-DSA-128f":  (55195.81, 62323.88,  4.303, 4.364),
        "leanSPHINCS":   (35469.63, 21594.27,  4.082, 3.834),
        "Bonsai Cust":   (34337.48, 36672.36,  4.066, 4.099),
        "SLH-DSA-128s":  (128225.31, 296855.67, 4.724, 5.143),
    }
    for _name, (u97, um6, x97, xm6) in fig2_16m.items():
        assert round(1.15 * math.log10((u97 / 1000.0) / 0.01), 3) == x97
        assert round(1.15 * math.log10((um6 / 1000.0) / 0.01), 3) == xm6
    # Verify exact ML-DSA-44 VG 64 B Sign x-coord on Ryzen 9700X (21.9437 us -> 0.393)
    assert round(1.15 * math.log10((21.9437 / 1000.0) / 0.01), 3) == 0.393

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

    # Bonsai Regular & Custody Sign p99 (cached & uncached continuous Erlang/exponential approximations)
    bon_w_p99 = inv99(lambda x: cdf_erlang3(x, 1.0 / 4141.0), 1e6)
    bon_cus_p99 = round((bon_sign_cus_b2s + bon_sign_cus_b2b) - 3 * 4141 + bon_w_p99)
    bon_reg_g_p99 = inv99(lambda x: cdf_exp_erlang3(x, 1.0 / (4 * 512.0), 1.0 / 4141.0), 1e6)
    bon_reg_p99 = round((bon_sign_reg_b2s + bon_sign_reg_b2b) - 3 * 4141 - 4 * 512 + bon_reg_g_p99)
    bon_reg_unc_p99 = round(bon_kg_reg + bon_sign_reg_b2s_full + bon_sign_reg_b2b_full - 3 * 4141 - 4 * 512 + bon_reg_g_p99)
    bon_cus_unc_p99 = round(bon_kg_cus + bon_sign_cus_b2s_full + bon_sign_cus_b2b_full - 3 * 4141 + bon_w_p99)
    assert (round(bon_reg_p99 / 1e3, 1), round(bon_cus_p99 / 1e3, 1)) == (205.0, 313.6)
    assert (round(bon_reg_unc_p99 / 1e3, 1), round(bon_cus_unc_p99 / 1e6, 2)) == (426.8, 28.76)
    bon_reg_cyc_fix = (bon_sign_reg_b2s - 3 * 4141) * b2s_m33 + (bon_sign_reg_b2b - 4 * 512) * 3600
    bon_reg_cyc_p99 = bon_reg_cyc_fix + inv99(lambda x: cdf_exp_erlang3(x, 1.0 / (4 * 512 * 3600.0), 1.0 / (4141.0 * b2s_m33)), 1e10)
    assert round(bon_reg_cyc_p99 / 1e8, 2) == 2.41

    # Official ethereum/lean-sphincs @ 28e21de4 Sign p99: Automated (Erlang-3 WOTS+C) & Standard (+ Geom(2^-8) pruning)
    ls_w_p99 = inv99(lambda x: cdf_erlang3(x, 1.0 / float(ls_tries)), 1e6)
    ls_std_p99_g = inv99(lambda x: cdf_exp_erlang3(x, 1.0 / 256.0, 1.0 / float(ls_tries)), 1e6)
    ls_auto_p99 = round(ls_sign_fix + 1 + ls_w_p99)
    ls_std_p99 = round(ls_sign_fix + ls_std_p99_g)
    assert (round(ls_auto_p99 / 1e3, 1), round(ls_std_p99 / 1e3, 1)) == (85.7, 86.0)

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

    # Dataset arrays: BLINCS r2 (5b6e809b), Bonsai 0.4.0-rc.2 (8b4c6d70), leanSPHINCS 0.1.0 (46689453)
    # from bench-sigs @ 260838c4 (dataset 2026-12-10-blincs-128) paired with locked 7-host baselines @ 4654fb7.
    panelA_expected = [
        # (BLINCS s64, BonR s64, BonC s64, leanS s64, SLHf s64, SLHs s64, FN s64, MLn s64, MLvg s64, FAEST s64,
        #  BLINCS v64, BonR v64, BonC v64, leanS v64, SLHs v64, FN v64, MLn v64, MLvg v64)
        (  677.1000, 10748.8400, 17640.2400, 11308.8700,  3763.6873,  77125.9707, 100.7993,  37.0267, 21.9437, 1337.0973,  5.3970,  43.7220,  43.8300, 160.8200, 118.4523, 20.3646, 11.4462,  7.0055),  # Ryzen 9700X
        (  843.7400, 13608.5200, 22236.0000, 14253.1200,  4719.6261,  97551.0425, 127.2688,  46.6567, 27.5558, 1682.7075,  6.8300,  55.3100,  55.2700, 202.8700, 150.4817, 25.7307, 14.4444,  8.7763),  # EPYC 9255
        ( 2803.6000, 40818.6800, 67014.3900, 34108.6400, 10683.4268, 219052.1450, 323.2267, 115.7541, 70.9711, 4499.3228, 16.4200, 162.3600, 162.3000, 567.3300, 372.7579, 72.6213, 33.0380, 23.1538),  # Xeon 6330
        ( 2702.6100, 18422.7100, 29955.3700, 16846.1700,  6677.0382, 136694.7840, 160.6607,  64.1943, 47.7652, 3039.8208, 12.1500,  73.7800,  73.7600, 260.2800, 207.6515, 34.9148, 19.1482, 17.4868),  # 2x EPYC 7443
        ( 1730.0170, 11017.2870, 18211.2700,  4667.4480, 11870.6970, 246353.6040,  80.9625,  38.1640, 25.3841, 1817.3221, 10.2540,  43.3910,  43.4000, 107.9860, 246.8131, 11.8324, 12.6863,  8.7339),  # Apple M6
        ( 2003.3580, 12253.3480, 20206.6900,  5616.3880, 13823.4699, 282496.5420, 101.0017,  42.4067, 28.5860, 2203.6750, 11.5310,  48.9050,  48.6600, 118.0420, 280.9406, 14.5671, 13.9229,  9.9328),  # Apple M4
        ( 7503.9000, 21571.7400, 35627.6700, 27766.8500, 28466.0920, 590089.7700, 248.8478, 126.4140, 91.5383, 7238.3271, 29.8600,  89.6900,  89.8800, 280.2200, 585.9907, 35.7102, 41.8985, 32.7575),  # AmpereOne VM
    ]
    panelB_expected = [
        # (BLINCS v1m, BonR v1m, BonC v1m, leanS v1m, SLHs v1m, FN v1m, MLn v1m, MLvg v1m,
        #  BLINCS s1m, FN s1m, MLn s1m, MLvg s1m, BLINCS s16m, MLn s16m, MLvg s16m)
        (  65.5800,  568.9500,  569.1700, 1684.7600, 1720.7790, 1779.9958, 1476.5345, 1355.2892,  800.4900, 1858.4710, 1492.6818, 1370.4644,  2620.7700, 23496.3727, 21596.8813),  # Ryzen 9700X
        (  81.3400,  717.3400,  719.6500, 2131.8700, 2175.2993, 2237.8312, 1864.7655, 1707.8094,  995.8900, 2337.4334, 1885.8481, 1727.5862,  3268.4100, 29670.2576, 27222.3634),  # EPYC 9255
        ( 274.4100, 2291.0700, 2291.6700, 5738.2000, 6315.4406, 5977.4897, 3752.4486, 4364.1962, 3329.0700, 6236.0919, 3807.5900, 4400.5259, 11254.0500, 59630.2690, 68781.8393),  # Xeon 6330
        ( 219.9000,  948.2300,  953.7800, 2697.5800, 2817.4935, 2987.2758, 1981.5293, 2088.9356, 3116.5500, 3109.6287, 2011.8446, 2119.6943,  9528.2100, 31452.2461, 33169.7418),  # 2x EPYC 7443
        ( 147.7390,  625.6760,  625.5500, 1163.8110, 1814.2198, 2185.8235, 1263.0134,  844.8873, 2007.0300, 2249.5058, 1279.5095,  862.1659,  6201.3800, 20135.7707, 13406.4768),  # Apple M6
        ( 167.8000,  709.7200,  708.5400, 1293.3400, 1965.2120, 2258.9456, 1336.8812,  944.4614, 2320.9600, 2344.0517, 1352.3310,  965.9602,  7396.8200, 21276.2918, 15007.0810),  # Apple M4
        ( 707.0400, 1167.2900, 1157.8000, 3054.0100, 3858.4600, 5059.1842, 3246.2546, 3147.5543, 8976.2400, 5277.8857, 3302.0541, 3211.0624, 31898.9900, 52768.4300, 50353.8833),  # AmpereOne VM
    ]

    # Verify all cross-host min/max speedup bounds quoted in "Reading the benchmarks" (2026-12-10-blincs-128)
    def minmax_ratio(rows, i_num, i_den, idxs=range(7)):
        vals = [rows[i][i_num] / rows[i][i_den] for i in idxs]
        return min(vals), max(vals)

    def minmax_minpair_ratio(rows, i_a, i_b, i_den, idxs=range(7)):
        vals = [min(rows[i][i_a], rows[i][i_b]) / rows[i][i_den] for i in idxs]
        return min(vals), max(vals)

    # Verify all cross-host min/max speedup ranges quoted in "Reading the benchmarks" (2026-12-10-blincs-128)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 17, 10, (0, 1, 2, 3, 6))) == (1.10, 1.44)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 16, 10)) == (1.21, 2.12)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 15, 10)) == (1.15, 4.42)
    assert tuple(round(x, 2) for x in minmax_minpair_ratio(panelA_expected, 11, 12, 10)) == (3.00, 9.88)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 13, 10)) == (9.38, 34.55)
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 14, 10, range(4))) == (17.1, 22.7)
    assert tuple(round(x, 1) for x in minmax_ratio(panelA_expected, 14, 10, range(4, 7))) == (19.6, 24.4)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 3, 0)) == (2.70, 16.89)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 1, 0)) == (2.87, 16.13)
    assert tuple(round(x, 2) for x in minmax_ratio(panelA_expected, 2, 0)) == (4.75, 26.35)
    assert tuple(round(x, 2) for x in minmax_minpair_ratio(panelB_expected, 1, 2, 0)) == (1.64, 8.82)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 3, 0)) == (4.32, 26.21)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 7, 0)) == (4.45, 21.00)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 6, 0)) == (4.59, 22.93)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 5, 0)) == (7.16, 27.51)
    assert tuple(round(x, 2) for x in minmax_ratio(panelB_expected, 14, 12)) == (1.58, 8.33)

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
                    assert len(cols) == 14, f"Panel A row arity != 14: {cols}"
                    panA_rows.append(cols)
            elif in_panel == "B":
                if "1\\,MiB Verify" in line or "Machine" in line:
                    panB_headers.append(cols)
                else:
                    assert len(cols) == 12, f"Panel B row arity != 12: {cols}"
                    panB_rows.append(cols)

        # Strict schema & column-order verification for Panel A headers
        assert len(panA_headers) == 2, f"Expected 2 Panel A header rows, got {len(panA_headers)}"
        assert [re.sub(r"\\multicolumn\{\d+\}\{[^}]*\}\{(.*)\}", r"\1", c) for c in panA_headers[0]] == [
            "", r"\textbf{64\,B Sign}", r"\textbf{64\,B Verify}",
        ], f"Panel A group header mismatch: {panA_headers[0]}"
        assert [strip_bf(c).replace(r"\textsuperscript{*}", "") for c in panA_headers[1]] == [
            "Machine", "BLINCS", "Bonsai", "leanS.", "SLH-f", "FN-DSA", "ML-DSA", "FAEST",
            "BLINCS", "Bonsai", "leanS.", "SLH-s", "FN-DSA", "ML-DSA",
        ], f"Panel A subheader mismatch: {panA_headers[1]}"

        # Strict schema & column-order verification for Panel B headers
        assert len(panB_headers) == 2, f"Expected 2 Panel B header rows, got {len(panB_headers)}"
        assert [re.sub(r"\\multicolumn\{\d+\}\{[^}]*\}\{(.*)\}", r"\1", c) for c in panB_headers[0]] == [
            "", r"\textbf{1\,MiB Verify}", r"\textbf{1\,MiB Sign}", r"\textbf{16\,MiB Sign}",
        ], f"Panel B group header mismatch: {panB_headers[0]}"
        assert [strip_bf(c).replace(r"\textsuperscript{*}", "") for c in panB_headers[1]] == [
            "Machine", "BLINCS", "Bonsai", "leanS.", "SLH-s", "FN-DSA", "ML-DSA",
            "BLINCS", "FN-DSA", "ML-DSA", "BLINCS", "ML-DSA",
        ], f"Panel B subheader mismatch: {panB_headers[1]}"

        # Panel A: 3 hosts x 13 displayed medians = 39 cells.
        assert len(panA_rows) == 3, f"Expected 3 Panel A rows, got {len(panA_rows)}"
        for label, di, rowA in zip(host_labels, host_idx, panA_rows):
            assert label in rowA[0], f"Panel A host mismatch: {rowA[0]} (expected {label})"
            e = panelA_expected[di]
            assert e[1] < e[2] and e[4] < e[5], "displayed Bonsai / SLH-DSA Sign variant is not the faster one"
            expA = [e[0], e[1], e[3], e[4], e[6], min(e[7], e[8]), e[9],
                    e[10], min(e[11], e[12]), e[13], e[14], e[15], min(e[16], e[17])]
            for j, (tok, exp_us) in enumerate(zip(rowA[1:], expA)):
                got_us, tol = parse_val_us(tok)
                assert abs(got_us - exp_us) <= tol, f"Panel A {label} cell {j}: {got_us} vs {exp_us} (tol {tol})"

        # Panel B: 3 hosts x 11 displayed medians = 33 cells.
        assert len(panB_rows) == 3, f"Expected 3 Panel B rows, got {len(panB_rows)}"
        for label, di, rowB in zip(host_labels, host_idx, panB_rows):
            assert label in rowB[0], f"Panel B host mismatch: {rowB[0]} (expected {label})"
            e = panelB_expected[di]
            expB = [e[0], min(e[1], e[2]), e[3], e[4], e[5], min(e[6], e[7]),
                    e[8], e[9], min(e[10], e[11]), e[12], min(e[13], e[14])]
            for j, (tok, exp_us) in enumerate(zip(rowB[1:], expB)):
                got_us, tol = parse_val_us(tok)
                assert abs(got_us - exp_us) <= tol, f"Panel B {label} cell {j}: {got_us} vs {exp_us} (tol {tol})"

    verify_tab7_tex(tab7)

    # Negative parser regression tests (confirming all 5 corruptions are rejected)
    neg_cases = [
        ("swapped Panel A ML-DSA/FAEST headers",
         tab7.replace(r"\textbf{ML-DSA} & \textbf{FAEST}", r"\textbf{FAEST} & \textbf{ML-DSA}", 1)),
        ("mutated Panel B 16 MiB -> 8 MiB group header",
         tab7.replace(r"\textbf{16\,MiB Sign}", r"\textbf{8\,MiB Sign}", 1)),
        ("Panel A Bonsai Sign unit mismatch (us instead of ms)",
         tab7.replace(r"& 10.7\,ms &", r"& 10.7\,\textmu s &", 1)),
        ("Panel A ML-DSA Verify shows the slower build on Ryzen 9700X",
         tab7.replace(r"& 7.01\,\textmu s \\", r"& 11.4\,\textmu s \\", 1)),
        ("Panel B perturbed BLINCS 1 MiB Verify median",
         tab7.replace(r"\textbf{65.6\,\textmu s}", r"\textbf{72.6\,\textmu s}", 1)),
    ]
    for label, bad_tab in neg_cases:
        assert bad_tab != tab7, f"Negative test setup did not mutate tab7 for {label}"
        try:
            verify_tab7_tex(bad_tab)
            raise AssertionError(f"Negative parser test FAILED to reject: {label}")
        except AssertionError as exc:
            if "FAILED to reject" in str(exc):
                raise
    print("Structurally verified Panel A/B headers, the 3 displayed hosts, arity, units, all 39 Panel A cells & 33 Panel B cells (72 displayed medians against the 2026-12-10-blincs-128 dataset arrays, + 5 negative parser regressions PASSED).")

    print("ALL ASSERTIONS IN check_comparison_counts.py EXECUTED (NO -O) AND PASSED.")


if __name__ == "__main__":
    main()
