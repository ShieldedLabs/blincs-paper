#!/usr/bin/env python3
"""Verification & modeling script for BLINCS_COMPARISON.tex (run with `python3 -B`, NOT `-O`).

Explicitly separates five categories of verified quantities:
  1. EXACT IDENTITIES: wire/key/cache sizes (BLINCS, SLH-DSA-128s/f, Bonsai,
     HSS/LMS), 64 B compression/permutation counts, pooled-R1CS worst-case hash
     calls, Q-table 126/158-bit prefix-sum widths, Layer-3 SRCC arithmetic, and
     Appendix A virtual-tree target counts.
  2. ZKGOLF F2-R1CS HASH-CORE MODEL: Lean-4-verified pure R1CS-over-GF(2)
     per-compression counts from https://zk.golf/ (BLAKE3=10,298; SHA-256=22,187),
     derived Keccak-f[1600] chi-gate count (38,400), and modeled SHA-512 count
     (56,817 via 1-bit carry+Ch/Maj AND-gate ratio) multiplied by verification calls.
  3. EXACT-RATIONAL CERTIFICATES: single-key worst-loaded-slot Abel FORS occupancy
     floors (-log2 B_{1,2^-42}, etc.) with zero floating-point reliance.
  4. NUMERICAL APPROXIMATIONS & MONTE CARLO ESTIMATES: Poisson average-slot FORS
     trial floors and exact-image 5,000-pair Monte Carlo post-reuse WOTS security
     (HC image counter validated against brute-force on small truncated instances).
  5. BENCHMARK & MCU MODELS: Cortex-M33 instruction/cycle models, Bonsai serial
     SHA-2 verify model, and Table 7A/7B measured 0x58/0x59 ratio checks.
"""

import math
import random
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
    assert num > 0 and den > 0
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while num * (1 << k) > den:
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


def exact_abel_fors_bound(h_bits: int, t: int, k: int, n_exp: int, U: int = 1) -> str:
    n = 1 << n_exp
    alpha = Fraction(1, 1 << h_bits)
    cutoff = Fraction(1, 1 << 220)
    a_r = Fraction(U << h_bits, 1)
    total = Fraction(0)
    p_prev = Fraction(0)
    for r in range(1, min(t, n) + 1):
        a_r = a_r * (n - r + 1) * alpha / r
        if a_r < cutoff:
            total += (Fraction(1) - p_prev) * a_r
            return fmt_x100(exact_floor_neg_log2_x100(total))
        p_r = Fraction(r, t) ** k
        dp = p_r - p_prev
        total += dp * (a_r if a_r < 1 else Fraction(1))
        p_prev = p_r
    return fmt_x100(exact_floor_neg_log2_x100(total))


def fors_avg_slot_poisson(h_live: int, h_total: int, q_s: int, k: int, a: int, r_cap: int = 80) -> float:
    lam = Fraction(q_s, 1 << h_live)
    t = 1 << a
    p_hit_sum = Fraction(0, 1)
    lam_pow = Fraction(1, 1)
    fact = 1
    for r in range(1, r_cap + 1):
        lam_pow *= lam
        fact *= r
        p_cov = (Fraction(1, 1) - Fraction(t - 1, t) ** r) ** k
        p_hit_sum += (lam_pow / fact) * p_cov
    p_live = Fraction(1, 1 << (h_total - h_live))
    B = float(p_hit_sum * p_live) * math.exp(-float(lam))
    return -math.log2(B)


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
    print("1. EXACT IDENTITIES: BLINCS (0x58) & BLINCS-144 (0x59) + Q-TABLE WIDTHS")
    print("=" * 78)
    T58 = build_hc_table(36, 16, 169)
    T59 = build_hc_table(44, 16, 219)
    Q58 = build_q_table(T58, 36, 169)
    Q59 = build_q_table(T59, 44, 219)
    assert T58[36][169] >= (1 << 128) and T58[36][168] < (1 << 128)
    assert T59[44][219] >= (1 << 160) and T59[44][218] < (1 << 160)
    # Exact bit widths of Q[0..L-2][*] prefix-sum lookup tables & lookup/ROM counts
    q58_bits = max(max(row) for row in Q58).bit_length()
    q59_bits = max(max(row) for row in Q59).bit_length()
    assert q58_bits <= 126 and q59_bits <= 158, f"Q widths: {q58_bits}, {q59_bits}"
    # 5 layers * (2 * L - 3) Q-table lookups (345 / 425); 1-row ROM sizes (S+1)*16 / (S+1)*20 B
    assert (5 * (2 * 36 - 3), 5 * (2 * 44 - 3)) == (345, 425)
    assert ((169 + 1) * 16, (219 + 1) * 20) == (2720, 4400)
    assert round(2720 / 1024, 2) == 2.66 and round(4400 / 1024, 2) == 4.30

    # Wire & VK sizes across Table 1 hash-based schemes
    vk58, sig58 = 32, 32 + 16 + 15 * 16 * 13 + 5 * 36 * 16 + 42 * 16
    vk59, sig59 = 40, 32 + 20 + 17 * 20 * 13 + 5 * 44 * 20 + 42 * 20
    vk_slh, sig_slh_s = 32, 16 * (1 + 14 * 13 + 7 * 35 + 63)
    sig_slh_f = 16 * (1 + 33 * 7 + 22 * 35 + 66)
    vk_bon, sig_bon = 40, 20 + 18 * 220 + 3 * 1064 + 32 * 20
    vk_hss, sig_hss_32 = 60, 4 + 2 * (4 + 4 + 32 + 34 * 32 + 4 + 20 * 32) + 56
    sig_hss_24 = 4 + 2 * (4 + 4 + 24 + 26 * 24 + 4 + 20 * 24) + 48
    assert (vk58, sig58, vk58 + sig58) == (32, 6720, 6752)
    assert (vk59, sig59, vk59 + sig59) == (40, 9712, 9752)
    assert (vk_slh, sig_slh_s, sig_slh_f) == (32, 7856, 17088)
    assert (vk_bon, sig_bon, vk_bon + sig_bon) == (40, 7812, 7852)
    assert (vk_hss, sig_hss_32, vk_hss + sig_hss_32, sig_hss_24) == (60, 3604, 3664, 2332)
    assert ((1 << 14) - 1) * 16 == 262128 and ((1 << 14) - 1) * 20 == 327660

    # Exact per-domain serialized input lengths -> BLAKE3 compressions (Specs §2.2, 64 B message c_M=1):
    # Single-block (<=64 B): PRF_PAIR(16), PRF_KEY(16), KDF_VK(36, 0x59), H_SUBSET(60/64),
    #   FORS_LEAF(32/36), CHAIN_STEP(32/36), WOTS_OTK_NODE(48/56), NODE(48/56), H_COMMIT_NODE(48/56).
    # Multi-block core domains: KDF_SALT(128 B = 2, signer-only), KDF_MSG(96 B = 2), H_SALT(c_M), H_MSG(c_M).
    assert all(b3_comps(n) == 1 for n in (16, 32, 36, 48, 56, 60, 64))
    assert (b3_comps(96), b3_comps(128)) == (2, 2)
    c_m64 = b3_comps(64)
    assert c_m64 == 1
    pre58_sign = b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(16) + b3_comps(60)  # 8
    pre58_ver = b3_comps(96) + c_m64 + b3_comps(60)  # 4 (KDF_MSG=2 + H_MSG=1 + H_SUBSET=1)
    assert (pre58_sign, pre58_ver) == (8, 4)

    wots58_leaf = 18 + 36 * 15 + 35
    kg58 = (1 << 14) * wots58_leaf + ((1 << 14) - 1)
    fors58 = 15 * (2048 + 4096 + 4095) + 15  # 153,600 (15 trees + 15 H_COMMIT_NODE folds)
    low58 = 4 * (128 * wots58_leaf + 127)
    l4_act58 = 18 + 36 * 15 - 169
    ver58_fixed = pre58_ver + 15 + 180 + 15 + 5 * 35 + 42
    ver58 = ver58_fixed + 5 * 169
    sign58_2p = pre58_sign + fors58 + low58 + l4_act58 + wots58_leaf
    sign58_3p = sign58_2p + ver58
    unc58 = pre58_sign + fors58 + low58 + kg58
    assert (wots58_leaf, fors58, kg58, ver58, sign58_2p, sign58_3p, unc58) == (
        593, 153600, 9732095, 1276, 458714, 459990, 10189827
    )

    pre59_sign = b3_comps(36) + b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(16) + b3_comps(64)  # 9 (+KDF_VK)
    pre59_ver = b3_comps(36) + b3_comps(96) + c_m64 + b3_comps(64)  # 5 (KDF_VK=1 + KDF_MSG=2 + H_MSG=1 + H_SUBSET=1)
    assert (pre59_sign, pre59_ver) == (9, 5)

    wots59_leaf = 22 + 44 * 15 + 43
    kg59 = (1 << 14) * wots59_leaf + ((1 << 14) - 1)
    fors59 = 17 * (2048 + 4096 + 4095) + 17  # 174,080 (17 trees + 17 H_COMMIT_NODE folds)
    low59 = 4 * (128 * wots59_leaf + 127)
    l4_act59 = 22 + 44 * 15 - 219
    ver59_fixed = pre59_ver + 17 + 204 + 17 + 5 * 43 + 42
    ver59 = ver59_fixed + 5 * 219
    sign59_2p = pre59_sign + fors59 + low59 + l4_act59 + wots59_leaf
    sign59_3p = sign59_2p + ver59
    unc59 = pre59_sign + fors59 + low59 + kg59
    assert (wots59_leaf, fors59, kg59, ver59, sign59_2p, sign59_3p, unc59) == (
        725, 174080, 11894783, 1595, 546985, 548580, 12440580
    )
    print(f"BLINCS 0x58:     Sig={sig58} KG={kg58:,} Sign2p={sign58_2p:,} Ver={ver58} Q_bits={q58_bits}")
    print(f"BLINCS-144 0x59: Sig={sig59} KG={kg59:,} Sign2p={sign59_2p:,} Ver={ver59} Q_bits={q59_bits}")

    print("\n" + "=" * 78)
    print("2. EXACT IDENTITIES: COMPETITOR COUNTS & ZKGOLF F2-R1CS HASH MODEL")
    print("=" * 78)
    L1, L2, L16, m16f, fmax16 = wots_dp_stats(128, 16)
    assert (L1, L2, L16, fmax16) == (32, 3, 35, 510)

    tlen_b, tk_b = b3_comps(48 + 16 * 35), b3_comps(48 + 16 * 14)
    wots_b = 35 + 35 * 15 + tlen_b
    kg_sb = 512 * wots_b + 511 * 2
    fors_sb = 14 * (2 * 4096 + 4095 * 2) + tk_b
    unc_sb = 7 * kg_sb + fors_sb + 4
    cac_sb_full = Fraction(6 * kg_sb + fors_sb + 4) + Fraction(35 + 35 * 15) - m16f
    ver_sb_mean = 2 + 14 + 14 * 12 * 2 + tk_b + 7 * (m16f + tlen_b) + 63 * 2
    ver_sb_pool = 2 + 14 + 14 * 12 * 2 + tk_b + 7 * (fmax16 + tlen_b) + 63 * 2
    assert (kg_sb, unc_sb, ver_sb_pool, wots_b) == (292862, 2279391, 4123, 570)
    assert round(float(cac_sb_full) / 1e6, 2) == 1.99 and round(float(ver_sb_mean)) == 2423

    tk_bf = b3_comps(48 + 16 * 33)
    kg_sbf = 8 * wots_b + 7 * 2
    fors_sbf = 33 * (2 * 64 + 63 * 2) + tk_bf
    unc_sbf = 22 * kg_sbf + fors_sbf + 4
    cac_sbf_full = Fraction(21 * kg_sbf + fors_sbf + 4) + Fraction(35 + 35 * 15) - m16f
    ver_sbf_mean = 2 + 33 + 33 * 6 * 2 + tk_bf + 22 * (m16f + tlen_b) + 66 * 2
    ver_sbf_pool = 2 + 33 + 33 * 6 * 2 + tk_bf + 22 * (fmax16 + tlen_b) + 66 * 2
    assert (kg_sbf, unc_sbf, ver_sbf_pool) == (4574, 109023, 12012)
    assert round(float(cac_sbf_full) / 1e3, 1) == 104.7 and round(float(ver_sbf_mean)) == 6669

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

    bon_sig = sig_bon
    bon_v256_mid = 18 + 3 * sha256_comps(86) + 3 * 139
    bon_v512_mid = sha512_comps(144) + sha512_comps(128) + 180 + sha512_comps(382) + 3 * sha512_comps(1082) + 32
    bon_v256_raw = 36 + 3 * sha256_comps(86) + 3 * 139 * 2
    bon_v512_raw = sha512_comps(144) + sha512_comps(128) + 360 + sha512_comps(510) + 3 * sha512_comps(1210) + 64
    assert (bon_sig, bon_v256_mid, bon_v512_mid, bon_v256_mid + bon_v512_mid) == (7812, 441, 247, 688)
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
    # - Modeled over F_2: SHA-512 scaled from SHA-256's 22,187 by 1-bit carry+Ch/Maj AND ratio
    #   (760*63 + 160*64) / (600*31 + 128*32) = 58,120 / 22,696 -> 56,817 constraints
    r1cs_b3 = 10298
    r1cs_s256 = 22187
    s256_ands = 600 * 31 + 128 * 32   # 22,696
    s512_ands = 760 * 63 + 160 * 64   # 58,120
    r1cs_s512 = round(r1cs_s256 * s512_ands / s256_ands)
    r1cs_keccak = 24 * 1600           # 38,400
    assert (r1cs_b3, r1cs_s256, r1cs_s512, r1cs_keccak) == (10298, 22187, 56817, 38400)

    c58 = ver58 * r1cs_b3
    c59 = ver59 * r1cs_b3
    c_bon_mid = bon_v256_mid * r1cs_s256 + bon_v512_mid * r1cs_s512
    c_bon_raw = bon_v256_raw * r1cs_s256 + bon_v512_raw * r1cs_s512
    c_sb = ver_sb_pool * r1cs_b3
    c_sb_mean = float(ver_sb_mean) * r1cs_b3
    c_s2 = ver_s2_pool * r1cs_s256
    c_sk = ver_k_pool * r1cs_keccak
    c_hss = hss_ver_pool * r1cs_s256
    assert round(c58 / 1e6, 1) == 13.1 and round(c59 / 1e6, 1) == 16.4
    assert round(c_bon_mid / 1e6, 1) == 23.8 and round(c_bon_raw / 1e6, 1) == 45.7
    assert round(c_sb / 1e6, 1) == 42.5 and round(c_sb_mean / 1e6, 1) == 25.0
    assert round(c_s2 / 1e6, 1) == 86.4 and round(c_sk / 1e6, 1) == 148.0 and round(c_hss / 1e6, 1) == 376.1
    assert (round(c59 / c58, 2), round(c_bon_mid / c58, 2), round(c_sb / c58, 2),
            round(c_bon_raw / c58, 2), round(c_s2 / c58, 2), round(c_sk / c58, 2),
            round(c_hss / c58, 2)) == (1.25, 1.81, 3.23, 3.48, 6.57, 11.26, 28.62)
    assert round(c_bon_mid / c59, 2) == 1.45 and round(c_sb / c59, 2) == 2.58 and round(c_s2 / c59, 2) == 5.26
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
    print(f"zk.golf F2-R1CS/call: B3={r1cs_b3:,}, S256={r1cs_s256:,} ({r1cs_s256/r1cs_b3:.2f}x), S512~{r1cs_s512:,} ({r1cs_s512/r1cs_b3:.2f}x), Keccak={r1cs_keccak:,} ({r1cs_keccak/r1cs_b3:.2f}x)")
    print(f"Hash-core F2-R1CS (M): 0x58={c58/1e6:.1f}, 0x59={c59/1e6:.1f} ({c59/c58:.2f}x), Bonsai-mid={c_bon_mid/1e6:.1f} ({c_bon_mid/c58:.2f}x), Bonsai-raw={c_bon_raw/1e6:.1f} ({c_bon_raw/c58:.2f}x), SLH-B={c_sb/1e6:.1f} ({c_sb/c58:.2f}x), SLH-SHA2={c_s2/1e6:.1f} ({c_s2/c58:.2f}x), SLH-SHAKE={c_sk/1e6:.1f} ({c_sk/c58:.2f}x), HSS={c_hss/1e6:.1f} ({c_hss/c58:.2f}x)")

    print("\n" + "=" * 78)
    print("3. PROOF TARGET COUNTS, ABEL FLOORS, POISSON AVG-SLOT & APPENDIX B CONTROLS")
    print("=" * 78)
    for label, h, heights, a, k, w, L, exp in [
        ("BLINCS 0x58", 42, [7, 7, 7, 7, 14], 12, 15, 16, 36, (42.01, 57.91, 47.18, 51.09)),
        ("BLINCS 0x59", 42, [7, 7, 7, 7, 14], 12, 17, 16, 44, (42.01, 58.09, 47.47, 51.38)),
        ("SLH-128s",    63, [9] * 7,          12, 14, 16, 35, (63.00, 78.81, 68.13, 72.04)),
        ("SLH-128f",    66, [3] * 22,          6, 33, 16, 35, (66.19, 77.04, 71.32, 75.23)),
        ("Bonsai Cust", 32, [8, 8, 16],       10, 18,  8, 53, (32.01, 46.17, 37.73, 40.54)),
    ]:
        N_wots, cum = 0, 0
        for hl in heights:
            N_wots += 1 << (h - cum)
            cum += hl
        vals = (math.log2(N_wots), math.log2((1 << h) * k * (1 << a)),
                math.log2(N_wots * L), math.log2(N_wots * L * (w - 1)))
        for g, e in zip(vals, exp):
            assert abs(g - e) < 0.01, f"{label}: {g} != {e}"

    assert (exact_abel_fors_bound(42, 4096, 15, 40),
            exact_abel_fors_bound(42, 4096, 17, 40),
            exact_abel_fors_bound(66, 4096, 16, 64),
            exact_abel_fors_bound(35, 2048, 16, 32)) == ("130.04", "147.36", "130.93", "130.58")
    # BLINCS overrun Abel floors at 2^41, 2^42, 2^44 signatures
    assert (exact_abel_fors_bound(42, 4096, 15, 41),
            exact_abel_fors_bound(42, 4096, 15, 42),
            exact_abel_fors_bound(42, 4096, 15, 44)) == ("125.93", "120.91", "107.71")
    assert (exact_abel_fors_bound(42, 4096, 17, 41),
            exact_abel_fors_bound(42, 4096, 17, 42),
            exact_abel_fors_bound(42, 4096, 17, 44)) == ("142.69", "137.00", "122.07")
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 15, 12) - 160.97) < 0.02
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 17, 12) - 180.20) < 0.02
    assert abs(fors_avg_slot_poisson(66, 66, 1 << 64, 16, 12) - 170.62) < 0.02
    assert abs(fors_avg_slot_poisson(35, 35, 1 << 32, 16, 11) - 159.38) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 21, 18, 10) - 162.76) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 28, 18, 10, r_cap=120) - 94.3) < 0.1
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 28, 18, 10) - 163.52) < 0.02

    # Appendix B matched controls + exact FORS signing-saving decomposition
    tlen_q, tk_q = b3_comps(48 + 16 * 35), b3_comps(48 + 16 * 15)
    wots_q = 35 + 35 * 15 + tlen_q
    fors_q = 15 * (2 * 4096 + 4095 * 2) + tk_q
    scac_q = Fraction(fors_q + 4 * (128 * wots_q + 127 * 2) + 4) + Fraction(35 + 35 * 15) - m16f
    ver_q_m = 2 + 15 + 15 * 12 * 2 + tk_q + 5 * (m16f + tlen_q) + 42 * 2
    ver_q_p = 2 + 15 + 15 * 12 * 2 + tk_q + 5 * (fmax16 + tlen_q) + 42 * 2
    assert (fors_q, fors58, fors_q - fors58) == (245735, 153600, 92135)
    # Exact FORS saving breakdown: 61,425 (1-comp binary FORS parent) + 30,720 (PRF_PAIR) - 10 (15 H_COMMIT_NODE vs 5-comp T_k)
    assert 15 * 4095 == 61425 and 15 * (4096 - 2048) == 30720 and (61425 + 30720 - (15 - tk_q)) == 92135
    non_fors_offset = (fors_q - fors58) - (scac_q - sign58_2p)
    assert abs(float(non_fors_offset) - 11961.1) < 0.2
    assert (16 + 15 * 16 * 13 + 5 * 35 * 16 + 42 * 16, ver_q_p) == (6608, 3066)
    assert abs(float(scac_q) - 538887.9) < 0.2 and abs(float(ver_q_m) - 1851.6) < 0.2
    assert (32 + 16 + 16 * 16 * 13 + 7 * 36 * 16 + 66 * 16, 16 * (2048 + 4096 + 4095) + 16 + 6 * (512 * 593 + 511),
            3 + 16 + 16 * 12 + 16 + 7 * (169 + 35) + 66) == (8464, 1988602, 1721)
    assert (32 + 16 + 16 * 16 * 12 + 4 * 36 * 16 + 35 * 16, 16 * (1024 + 2048 + 2047) + 16 + 3 * (128 * 593 + 127),
            3 + 16 + 16 * 11 + 16 + 4 * (169 + 35) + 35) == (5984, 310013, 1062)
    print("All proof targets, Abel floors, Poisson approximations, and Appendix B controls PASSED.")

    print("\n" + "=" * 78)
    print("4. EXACT-IMAGE MONTE CARLO POST-REUSE SECURITY (5,000 PAIRS)")
    print("=" * 78)
    N_mc = 5000
    def report_mc(label: str, ps, exp_b: float, tol: float = 0.45):
        mean_p = sum(ps) / len(ps)
        var_p = sum((p - mean_p) ** 2 for p in ps) / (len(ps) - 1)
        se_p = math.sqrt(var_p / len(ps))
        b_mid = -math.log2(mean_p)
        b_lo = -math.log2(mean_p + se_p)
        b_hi = -math.log2(max(mean_p - se_p, 1e-300))
        assert abs(b_mid - exp_b) < tol, f"{label}: {b_mid:.2f} vs {exp_b}"
        print(f"  {label:18s}: -log2(mean P_s) = {b_mid:.2f} b (1-SE: [{b_lo:.2f}, {b_hi:.2f}])")

    for seed, label, T, L, S, nb, exp_b in [
        (13058, "HC16 0x58 (L=36)", T58, 36, 169, 128, 35.82),
        (13059, "HC16 0x59 (L=44)", T59, 44, 219, 160, 42.80),
    ]:
        rng = random.Random(seed)
        vmax = unrank_hc(T, L, 16, S, (1 << nb) - 1)
        assert count_dom_hc_exact_image([15] * L, vmax, S) == (1 << nb)
        ps = [count_dom_hc_exact_image(
            [max(a, b) for a, b in zip(unrank_hc(T, L, 16, S, rng.randrange(1 << nb)),
                                       unrank_hc(T, L, 16, S, rng.randrange(1 << nb)))],
            vmax, S) / (1 << nb) for _ in range(N_mc)]
        report_mc(label, ps, exp_b, tol=0.05)

    # Classic 128-bit WOTS+ (L=35) and 2-segment WOTS+CS (L=36, 64+64b) on 5,000 pairs
    rng_w = random.Random(13073)
    ps_wots = [count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_w.randrange(1 << 128), 128, 16),
                                   wots_digits(rng_w.randrange(1 << 128), 128, 16))],
        128, 16) / (1 << 128) for _ in range(N_mc)]
    report_mc("WOTS+ 128b (L=35)", ps_wots, 18.43, tol=0.05)

    rng_cs = random.Random(13074)
    ps_cs = [(count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_cs.randrange(1 << 64), 64, 16),
                                   wots_digits(rng_cs.randrange(1 << 64), 64, 16))],
        64, 16) * count_wots_forge_1seg(
        [min(a, b) for a, b in zip(wots_digits(rng_cs.randrange(1 << 64), 64, 16),
                                   wots_digits(rng_cs.randrange(1 << 64), 64, 16))],
        64, 16)) / (1 << 128) for _ in range(N_mc)]
    report_mc("WOTS+CS 2x64b (36)", ps_cs, 25.24, tol=0.05)

    print("\n" + "=" * 78)
    print("5. CORTEX-M33, SRCC & 7-HOST MEASURED 0x58/0x59 BENCHMARK CHECKS")
    print("=" * 78)
    l3_58, l3_59 = 128 * wots58_leaf + 127, 128 * wots59_leaf + 127
    assert (l3_58, l3_59, 64 * wots58_leaf + 63, 64 * wots59_leaf + 63) == (76031, 92927, 38015, 46463)
    assert round(l3_58 / sign58_2p * 100, 1) == 16.6 and round(l3_59 / sign59_2p * 100, 1) == 17.0
    assert ((1 << 14) * 3 * 16, (1 << 14) * 3 * 20) == (768 * 1024, 960 * 1024)
    assert (bon_v256_mid * 1150 + bon_v512_mid * 3600 + 30000) == 1426350
    assert (bon_v256_raw * 1150 + bon_v512_raw * 3600 + 30000) == 2704200
    for name, T, L, S, nbits, w_insns, n_fixed, n_chain, ch_insns, sign_c, exp_avg, exp_max, exp_s in [
        ("0x58", T58, 36, 169, 128, 14, ver58_fixed, 5 * 169, 675.2, sign58_2p, 15.6, 17.5, 4.46),
        ("0x59", T59, 44, 219, 160, 18, ver59_fixed, 5 * 219, 705.0, sign59_2p, 22.0, 25.9, 5.32),
    ]:
        avg_it, max_it = peel_work_stats(T, L, S, 16, nbits)
        v_avg = (n_fixed * 805 + n_chain * ch_insns + 5 * avg_it * w_insns + 25000) * 1.35 / 1e5
        v_max = (n_fixed * 805 + n_chain * ch_insns + 5 * max_it * w_insns + 25000) * 1.35 / 1e5
        s_sec = sign_c * 720 * 1.35 / 1e8
        assert abs(v_avg - exp_avg) < 0.1 and abs(v_max - exp_max) < 0.1 and abs(s_sec - exp_s) < 0.02
    # BLINCS 0x58 on-device 256 KiB cache build, cold uncached sign, & SLH-DSA-B / SHA2 M33 models
    kg58_m33_s = kg58 * 720 * 1.35 / 1e8
    unc58_m33_s = unc58 * 720 * 1.35 / 1e8
    sb_ver_m33_ms = (float(ver_sb_mean - 7 * m16f) * 805 + float(7 * m16f) * 675.2 + 25000) * 1.35 / 1e5
    sb_sign_m33_s = float(cac_sb_full) * 720 * 1.35 / 1e8
    s2_ver_m33_ms = (float(ver_s2_mean) * 1150 + 30000) / 1e5
    s2_sign_m33_s = float(cac_s2_full) * 1150 / 1e8
    assert abs(kg58_m33_s - 94.6) < 0.1 and abs(unc58_m33_s - 99.05) < 0.05
    assert abs(sb_ver_m33_ms - 23.4) < 0.2 and abs(sb_sign_m33_s - 19.3) < 0.1
    assert abs(s2_ver_m33_ms - 25.5) < 0.1 and abs(s2_sign_m33_s - 22.2) < 0.1
    # pqm4 commit 0dd10ee5 STM32F407 m4f/m4fstack cycle->100 MHz ms & stack KiB conversions (Table 5)
    assert (round(1421623 / 1e5, 1), round(3943121 / 1e5, 1)) == (14.2, 39.4)
    assert (round(3242333 / 1e5, 1), round(12134284 / 1e5, 1)) == (32.4, 121.3)
    assert (round(396949 / 1e5, 1), round(22469685 / 1e5)) == (4.0, 225)
    assert (round(8912 / 1024, 1), round(44816 / 1024, 1), round(2712 / 1024, 1), round(5080 / 1024, 1)) == (8.7, 43.8, 2.6, 5.0)
    assert (round(2976 / 1024, 1), round(41952 / 1024)) == (2.9, 41)

    # Bonsai serial SHA-2 desktop Verify model (bench-hashes d4c88a44, 9700X / M6)
    bon_9700 = (441 * 26.1 + 247 * 95.0) * 1.3 / 1000.0
    bon_m6 = (441 * 17.7 + 247 * 61.4) * 1.3 / 1000.0
    assert abs(bon_9700 - 45.5) < 0.1 and abs(bon_m6 - 29.9) < 0.1
    assert abs((bon_9700 + 780.0) - 825.5) < 0.6 and abs((bon_m6 + 503.0) - 532.9) < 0.5

    # Guessing losses e*(k*q_s + 1) for reducing sm-ow-open back to non-adaptive sm-ow
    assert abs(math.log2(math.e * (15 * (1 << 40) + 1)) - 45.35) < 0.01
    assert abs(math.log2(math.e * (14 * (1 << 64) + 1)) - 69.25) < 0.01

    # Check reported Table 7A/7B measured 0x58 & 0x59 ranges using unrounded raw TSV medians
    # from devonjonte/bench-sigs@0833582b (results/2026-12-04-blincs-pid58-pid59/raw/*.tsv, n=32)
    # Tuples: (b58_s_ms, b59_s_ms, slh_s_ms, mldsa_s_us, faest_s_ms,
    #          b58_v_us, b59_v_us, slh_v_us, mldsa_v_us, faest_v_us,
    #          b58_1m_us, b59_1m_us, mldsa_1m_us, faest_1m_us,
    #          b58_16m_ms, b59_16m_ms, mldsa_16m_ms)
    hosts_bm = [
        (1.3442, 1.7287,  77.126,  37.027, 1.3371, 13.810, 15.711, 118.45, 11.060, 1122.30,  73.98,  76.45, 1360.92, 2558.56,  4.272,  4.662, 21.640),  # 9700X
        (1.6815, 2.1625,  97.551,  46.657, 1.6827, 17.481, 19.846, 150.48, 13.945, 1413.40,  92.45,  94.74, 1714.44, 3225.50,  5.310,  5.807, 27.257),  # 9255
        (5.8340, 7.5001, 219.052, 115.754, 4.4993, 38.553, 46.707, 372.76, 33.038, 3719.85, 297.21, 305.16, 3752.45, 7301.29, 18.552, 20.251, 59.630),  # 6330
        (5.8524, 7.1799, 136.695,  64.194, 3.0398, 26.339, 33.310, 207.65, 19.060, 2439.90, 236.51, 242.83, 1981.53, 4408.37, 16.134, 17.409, 31.452),  # 7443
        (3.4682, 4.9422, 246.354,  29.286, 1.8173, 19.824, 23.387, 246.81,  9.218, 1491.25, 156.497, 159.90,  846.45, 2206.38, 10.177, 11.647, 13.426),  # M6
        (3.9960, 5.6560, 282.497,  32.905, 2.2037, 22.331, 26.441, 280.94, 10.450, 1810.08, 177.26, 180.44,  965.17, 2626.38, 12.066, 13.736, 15.320),  # M4
    ]
    vm = (15.7739, 19.3942, 590.090, 93.104, 7.2383, 59.266, 71.190, 585.99, 28.360, 5599.27, 735.16, 742.93, 2061.53, 9133.95, 53.101, 57.067, 32.901)  # VM
    all_h = hosts_bm + [vm]
    x86_h = hosts_bm[:4]

    s58_ml = [h[0] * 1000 / h[3] for h in hosts_bm]
    s59_ml = [h[1] * 1000 / h[3] for h in hosts_bm]
    assert round(min(s58_ml)) == 36 and round(max(s58_ml)) == 121 and round(vm[0] * 1000 / vm[3]) == 169
    assert round(min(s59_ml)) == 46 and round(max(s59_ml)) == 172 and round(vm[1] * 1000 / vm[3]) == 208
    s58_fa = [h[0] / h[4] for h in all_h]
    s59_fa = [h[1] / h[4] for h in all_h]
    assert round(min(s58_fa), 2) == 1.00 and round(max(s58_fa), 2) == 2.18
    assert round(min(s59_fa), 2) == 1.29 and round(max(s59_fa), 2) == 2.72
    slh_s58 = [h[2] / h[0] for h in all_h]
    assert round(min(slh_s58)) == 23 and round(max(slh_s58)) == 71

    v58_ml_x86 = [h[5] / h[8] for h in x86_h]
    v58_ml = [h[5] / h[8] for h in all_h]
    v59_ml = [h[6] / h[8] for h in all_h]
    assert round(min(v58_ml_x86), 2) == 1.17 and round(max(v58_ml_x86), 2) == 1.38
    assert round(min(v58_ml), 2) == 1.17 and round(max(v58_ml), 2) == 2.15
    assert round(min(v59_ml), 2) == 1.41 and round(max(v59_ml), 2) == 2.54
    slh_v58 = [h[7] / h[5] for h in all_h]
    assert round(min(slh_v58), 1) == 7.9 and round(max(slh_v58), 1) == 12.6
    fa_v58 = [h[9] / h[5] for h in all_h]
    fa_v59 = [h[9] / h[6] for h in all_h]
    assert round(min(fa_v58)) == 75 and round(max(fa_v58)) == 96
    assert round(min(fa_v59)) == 64 and round(max(fa_v59)) == 80

    m1_ml = [h[12] / h[10] for h in all_h]
    m1_fa = [h[13] / h[10] for h in all_h]
    assert round(min(m1_ml), 1) == 2.8 and round(max(m1_ml), 1) == 18.5
    assert round(min(m1_fa), 1) == 12.4 and round(max(m1_fa), 1) == 34.9
    m16_58 = [h[16] / h[14] for h in hosts_bm]
    m16_59 = [h[16] / h[15] for h in hosts_bm]
    assert round(min(m16_58), 2) == 1.27 and round(max(m16_58), 2) == 5.13
    assert round(min(m16_59), 2) == 1.12 and round(max(m16_59), 2) == 4.69
    assert round(vm[14] / vm[16], 2) == 1.61
    # 1 MiB Verify vs modeled Bonsai (825.5 / 73.98 = 11.16x -> 11.2x on 9700X; 532.9 / 156.497 = 3.41x -> 3.4x on M6)
    assert round((bon_9700 + 780.0) / 73.98, 1) == 11.2 and round((bon_m6 + 503.0) / 156.497, 1) == 3.4

    print("ALL ASSERTIONS IN check_comparison_counts.py EXECUTED (NO -O) AND PASSED.")


if __name__ == "__main__":
    main()
