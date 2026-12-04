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
     (validated against brute-force enumeration on small truncated instances).
  5. PROJECTION MODELS: Cortex-M33 instruction/cycle models and desktop 0x58/0x59
     compression-ratio scaling from recorded 2026-12-04 bench-sigs 0x56/0x57 medians.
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

    wots58_leaf = 18 + 36 * 15 + 35
    kg58 = (1 << 14) * wots58_leaf + ((1 << 14) - 1)
    fors58 = 15 * (2048 + 4096 + 4095) + 15 + 1
    low58 = 4 * (128 * wots58_leaf + 127)
    l4_act58 = 18 + 36 * 15 - 169
    ver58_fixed = 3 + 1 + 15 + 180 + 15 + 5 * 35 + 42
    ver58 = ver58_fixed + 5 * 169
    # Setup calls: 0x58 uses 7 (PRF_R, KDF_MSG, H_MSGx3, PRF_KJ, KDF_KJ); 0x59 uses 8 (+KDF_VK).
    sign58_2p = 7 + fors58 + low58 + l4_act58 + wots58_leaf
    sign58_3p = sign58_2p + ver58
    unc58 = 7 + fors58 + low58 + kg58
    assert (wots58_leaf, kg58, ver58, sign58_2p, sign58_3p, unc58) == (
        593, 9732095, 1276, 458714, 459990, 10189827
    )

    wots59_leaf = 22 + 44 * 15 + 43
    kg59 = (1 << 14) * wots59_leaf + ((1 << 14) - 1)
    fors59 = 17 * (2048 + 4096 + 4095) + 17 + 1
    low59 = 4 * (128 * wots59_leaf + 127)
    l4_act59 = 22 + 44 * 15 - 219
    ver59_fixed = 4 + 1 + 17 + 204 + 17 + 5 * 43 + 42
    ver59 = ver59_fixed + 5 * 219
    sign59_2p = 8 + fors59 + low59 + l4_act59 + wots59_leaf
    sign59_3p = sign59_2p + ver59
    unc59 = 8 + fors59 + low59 + kg59
    assert (wots59_leaf, kg59, ver59, sign59_2p, sign59_3p, unc59) == (
        725, 11894783, 1595, 546985, 548580, 12440580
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
    assert (fors_q, fors58, fors_q - fors58) == (245735, 153601, 92134)
    # Exact FORS saving breakdown: 61,425 (1-comp binary FORS parent) + 30,720 (PRF_PAIR) - 11 (commit/setup)
    assert 15 * 4095 == 61425 and 15 * (4096 - 2048) == 30720 and (61425 + 30720 - 11) == 92134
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
    print("5. CORTEX-M33, SRCC & DESKTOP PROJECTION MODELS")
    print("=" * 78)
    l3_58, l3_59 = 128 * wots58_leaf + 127, 128 * wots59_leaf + 127
    assert (l3_58, l3_59, 64 * wots58_leaf + 63, 64 * wots59_leaf + 63) == (76031, 92927, 38015, 46463)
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
    # BLINCS 0x58 on-device 256 KiB cache build, cold uncached sign, & SLH-DSA-B M33 model
    kg58_m33_s = kg58 * 720 * 1.35 / 1e8
    unc58_m33_s = unc58 * 720 * 1.35 / 1e8
    sb_ver_m33_ms = (float(ver_sb_mean - 7 * m16f) * 805 + float(7 * m16f) * 675.2 + 25000) * 1.35 / 1e5
    sb_sign_m33_s = float(cac_sb_full) * 720 * 1.35 / 1e8
    assert abs(kg58_m33_s - 94.6) < 0.1 and abs(unc58_m33_s - 99.05) < 0.05
    assert abs(sb_ver_m33_ms - 23.4) < 0.2 and abs(sb_sign_m33_s - 19.3) < 0.1

    # Desktop compression-ratio projections from Table 7A recorded 0x56/0x57 medians (all 12 Panel C cells)
    r58_kg, r58_s, r58_v = kg58 / 25362431.0, sign58_3p / 952377.0, ver58 / 3897.5
    r59_kg, r59_s, r59_v = kg59 / 18104319.0, sign59_3p / 744544.0, ver59 / 3082.6
    v58_9700, v58_m6 = 27.8 * r58_v + 2.5, 48.1 * r58_v + 2.5
    v59_9700, v59_m6 = 21.7 * r59_v + 3.5, 40.2 * r59_v + 3.5
    assert abs(68.5 * r58_kg - 26.3) < 0.2 and abs(161 * r58_kg - 61.8) < 0.2
    assert abs(2.77 * r58_s - 1.34) < 0.02 and abs(6.66 * r58_s - 3.22) < 0.02
    assert abs(v58_9700 - 11.6) < 0.1 and abs(v58_m6 - 18.2) < 0.1
    assert abs((88.3 - 27.8 + v58_9700) - 72.1) < 0.2 and abs((183.5 - 48.1 + v58_m6) - 153.6) < 0.5
    assert abs(50.8 * r59_kg - 33.4) < 0.2 and abs(123 * r59_kg - 80.8) < 0.2
    assert abs(2.35 * r59_s - 1.73) < 0.02 and abs(6.04 * r59_s - 4.45) < 0.02
    assert abs(v59_9700 - 14.7) < 0.1 and abs(v59_m6 - 24.3) < 0.1
    assert abs((81.0 - 21.7 + v59_9700) - 74.0) < 0.2 and abs((176.1 - 40.2 + v59_m6) - 160.2) < 0.3
    bon_9700 = (441 * 26.1 + 247 * 95.0) * 1.3 / 1000.0
    bon_m6 = (441 * 17.7 + 247 * 61.4) * 1.3 / 1000.0
    assert abs(bon_9700 - 45.5) < 0.1 and abs(bon_m6 - 29.9) < 0.1
    assert abs((bon_9700 + 780.0) - 825.5) < 0.6 and abs((bon_m6 + 503.0) - 532.9) < 0.5
    assert abs(2.5 / v58_m6 - 0.137) < 0.002 and abs(3.5 / v59_9700 - 0.238) < 0.002

    # Guessing losses e*(k*q_s + 1) for reducing sm-ow-open back to non-adaptive sm-ow
    assert abs(math.log2(math.e * (15 * (1 << 40) + 1)) - 45.35) < 0.01
    assert abs(math.log2(math.e * (14 * (1 << 64) + 1)) - 69.25) < 0.01

    # Check reported Table 7A/7B measured ranges (7 hosts)
    # Tuples: (b56_s_ms, b57_s_ms, mldsa_s_us, faest_s_ms, b56_v_us, b57_v_us, mldsa_v_us, faest_v_us,
    #          b57_1m_us, mldsa_1m_us, faest_1m_us, b57_16m_ms, mldsa_16m_ms)
    hosts_bm = [
        (2.77, 2.35, 37.0, 1.34, 27.8, 21.7, 11.1, 1120,  81.0, 1360, 2560,  5.21, 21.6),
        (3.47, 2.93, 46.7, 1.68, 35.3, 27.4, 13.9, 1410, 102.0, 1710, 3230,  6.47, 27.3),
        (12.0, 10.1, 116., 4.50, 79.3, 59.6, 33.0, 3720, 317.0, 3750, 7300, 22.50, 59.6),
        (12.1, 10.1, 64.2, 3.04, 57.5, 48.7, 19.1, 2440, 258.0, 1980, 4410, 19.90, 31.5),
        (6.66, 6.04, 29.3, 1.82, 48.1, 40.2,  9.2, 1490, 176.0,  847, 2210, 12.80, 13.4),
        (7.57, 6.84, 32.9, 2.20, 53.3, 44.8, 10.5, 1810, 197.0,  965, 2630, 15.00, 15.3),
    ]
    vm = (31.9, 26.1, 93.1, 7.24, 147.0, 121.0, 28.4, 5600, 803.0, 2060, 9130, 63.6, 32.9)
    all_h = hosts_bm + [vm]
    s56_ml = [h[0] * 1000 / h[2] for h in hosts_bm]
    assert round(min(s56_ml)) == 74 and round(max(s56_ml)) == 230 and round(vm[0] * 1000 / vm[2]) == 343
    v56_ml = [h[4] / h[6] for h in all_h]
    v57_ml = [h[5] / h[6] for h in all_h]
    assert round(min(v57_ml), 1) == 1.8 and round(min(v56_ml), 1) == 2.4 and round(max(v56_ml), 1) == 5.2
    s56_fa = [h[0] / h[3] for h in all_h]
    s57_fa = [h[1] / h[3] for h in all_h]
    assert round(min(s57_fa), 1) == 1.7 and round(max(s57_fa), 1) == 3.6
    assert round(min(s56_fa), 1) == 2.1 and round(max(s56_fa), 1) == 4.4
    fa_v = [h[7] / h[4] for h in all_h] + [h[7] / h[5] for h in all_h]
    assert round(min(fa_v)) == 31 and round(max(fa_v)) == 62
    m1_ml = [h[9] / h[8] for h in all_h]
    m1_fa = [h[10] / h[8] for h in all_h]
    assert round(min(m1_ml), 1) == 2.6 and round(max(m1_ml), 1) == 16.8
    assert round(min(m1_fa), 1) == 11.4 and round(max(m1_fa), 1) == 31.7
    assert round(vm[11] / vm[12], 1) == 1.9
    # Apple M4/M6 16 MiB Sign margins (2-5%): M4 15.0 vs 15.3 (2.0%), M6 12.8 vs 13.4 (4.5%)
    assert abs((15.3 - 15.0) / 15.3 - 0.020) < 0.002 and abs((13.4 - 12.8) / 13.4 - 0.045) < 0.002

    print("ALL ASSERTIONS IN check_comparison_counts.py EXECUTED (NO -O) AND PASSED.")


if __name__ == "__main__":
    main()
