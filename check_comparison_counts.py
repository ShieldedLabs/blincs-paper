#!/usr/bin/env python3
"""Verification & modeling script for BLINCS_COMPARISON.tex and BLINCS144_VS_BONSAI_SECURITY.md (run with `python3 -B`, NOT `-O`).

Explicitly separates five categories of verified quantities (note: external benchmark
TSVs, hardware-wallet timings, and zk.golf records are transcribed constants, not ingested raw):
  1. EXACT IDENTITIES: wire/key/cache sizes (BLINCS-128 0x5B, BLINCS-144 0x5C,
     BLINCS-160 0x5D, SLH-DSA-128s/f, Bonsai, HSS/LMS), itemized per-domain serialized
     byte lengths for 0x5B/0x5C/0x5D, 64 B compression/permutation counts, pooled-R1CS
     worst-case hash calls, Q-table 126/158/190-bit prefix-sum widths, Layer-3 SRCC
     arithmetic, Regular 512-pass tail, and Appendix A virtual-tree target counts.
  2. ZKGOLF F2-R1CS HASH-CORE MODEL: Lean-4-verified pure R1CS-over-GF(2)
     per-compression counts from https://zk.golf/ (BLAKE3=10,298; SHA-256=22,187),
     derived Keccak-f[1600] chi-gate count (38,400), and modeled SHA-512 count
     (56,817 via 1-bit carry+Ch/Maj AND-gate ratio) multiplied by verification calls.
  3. EXACT-RATIONAL CERTIFICATES: exact-rational averaged-ITSR FORS occupancy floors
     and complete Theorem 2 classical & Theorem 5 QROM bounds for BLINCS-128 (0x5B),
     BLINCS-144 (0x5C), and BLINCS-160 (0x5D) (imported directly from the companion
     exact-rational ledger scripts check_qrom_ledger_0x5{b,c,d}.py).
  4. NUMERICAL APPROXIMATIONS & MONTE CARLO ESTIMATES: Poisson average-slot FORS
     estimates (BLINCS, Bonsai Custody/Regular cap & 2x/4x/16x/128x overruns, sketches)
     and exact-image 5,000-pair Monte Carlo post-reuse WOTS security for BLINCS
     0x5B/0x5C/0x5D, Bonsai WOTS+C (w=8, L=53, Sigma=232), WOTS+, and WOTS+CS
     (HC image counter validated against brute-force on small truncated instances).
  5. BENCHMARK & MCU MODELS: Table 5 Cortex-M33 instruction/cycle models, Table 6 R1CS,
     and Table 7A/7B measured 0x5B + Bonsai + SLH-DSA-128s/f + comparator pooled-median
     ratio checks (bench-sigs commit 35ff5104 raw TSVs).
"""

import math
import random
from fractions import Fraction
from math import comb, isqrt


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


def exact_abel_fors_frac(h_bits: int, t: int, k: int, n_exp: int, U: int = 1) -> tuple[Fraction, str]:
    n = 1 << n_exp
    alpha = Fraction(1, 1 << h_bits)
    cutoff = Fraction(1, 1 << 240)
    a_r = Fraction(U << h_bits, 1)
    total = Fraction(0)
    p_prev = Fraction(0)
    for r in range(1, min(t, n) + 1):
        a_r = a_r * (n - r + 1) * alpha / r
        if a_r < cutoff:
            total += (Fraction(1) - p_prev) * a_r
            return total, fmt_x100(exact_floor_neg_log2_x100(total))
        p_r = Fraction(r, t) ** k
        dp = p_r - p_prev
        total += dp * (a_r if a_r < 1 else Fraction(1))
        p_prev = p_r
    return total, fmt_x100(exact_floor_neg_log2_x100(total))


def exact_abel_fors_bound(h_bits: int, t: int, k: int, n_exp: int, U: int = 1) -> str:
    return exact_abel_fors_frac(h_bits, t, k, n_exp, U)[1]


def sqrt_up(x: Fraction, precision: int = 448) -> Fraction:
    scale = 1 << precision
    num = x.numerator * scale * scale
    den = x.denominator
    k = isqrt(num // den)
    k += k * k * den != num
    assert k * k * den >= num and (k == 0 or (k - 1) * (k - 1) * den < num)
    return Fraction(k, scale)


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
    print("1. EXACT IDENTITIES: BLINCS-128 (0x5B), BLINCS-144 (0x5C), BLINCS-160 (0x5D)")
    print("=" * 78)
    T5b = build_hc_table(36, 16, 169)
    T5c = build_hc_table(44, 16, 219)
    T5d = build_hc_table(52, 16, 270)
    Q5b = build_q_table(T5b, 36, 169)
    Q5c = build_q_table(T5c, 44, 219)
    Q5d = build_q_table(T5d, 52, 270)
    assert T5b[36][169] >= (1 << 128) and T5b[36][168] < (1 << 128)
    assert T5c[44][219] >= (1 << 160) and T5c[44][218] < (1 << 160)
    assert T5d[52][270] >= (1 << 192) and T5d[52][269] < (1 << 192)
    # Exact bit widths of Q[0..L-2][*] prefix-sum lookup tables & lookup/ROM counts
    q5b_bits = max(max(row) for row in Q5b).bit_length()
    q5c_bits = max(max(row) for row in Q5c).bit_length()
    q5d_bits = max(max(row) for row in Q5d).bit_length()
    assert q5b_bits <= 126 and q5c_bits <= 158 and q5d_bits <= 190, f"Q widths: {q5b_bits}, {q5c_bits}, {q5d_bits}"
    # 5 layers * (2 * L - 3) Q-table lookups (345 / 425 / 505); 1-row ROM sizes (S+1)*n B
    assert (5 * (2 * 36 - 3), 5 * (2 * 44 - 3), 5 * (2 * 52 - 3)) == (345, 425, 505)
    assert ((169 + 1) * 16, (219 + 1) * 20, (270 + 1) * 24) == (2720, 4400, 6504)
    assert round(2720 / 1024, 2) == 2.66 and round(4400 / 1024, 2) == 4.30 and round(6504 / 1024, 2) == 6.35

    # Wire & VK sizes across Table 1 hash-based schemes (0x5B/0x5C/0x5D)
    vk5b, sig5b = 32, 32 + 12 * 16 * 13 + 5 * 36 * 16 + 42 * 16
    vk5c, sig5c = 40, 32 + 14 * 20 * 13 + 5 * 44 * 20 + 42 * 20
    vk5d, sig5d = 48, 32 + 16 * 24 * 13 + 5 * 52 * 24 + 42 * 24
    vk_slh, sig_slh_s = 32, 16 * (1 + 14 * 13 + 7 * 35 + 63)
    sig_slh_f = 16 * (1 + 33 * 7 + 22 * 35 + 66)
    vk_bon, sig_bon = 40, 20 + 18 * 220 + 3 * 1064 + 32 * 20
    vk_hss, sig_hss_32 = 60, 4 + 2 * (4 + 4 + 32 + 34 * 32 + 4 + 20 * 32) + 56
    sig_hss_24 = 4 + 2 * (4 + 4 + 24 + 26 * 24 + 4 + 20 * 24) + 48
    assert (vk5b, sig5b, vk5b + sig5b) == (32, 6080, 6112)
    assert (vk5c, sig5c, vk5c + sig5c) == (40, 8912, 8952)
    assert (vk5d, sig5d, vk5d + sig5d) == (48, 12272, 12320)
    assert (vk_slh, sig_slh_s, sig_slh_f) == (32, 7856, 17088)
    assert (vk_bon, sig_bon, vk_bon + sig_bon) == (40, 7812, 7852)
    assert (vk_hss, sig_hss_32, vk_hss + sig_hss_32, sig_hss_24) == (60, 3604, 3664, 2332)
    assert ((1 << 14) - 1) * 16 == 262128 and ((1 << 14) - 1) * 20 == 327660 and ((1 << 14) - 1) * 24 == 393192

    # Field-by-field serialized input lengths for 0x5B / 0x5C / 0x5D -> exact BLAKE3 compressions:
    # 0x5B (n=16 B): 01=16 B; 03=2+30+32+32+32=128 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+30+32=64 B; 06/07=16+16=32 B; 08/09/0A=16+16+16=48 B.
    # 0x5C (n=20 B): 01=16 B; 03=2+22+40+32+32=128 B; 0B=2+14+20=36 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+30+32=64 B; 06/07=16+20=36 B; 08/09/0A=16+20+20=56 B.
    # 0x5D (n=24 B): 01=16 B; 03=2+14+48+32+32=128 B; 0B=2+14+24=40 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+30+32=64 B; 06/07=16+24=40 B; 08/09/0A=16+24+24=64 B.
    assert (2 + 30 + 32 + 32 + 32, 2 + 30 + 32, 16 + 16, 16 + 16 + 16) == (128, 64, 32, 48)
    assert (2 + 22 + 40 + 32 + 32, 2 + 14 + 20, 2 + 30 + 32, 16 + 20, 16 + 20 + 20) == (128, 36, 64, 36, 56)
    assert (16, 2 + 14 + 48 + 32 + 32, 2 + 14 + 24, 2 + 30 + 32 + 32) == (16, 128, 40, 96)
    assert (2 + 30 + 32, 16 + 24, 16 + 24 + 24) == (64, 40, 64)
    assert all(b3_comps(n) == 1 for n in (16, 32, 36, 40, 48, 56, 64))
    assert (b3_comps(96), b3_comps(128)) == (2, 2)
    c_m64 = b3_comps(64)
    assert c_m64 == 1
    pre5b_sign = b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(64)  # 7
    pre5b_ver = b3_comps(96) + c_m64 + b3_comps(64)  # 4 (KDF_MSG=2 + H_MSG=1 + H_SUBSET=1)
    assert (pre5b_sign, pre5b_ver) == (7, 4)

    wots5b_leaf = 18 + 36 * 15 + 35
    kg5b = (1 << 14) * wots5b_leaf + ((1 << 14) - 1)
    fors5b = 12 * (2048 + 4096 + 4095) + 11  # 122,879 (12 trees + 11 H_COMMIT_NODE folds)
    low5b = 4 * (128 * wots5b_leaf + 127)
    l4_act5b = 18 + 36 * 15 - 169
    ver5b_fixed = pre5b_ver + 12 + 144 + 11 + 5 * 35 + 42
    ver5b = ver5b_fixed + 5 * 169
    sign5b_2p = pre5b_sign + fors5b + low5b + l4_act5b + wots5b_leaf
    sign5b_3p = sign5b_2p + ver5b
    unc5b = pre5b_sign + fors5b + low5b + kg5b
    assert (wots5b_leaf, fors5b, kg5b, ver5b, sign5b_2p, sign5b_3p, unc5b) == (
        593, 122879, 9732095, 1233, 427992, 429225, 10159105
    )

    pre5c_sign = b3_comps(36) + b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(64)  # 8 (+KDF_VK)
    pre5c_ver = b3_comps(36) + b3_comps(96) + c_m64 + b3_comps(64)  # 5 (KDF_VK=1 + KDF_MSG=2 + H_MSG=1 + H_SUBSET=1)
    assert (pre5c_sign, pre5c_ver) == (8, 5)

    wots5c_leaf = 22 + 44 * 15 + 43
    kg5c = (1 << 14) * wots5c_leaf + ((1 << 14) - 1)
    fors5c = 14 * (2048 + 4096 + 4095) + 13  # 143,359 (14 trees + 13 H_COMMIT_NODE folds)
    low5c = 4 * (128 * wots5c_leaf + 127)
    l4_act5c = 22 + 44 * 15 - 219
    ver5c_fixed = pre5c_ver + 14 + 168 + 13 + 5 * 43 + 42
    ver5c = ver5c_fixed + 5 * 219
    sign5c_2p = pre5c_sign + fors5c + low5c + l4_act5c + wots5c_leaf
    sign5c_3p = sign5c_2p + ver5c
    unc5c = pre5c_sign + fors5c + low5c + kg5c
    assert (wots5c_leaf, fors5c, kg5c, ver5c, sign5c_2p, sign5c_3p, unc5c) == (
        725, 143359, 11894783, 1552, 516263, 517815, 12409858
    )

    pre5d_sign = b3_comps(40) + b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(64)  # 8 (+KDF_VK)
    pre5d_ver = b3_comps(40) + b3_comps(96) + c_m64 + b3_comps(64)  # 5
    assert (pre5d_sign, pre5d_ver) == (8, 5)
    wots5d_leaf = 26 + 52 * 15 + 51
    kg5d = (1 << 14) * wots5d_leaf + ((1 << 14) - 1)
    fors5d = 16 * (2048 + 4096 + 4095) + 15  # 163,839 (16 trees + 15 H_COMMIT_NODE folds)
    low5d = 4 * (128 * wots5d_leaf + 127)
    l4_act5d = 26 + 52 * 15 - 270
    ver5d_fixed = pre5d_ver + 16 + 192 + 15 + 5 * 51 + 42
    ver5d = ver5d_fixed + 5 * 270
    sign5d_2p = pre5d_sign + fors5d + low5d + l4_act5d + wots5d_leaf
    sign5d_3p = sign5d_2p + ver5d
    unc5d = pre5d_sign + fors5d + low5d + kg5d
    assert (wots5d_leaf, fors5d, kg5d, ver5d, sign5d_2p, sign5d_3p, unc5d) == (
        857, 163839, 14057471, 1875, 604532, 606407, 14660610
    )
    assert round((sign5c_2p / sign5b_2p - 1) * 100, 1) == 20.6 and round((sign5d_2p / sign5b_2p - 1) * 100, 1) == 41.2
    assert round((ver5c / ver5b - 1) * 100, 1) == 25.9 and round((ver5d / ver5b - 1) * 100, 1) == 52.1
    assert round((ver5c + 17406) / (ver5b + 17406) * 100 - 100, 1) == 1.7
    assert round((ver5d + 17406) / (ver5b + 17406) * 100 - 100, 1) == 3.4
    print(f"BLINCS-128 0x5B: Sig={sig5b} KG={kg5b:,} Sign2p={sign5b_2p:,} Ver={ver5b} Q_bits={q5b_bits}")
    print(f"BLINCS-144 0x5C: Sig={sig5c} KG={kg5c:,} Sign2p={sign5c_2p:,} Ver={ver5c} Q_bits={q5c_bits}")
    print(f"BLINCS-160 0x5D: Sig={sig5d} KG={kg5d:,} Sign2p={sign5d_2p:,} Ver={ver5d} Q_bits={q5d_bits}")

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

    c5b = ver5b * r1cs_b3
    c5c = ver5c * r1cs_b3
    c5d = ver5d * r1cs_b3
    c_bon_mid = bon_v256_mid * r1cs_s256 + bon_v512_mid * r1cs_s512
    c_bon_raw = bon_v256_raw * r1cs_s256 + bon_v512_raw * r1cs_s512
    c_sb = ver_sb_pool * r1cs_b3
    c_sb_mean = float(ver_sb_mean) * r1cs_b3
    c_s2 = ver_s2_pool * r1cs_s256
    c_sk = ver_k_pool * r1cs_keccak
    c_hss = hss_ver_pool * r1cs_s256
    assert round(c5b / 1e6, 1) == 12.7 and round(c5c / 1e6, 1) == 16.0 and round(c5d / 1e6, 1) == 19.3
    assert round(c_bon_mid / 1e6, 1) == 23.8 and round(c_bon_raw / 1e6, 1) == 45.7
    assert round(c_sb / 1e6, 1) == 42.5 and round(c_sb_mean / 1e6, 1) == 25.0
    assert round(c_s2 / 1e6, 1) == 86.4 and round(c_sk / 1e6, 1) == 148.0 and round(c_hss / 1e6, 1) == 376.1
    assert (round(c5c / c5b, 2), round(c5d / c5b, 2), round(c_bon_mid / c5b, 2), round(c_sb / c5b, 2),
            round(c_bon_raw / c5b, 2), round(c_s2 / c5b, 2), round(c_sk / c5b, 2),
            round(c_hss / c5b, 2)) == (1.26, 1.52, 1.88, 3.34, 3.60, 6.80, 11.66, 29.62)
    assert round(c_bon_mid / c5c, 2) == 1.49 and round(c_sb / c5c, 2) == 2.66 and round(c_s2 / c5c, 2) == 5.40
    assert round(c_bon_mid / c5d, 2) == 1.23 and round(c_sb / c5d, 2) == 2.20 and round(c_s2 / c5d, 2) == 4.47
    assert round(float(ver_sb_mean) / ver5d, 2) == 1.29 and round(float(cac_sb_full) / sign5d_2p, 2) == 3.29
    assert round(kg5d / kg_sb, 1) == 48.0 and round(unc5d / unc_sb, 2) == 6.43 and round(unc5d / sign5d_2p, 1) == 24.3
    assert round((c5d - bon_v256_mid * r1cs_s256) / bon_v512_mid / 1e3, 1) == 38.6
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
    print(f"Hash-core F2-R1CS (M): 0x5B={c5b/1e6:.1f}, 0x5C={c5c/1e6:.1f} ({c5c/c5b:.2f}x), 0x5D={c5d/1e6:.1f} ({c5d/c5b:.2f}x), Bonsai-mid={c_bon_mid/1e6:.1f} ({c_bon_mid/c5b:.2f}x), Bonsai-raw={c_bon_raw/1e6:.1f} ({c_bon_raw/c5b:.2f}x), SLH-B={c_sb/1e6:.1f} ({c_sb/c5b:.2f}x), SLH-SHA2={c_s2/1e6:.1f} ({c_s2/c5b:.2f}x), SLH-SHAKE={c_sk/1e6:.1f} ({c_sk/c5b:.2f}x), HSS={c_hss/1e6:.1f} ({c_hss/c5b:.2f}x)")

    print("\n" + "=" * 78)
    print("3. PROOF TARGET COUNTS, AVERAGED-ITSR FLOORS, POISSON & APPENDIX B CONTROLS")
    print("=" * 78)
    for label, h, heights, a, k, w, L, exp in [
        ("BLINCS-128 0x5B", 42, [7, 7, 7, 7, 14], 12, 12, 16, 36, (42.01, 57.58, 47.18, 51.09)),
        ("BLINCS-144 0x5C", 42, [7, 7, 7, 7, 14], 12, 14, 16, 44, (42.01, 57.81, 47.47, 51.38)),
        ("BLINCS-160 0x5D", 42, [7, 7, 7, 7, 14], 12, 16, 16, 52, (42.01, 58.00, 47.71, 51.62)),
        ("SLH-128s",        63, [9] * 7,          12, 14, 16, 35, (63.00, 78.81, 68.13, 72.04)),
        ("SLH-128f",        66, [3] * 22,          6, 33, 16, 35, (66.19, 77.04, 71.32, 75.23)),
        ("Bonsai Cust",     32, [8, 8, 16],       10, 18,  8, 53, (32.01, 46.17, 37.73, 40.54)),
    ]:
        N_wots, cum = 0, 0
        for hl in heights:
            N_wots += 1 << (h - cum)
            cum += hl
        vals = (math.log2(N_wots), math.log2((1 << h) * k * (1 << a)),
                math.log2(N_wots * L), math.log2(N_wots * L * (w - 1)))
        for g, e in zip(vals, exp):
            assert abs(g - e) < 0.01, f"{label}: {g} != {e}"

    # Import exact-rational averaged-ITSR / classical / QROM certificates directly from companion ledgers
    import check_qrom_ledger_0x5b as l5b
    import check_qrom_ledger_0x5c as l5c
    import check_qrom_ledger_0x5d as l5d

    # Exact-rational averaged-ITSR single-user, U=2^40, and overrun (2^41, 2^42, 2^44) floors
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.avg_itsr_multi_user(1, 40))) == "131.56"
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.avg_itsr_multi_user(1 << 40, 40))) == "131.51"
    assert (fmt_x100(exact_floor_neg_log2_x100(l5b.avg_itsr_u1_exact(1 << 41, Fraction(1, 1 << 42), 70, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5b.avg_itsr_u1_exact(1 << 42, Fraction(1, 1 << 42), 80, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5b.avg_itsr_u1_exact(1 << 44, Fraction(1, 1 << 42), 100, True)))) == ("127.14", "122.00", "108.97")
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.avg_itsr_multi_user(1, 40))) == "151.24"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.avg_itsr_multi_user(1 << 40, 40))) == "150.85"
    assert (fmt_x100(exact_floor_neg_log2_x100(l5c.avg_itsr_u1_exact(1 << 41, Fraction(1, 1 << 42), 70, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5c.avg_itsr_u1_exact(1 << 42, Fraction(1, 1 << 42), 80, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5c.avg_itsr_u1_exact(1 << 44, Fraction(1, 1 << 42), 100, True)))) == ("146.28", "140.50", "125.85")
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.avg_itsr_multi_user(1, 40))) == "170.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.avg_itsr_multi_user(1 << 40, 40))) == "168.51"
    assert (fmt_x100(exact_floor_neg_log2_x100(l5d.avg_itsr_u1_exact(1 << 41, Fraction(1, 1 << 42), 70, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5d.avg_itsr_u1_exact(1 << 42, Fraction(1, 1 << 42), 80, True))),
            fmt_x100(exact_floor_neg_log2_x100(l5d.avg_itsr_u1_exact(1 << 44, Fraction(1, 1 << 42), 100, True)))) == ("165.12", "158.73", "142.51")

    # Whole-scheme classical Thm 2 & QROM Thm 5 checks quoted in BLINCS_COMPARISON.tex §1.2
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.thm2_classical(1 << 64, 1 << 40, 1)[3])) == "62.37"
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.thm2_classical(1 << 124, 1 << 40, 1)[3])) == "2.37"
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.thm5_sharp(1, 40, 1 << 40, 1 << 40, 1))) == "44.94"
    assert fmt_x100(exact_floor_neg_log2_x100(l5b.thm5_sharp(1, 40, 1 << 40, 1 << 60, 1))) == "4.94"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.thm2_classical(1 << 144, 1 << 40, 17407)[3])) == "7.23"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.thm2_classical(1 << 150, 1 << 40, 17407)[3])) == "1.23"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.thm5_sharp(1, 40, 1 << 40, 1 << 64, 1))) == "21.23"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.thm5_sharp(1, 40, 1 << 40, 1 << 74, 1))) == "1.23"
    assert fmt_x100(exact_floor_neg_log2_x100(l5c.thm5_sharp(1 << 40, 40, 1 << 80, 1 << 40, 1))) == "48.38"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm2_classical(1 << 160, 1 << 40, 17407)[3])) == "10.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm2_classical(1 << 170, 1 << 40, 17407)[3])) == "0.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm5_sharp(1, 40, 1 << 40, 1 << 64, 1))) == "40.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm5_sharp(1, 40, 1 << 40, 1 << 80, 1))) == "8.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm5_sharp(1, 40, 1 << 40, 1 << 84, 1))) == "0.61"
    assert fmt_x100(exact_floor_neg_log2_x100(l5d.thm5_sharp(1 << 40, 40, 1 << 80, 1 << 40, 1))) == "48.38"

    # Poisson average-slot approximations (Table 10 & §1.2)
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 12, 12) - 131.56) < 0.02
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 14, 12) - 151.24) < 0.02
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 16, 12) - 170.62) < 0.02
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
    assert abs(((511 / 512) ** 2350) - 0.0101) < 0.0005

    # Appendix B matched controls + exact FORS signing-saving decomposition (k=12)
    tlen_q, tk_q = b3_comps(48 + 16 * 35), b3_comps(48 + 16 * 12)
    wots_q = 35 + 35 * 15 + tlen_q
    fors_q = 12 * (2 * 4096 + 4095 * 2) + tk_q
    scac_q = Fraction(fors_q + 4 * (128 * wots_q + 127 * 2) + 4) + Fraction(35 + 35 * 15) - m16f
    ver_q_m = 2 + 12 + 12 * 12 * 2 + tk_q + 5 * (m16f + tlen_q) + 42 * 2
    ver_q_p = 2 + 12 + 12 * 12 * 2 + tk_q + 5 * (fmax16 + tlen_q) + 42 * 2
    assert (fors_q, fors5b, fors_q - fors5b) == (196588, 122879, 73709)
    # Exact FORS saving breakdown: 49,140 (1-comp binary FORS parent) + 24,576 (PRF_PAIR) - 7 (11 H_COMMIT_NODE vs 4-comp T_k)
    assert 12 * 4095 == 49140 and 12 * (4096 - 2048) == 24576 and (49140 + 24576 - (11 - tk_q)) == 73709
    non_fors_offset = (fors_q - fors5b) - (scac_q - sign5b_2p)
    assert abs(float(non_fors_offset) - 11960.1) < 0.2
    assert (16 + 12 * 16 * 13 + 5 * 35 * 16 + 42 * 16, ver_q_p) == (5984, 2990)
    assert abs(float(scac_q) - 489740.9) < 0.2 and abs(float(ver_q_m) - 1775.6) < 0.2
    assert (32 + 16 * 16 * 13 + 7 * 36 * 16 + 66 * 16, 16 * (2048 + 4096 + 4095) + 15 + 6 * (512 * 593 + 511),
            3 + 16 + 16 * 12 + 15 + 7 * (169 + 35) + 66) == (8448, 1988601, 1720)
    assert (32 + 16 * 16 * 12 + 4 * 36 * 16 + 35 * 16, 16 * (1024 + 2048 + 2047) + 15 + 3 * (128 * 593 + 127),
            3 + 16 + 16 * 11 + 15 + 4 * (169 + 35) + 35) == (5968, 310012, 1061)
    print("All proof targets, exact averaged-ITSR floors, Poisson approximations, and Appendix B controls PASSED.")

    print("\n" + "=" * 78)
    print("4. EXACT-IMAGE MONTE CARLO POST-REUSE SECURITY (5,000 PAIRS)")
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

    for seed, label, T, L, S, nb, exp_t in [
        (13058, "HC16 0x5B (L=36)", T5b, 36, 169, 128, (35.8, 35.7, 35.9)),
        (13059, "HC16 0x5C (L=44)", T5c, 44, 219, 160, (42.8, 42.5, 43.1)),
        (13060, "HC16 0x5D (L=52)", T5d, 52, 270, 192, (50.7, 50.4, 51.1)),
    ]:
        rng = random.Random(seed)
        vmax = unrank_hc(T, L, 16, S, (1 << nb) - 1)
        assert count_dom_hc_exact_image([15] * L, vmax, S) == (1 << nb)
        ps = [count_dom_hc_exact_image(
            [max(a, b) for a, b in zip(unrank_hc(T, L, 16, S, rng.randrange(1 << nb)),
                                       unrank_hc(T, L, 16, S, rng.randrange(1 << nb)))],
            vmax, S) / (1 << nb) for _ in range(N_mc)]
        report_mc(label, ps, exp_t)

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
    bon_bits_slice = -math.log2(bon_mean_slice)
    bon_grind_bits = math.log2(bon_expected_trials)  # ~12.016 b
    bon_bits_raw = bon_bits_slice + bon_grind_bits
    assert round(bon_bits_slice, 1) == 44.1 and round(bon_bits_raw, 1) == 56.1
    print(f"  {'Bonsai WOTS+C':18s}: -log2(mean P_s) = {bon_bits_slice:.2f} b in-slice (+{bon_grind_bits:.2f} b grind = {bon_bits_raw:.2f} b raw)")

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
    print("5. CORTEX-M33, SRCC & 7-HOST MEASURED 0x5B BENCHMARK CHECKS (bench-sigs 35ff5104)")
    print("=" * 78)
    l3_5b, l3_5c, l3_5d = 128 * wots5b_leaf + 127, 128 * wots5c_leaf + 127, 128 * wots5d_leaf + 127
    assert (l3_5b, l3_5c, l3_5d, 64 * wots5b_leaf + 63, 64 * wots5c_leaf + 63, 64 * wots5d_leaf + 63) == (
        76031, 92927, 109823, 38015, 46463, 54911
    )
    assert round(l3_5b / sign5b_2p * 100, 1) == 17.8 and round(l3_5c / sign5c_2p * 100, 1) == 18.0 and round(l3_5d / sign5d_2p * 100, 1) == 18.2
    assert (round((64 * wots5b_leaf + 63) / sign5b_2p * 100, 1),
            round((64 * wots5c_leaf + 63) / sign5c_2p * 100, 1),
            round((64 * wots5d_leaf + 63) / sign5d_2p * 100, 1)) == (8.9, 9.0, 9.1)
    assert (round((1 << 14) * l3_5b / 1e9, 2), round((1 << 14) * l3_5c / 1e9, 2), round((1 << 14) * l3_5d / 1e9, 2)) == (1.25, 1.52, 1.80)
    assert ((1 << 14) * 3 * 16, (1 << 14) * 3 * 20, (1 << 14) * 3 * 24) == (768 * 1024, 960 * 1024, 1152 * 1024)
    assert (bon_v256_mid * 1150 + bon_v512_mid * 3600 + 30000) == 1426350
    assert (bon_v256_raw * 1150 + bon_v512_raw * 3600 + 30000) == 2704200
    for name, T, L, S, nbits, w_insns, n_fixed, n_chain, ch_insns, sign_c, exp_avg, exp_max, exp_s in [
        ("0x5B", T5b, 36, 169, 128, 14, ver5b_fixed, 5 * 169, 675.2, sign5b_2p, 15.1, 17.1, 4.16),
        ("0x5C", T5c, 44, 219, 160, 18, ver5c_fixed, 5 * 219, 705.0, sign5c_2p, 21.5, 25.4, 5.02),
        ("0x5D", T5d, 52, 270, 192, 22, ver5d_fixed, 5 * 270, 735.0, sign5d_2p, 29.7, 36.6, 5.88),
    ]:
        avg_it, max_it = peel_work_stats(T, L, S, 16, nbits)
        v_avg = (n_fixed * 805 + n_chain * ch_insns + 5 * avg_it * w_insns + 25000) * 1.35 / 1e5
        v_max = (n_fixed * 805 + n_chain * ch_insns + 5 * max_it * w_insns + 25000) * 1.35 / 1e5
        s_sec = sign_c * 720 * 1.35 / 1e8
        assert abs(v_avg - exp_avg) < 0.1 and abs(v_max - exp_max) < 0.1 and abs(s_sec - exp_s) < 0.02
    # BLINCS-128 0x5B on-device 256 KiB cache build, cold uncached sign, & SLH-DSA-B / SHA2 M33 models
    kg5b_m33_s = kg5b * 720 * 1.35 / 1e8
    unc5b_m33_s = unc5b * 720 * 1.35 / 1e8
    sb_ver_m33_ms = (float(ver_sb_mean - 7 * m16f) * 805 + float(7 * m16f) * 675.2 + 25000) * 1.35 / 1e5
    sb_sign_m33_s = float(cac_sb_full) * 720 * 1.35 / 1e8
    s2_ver_m33_ms = (float(ver_s2_mean) * 1150 + 30000) / 1e5
    s2_sign_m33_s = float(cac_s2_full) * 1150 / 1e8
    assert abs(kg5b_m33_s - 94.6) < 0.1 and abs(unc5b_m33_s - 98.7) < 0.1
    assert abs(sb_ver_m33_ms - 23.4) < 0.2 and abs(sb_sign_m33_s - 19.3) < 0.1
    assert abs(s2_ver_m33_ms - 25.5) < 0.1 and abs(s2_sign_m33_s - 22.2) < 0.1
    # pqm4 commit 0dd10ee5 STM32F407 m4f/m4fstack cycle->100 MHz ms & stack KiB conversions (Table 5)
    assert (round(1421623 / 1e5, 1), round(3943121 / 1e5, 1)) == (14.2, 39.4)
    assert (round(3242333 / 1e5, 1), round(12134284 / 1e5, 1)) == (32.4, 121.3)
    assert (round(396949 / 1e5, 1), round(22469685 / 1e5)) == (4.0, 225)
    assert (round(8912 / 1024, 1), round(44816 / 1024, 1), round(2712 / 1024, 1), round(5080 / 1024, 1)) == (8.7, 43.8, 2.6, 5.0)
    assert (round(2976 / 1024, 1), round(41952 / 1024)) == (2.9, 41)

    # Guessing losses e*(k*q_s + 1) for reducing sm-ow-open back to non-adaptive sm-ow
    assert abs(math.log2(math.e * (12 * (1 << 40) + 1)) - 45.03) < 0.01
    assert abs(math.log2(math.e * (14 * (1 << 64) + 1)) - 69.25) < 0.01

    # Check reported Table 7A/7B measured 0x5B, Bonsai, & SLH-DSA-128s/f ranges using unrounded raw TSV pooled medians
    # from devonjonte/bench-sigs@35ff5104 (n=32; n=16 for Bonsai Custody & Apple Bonsai Regular)
    # Also verify SLH-DSA-128f 64 B Sign/Verify, SLH-128s 1 MiB Verify, Bonsai Custody 64 B & 1 MiB Verify,
    # KeyGen, SLH/FAEST 16 MiB Sign, AND parse every cell of Table 7 Panels A & B directly from BLINCS_COMPARISON.tex:
    kg5b_ms = [26.948, 33.688, 116.060, 121.170, 67.420, 76.148, 322.548]
    slh128f_s = [3.7637, 4.7196, 10.6834, 6.6770, 11.8707, 13.8235, 28.4661]
    slh128f_v = [316.000, 396.191, 952.393, 551.517, 713.484, 826.454, 1696.265]
    slh128s_1m = [1720.779, 2175.299, 6315.441, 2817.494, 1814.220, 1965.212, 3858.460]
    slh128s_16m = [128.23, 161.90, 409.61, 220.37, 296.86, 338.69, 698.14]
    faest_16m = [24.42, 30.76, 61.53, 34.14, 13.96, 15.63, 64.90]
    bonc_v = [59.511, 73.194, 187.919, 96.987, 34.812, 40.518, 87.239]
    bonc_1m = [979.17, 1231.33, 3301.04, 1709.30, 536.46, 588.79, 1183.27]
    # Tuples: (b5b_s_ms, bonR_s_ms, bonC_s_ms, slh_s_ms, mldsa_s_us, faest_s_ms,
    #          b5b_v_us, bonR_v_us, slh_v_us, mldsa_v_us, faest_v_us,
    #          b5b_1m_us, bonR_1m_us, mldsa_1m_us, faest_1m_us,
    #          b5b_16m_ms, bonC_16m_ms, bonR_16m_ms, mldsa_16m_ms)
    hosts_bm = [
        (1.2405,  8.4476, 11.4526,  77.126,  37.027, 1.3371, 14.391,  58.555, 118.45, 11.060, 1122.30,  74.37,  977.20, 1360.92, 2558.56,  4.158,  39.773,  7619.3, 21.640),  # 9700X
        (1.5515, 10.6409, 14.4289,  97.551,  46.657, 1.6827, 18.159,  73.420, 150.48, 13.945, 1413.40,  94.27, 1230.48, 1714.44, 3225.50,  5.185,  49.978,  9567.4, 27.257),  # 9255
        (5.3393, 29.4343, 38.7263, 219.052, 115.754, 4.4993, 37.840, 187.776, 372.76, 33.038, 3719.85, 296.74, 3304.97, 3752.45, 7301.29, 18.037, 152.467, 30754.3, 59.630),  # 6330
        (5.4560, 13.3750, 17.1706, 136.695,  64.194, 3.0398, 26.748,  97.149, 207.65, 19.060, 2439.90, 237.53, 1710.59, 1981.53, 4408.37, 15.732,  69.435, 14070.5, 31.452),  # 7443
        (3.2011, 18.4223, 28.4370, 246.354,  29.286, 1.8173, 19.923,  34.737, 246.81,  9.218, 1491.25, 155.30,  536.43,  846.45, 2206.38,  9.820,  60.232,  8549.0, 13.426),  # M6
        (3.6845, 19.8749, 31.0400, 282.497,  32.905, 2.2037, 22.210,  40.128, 280.94, 10.450, 1810.08, 177.33,  588.97,  965.17, 2626.38, 11.776,  66.003,  9289.8, 15.320),  # M4
    ]
    vm = (14.6541, 40.5533, 62.1058, 590.090, 93.104, 7.2383, 56.807, 86.969, 585.99, 28.360, 5599.27, 715.32, 1186.87, 2061.53, 9133.95, 52.182, 130.720, 18405.9, 32.901)  # VM
    all_h = hosts_bm + [vm]
    x86_h = hosts_bm[:4]

    s5b_ml = [h[0] * 1000 / h[4] for h in hosts_bm]
    assert round(min(s5b_ml)) == 33 and round(max(s5b_ml)) == 112 and round(vm[0] * 1000 / vm[4]) == 157
    s5b_fa = [h[0] / h[5] for h in all_h]
    assert round(min(s5b_fa), 2) == 0.92 and round(max(s5b_fa), 2) == 2.02
    bonR_s = [h[1] / h[0] for h in all_h]
    bonC_s = [h[2] / h[0] for h in all_h]
    assert round(min(bonR_s), 1) == 2.5 and round(max(bonR_s), 1) == 6.9
    assert round(min(bonC_s), 1) == 3.1 and round(max(bonC_s), 1) == 9.3
    slh_s = [h[3] / h[0] for h in all_h]
    assert round(min(slh_s)) == 25 and round(max(slh_s)) == 77

    v5b_ml_x86 = [h[6] / h[9] for h in x86_h]
    v5b_ml = [h[6] / h[9] for h in all_h]
    assert round(min(v5b_ml_x86), 2) == 1.15 and round(max(v5b_ml_x86), 2) == 1.40
    assert round(min(v5b_ml), 2) == 1.15 and round(max(v5b_ml), 2) == 2.16
    bonR_v = [h[7] / h[6] for h in all_h]
    assert round(min(bonR_v), 1) == 1.5 and round(max(bonR_v), 1) == 5.0
    slh_v = [h[8] / h[6] for h in all_h]
    assert round(min(slh_v), 1) == 7.8 and round(max(slh_v), 1) == 12.6
    fa_v = [h[10] / h[6] for h in all_h]
    assert round(min(fa_v)) == 75 and round(max(fa_v)) == 99

    m1_ml = [h[13] / h[11] for h in all_h]
    m1_bon = [h[12] / h[11] for h in all_h]
    m1_fa = [h[14] / h[11] for h in all_h]
    assert round(min(m1_ml), 1) == 2.9 and round(max(m1_ml), 1) == 18.3
    assert round(min(m1_bon), 1) == 1.7 and round(max(m1_bon), 1) == 13.1
    assert round(min(m1_fa), 1) == 12.8 and round(max(m1_fa), 1) == 34.4
    m16_ml = [h[18] / h[15] for h in hosts_bm]
    m16_bonC = [h[16] / h[15] for h in all_h]
    m16_bonR = [h[17] / h[15] for h in all_h]
    assert round(min(m16_ml), 2) == 1.30 and round(max(m16_ml), 2) == 5.26
    assert round(vm[15] / vm[18], 2) == 1.59
    assert round(min(m16_bonC), 1) == 2.5 and round(max(m16_bonC), 1) == 9.6
    assert round(min(m16_bonR)) == 353 and round(max(m16_bonR)) == 1845

    f_s = [s / h[0] for s, h in zip(slh128f_s, all_h)]
    f_v = [v / h[6] for v, h in zip(slh128f_v, all_h)]
    s1m = [v / h[11] for v, h in zip(slh128s_1m, all_h)]
    bc_diff_64 = [abs(c / h[7] - 1.0) * 100.0 for c, h in zip(bonc_v, all_h)]
    bc_diff_1m = [abs(c / h[12] - 1.0) * 100.0 for c, h in zip(bonc_1m, all_h)]
    assert (round(min(f_s), 2), round(max(f_s), 2)) == (1.22, 3.75)
    assert (round(min(f_v), 1), round(max(f_v), 1)) == (20.6, 37.2)
    assert (round(min(s1m), 1), round(max(s1m), 1)) == (5.4, 23.1)
    assert max(bc_diff_64 + bc_diff_1m) < 1.7 and round(max(bc_diff_64), 2) == 1.63 and max(bc_diff_1m) < 0.35

    # Parse every numeric cell of Table 7 Panels A & B from BLINCS_COMPARISON.tex and verify against exact medians
    import os, re
    tex_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "BLINCS_COMPARISON.tex")
    tex_src = open(tex_path, encoding="utf-8").read()
    m_tab = re.search(r"\\label\{tab:bench7\}(.*?)\\end\{table\}", tex_src, re.S)
    assert m_tab is not None, "Table 7 not found in BLINCS_COMPARISON.tex"
    tab7 = m_tab.group(1)
    def parse_val_us(tok: str) -> tuple[float, float]:
        t = re.sub(r"\\textbf\{([^}]*)\}", r"\1", tok).replace(r"\,", " ").strip()
        m = re.fullmatch(r"([0-9]+(?:\.[0-9]+)?)\s*(\\textmu s|ms|s)", t)
        assert m, f"Cannot parse cell token: {tok!r}"
        num_s, unit = m.group(1), m.group(2)
        dec = len(num_s.split(".")[1]) if "." in num_s else 0
        mult = {r"\textmu s": 1.0, "ms": 1e3, "s": 1e6}[unit]
        tol = 0.51 * (10.0 ** (-dec)) * mult
        return float(num_s) * mult, tol
    host_labels = ["Ryzen 9700X", "EPYC 9255", "Xeon 6330", "EPYC 7443", "Apple M6", "Apple M4", "AmpereOne"]
    panA_rows, panB_rows = [], []
    in_panel = None
    for line in tab7.splitlines():
        if "Panel A:" in line: in_panel = "A"
        elif "Panel B:" in line: in_panel = "B"
        elif "Panel C:" in line: in_panel = "C"
        if in_panel in ("A", "B") and any(hl in line for hl in host_labels) and "&" in line:
            cols = [c.strip() for c in line.split(r"\\")[0].split("&")]
            (panA_rows if in_panel == "A" else panB_rows).append(cols)
    assert len(panA_rows) == 7 and len(panB_rows) == 7, f"Got {len(panA_rows)}/{len(panB_rows)} rows"
    for idx, (rowA, rowB, h) in enumerate(zip(panA_rows, panB_rows, all_h)):
        assert host_labels[idx] in rowA[0] and host_labels[idx] in rowB[0]
        # Panel A: KG, B-5B S64, Bon R/C S64, SLH-s S64, ML-DSA S64, FAEST S64, B-5B V64, Bon R V64, SLH-s V64, ML-DSA V64, FAEST V64
        bon_rc = rowA[3].split("/")
        assert len(bon_rc) == 2
        expA = [
            (rowA[1], kg5b_ms[idx] * 1e3), (rowA[2], h[0] * 1e3),
            (bon_rc[0] + r"\,ms", h[1] * 1e3), (bon_rc[1], h[2] * 1e3),
            (rowA[4], h[3] * 1e3), (rowA[5], h[4]), (rowA[6], h[5] * 1e3),
            (rowA[7], h[6]), (rowA[8], h[7]), (rowA[9], h[8]), (rowA[10], h[9]), (rowA[11], h[10]),
        ]
        for tok, exp_us in expA:
            got_us, tol = parse_val_us(tok)
            assert abs(got_us - exp_us) <= tol, f"Panel A host {idx} {tok}: {got_us} vs {exp_us} (tol {tol})"
        # Panel B: B-5B 1M, Bon R 1M, SLH-s 1M, ML-DSA 1M, FAEST 1M, B-5B 16M, Bon C/R 16M, SLH-s 16M, ML-DSA 16M, FAEST 16M
        bon_cr16 = rowB[7].split("/")
        assert len(bon_cr16) == 2
        expB = [
            (rowB[1], h[11]), (rowB[2], h[12]), (rowB[3], slh128s_1m[idx]), (rowB[4], h[13]), (rowB[5], h[14]),
            (rowB[6], h[15] * 1e3), (bon_cr16[0], h[16] * 1e3), (bon_cr16[1], h[17] * 1e3),
            (rowB[8], slh128s_16m[idx] * 1e3), (rowB[9], h[18] * 1e3), (rowB[10], faest_16m[idx] * 1e3),
        ]
        for tok, exp_us in expB:
            got_us, tol = parse_val_us(tok)
            assert abs(got_us - exp_us) <= tol, f"Panel B host {idx} {tok}: {got_us} vs {exp_us} (tol {tol})"
    print("Verified all 161 numeric cells of Table 7 Panels A & B directly against BLINCS_COMPARISON.tex.")

    print("ALL ASSERTIONS IN check_comparison_counts.py EXECUTED (NO -O) AND PASSED.")


if __name__ == "__main__":
    main()
