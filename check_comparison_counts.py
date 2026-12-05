#!/usr/bin/env python3
"""Verification & modeling script for BLINCS_COMPARISON.tex and BLINCS144_VS_BONSAI_SECURITY.md (run with `python3 -B`, NOT `-O`).

Explicitly separates five categories of verified quantities (note: external benchmark
TSVs, Ledger timings, and zk.golf records are transcribed constants, not ingested raw):
  1. EXACT IDENTITIES: wire/key/cache sizes (BLINCS 0x58/0x59/0x5A, SLH-DSA-128s/f,
     Bonsai, HSS/LMS), itemized per-domain serialized byte lengths for 0x58/0x59/0x5A,
     64 B compression/permutation counts, pooled-R1CS worst-case hash calls, Q-table
     126/158/190-bit prefix-sum widths, Layer-3 SRCC arithmetic, Regular 512-pass tail,
     and Appendix A virtual-tree target counts.
  2. ZKGOLF F2-R1CS HASH-CORE MODEL: Lean-4-verified pure R1CS-over-GF(2)
     per-compression counts from https://zk.golf/ (BLAKE3=10,298; SHA-256=22,187),
     derived Keccak-f[1600] chi-gate count (38,400), and modeled SHA-512 count
     (56,817 via 1-bit carry+Ch/Maj AND-gate ratio) multiplied by verification calls.
  3. EXACT-RATIONAL CERTIFICATES: single-key & multi-user Abel FORS occupancy floors
     (BLINCS 0x58/0x59/0x5A, Bonsai Custody & Regular at cap & overrun) plus complete
     BLINCS-144 (0x59) and BLINCS-160 (0x5A) Theorem 2 classical & Theorem 5 QROM bounds.
  4. NUMERICAL APPROXIMATIONS & MONTE CARLO ESTIMATES: adaptive-cap Poisson average-slot
     FORS trial floors and exact-image 5,000-pair Monte Carlo post-reuse WOTS security
     for BLINCS 0x58/0x59/0x5A, Bonsai WOTS+C (w=8, L=53, Sigma=232), WOTS+, and WOTS+CS
     (HC image counter validated against brute-force on small truncated instances).
  5. BENCHMARK & MCU MODELS: Cortex-M33 instruction/cycle models, Bonsai serial
     SHA-2 verify model, and Table 7A/7B measured 0x58/0x59 ratio checks.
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
    print("1. EXACT IDENTITIES: BLINCS (0x58), BLINCS-144 (0x59), BLINCS-160 (0x5A) + Q-TABLE WIDTHS")
    print("=" * 78)
    T58 = build_hc_table(36, 16, 169)
    T59 = build_hc_table(44, 16, 219)
    T5a = build_hc_table(52, 16, 270)
    Q58 = build_q_table(T58, 36, 169)
    Q59 = build_q_table(T59, 44, 219)
    Q5a = build_q_table(T5a, 52, 270)
    assert T58[36][169] >= (1 << 128) and T58[36][168] < (1 << 128)
    assert T59[44][219] >= (1 << 160) and T59[44][218] < (1 << 160)
    assert T5a[52][270] >= (1 << 192) and T5a[52][269] < (1 << 192)
    # Exact bit widths of Q[0..L-2][*] prefix-sum lookup tables & lookup/ROM counts
    q58_bits = max(max(row) for row in Q58).bit_length()
    q59_bits = max(max(row) for row in Q59).bit_length()
    q5a_bits = max(max(row) for row in Q5a).bit_length()
    assert q58_bits <= 126 and q59_bits <= 158 and q5a_bits <= 190, f"Q widths: {q58_bits}, {q59_bits}, {q5a_bits}"
    # 5 layers * (2 * L - 3) Q-table lookups (345 / 425 / 505); 1-row ROM sizes (S+1)*n B
    assert (5 * (2 * 36 - 3), 5 * (2 * 44 - 3), 5 * (2 * 52 - 3)) == (345, 425, 505)
    assert ((169 + 1) * 16, (219 + 1) * 20, (270 + 1) * 24) == (2720, 4400, 6504)
    assert round(2720 / 1024, 2) == 2.66 and round(4400 / 1024, 2) == 4.30 and round(6504 / 1024, 2) == 6.35

    # Wire & VK sizes across Table 1 hash-based schemes
    vk58, sig58 = 32, 32 + 16 + 15 * 16 * 13 + 5 * 36 * 16 + 42 * 16
    vk59, sig59 = 40, 32 + 20 + 17 * 20 * 13 + 5 * 44 * 20 + 42 * 20
    vk5a, sig5a = 48, 32 + 24 + 19 * 24 * 13 + 5 * 52 * 24 + 42 * 24
    vk_slh, sig_slh_s = 32, 16 * (1 + 14 * 13 + 7 * 35 + 63)
    sig_slh_f = 16 * (1 + 33 * 7 + 22 * 35 + 66)
    vk_bon, sig_bon = 40, 20 + 18 * 220 + 3 * 1064 + 32 * 20
    vk_hss, sig_hss_32 = 60, 4 + 2 * (4 + 4 + 32 + 34 * 32 + 4 + 20 * 32) + 56
    sig_hss_24 = 4 + 2 * (4 + 4 + 24 + 26 * 24 + 4 + 20 * 24) + 48
    assert (vk58, sig58, vk58 + sig58) == (32, 6720, 6752)
    assert (vk59, sig59, vk59 + sig59) == (40, 9712, 9752)
    assert (vk5a, sig5a, vk5a + sig5a) == (48, 13232, 13280)
    assert (vk_slh, sig_slh_s, sig_slh_f) == (32, 7856, 17088)
    assert (vk_bon, sig_bon, vk_bon + sig_bon) == (40, 7812, 7852)
    assert (vk_hss, sig_hss_32, vk_hss + sig_hss_32, sig_hss_24) == (60, 3604, 3664, 2332)
    assert ((1 << 14) - 1) * 16 == 262128 and ((1 << 14) - 1) * 20 == 327660 and ((1 << 14) - 1) * 24 == 393192

    # Field-by-field serialized input lengths for 0x58 / 0x59 / 0x5A -> exact BLAKE3 compressions:
    # 0x58 (n=16 B): 01/02=12+4=16 B; 03=2+30+32+32+32=128 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+2(0^2)+8(le64(J))+16+32=60 B; 06/07=12+4+16=32 B; 08/09/0A=12+4+16+16=48 B.
    # 0x59 (n=20 B): 01/02=12+4=16 B; 03=2+22+40+32+32=128 B; 0B=2+14+20=36 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+2(0^2)+8(le64(J))+20+32=64 B; 06/07=12+4+20=36 B; 08/09/0A=12+4+20+20=56 B.
    # 0x5A (n=24 B): 01/02=12+4=16 B; 03=2+14+48+32+32=128 B; 0B=2+14+24=40 B; 04=2+30+32+32=96 B;
    #   05 H_SUBSET=2+6(le48(J))+24+32=64 B (J <= 2^42-1 < 2^48); 06/07=12+4+24=40 B; 08/09/0A=12+4+24+24=64 B.
    assert ((1 << 42) - 1) < (1 << 48)
    assert (2 + 30 + 32 + 32 + 32, 2 + 2 + 8 + 16 + 32, 12 + 4 + 16, 12 + 4 + 16 + 16) == (128, 60, 32, 48)
    assert (2 + 22 + 40 + 32 + 32, 2 + 14 + 20, 2 + 2 + 8 + 20 + 32, 12 + 4 + 20, 12 + 4 + 20 + 20) == (128, 36, 64, 36, 56)
    assert (12 + 4, 2 + 14 + 48 + 32 + 32, 2 + 14 + 24, 2 + 30 + 32 + 32) == (16, 128, 40, 96)
    assert (2 + 6 + 24 + 32, 12 + 4 + 24, 12 + 4 + 24 + 24) == (64, 40, 64)
    assert all(b3_comps(n) == 1 for n in (16, 32, 36, 40, 48, 56, 60, 64))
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

    pre5a_sign = b3_comps(40) + b3_comps(128) + c_m64 + b3_comps(96) + c_m64 + b3_comps(16) + b3_comps(64)  # 9 (+KDF_VK)
    pre5a_ver = b3_comps(40) + b3_comps(96) + c_m64 + b3_comps(64)  # 5 (KDF_VK=1 + KDF_MSG=2 + H_MSG=1 + H_SUBSET=1)
    assert (pre5a_sign, pre5a_ver) == (9, 5)
    wots5a_leaf = 26 + 52 * 15 + 51
    kg5a = (1 << 14) * wots5a_leaf + ((1 << 14) - 1)
    fors5a = 19 * (2048 + 4096 + 4095) + 19  # 194,560 (19 trees + 19 H_COMMIT_NODE folds)
    low5a = 4 * (128 * wots5a_leaf + 127)
    l4_act5a = 26 + 52 * 15 - 270
    ver5a_fixed = pre5a_ver + 19 + 228 + 19 + 5 * 51 + 42
    ver5a = ver5a_fixed + 5 * 270
    sign5a_2p = pre5a_sign + fors5a + low5a + l4_act5a + wots5a_leaf
    sign5a_3p = sign5a_2p + ver5a
    unc5a = pre5a_sign + fors5a + low5a + kg5a
    assert (wots5a_leaf, fors5a, kg5a, ver5a, sign5a_2p, sign5a_3p, unc5a) == (
        857, 194560, 14057471, 1918, 635254, 637172, 14691332
    )
    assert round((sign5a_2p / sign59_2p - 1) * 100, 1) == 16.1 and round((ver5a / ver59 - 1) * 100, 1) == 20.3
    assert round((ver5a + 17407 - 1) / (ver59 + 17407 - 1) * 100 - 100, 1) == 1.7
    print(f"BLINCS 0x58:     Sig={sig58} KG={kg58:,} Sign2p={sign58_2p:,} Ver={ver58} Q_bits={q58_bits}")
    print(f"BLINCS-144 0x59: Sig={sig59} KG={kg59:,} Sign2p={sign59_2p:,} Ver={ver59} Q_bits={q59_bits}")
    print(f"BLINCS-160 0x5A: Sig={sig5a} KG={kg5a:,} Sign2p={sign5a_2p:,} Ver={ver5a} Q_bits={q5a_bits}")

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
    c5a = ver5a * r1cs_b3
    c_bon_mid = bon_v256_mid * r1cs_s256 + bon_v512_mid * r1cs_s512
    c_bon_raw = bon_v256_raw * r1cs_s256 + bon_v512_raw * r1cs_s512
    c_sb = ver_sb_pool * r1cs_b3
    c_sb_mean = float(ver_sb_mean) * r1cs_b3
    c_s2 = ver_s2_pool * r1cs_s256
    c_sk = ver_k_pool * r1cs_keccak
    c_hss = hss_ver_pool * r1cs_s256
    assert round(c58 / 1e6, 1) == 13.1 and round(c59 / 1e6, 1) == 16.4 and round(c5a / 1e6, 1) == 19.8
    assert round(c_bon_mid / 1e6, 1) == 23.8 and round(c_bon_raw / 1e6, 1) == 45.7
    assert round(c_sb / 1e6, 1) == 42.5 and round(c_sb_mean / 1e6, 1) == 25.0
    assert round(c_s2 / 1e6, 1) == 86.4 and round(c_sk / 1e6, 1) == 148.0 and round(c_hss / 1e6, 1) == 376.1
    assert (round(c59 / c58, 2), round(c5a / c58, 2), round(c_bon_mid / c58, 2), round(c_sb / c58, 2),
            round(c_bon_raw / c58, 2), round(c_s2 / c58, 2), round(c_sk / c58, 2),
            round(c_hss / c58, 2)) == (1.25, 1.50, 1.81, 3.23, 3.48, 6.57, 11.26, 28.62)
    assert round(c_bon_mid / c59, 2) == 1.45 and round(c_sb / c59, 2) == 2.58 and round(c_s2 / c59, 2) == 5.26
    assert round(c_bon_mid / c5a, 2) == 1.21 and round(c_sb / c5a, 2) == 2.15 and round(c_s2 / c5a, 2) == 4.37
    assert round(float(ver_sb_mean) / ver5a, 2) == 1.26 and round(float(cac_sb_full) / sign5a_2p, 2) == 3.13
    assert round(kg5a / kg_sb, 1) == 48.0 and round(unc5a / unc_sb, 2) == 6.45 and round(unc5a / sign5a_2p, 1) == 23.1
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
    print(f"Hash-core F2-R1CS (M): 0x58={c58/1e6:.1f}, 0x59={c59/1e6:.1f} ({c59/c58:.2f}x), 0x5A={c5a/1e6:.1f} ({c5a/c58:.2f}x), Bonsai-mid={c_bon_mid/1e6:.1f} ({c_bon_mid/c58:.2f}x), Bonsai-raw={c_bon_raw/1e6:.1f} ({c_bon_raw/c58:.2f}x), SLH-B={c_sb/1e6:.1f} ({c_sb/c58:.2f}x), SLH-SHA2={c_s2/1e6:.1f} ({c_s2/c58:.2f}x), SLH-SHAKE={c_sk/1e6:.1f} ({c_sk/c58:.2f}x), HSS={c_hss/1e6:.1f} ({c_hss/c58:.2f}x)")

    print("\n" + "=" * 78)
    print("3. PROOF TARGET COUNTS, ABEL FLOORS, POISSON AVG-SLOT & APPENDIX B CONTROLS")
    print("=" * 78)
    for label, h, heights, a, k, w, L, exp in [
        ("BLINCS 0x58", 42, [7, 7, 7, 7, 14], 12, 15, 16, 36, (42.01, 57.91, 47.18, 51.09)),
        ("BLINCS 0x59", 42, [7, 7, 7, 7, 14], 12, 17, 16, 44, (42.01, 58.09, 47.47, 51.38)),
        ("BLINCS 0x5A", 42, [7, 7, 7, 7, 14], 12, 19, 16, 52, (42.01, 58.25, 47.71, 51.62)),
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
            exact_abel_fors_bound(42, 4096, 19, 40),
            exact_abel_fors_bound(66, 4096, 16, 64),
            exact_abel_fors_bound(35, 2048, 16, 32)) == ("130.04", "147.36", "164.68", "130.93", "130.58")
    # BLINCS overrun Abel floors at 2^41, 2^42, 2^44 signatures
    assert (exact_abel_fors_bound(42, 4096, 15, 41),
            exact_abel_fors_bound(42, 4096, 15, 42),
            exact_abel_fors_bound(42, 4096, 15, 44)) == ("125.93", "120.91", "107.71")
    assert (exact_abel_fors_bound(42, 4096, 17, 41),
            exact_abel_fors_bound(42, 4096, 17, 42),
            exact_abel_fors_bound(42, 4096, 17, 44)) == ("142.69", "137.00", "122.07")
    assert (exact_abel_fors_bound(42, 4096, 19, 41),
            exact_abel_fors_bound(42, 4096, 19, 42),
            exact_abel_fors_bound(42, 4096, 19, 44)) == ("159.44", "153.07", "136.42")
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 15, 12) - 160.97) < 0.02
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 17, 12) - 180.20) < 0.02
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 40, 19, 12) - 199.17) < 0.02

    # Complete BLINCS-144 (0x59) and Bonsai §2 Abel + Poisson + QROM checks (all MD §2/§3 cells)
    B1_59, b1_59_str = exact_abel_fors_frac(42, 4096, 17, 40, U=1)
    BU40_59, bu40_59_str = exact_abel_fors_frac(42, 4096, 17, 40, U=1 << 40)
    assert b1_59_str == "147.36" and bu40_59_str == "134.69"
    assert exact_abel_fors_bound(32, 1024, 18, 28, U=1) == "134.68"   # Bonsai Custody 2^28
    assert exact_abel_fors_bound(32, 1024, 18, 32, U=1) == "113.48"   # Bonsai Custody 2^32
    assert exact_abel_fors_bound(32, 1024, 18, 40, U=1) == "9.36"     # Bonsai Custody 2^40
    assert exact_abel_fors_bound(23, 1024, 18, 21, U=1) == "131.80"   # Bonsai Regular 2^21 live-slot (+9 -> 140.80 uncond)
    assert exact_abel_fors_bound(23, 1024, 18, 28, U=1) == "60.56"    # Bonsai Regular 2^28 live-slot (+9 -> 69.56 uncond)
    assert abs(fors_avg_slot_poisson(42, 42, 1 << 44, 17, 12) - 150.77) < 0.05  # BLINCS-144 2^44
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 32, 18, 10) - 140.78) < 0.05  # Bonsai Custody 2^32
    assert abs(fors_avg_slot_poisson(32, 32, 1 << 40, 18, 10) - 38.54) < 0.05   # Bonsai Custody 2^40 (lam=256)
    # BLINCS-144 (0x59) exact-rational whole-scheme classical Theorem 2 & QROM Theorem 5 ledger checks
    # (AI-QROM Appendix D row 2^-35.86 is checked in check_blincs144_qrom_ledger.py)
    N160, D256, C160, W160 = 1 << 160, 1 << 256, 1590, 237
    for cm_cap in (1, b3_comps(1 << 20)):
        qc, qs = 1 << 144, 1 << 40
        q0 = qc + 3 + cm_cap
        R1 = 2 + qs * (2 * cm_cap + 3)
        Rpriv = 2 + qs * (1 + cm_cap)
        tot_cl_59 = (
            Fraction(3 * qc + C160 + W160, N160)
            + Fraction(qc + 1, 1) * B1_59
            + Fraction(R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm_cap + 2)
                       + q0 * Rpriv + qs * (cm_cap + 3) * qc + q0 * (qs * (cm_cap + 2) + 2), D256)
        )
        assert fmt_x100(exact_floor_neg_log2_x100(tot_cl_59)) == "3.36"
    for U_q, s_q, Q_q, cm_q, B_q, exp_q in [
        (1, 1 << 40, 1 << 64, 1, B1_59, "17.36"),
        (1, 1 << 40, 1 << 70, 1, B1_59, "5.36"),
        (1 << 40, 1 << 80, 1 << 60, 1, BU40_59, "12.67"),
    ]:
        qq, qq0 = Q_q + 1594 + cm_q, Q_q + 3 + cm_q
        Rp = 2 * U_q + s_q * (1 + cm_q)
        Rr = 3 * U_q + s_q * (2 * cm_q + 3)
        a_q = Fraction(comb(U_q, 2), N160)
        b_q = Fraction(comb(Rr, 2) + U_q * Rr + s_q * s_q * (cm_q + 2), D256)
        L_q = (Fraction(4 * qq * qq, N160) + (2 * qq + sqrt_up(Fraction(C160))) ** 2 / N160
               + 4 * qq * qq * B_q + Fraction(4 * qq0 * qq0 * (s_q * (cm_q + 2) + 2 * U_q), D256))
        e0_q = 2 * s_q * (6 + 2 * cm_q) * sqrt_up(Fraction(Q_q, D256)) + 2 * qq0 * sqrt_up(Fraction(Rp, D256))
        tot_q = min(Fraction(1), a_q + (sqrt_up(min(Fraction(1), L_q + b_q)) + e0_q) ** 2)
        assert fmt_x100(exact_floor_neg_log2_x100(tot_q)) == exp_q
    # Leading 0x59 single-user QROM term 4*Q^2*B1_59 = 1 => Q = 1/(2*sqrt(B1_59)) ~ 2^72.68
    q_vac_log2 = -1.0 - 0.5 * math.log2(float(B1_59))
    assert abs(q_vac_log2 - 72.68) < 0.05
    # Bonsai Regular geometric tail: Pr[>2350 trials] = (511/512)^2350 ~ 1.01%
    assert abs(((511 / 512) ** 2350) - 0.0101) < 0.0005

    # Complete BLINCS-160 (0x5A) exact-rational whole-scheme classical & QROM ledger checks
    B1_5a, b1_str = exact_abel_fors_frac(42, 4096, 19, 40, U=1)
    BU40_5a, bu40_str = exact_abel_fors_frac(42, 4096, 19, 40, U=1 << 40)
    assert b1_str == "164.68" and bu40_str == "150.52"
    N192, C192, W192 = 1 << 192, 1913, 279
    for cm_cap in (1, b3_comps(1 << 20), b3_comps(1 << 30)):
        qc, qs = 1 << 160, 1 << 40
        q0 = qc + 3 + cm_cap
        R1 = 2 + qs * (2 * cm_cap + 3)
        Rpriv = 2 + qs * (1 + cm_cap)
        tot_cl = (
            Fraction(3 * qc + C192 + W192, N192)
            + Fraction(qc + 1, 1) * B1_5a
            + Fraction(R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm_cap + 2)
                       + q0 * Rpriv + qs * (cm_cap + 3) * qc + q0 * (qs * (cm_cap + 2) + 2), D256)
        )
        assert fmt_x100(exact_floor_neg_log2_x100(tot_cl)) == "4.68"
    for U_q, s_q, Q_q, cm_q, B_q, exp_q in [
        (1, 1 << 40, 1 << 64, b3_comps(1 << 20), B1_5a, "34.68"),
        (1, 1 << 40, 1 << 80, b3_comps(1 << 20), B1_5a, "2.68"),
        (1 << 40, 1 << 80, 1 << 64, 1, BU40_5a, "19.76"),
    ]:
        qq, qq0 = Q_q + 1917 + cm_q, Q_q + 3 + cm_q
        Rp = 2 * U_q + s_q * (1 + cm_q)
        Rr = 3 * U_q + s_q * (2 * cm_q + 3)
        a_q = Fraction(comb(U_q, 2), N192)
        b_q = Fraction(comb(Rr, 2) + U_q * Rr + s_q * s_q * (cm_q + 2), D256)
        L_q = (Fraction(4 * qq * qq, N192) + (2 * qq + sqrt_up(Fraction(C192))) ** 2 / N192
               + 4 * qq * qq * B_q + Fraction(4 * qq0 * qq0 * (s_q * (cm_q + 2) + 2 * U_q), D256))
        e0_q = 2 * s_q * (6 + 2 * cm_q) * sqrt_up(Fraction(Q_q, D256)) + 2 * qq0 * sqrt_up(Fraction(Rp, D256))
        tot_q = min(Fraction(1), a_q + (sqrt_up(min(Fraction(1), L_q + b_q)) + e0_q) ** 2)
        assert fmt_x100(exact_floor_neg_log2_x100(tot_q)) == exp_q
    assert abs(fors_avg_slot_poisson(66, 66, 1 << 64, 16, 12) - 170.62) < 0.02
    assert abs(fors_avg_slot_poisson(35, 35, 1 << 32, 16, 11) - 159.38) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 21, 18, 10) - 162.76) < 0.02
    assert abs(fors_avg_slot_poisson(23, 32, 1 << 28, 18, 10) - 94.26) < 0.05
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
        (13058, "HC16 0x58 (L=36)", T58, 36, 169, 128, (35.8, 35.7, 35.9)),
        (13059, "HC16 0x59 (L=44)", T59, 44, 219, 160, (42.8, 42.5, 43.1)),
        (13060, "HC16 0x5A (L=52)", T5a, 52, 270, 192, (50.7, 50.4, 51.1)),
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
    print("5. CORTEX-M33, SRCC & 7-HOST MEASURED 0x58/0x59 BENCHMARK CHECKS")
    print("=" * 78)
    l3_58, l3_59, l3_5a = 128 * wots58_leaf + 127, 128 * wots59_leaf + 127, 128 * wots5a_leaf + 127
    assert (l3_58, l3_59, l3_5a, 64 * wots58_leaf + 63, 64 * wots59_leaf + 63, 64 * wots5a_leaf + 63) == (
        76031, 92927, 109823, 38015, 46463, 54911
    )
    assert round(l3_58 / sign58_2p * 100, 1) == 16.6 and round(l3_59 / sign59_2p * 100, 1) == 17.0 and round(l3_5a / sign5a_2p * 100, 1) == 17.3
    assert round((64 * wots59_leaf + 63) / sign59_2p * 100, 1) == 8.5
    assert round((1 << 14) * l3_59 / 1e9, 2) == 1.52
    assert ((1 << 14) * 3 * 16, (1 << 14) * 3 * 20, (1 << 14) * 3 * 24) == (768 * 1024, 960 * 1024, 1152 * 1024)
    assert (bon_v256_mid * 1150 + bon_v512_mid * 3600 + 30000) == 1426350
    assert (bon_v256_raw * 1150 + bon_v512_raw * 3600 + 30000) == 2704200
    for name, T, L, S, nbits, w_insns, n_fixed, n_chain, ch_insns, sign_c, exp_avg, exp_max, exp_s in [
        ("0x58", T58, 36, 169, 128, 14, ver58_fixed, 5 * 169, 675.2, sign58_2p, 15.6, 17.5, 4.46),
        ("0x59", T59, 44, 219, 160, 18, ver59_fixed, 5 * 219, 705.0, sign59_2p, 22.0, 25.9, 5.32),
        ("0x5A", T5a, 52, 270, 192, 22, ver5a_fixed, 5 * 270, 735.0, sign5a_2p, 30.2, 37.0, 6.17),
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
