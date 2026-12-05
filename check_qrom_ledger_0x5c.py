#!/usr/bin/env python3
"""Exact-rational security ledger verifier for BLINCS-144 (PID = 0x5C):
BLINCS-BLAKE3-q40-160-hc16-f14-7-7-7-7-14 (8,912 B signatures).

Run WITHOUT -O: `python3 -B check_qrom_ledger_0x5c.py`
Zero floating-point rounding enters any certified bound: every bound is proved
via exact Python `Fraction` arithmetic and integer inequalities.

Certifies:
  1. §4.1 Exact-rational averaged-ITSR FORS occupancy floors for 14 x 2^12:
     - Single-user exact Binomial(2^40, 2^-42) with independent uniform tree leaves
     - Multi-user U in {2^10, 2^20, 2^30, 2^40} via exact cumulative Poissonization
     - Inflated-alpha stochastic-domination rows & overuse n in {2^41, 2^42, 2^44}
  2. §4.3 Theorem 2 direct classical ideal-f_B3 ledger (C_144 = 1,547, W_144 = 234).
  3. §5.3 Theorem 5 & Appendix C Theorem C.1 adaptive multi-user QROM bounds
     (sharp & 3-term summary with constants 10, 5, 2, 64, 110).
  4. Appendix D Theorem D.3 adaptive AI-QROM bounds with S_adv-bit classical advice.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

N = 1 << 160
D = 1 << 256
M_BINS = 1 << 42
K_FORS = 14
T_LEAVES = 4096
C144 = 1547  # 14 + 168 + 13 + 215 + 42 + 5*219
W144 = 234   # 14 + 5*44


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def exact_floor_neg_log2_x100(x: F) -> int:
    check(x > 0, "x must be positive")
    if x >= 1:
        return 0
    num, den = x.numerator, x.denominator
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while num * (1 << k) > den:
        k -= 1
    rn, rd = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rn ** 100) >= (rd ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    res = 100 * k + lo
    check((den ** 100) >= (num ** 100) * (1 << res), "floor lower check failed")
    check((den ** 100) < (num ** 100) * (1 << (res + 1)), "floor upper check failed")
    return res


def fmt_x100(e: int) -> str:
    return f"{e // 100}.{e % 100:02d}"


def sqrt_up(x: F, prec: int = 512) -> F:
    check(x >= 0, "sqrt_up domain")
    if x == 0:
        return F(0)
    scale = 1 << prec
    num = x.numerator * scale * scale
    den = x.denominator
    k = isqrt((num + den - 1) // den)
    while k * k * den < num:
        k += 1
    out = F(k, scale)
    check(out * out >= x, "sqrt_up failed")
    return out


def round_up_sig(v: F, bits: int = 160) -> F:
    if v == 0:
        return F(0)
    check(v > 0, "round_up_sig positive")
    num, den = v.numerator, v.denominator
    k = num.bit_length() - den.bit_length()
    shift = bits - k
    if shift >= 0:
        q = ((num << shift) + den - 1) // den
        out_v = F(q, 1 << shift)
    else:
        den_s = den << (-shift)
        q = (num + den_s - 1) // den_s
        out_v = F(q << (-shift))
    check(out_v >= v, "round_up_sig")
    return out_v


def exp_neg_ub(x: F) -> F:
    check(x >= 0, "x >= 0")
    if x == 0:
        return F(1)
    scale = 1 << 40
    x_lb = F((x.numerator * scale) // x.denominator, scale)
    if x_lb == 0:
        return F(1)
    if x_lb <= F(4):
        s = F(0)
        term = F(1)
        for j in range(21):
            s += term
            term = -term * x_lb / (j + 1)
        check(s > 0, "taylor positive")
        return round_up_sig(s, 128)
    q_int = int(x_lb)
    rem = x_lb - q_int
    e_lb = sum(F(1, factorial(j)) for j in range(21))
    e_inv_dyad = round_up_sig(F(1) / e_lb, 128)
    res = F(1)
    b = e_inv_dyad
    e = q_int
    while e > 0:
        if e & 1:
            res = round_up_sig(res * b, 128)
        e >>= 1
        if e > 0:
            b = round_up_sig(b * b, 128)
    if rem > 0:
        res = round_up_sig(res * (F(1) - rem + (rem * rem) / 2), 128)
    return res


def p_max_frac(r: int) -> F:
    rc = min(r, T_LEAVES)
    return F(rc ** K_FORS, T_LEAVES ** K_FORS)


def p_indep_frac(r: int) -> F:
    return (F(1) - F(T_LEAVES - 1, T_LEAVES) ** r) ** K_FORS


def avg_itsr_u1_exact(n_val: int, alpha: F, c: int = 55, indep_trees: bool = True) -> F:
    c_eff = min(n_val, c)
    if indep_trees:
        total = F(0)
        bt = F(1)
        for r in range(1, c_eff + 1):
            bt = bt * (n_val - r + 1) * alpha / r
            e_ub = exp_neg_ub(alpha * (n_val - r))
            total = round_up_sig(total + bt * e_ub * round_up_sig(p_indep_frac(r), 256), 256)
        if c_eff < n_val:
            bt_next = bt * (n_val - c_eff) * alpha / (c_eff + 1)
            total = round_up_sig(total + bt_next, 256)
        return total
    else:
        total = F(0)
        bt = F(1)
        prev_p = F(0)
        for r in range(1, c_eff + 1):
            bt = bt * (n_val - r + 1) * alpha / r
            cur_p = p_max_frac(r)
            dp = cur_p - prev_p
            prev_p = cur_p
            total = round_up_sig(total + dp * min(F(1), bt), 256)
        if c_eff < n_val:
            bt_next = bt * (n_val - c_eff) * alpha / (c_eff + 1)
            total = round_up_sig(total + (F(1) - prev_p) * min(F(1), bt_next), 256)
        return total


@lru_cache(maxsize=None)
def avg_itsr_multi_user(U: int, n_exp: int = 40, c_cut: int = 55) -> F:
    n_val = 1 << n_exp
    if U == 1:
        return avg_itsr_u1_exact(n_val, F(1, M_BINS), c=c_cut, indep_trees=True)

    delta = 1 << 25
    n_p = n_val + delta
    lam_p = F(n_p, M_BINS)
    pois_err = exp_neg_ub(F(delta * delta, 2 * n_p))
    e_neg_lam_ub = exp_neg_ub(lam_p)

    tot = U * pois_err
    for r in range(1, c_cut + 1):
        s_tail = F(0)
        term = (lam_p ** r) / factorial(r)
        for j in range(r, r + 16):
            s_tail += term
            term = term * lam_p / (j + 1)
        rem = term / (F(1) - lam_p / (r + 17))
        q_ge_ub = round_up_sig(e_neg_lam_ub * (s_tail + rem), 256)
        nu = M_BINS * q_ge_ub
        dp = p_max_frac(r) - p_max_frac(r - 1)

        if nu >= F(1):
            lo = int(nu) + 1
            u_bits = U.bit_length()
            hi = lo + 400 + 25 * isqrt(int(nu) * (u_bits + 180) + 1)
            a, b = lo, hi
            target = nu * F(1, 10 ** 9)
            while a < b:
                mid = (a + b) // 2
                diff = F(mid) - nu
                X = (diff * diff) / (F(mid) + nu)
                tail_ub = U * (nu / diff) * exp_neg_ub(X)
                if tail_ub <= target:
                    b = mid
                else:
                    a = mid + 1
            m0 = a
            diff = F(m0) - nu
            X = (diff * diff) / (F(m0) + nu)
            e_max = F(m0) + U * (nu / diff) * exp_neg_ub(X)
        else:
            e_max = F(0)
            t_m = nu
            for m in range(1, 70):
                e_max += min(F(1), U * t_m)
                t_m = t_m * nu / (m + 1)
            e_max += U * t_m / (F(1) - nu / 71)
        tot = round_up_sig(tot + (dp / M_BINS) * round_up_sig(e_max, 256), 256)

    q_tail_ub = (lam_p ** (c_cut + 1)) / factorial(c_cut + 1)
    tot = round_up_sig(tot + (F(1) - p_max_frac(c_cut)) * U * q_tail_ub, 256)
    return tot


def thm2_classical(qc: int, qs: int, cm: int) -> tuple[F, F, F, F]:
    q0 = qc + 4 + cm
    R1 = 3 + qs * (2 * cm + 3)
    Rpriv = 2 + qs * (1 + cm)
    A1 = avg_itsr_multi_user(1, 40) if qs == (1 << 40) else avg_itsr_u1_exact(qs, F(1, M_BINS), 55, True)
    t160 = F(3 * qc + C144 + W144, N)
    tfors = F(qc + 1, 1) * A1
    t256 = F(
        comb(R1, 2) + R1 + qs * qs * (cm + 2)
        + q0 * (Rpriv + qs * (cm + 2) + 2) + qs * (cm + 3) * qc,
        D,
    )
    return t160, tfors, t256, min(F(1), t160 + tfors + t256)


def thm5_sharp(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and cm >= 1, "caps")
    q = Q + 1551 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (s * (cm + 2) + 2 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C144))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm5_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1551 + cm
    q0 = Q + 4 + cm
    R = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    return min(
        F(1),
        F(comb(U, 2) + 10 * q * q, N)
        + 5 * q * q * A_U
        + F(2 * R * R + 64 * q0 * q0 * R + 110 * R * R * Q, D),
    )


def thm_c1_sharp(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1551 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (R_res + U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C144))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm_c1_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1551 + cm
    q0 = Q + 4 + cm
    R = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    return min(
        F(1),
        F(comb(U, 2) + 10 * q * q, N)
        + 5 * q * q * A_U
        + F(2 * R * R + 64 * q0 * q0 * R + 110 * R * R * Q, D),
    )


def ai_qrom_single(S_adv: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    r = max(1, S_adv)
    if r > N // 2:
        raise ValueError(f"r={r} exceeds Theorem D.3 domain N//2={N // 2}")
    q = Q + 1551 + cm
    q0 = Q + 4 + cm
    R_priv = 2 + s * (1 + cm)
    R_res = 3 + s * (2 * cm + 3)
    A1 = avg_itsr_multi_user(1, n_exp)
    M_prev = (r - 1) * (q + R_res + 1)
    K_prev = (r - 1) * (q + 11894784 + s * (517812 + 3 * cm))
    delta_seed = F((r - 1) * (q + R_res), N - (r - 1))
    delta_kv = F(M_prev, D)
    b1 = F(comb(R_res, 2) + R_res + s * s * (cm + 2), D)
    m_j = s * (cm + 2) + 2
    eta0 = F(K_prev * (s * (cm + 2) + 1), D) + F(K_prev, N - (r - 1))
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + q0 * sqrt_up(F(10 * m_j, D)) + sqrt_up(F(1, D))) ** 2)
    L_ai = F(4 * q * q, N) + (2 * q + sqrt_up(F(C144))) ** 2 / N + 4 * q * q * A1 + p_msg
    e_ai = 2 * (2 + s * (5 + 2 * cm)) * sqrt_up(F(Q + M_prev, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    p_j = min(
        F(1),
        (sqrt_up(min(F(1), L_ai + b1)) + e_ai + sqrt_up(min(F(1), delta_kv)) + sqrt_up(min(F(1), delta_seed))) ** 2,
    )
    return min(F(1), F(r - 1, N) + 2 * p_j)


if __name__ == "__main__":
    # 0. Verify algebraic summary constants in exact rationals
    check(C144 * 1521 < 1552 * 1552, "sqrt(C144) < q/39 for all q >= 1552")
    check(F(7, 6) * (4 + (2 + F(1, 39)) ** 2) < 10, "Thm 5 1/N coeff < 10")
    check(F(7, 6) * 4 < 5, "A_U coeff < 5")
    check(F(7, 6) * (F(1, 2) + F(1, 3) + F(3, 25)) <= 2, "R^2 coeff <= 2 (1001/900 < 2)")
    check(F(7, 6) * 4 + 56 <= 64, "Thm 5 q0^2 R coeff <= 64")
    check(F(7, 6) * 4 * F(4, 3) + 56 <= 64, "Thm C.1 q0^2 R coeff <= 64")
    check(56 * F(49, 25) <= 110, "R^2 Q coeff <= 110")

    # 0b. Certify HC16 (L=44, w=16, Sigma=219) slice cardinality directly
    dp = [[0] * 220 for _ in range(45)]
    dp[0][0] = 1
    for m in range(1, 45):
        for s_val in range(220):
            dp[m][s_val] = sum(dp[m - 1][s_val - d] for d in range(min(16, s_val + 1)))
    check(dp[44][219] >= N and dp[44][218] < N, "HC16 |S_{44,16,219}| >= 2^160 > |S_{44,16,218}|")

    N_wots = sum(1 << s for s in (42, 35, 28, 21, 14))
    q3_fors = (1 << 42) * K_FORS * T_LEAVES
    q3_step = N_wots * 44
    q3_wots = q3_step * 15
    q2_ub = q3_fors + q3_wots + (1 << 42) * (K_FORS * (T_LEAVES - 1) + (K_FORS - 1)) + 44 * N_wots
    q2_bits = exact_floor_neg_log2_x100(F(1, q2_ub))
    print(f"Theorem 1 virtual-structure size q_2 < {q2_ub} (~ 2^{fmt_x100(q2_bits)})")

    print("\n=== Section 4.1: Exact-Rational Averaged-ITSR Occupancy Floors (14 x 2^12) ===")
    for label, val in [
        ("U=1, n=2^40, exact i.i.d.",       avg_itsr_multi_user(1, 40)),
        ("U=2^10, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 10, 40)),
        ("U=2^20, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 20, 40)),
        ("U=2^30, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 30, 40)),
        ("U=2^40, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 40, 40)),
        ("U=1, n=2^40, alpha=1.01*2^-42 (i.i.d.)", avg_itsr_u1_exact(1 << 40, F(101, 100 * M_BINS), 55, True)),
        ("U=1, n=2^40, alpha=1.10*2^-42 (i.i.d.)", avg_itsr_u1_exact(1 << 40, F(11, 10 * M_BINS), 55, True)),
        ("U=1, n=2^40, cond-only alpha=2^-42",     avg_itsr_u1_exact(1 << 40, F(1, M_BINS), 55, False)),
        ("U=1, n=2^41, exact i.i.d.",       avg_itsr_u1_exact(1 << 41, F(1, M_BINS), 65, True)),
        ("U=1, n=2^42, exact i.i.d.",       avg_itsr_u1_exact(1 << 42, F(1, M_BINS), 75, True)),
        ("U=1, n=2^44, exact i.i.d.",       avg_itsr_u1_exact(1 << 44, F(1, M_BINS), 95, True)),
    ]:
        e = exact_floor_neg_log2_x100(val)
        print(f"  {label:40s}: {fmt_x100(e)} b")

    print("\n=== Section 4.3: Theorem 2 Classical Ideal-f_B3 Ledger ===")
    for qe, cm in [(64, 1), (64, 17407), (96, 1), (128, 1), (128, 17407), (144, 1), (144, 17407), (150, 1), (150, 17407), (152, 1), (152, 17407)]:
        t160, tf, t256, tot = thm2_classical(1 << qe, 1 << 40, cm)
        print(
            f"  q_c=2^{qe:3d} cm={cm:5d}: 160b=2^(-{fmt_x100(exact_floor_neg_log2_x100(t160)):>6s})"
            f"  FORS=2^(-{fmt_x100(exact_floor_neg_log2_x100(tf)):>6s})"
            f"  256b=2^(-{fmt_x100(exact_floor_neg_log2_x100(t256)):>6s})"
            f"  TOT=2^(-{fmt_x100(exact_floor_neg_log2_x100(tot)):>6s})"
        )

    print("\n=== Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 QROM Ledger ===")
    regimes = [
        (1, 40, 1 << 40, 0, 1),
        (1, 40, 1 << 40, 1 << 40, 1),
        (1, 40, 1 << 40, 1 << 40, 17407),
        (1, 40, 1 << 40, 1 << 60, 1),
        (1, 40, 1 << 40, 1 << 72, 1),
        (1, 40, 1 << 40, 1 << 74, 1),
        (1 << 10, 40, 1 << 50, 1 << 40, 1),
        (1 << 20, 40, 1 << 60, 1 << 40, 1),
        (1 << 40, 40, 1 << 80, 0, 1),
        (1 << 40, 40, 1 << 80, 1 << 40, 1),
        (1 << 40, 40, 1 << 80, 1 << 48, 1),
        (1 << 40, 40, 1 << 80, 1 << 56, 1),
    ]
    for U, ne, s, Q, cm in regimes:
        s5 = thm5_sharp(U, ne, s, Q, cm)
        sh5 = thm5_short(U, ne, s, Q, cm)
        sc = thm_c1_sharp(U, ne, s, Q, cm)
        shc = thm_c1_short(U, ne, s, Q, cm)
        check(s5 <= sh5 and sc <= shc, "sharp <= summary violated")
        print(
            f"  U={U:13d} s=2^{s.bit_length()-1:2d} Q={Q:21d} c={cm:5d}"
            f"  Thm5 2^(-{fmt_x100(exact_floor_neg_log2_x100(s5)):>6s})/2^(-{fmt_x100(exact_floor_neg_log2_x100(sh5)):>6s})"
            f"  Corr 2^(-{fmt_x100(exact_floor_neg_log2_x100(sc)):>6s})/2^(-{fmt_x100(exact_floor_neg_log2_x100(shc)):>6s})"
        )

    print("\n=== Appendix D: Theorem D.3 AI-QROM Ledger (U=1, n=s=2^40, Q=2^40, c_max=1) ===")
    for sa_exp in (40, 50, 60, 70, 80):
        v = ai_qrom_single(1 << sa_exp, 40, 1 << 40, 1 << 40, 1)
        print(f"  S_adv=2^{sa_exp}  AI-QROM bound  2^(-{fmt_x100(exact_floor_neg_log2_x100(v)):>6s})")

    # Regression assertions pinning EVERY tabulated row & column in BLINCS144_SECURITY_REDUCTION.tex
    # §4.1 occupancy table (all 11 rows)
    check(exact_floor_neg_log2_x100(avg_itsr_multi_user(1, 40)) == 15124, "U=1 avg-ITSR")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 40, F(1, M_BINS), 55, False)) == 15093, "U=1 cond-only")
    check(exact_floor_neg_log2_x100(avg_itsr_multi_user(1 << 10, 40)) == 15122, "U=2^10 avg-ITSR")
    check(exact_floor_neg_log2_x100(avg_itsr_multi_user(1 << 20, 40)) == 15120, "U=2^20 avg-ITSR")
    check(exact_floor_neg_log2_x100(avg_itsr_multi_user(1 << 30, 40)) == 15112, "U=2^30 avg-ITSR")
    check(exact_floor_neg_log2_x100(avg_itsr_multi_user(1 << 40, 40)) == 15085, "U=2^40 avg-ITSR")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 40, F(101, 100 * M_BINS), 55, True)) == 15117, "alpha=1.01")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 40, F(11, 10 * M_BINS), 55, True)) == 15060, "alpha=1.10")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 41, F(1, M_BINS), 65, True)) == 14628, "n=2^41")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 42, F(1, M_BINS), 75, True)) == 14050, "n=2^42")
    check(exact_floor_neg_log2_x100(avg_itsr_u1_exact(1 << 44, F(1, M_BINS), 95, True)) == 12585, "n=2^44")

    # §4.3 Theorem 2 table (every row and all 4 columns)
    expected_thm2 = [
        (64, 1,     (9441, 8724, 14883, 8723)),
        (64, 17407, (9441, 8724, 13632, 8723)),
        (96, 1,     (6241, 5524, 11683, 5523)),
        (128, 1,    (3041, 2324,  8483, 2323)),
        (128, 17407,(3041, 2324,  7232, 2323)),
        (144, 1,    (1441,  724,  6883,  723)),
        (144, 17407,(1441,  724,  5632,  723)),
        (150, 1,    ( 841,  124,  6283,  123)),
        (150, 17407,( 841,  124,  5032,  123)),
    ]
    for qe, cm, exp_cols in expected_thm2:
        got = tuple(exact_floor_neg_log2_x100(v) for v in thm2_classical(1 << qe, 1 << 40, cm))
        check(got == exp_cols, f"Thm2 mismatch at 2^{qe}, cm={cm}: {got} != {exp_cols}")

    # §5.3 Theorem 5 & Appendix C Theorem C.1 table (every row, sharp + summary + 2-decimal C.1 agreement)
    expected_thm5 = [
        ((1, 40, 1 << 40, 0, 1),              (12803, 12771)),
        ((1, 40, 1 << 40, 1 << 40, 1),        ( 6923,  6891)),
        ((1, 40, 1 << 40, 1 << 40, 17407),    ( 6923,  6891)),
        ((1, 40, 1 << 40, 1 << 60, 1),        ( 2923,  2891)),
        ((1, 40, 1 << 40, 1 << 72, 1),        (  523,   491)),
        ((1, 40, 1 << 40, 1 << 74, 1),        (  123,    91)),
        ((1 << 10, 40, 1 << 50, 1 << 40, 1),  ( 6921,  6889)),
        ((1 << 20, 40, 1 << 60, 1 << 40, 1),  ( 6919,  6887)),
        ((1 << 40, 40, 1 << 80, 0, 1),        ( 8099,  8099)),
        ((1 << 40, 40, 1 << 80, 1 << 40, 1),  ( 4838,  4457)),
        ((1 << 40, 40, 1 << 80, 1 << 48, 1),  ( 4034,  3657)),
        ((1 << 40, 40, 1 << 80, 1 << 56, 1),  ( 3182,  2856)),
    ]
    for args, (exp_s, exp_sh) in expected_thm5:
        g5 = (exact_floor_neg_log2_x100(thm5_sharp(*args)), exact_floor_neg_log2_x100(thm5_short(*args)))
        gc = (exact_floor_neg_log2_x100(thm_c1_sharp(*args)), exact_floor_neg_log2_x100(thm_c1_short(*args)))
        check(g5 == (exp_s, exp_sh), f"Thm5 mismatch at {args}: {g5} != {(exp_s, exp_sh)}")
        check(gc == g5, f"Thm C.1 2-decimal agreement failed at {args}: {gc} != {g5}")

    # Appendix D Theorem D.3 AI-QROM (all 5 tabulated S_adv points)
    for sa_exp, exp_ai in [(40, 6000), (50, 5000), (60, 4000), (70, 3000), (80, 2000)]:
        check(exact_floor_neg_log2_x100(ai_qrom_single(1 << sa_exp, 40, 1 << 40, 1 << 40, 1)) == exp_ai, f"AI-QROM 2^{sa_exp}")
    print("\nALL BLINCS-144 (PID = 0x5C) EXACT-RATIONAL ARITHMETIC LEDGER CHECKS PASSED.")
