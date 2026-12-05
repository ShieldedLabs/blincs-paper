#!/usr/bin/env python3
"""Exact-rational arithmetic upper-enclosure verification for BLINCS-128 (PID = 0x5B):
BLINCS-BLAKE3-q40-128-hc16-f12-7-7-7-7-14 (n = 128 b, w = 16, L = 36, Sigma = 169, FORS 12x2^12).

Certifies in exact Python Fractions (zero floating-point rounding):
  - Section 4.1: exact single-user averaged-ITSR floor A_{1, alpha} and exact cumulative-Poissonization
    multi-user averaged-ITSR floor A_{U, 2^-42} up to U = 2^40,
  - Section 4.3: Theorem 2 direct ideal-compression classical ledger (64 B and 1 MiB, q_c = 2^64..2^126),
  - Section 5.3: Theorem 5 adaptive multi-user compression-QROM sharp & 3-term summary bounds,
  - Appendix C: Theorem C.1 adaptive multi-user corruptions sharp & 3-term summary bounds,
  - Appendix D: Theorem D.3 single-user AI-QROM sample evaluations (S_adv = 2^40, 2^50, 2^60).
"""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

N, D = 1 << 128, 1 << 256
M_BINS = 1 << 42
T_LEAVES = 4096
K_FORS = 12
C128 = 1229  # exact designated public 128-bit tree compressions (06..0A) in Verify
W128 = 192   # 12 FORS leaf secrets + 180 WOTS wire starts


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def sqrt_up(x: F, precision: int = 384) -> F:
    x = F(x)
    scale = 1 << precision
    num = x.numerator * scale * scale
    den = x.denominator
    k = isqrt(num // den)
    k += k * k * den != num
    check(k * k * den >= num and (k == 0 or (k - 1) ** 2 * den < num), "sqrt enclosure")
    return F(k, scale)


def exact_floor_neg_log2_x100(val: F) -> int:
    check(val > 0, "positive probability")
    if val >= 1:
        return 0
    num, den = val.numerator, val.denominator
    k = den.bit_length() - num.bit_length() - 1
    if k < 0:
        k = 0
    while num * (1 << (k + 1)) <= den:
        k += 1
    rn, rd = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rn ** 100) >= (rd ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    m = 100 * k + lo
    check((1 << m) * (num ** 100) <= (den ** 100) < (1 << (m + 1)) * (num ** 100), "exact floor cert")
    return m


def fmt_x100(e: int) -> str:
    return f"{e // 100}.{e % 100:02d}"


def fmt_prob(p: F) -> str:
    return "1 (vacuous)" if p >= 1 else f"2^(-{fmt_x100(exact_floor_neg_log2_x100(p))})"


def round_up_sig(v: F, bits: int = 256) -> F:
    """Strict exact rational upper bound with at most `bits` significant bits."""
    if v == 0:
        return v
    shift = bits - (v.numerator.bit_length() - v.denominator.bit_length())
    if shift >= 0:
        q = ((v.numerator << shift) + v.denominator - 1) // v.denominator
        out_v = F(q, 1 << shift)
    else:
        den = v.denominator << (-shift)
        q = (v.numerator + den - 1) // den
        out_v = F(q << (-shift))
    check(out_v >= v, "round_up_sig")
    return out_v


def exp_neg_ub(x: F) -> F:
    """Strict exact rational upper bound on e^{-x} for x >= 0 (fast dyadic lower-enclosure on x)."""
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
    """Exact conditional coverage prob (1 - (1 - 1/t)^r)^k for r i.i.d. uniform FORS draws."""
    return (F(1) - F(T_LEAVES - 1, T_LEAVES) ** r) ** K_FORS


def avg_itsr_u1_exact(n_val: int, alpha: F, c: int = 55, indep_trees: bool = True) -> F:
    """Exact rational upper bound on E[bar_p_1].
    - indep_trees=True: exact i.i.d. Binomial(n_val, alpha) with independent uniform tree leaves.
    - indep_trees=False: conditional-routing ceiling alpha ONLY (no independence between bins or lower tail).
    """
    c_eff = min(n_val, c)
    if indep_trees:
        total = F(0)
        bt = F(1)
        for r in range(1, c_eff + 1):
            bt = bt * (n_val - r + 1) * alpha / r
            # Strict UB: (1 - alpha)^{n - r} <= exp(-alpha*(n - r))
            x = alpha * (n_val - r)
            e_ub = exp_neg_ub(x)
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
            total = round_up_sig(total + (F(1) - prev_p) * bt_next, 256)
        return total


@cache
def avg_itsr_multi_user(U: int, n_exp: int = 40) -> F:
    """100% exact-rational upper bound on E[max_{1<=u<=U} bar_p_u] for i.i.d. uniform slots.
    - U = 1: exact Binomial expectation with independent uniform tree leaves.
    - U >= 2: cumulative Poissonization N'_u ~ Poisson(n + 2^25) with exact Binomial(M, q_{>=r})
      Chernoff upper tails using Pade [1/1] ln(1+d) >= 2d/(2+d) and exp_neg_ub(X).
    """
    n_val = 1 << n_exp
    if U == 1:
        return avg_itsr_u1_exact(n_val, F(1, M_BINS), c=55, indep_trees=True)

    delta = 1 << 25
    n_p = n_val + delta
    lam_p = F(n_p, M_BINS)
    # Exact Chernoff for Pr[Poisson(n_p) < n_val] <= exp(-delta^2 / (2 * n_p))
    pois_err = exp_neg_ub(F(delta * delta, 2 * n_p))
    e_neg_lam_ub = exp_neg_ub(lam_p)

    c_cut = 55
    tot = U * pois_err
    # Precompute exact rational UB on q_{>= r} = Pr[Poisson(lam_p) >= r]
    # Note: Pr[Poisson(lam_p) >= r] = e^{-lam_p} sum_{j>=r} lam_p^j/j!
    # <= e_neg_lam_ub * (sum_{j=r}^{r+15} lam_p^j/j! + (lam_p^{r+16}/(r+16)!) / (1 - lam_p/(r+17)))
    for r in range(1, c_cut + 1):
        s_tail = F(0)
        term = (lam_p ** r) / factorial(r)
        for j in range(r, r + 16):
            s_tail += term
            term = term * lam_p / (j + 1)
        # Geometric remainder strictly >= sum_{j>=r+16} lam_p^j/j!
        rem = term / (F(1) - lam_p / (r + 17))
        q_ge_ub = round_up_sig(e_neg_lam_ub * (s_tail + rem), 256)
        nu = M_BINS * q_ge_ub
        dp = p_max_frac(r) - p_max_frac(r - 1)

        if nu >= F(1):
            # Choose integer m0 > nu via binary search so U * (nu/(m0-nu)) * exp(-(m0-nu)^2/(m0+nu)) <= 10^-9 * nu
            # using exact rational upper bound exp_neg_ub(X).
            lo = int(nu) + 1
            # Upper guess: nu + 400 + 25 * sqrt(nu * (log2(U) + 180))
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
            # nu < 1: exact Pr[Bin(M, q) >= m] <= nu^m / m!
            e_max = F(0)
            t_m = nu
            for m in range(1, 70):
                e_max += min(F(1), U * t_m)
                t_m = t_m * nu / (m + 1)
            # Remainder m >= 70 bounded by U * t_m / (1 - nu/71)
            e_max += U * t_m / (F(1) - nu / 71)
        tot = round_up_sig(tot + (dp / M_BINS) * round_up_sig(e_max, 256), 256)

    # Tail r >= c_cut + 1: (1 - p(c_cut)) * U * q_{>= c_cut + 1} <= U * lam_p^{c_cut+1} / (c_cut+1)!
    q_tail_ub = (lam_p ** (c_cut + 1)) / factorial(c_cut + 1)
    tot = round_up_sig(tot + (F(1) - p_max_frac(c_cut)) * U * q_tail_ub, 256)
    return tot


def thm2_classical(qc: int, qs: int, cm: int) -> tuple[F, F, F, F]:
    q0 = qc + 4 + cm
    R1 = 3 + qs * (2 * cm + 3)
    Rpriv = 2 + qs * (1 + cm)
    A1 = avg_itsr_multi_user(1, 40) if qs == (1 << 40) else avg_itsr_u1_exact(qs, F(1, M_BINS), 55, True)
    t128 = F(3 * qc + C128 + W128, N)
    tfors = F(qc + 1, 1) * A1
    t256 = F(
        comb(R1, 2) + 2 * R1 + qs * qs * (cm + 2)
        + q0 * (Rpriv + qs * (cm + 2) + 3) + qs * (cm + 3) * qc,
        D,
    )
    return t128, tfors, t256, min(F(1), t128 + tfors + t256)


def thm5_sharp(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and cm >= 1, "caps")
    q = Q + 1233 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + 2 * U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (s * (cm + 2) + 3 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm5_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1233 + cm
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
    q = Q + 1233 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + 2 * U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (R_res + 2 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm_c1_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1233 + cm
    q0 = Q + 4 + cm
    R = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    # App. C: q0^2 R coefficient is (7/6)*4*(5/3) + 56 = 574/9 < 64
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
    q = Q + 1233 + cm
    q0 = Q + 4 + cm
    R_priv = 2 + s * (1 + cm)
    R_res = 3 + s * (2 * cm + 3)
    A1 = avg_itsr_multi_user(1, n_exp)
    M_prev = (r - 1) * (q + R_res + 2)
    K_prev = (r - 1) * (q + 9732096 + s * (429224 + 3 * cm))
    delta_seed = F((r - 1) * (q + R_res), N - (r - 1))
    delta_kv = F(M_prev, D)
    b1 = F(comb(R_res, 2) + 2 * R_res + s * s * (cm + 2), D)
    m_j = s * (cm + 2) + 3
    eta0 = F(K_prev * (s * (cm + 2) + 1), D) + F(K_prev, N - (r - 1)) + F(K_prev, N * (N - (r - 1)))
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + q0 * sqrt_up(F(10 * m_j, D)) + sqrt_up(F(1, D))) ** 2)
    L_ai = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A1 + p_msg
    e_ai = 2 * (2 + s * (5 + 2 * cm)) * sqrt_up(F(Q + M_prev, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    p_j = min(
        F(1),
        (sqrt_up(min(F(1), L_ai + b1)) + e_ai + sqrt_up(min(F(1), delta_kv)) + sqrt_up(min(F(1), delta_seed))) ** 2,
    )
    return min(F(1), F(r - 1, N) + 2 * p_j)


if __name__ == "__main__":
    # 0. Verify algebraic summary constants in exact rationals
    check(C128 * 1225 < 1234 * 1234, "sqrt(C128) < q/35 for all q >= 1234")
    check(F(7, 6) * (4 + (2 + F(1, 35)) ** 2) < 10, "Thm 5 1/N coeff < 10")
    check(F(7, 6) * 4 < 5, "A_U coeff < 5")
    check(F(7, 6) * (F(1, 2) + F(2, 3) + F(3, 25)) <= 2, "R^2 coeff <= 2")
    check(F(7, 6) * 4 + 56 <= 64, "Thm 5 q0^2 R coeff <= 64")
    check(F(7, 6) * 4 * F(5, 3) + 56 <= 64, "Thm C.1 q0^2 R coeff <= 64")
    check(56 * F(49, 25) <= 110, "R^2 Q coeff <= 110")

    # Virtual-structure size q_2 for Theorem 1
    N_wots = sum(1 << s for s in (42, 35, 28, 21, 14))
    q3_fors = (1 << 42) * K_FORS * T_LEAVES
    q3_step = N_wots * 36
    q3_wots = q3_step * 15
    q2_ub = q3_fors + q3_wots + (1 << 42) * (K_FORS * (T_LEAVES - 1) + (K_FORS - 1)) + 36 * N_wots
    q2_bits = exact_floor_neg_log2_x100(F(1, q2_ub))
    check(q2_ub == 434894388016971776 and q2_bits == 5859, f"q2 check failed: {q2_ub}, {q2_bits}")
    print(f"Theorem 1 virtual-structure size q_2 < {q2_ub} (~ 2^{fmt_x100(q2_bits)})")

    print("\n=== Section 4.1: Exact-Rational Averaged-ITSR Occupancy Floors ===")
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
        print(f"  {label:40s}: {fmt_x100(exact_floor_neg_log2_x100(val))} b")

    print("\n=== Section 4.3: Theorem 2 Classical Ideal-f_B3 Ledger ===")
    for qc_exp, cm in [(64, 1), (64, 17407), (80, 1), (96, 1), (112, 1), (120, 1), (120, 17407), (126, 1), (126, 17407)]:
        t128, tfors, t256, tot = thm2_classical(1 << qc_exp, 1 << 40, cm)
        print(f"  q_c=2^{qc_exp:3d} cm={cm:5d}: 128b={fmt_prob(t128):>10}  FORS={fmt_prob(tfors):>10}  256b={fmt_prob(t256):>11}  TOT={fmt_prob(tot):>10}")

    print("\n=== Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 QROM Ledger ===")
    cases = [
        (1, 40, 1 << 40, 0, 1),
        (1, 40, 1 << 40, 1 << 40, 1),
        (1, 40, 1 << 40, 1 << 40, 17407),
        (1, 40, 1 << 40, 1 << 48, 1),
        (1, 40, 1 << 40, 1 << 60, 1),
        (1024, 40, 1 << 50, 1 << 40, 1),
        (1 << 20, 40, 1 << 60, 1 << 40, 1),
        (1 << 40, 40, 1 << 80, 0, 1),
        (1 << 40, 40, 1 << 80, 1 << 40, 1),
        (1 << 40, 40, 1 << 80, 1 << 48, 1),
    ]
    for U, n_exp, s, Q, cm in cases:
        sh, st = thm5_sharp(U, n_exp, s, Q, cm), thm5_short(U, n_exp, s, Q, cm)
        check(sh <= st, f"Thm 5 short < sharp at {U},{Q},{cm}")
        ch, ct = thm_c1_sharp(U, n_exp, s, Q, cm), thm_c1_short(U, n_exp, s, Q, cm)
        check(ch <= ct, f"Thm C.1 short < sharp at {U},{Q},{cm}")
        print(f"  U={U:>13} s=2^{s.bit_length()-1:<2} Q={Q:>20} c={cm:>5}  Thm5 {fmt_prob(sh):>11}/{fmt_prob(st):>11}  Corr {fmt_prob(ch):>11}/{fmt_prob(ct):>11}")

    print("\n=== Appendix D: Theorem D.3 AI-QROM Ledger (U=1, n=s=2^40, Q=2^40, c_max=1) ===")
    for S_adv in (1 << 40, 1 << 50, 1 << 60):
        p = ai_qrom_single(S_adv, 40, 1 << 40, 1 << 40, 1)
        print(f"  S_adv=2^{S_adv.bit_length()-1:<2}  AI-QROM bound {fmt_prob(p):>11}")

    # 1. Exact-rational arithmetic ledger checks against tabulated values in BLINCS_SECURITY_REDUCTION.tex
    check(round_up_sig(F(1 << 300), 256) == F(1 << 300), "round_up_sig shift < 0")
    check(avg_itsr_u1_exact(5, F(1, M_BINS), 55, True) > 0, "small-n avg_itsr_u1_exact")
    e = exact_floor_neg_log2_x100
    n40 = 1 << 40
    check([e(avg_itsr_multi_user(1 << u, 40)) for u in (0, 10, 20, 30, 40)] == [13156, 13154, 13154, 13153, 13151], "§4.1 multi-user floors")
    check(e(avg_itsr_u1_exact(n40, F(1, M_BINS), 55, False)) == 13126, "§4.1 cond-only floor")
    check([e(avg_itsr_u1_exact(n40, a)) for a in (F(101, 100 * M_BINS), F(11, 10 * M_BINS))] == [13150, 13099], "§4.1 alpha sensitivity")
    check([e(avg_itsr_u1_exact(1 << i, F(1, M_BINS), c)) for i, c in ((41, 65), (42, 75), (44, 95))] == [12714, 12200, 10897], "§4.1 overuse")
    check((avg_itsr_multi_user(1 << 40, 40) / avg_itsr_multi_user(1, 40)) ** 100 < (1 << 5), "strict < 0.05-bit multi-user degradation")
    for qc_e, cm, exp_t in [
        (64, 1, (6241, 6756, 14883, 6237)), (64, 17407, (6241, 6756, 13632, 6237)),
        (80, 1, (4641, 5156, 13283, 4637)), (96, 1, (3041, 3556, 11683, 3037)),
        (112, 1, (1441, 1956, 10083, 1437)), (120, 1, (641, 1156, 9283, 637)),
        (120, 17407, (641, 1156, 8032, 637)), (126, 1, (41, 556, 8683, 37)),
        (126, 17407, (41, 556, 7432, 37)),
    ]:
        check(tuple(map(e, thm2_classical(1 << qc_e, n40, cm))) == exp_t, f"Thm 2 row {qc_e},{cm}")
    for u_e, s_e, Q_v, cm, exp_q in [
        (0, 40, 0, 1, (10438, 10407)), (0, 40, 1 << 40, 1, (4494, 4461)),
        (0, 40, 1 << 40, 17407, (4494, 4461)), (0, 40, 1 << 48, 1, (2894, 2861)),
        (0, 40, 1 << 60, 1, (494, 461)), (10, 50, 1 << 40, 1, (4493, 4461)),
        (20, 60, 1 << 40, 1, (4493, 4461)), (40, 80, 0, 1, (4900, 4900)),
        (40, 80, 1 << 40, 1, (4412, 4356)), (40, 80, 1 << 48, 1, (2888, 2861)),
    ]:
        for sh_fn, st_fn in ((thm5_sharp, thm5_short), (thm_c1_sharp, thm_c1_short)):
            check((e(sh_fn(1 << u_e, 40, 1 << s_e, Q_v, cm)), e(st_fn(1 << u_e, 40, 1 << s_e, Q_v, cm))) == exp_q, f"Thm5/C1 {u_e},{Q_v},{cm}")
    check([e(ai_qrom_single(1 << i, 40, n40, 1 << 40, 1)) for i in (40, 50, 60)] == [2827, 1827, 827], "Thm D.3 AI-QROM")

    print("\nALL BLINCS-128 (PID = 0x5B) EXACT-RATIONAL SECURITY CERTIFICATES & TABLE REGRESSIONS PASSED.")
