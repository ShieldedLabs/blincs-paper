#!/usr/bin/env python3
"""Exact-rational security ledger verifier for BLINCS-160 (PID = 0x5D):
BLINCS-BLAKE3-q40-192-hc16-f16-7-7-7-7-14 (12,272 B signatures).

Run WITHOUT -O: `python3 -B check_qrom_ledger_0x5d.py`
Zero floating-point rounding enters any certified bound: every bound is proved
via exact Python `Fraction` arithmetic and integer inequalities.

Certifies:
  1. §4.1 Exact-rational averaged-ITSR FORS occupancy floors for 16 x 2^12:
     - Single-user exact Binomial(2^40, 2^-42) with independent uniform tree leaves
     - Multi-user U in {2^10, 2^20, 2^30, 2^40} via exact cumulative Poissonization
     - Inflated-alpha stochastic-domination rows & overuse n in {2^41, 2^42, 2^44}
  2. §4.3 Theorem 2 direct classical ideal-f_B3 ledger (C_160 = 1,870, W_160 = 276).
  3. §5.3 Theorem 5 & Appendix C Theorem C.1 adaptive multi-user QROM bounds
     (sharp & 3-term summary with constants 10, 5, 2, 64, 110).
  4. Appendix D Theorem D.3 adaptive AI-QROM bounds with S_adv-bit classical advice.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

N = 1 << 192
D = 1 << 256
M_BINS = 1 << 42
K_FORS = 16
T_LEAVES = 4096
C160 = K_FORS + K_FORS * 12 + (K_FORS - 1) + 5 * (52 - 1) + 42 + 5 * 270
W160 = K_FORS + 5 * 52
assert C160 == 1870 and W160 == 276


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


def avg_itsr_u1_exact(n_val: int, alpha: F, c: int = 60, indep_trees: bool = True) -> F:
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
def avg_itsr_multi_user(U: int, n_exp: int = 40, c_cut: int = 60) -> F:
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
            hi = lo + 400 + 25 * isqrt(int(nu) * (u_bits + 220) + 1)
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
            for m in range(1, 75):
                e_max += min(F(1), U * t_m)
                t_m = t_m * nu / (m + 1)
            e_max += U * t_m / (F(1) - nu / 76)
        tot = round_up_sig(tot + (dp / M_BINS) * round_up_sig(e_max, 256), 256)

    q_tail_ub = (lam_p ** (c_cut + 1)) / factorial(c_cut + 1)
    tot = round_up_sig(tot + (F(1) - p_max_frac(c_cut)) * U * q_tail_ub, 256)
    return tot


def thm2_classical(qc: int, qs: int, cm: int) -> tuple[F, F, F, F]:
    q0 = qc + 4 + cm
    R1 = 3 + qs * (2 * cm + 3)
    Rpriv = 2 + qs * (1 + cm)
    A1 = avg_itsr_multi_user(1, 40) if qs == (1 << 40) else avg_itsr_u1_exact(qs, F(1, M_BINS), 60, True)
    t192 = F(3 * qc + C160 + W160, N)
    tfors = F(qc + 1, 1) * A1
    t256 = F(
        comb(R1, 2) + R1 + qs * qs * (cm + 2)
        + q0 * (Rpriv + qs * (cm + 2) + 2) + qs * (cm + 3) * qc,
        D,
    )
    return t192, tfors, t256, min(F(1), t192 + tfors + t256)


def thm5_sharp(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and cm >= 1, "caps")
    q = Q + 1874 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (s * (cm + 2) + 2 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C160))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm5_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1874 + cm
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
    q = Q + 1874 + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_exp)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (R_res + U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C160))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm_c1_short(U: int, n_exp: int, s: int, Q: int, cm: int) -> F:
    q = Q + 1874 + cm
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
    q = Q + 1874 + cm
    q0 = Q + 4 + cm
    R_priv = 2 + s * (1 + cm)
    R_res = 3 + s * (2 * cm + 3)
    A1 = avg_itsr_multi_user(1, n_exp)
    M_prev = (r - 1) * (q + R_res + 1)
    K_prev = (r - 1) * (q + 14057472 + s * (606404 + 3 * cm))
    delta_seed = F((r - 1) * (q + R_res), N - (r - 1))
    delta_kv = F(M_prev, D)
    b1 = F(comb(R_res, 2) + R_res + s * s * (cm + 2), D)
    m_j = s * (cm + 2) + 2
    eta0 = F(K_prev * (s * (cm + 2) + 1), D) + F(K_prev, N - (r - 1))
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + q0 * sqrt_up(F(10 * m_j, D)) + sqrt_up(F(1, D))) ** 2)
    L_ai = F(4 * q * q, N) + (2 * q + sqrt_up(F(C160))) ** 2 / N + 4 * q * q * A1 + p_msg
    e_ai = 2 * (2 + s * (5 + 2 * cm)) * sqrt_up(F(Q + M_prev, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    p_j = min(
        F(1),
        (sqrt_up(min(F(1), L_ai + b1)) + e_ai + sqrt_up(min(F(1), delta_kv)) + sqrt_up(min(F(1), delta_seed))) ** 2,
    )
    return min(F(1), F(r - 1, N) + 2 * p_j)


if __name__ == "__main__":
    # 0. Verify algebraic summary constants & Hypercube HC16 slice cardinality in exact rationals
    dp = [1] + [0] * 270
    for _ in range(52):
        ndp = [0] * 271
        for s_cur in range(271):
            v = dp[s_cur]
            if v:
                for d in range(min(16, 271 - s_cur)):
                    ndp[s_cur + d] += v
        dp = ndp
    check(dp[270] == 6632458169110191761092707571209928231839206098749326225856, "HC16 exact |S_{52,16,270}|")
    check(dp[270] >= (1 << 192) and dp[269] < (1 << 192), "HC16 |S_{52,16,270}| >= 2^192 > |S_{52,16,269}|")
    # Collected q_c leading coefficient in Theorem 2 at s=2^40, c_max=17,407 (<= 1 MiB)
    A1_40 = avg_itsr_multi_user(1, 40)
    lead_qc_1m = A1_40 + F(3, N) + F(4 + (1 << 40) * (3 * 17407 + 6), D)
    check(fmt_x100(exact_floor_neg_log2_x100(lead_qc_1m)) == "170.61", "Collected q_c leading coeff at c_max=17,407")
    check(C160 * 43 * 43 < 1875 * 1875, "sqrt(C160) < q/43 for all q >= 1875")
    check(F(7, 6) * (4 + (2 + F(1, 43)) ** 2) < 10, "Thm 5 1/N coeff < 10")
    check(F(7, 6) * 4 < 5, "A_U coeff < 5")
    check(F(7, 6) * (F(1, 2) + F(1, 3) + F(3, 25)) == F(1001, 900) and F(1001, 900) < 2, "R^2 coeff == 1001/900 < 2")
    check(F(7, 6) * 4 + 56 <= 64, "Thm 5 q0^2 R coeff <= 64")
    check(F(7, 6) * 4 * F(4, 3) + 56 <= 64, "Thm C.1 q0^2 R coeff <= 64")
    check(56 * F(49, 25) <= 110, "R^2 Q coeff <= 110")

    N_wots = sum(1 << s for s in (42, 35, 28, 21, 14))
    q3_fors = (1 << 42) * K_FORS * T_LEAVES
    q3_step = N_wots * 52
    q3_wots = q3_step * 15
    q2_ub = q3_fors + q3_wots + (1 << 42) * (K_FORS * (T_LEAVES - 1) + (K_FORS - 1)) + 52 * N_wots
    q2_bits = exact_floor_neg_log2_x100(F(1, q2_ub))
    check(fmt_x100(q2_bits) == "59.00", f"q2_bits mismatch: {fmt_x100(q2_bits)}")
    print(f"Theorem 1 virtual-structure size q_2 < {q2_ub} (~ 2^{fmt_x100(q2_bits)})")

    print("\n=== Section 4.1: Exact-Rational Averaged-ITSR Occupancy Floors (16 x 2^12) ===")
    sec41_rows = [
        ("U=1, n=2^40, exact i.i.d.",       avg_itsr_multi_user(1, 40), "170.61"),
        ("U=2^10, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 10, 40), "170.56"),
        ("U=2^20, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 20, 40), "170.45"),
        ("U=2^30, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 30, 40), "169.89"),
        ("U=2^40, n=2^40, exact cum-Pois",  avg_itsr_multi_user(1 << 40, 40), "168.51"),
        ("U=1, n=2^40, alpha=1.01*2^-42 (i.i.d.)", avg_itsr_u1_exact(1 << 40, F(101, 100 * M_BINS), 60, True), "170.54"),
        ("U=1, n=2^40, alpha=1.10*2^-42 (i.i.d.)", avg_itsr_u1_exact(1 << 40, F(11, 10 * M_BINS), 60, True), "169.90"),
        ("U=1, n=2^40, cond-only alpha=2^-42",     avg_itsr_u1_exact(1 << 40, F(1, M_BINS), 60, False), "170.30"),
        ("U=1, n=2^41, exact i.i.d.",       avg_itsr_u1_exact(1 << 41, F(1, M_BINS), 70, True), "165.12"),
        ("U=1, n=2^42, exact i.i.d.",       avg_itsr_u1_exact(1 << 42, F(1, M_BINS), 80, True), "158.73"),
        ("U=1, n=2^44, exact i.i.d.",       avg_itsr_u1_exact(1 << 44, F(1, M_BINS), 100, True), "142.51"),
    ]
    for label, val, exp_s in sec41_rows:
        got = fmt_x100(exact_floor_neg_log2_x100(val))
        check(got == exp_s, f"Sec 4.1 {label}: got {got}, expected {exp_s}")
        print(f"  {label:40s}: {got} b")

    print("\n=== Section 4.3: Theorem 2 Classical Ideal-f_B3 Ledger ===")
    thm2_rows = [
        (64, 1, "126.41", "106.61", "148.83", "106.61"),
        (64, 17407, "126.41", "106.61", "136.32", "106.61"),
        (128, 1, "62.41", "42.61", "84.83", "42.61"),
        (128, 17407, "62.41", "42.61", "72.32", "42.61"),
        (160, 1, "30.41", "10.61", "52.83", "10.61"),
        (160, 17407, "30.41", "10.61", "40.32", "10.61"),
        (170, 1, "20.41", "0.61", "42.83", "0.61"),
        (170, 17407, "20.41", "0.61", "30.32", "0.61"),
        (174, 1, "16.41", "0.00", "38.83", "0.00"),
        (174, 17407, "16.41", "0.00", "26.32", "0.00"),
    ]
    for qe, cm, e192, ef, e256, etot in thm2_rows:
        t192, tf, t256, tot = thm2_classical(1 << qe, 1 << 40, cm)
        g192 = fmt_x100(exact_floor_neg_log2_x100(min(F(1), t192)))
        gf = fmt_x100(exact_floor_neg_log2_x100(min(F(1), tf)))
        g256 = fmt_x100(exact_floor_neg_log2_x100(min(F(1), t256)))
        gtot = fmt_x100(exact_floor_neg_log2_x100(tot))
        check((g192, gf, g256, gtot) == (e192, ef, e256, etot), f"Thm2 (2^{qe}, {cm}): got {(g192, gf, g256, gtot)}")
        clip = " (clipped)" if tf >= 1 else ""
        print(f"  q_c=2^{qe:3d} cm={cm:5d}: 192b=2^(-{g192:>6s})  FORS=2^(-{gf:>6s}){clip}  256b=2^(-{g256:>6s})  TOT=2^(-{gtot:>6s})")

    print("\n=== Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 QROM Ledger ===")
    regimes = [
        (1, 40, 1 << 40, 0, 1, "146.87", "146.54"),
        (1, 40, 1 << 40, 1 << 40, 1, "88.61", "88.29"),
        (1, 40, 1 << 40, 1 << 40, 17407, "88.60", "88.29"),
        (1, 40, 1 << 40, 1 << 64, 1, "40.61", "40.29"),
        (1, 40, 1 << 40, 1 << 64, 17407, "40.61", "40.29"),
        (1, 40, 1 << 40, 1 << 80, 1, "8.61", "8.29"),
        (1, 40, 1 << 40, 1 << 80, 17407, "8.61", "8.29"),
        (1, 40, 1 << 40, 1 << 84, 1, "0.61", "0.29"),
        (1 << 10, 40, 1 << 50, 1 << 40, 1, "88.55", "88.23"),
        (1 << 20, 40, 1 << 60, 1 << 40, 1, "86.42", "84.45"),
        (1 << 40, 40, 1 << 80, 0, 1, "92.04", "90.35"),
        (1 << 40, 40, 1 << 80, 1 << 40, 1, "48.38", "44.57"),
        (1 << 40, 40, 1 << 80, 1 << 48, 1, "40.38", "36.57"),
        (1 << 40, 40, 1 << 80, 1 << 56, 1, "32.38", "28.57"),
    ]
    for U, ne, s, Q, cm, esharp, eshort in regimes:
        s5 = thm5_sharp(U, ne, s, Q, cm)
        sh5 = thm5_short(U, ne, s, Q, cm)
        sc = thm_c1_sharp(U, ne, s, Q, cm)
        shc = thm_c1_short(U, ne, s, Q, cm)
        check(s5 <= sh5 and sc <= shc, "sharp <= summary violated")
        g5, g5s = fmt_x100(exact_floor_neg_log2_x100(s5)), fmt_x100(exact_floor_neg_log2_x100(sh5))
        gc, gcs = fmt_x100(exact_floor_neg_log2_x100(sc)), fmt_x100(exact_floor_neg_log2_x100(shc))
        check((g5, g5s) == (esharp, eshort), f"Thm5 ({U}, {Q}, {cm}): got {(g5, g5s)}, expected {(esharp, eshort)}")
        check((gc, gcs) == (esharp, eshort), f"ThmC1 ({U}, {Q}, {cm}): got {(gc, gcs)}, expected {(esharp, eshort)}")
        print(
            f"  U={U:13d} s=2^{s.bit_length()-1:2d} Q={Q:21d} c={cm:5d}"
            f"  Thm5 2^(-{g5:>6s})/2^(-{g5s:>6s})"
            f"  Corr 2^(-{gc:>6s})/2^(-{gcs:>6s})"
        )

    print("\n=== Appendix D: Theorem D.3 AI-QROM Ledger (U=1, n=s=2^40, Q=2^40, c_max=1) ===")
    for sa_exp, exp_ai in [(40, "83.85"), (50, "74.55"), (60, "64.55"), (70, "54.55"), (80, "44.55")]:
        v = ai_qrom_single(1 << sa_exp, 40, 1 << 40, 1 << 40, 1)
        got = fmt_x100(exact_floor_neg_log2_x100(v))
        check(got == exp_ai, f"AI-QROM S_adv=2^{sa_exp}: got {got}, expected {exp_ai}")
        print(f"  S_adv=2^{sa_exp}  AI-QROM bound  2^(-{got:>6s})")
    # Component dominance check across all 5 S_adv points (comparing actual relocation amplitude vs sqrt(L_ai + b1))
    s40 = 1 << 40
    q40 = s40 + 1875
    q0_40 = s40 + 5
    Rres1 = 3 + 5 * s40
    Rpriv1 = 2 + 2 * s40
    A1_40 = avg_itsr_multi_user(1, 40)
    b1_40 = F(comb(Rres1, 2) + Rres1 + s40 * s40 * 3, D)
    m_j_40 = 3 * s40 + 2
    for sa_exp in (40, 50, 60, 70, 80):
        rsa = 1 << sa_exp
        Mprev = (rsa - 1) * (q40 + Rres1 + 1)
        Kprev = (rsa - 1) * (q40 + 14057472 + s40 * 606407)
        eta0 = F(Kprev * (3 * s40 + 1), D) + F(Kprev, N - (rsa - 1))
        p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + q0_40 * sqrt_up(F(10 * m_j_40, D)) + sqrt_up(F(1, D))) ** 2)
        L_ai = F(4 * q40 * q40, N) + (2 * q40 + sqrt_up(F(C160))) ** 2 / N + 4 * q40 * q40 * A1_40 + p_msg
        e_ai = 2 * (2 + 7 * s40) * sqrt_up(F(s40 + Mprev, D)) + 2 * q0_40 * sqrt_up(F(Rpriv1, D))
        amp_ratio = e_ai / sqrt_up(min(F(1), L_ai + b1_40))
        if sa_exp >= 50:
            check(amp_ratio > F(10), f"Expected e_ai > 10x sqrt(L_ai+b1) at 2^{sa_exp}: {float(amp_ratio):.2f}")
        else:
            check(amp_ratio > F(2), f"Expected e_ai > 2x sqrt(L_ai+b1) at 2^40: {float(amp_ratio):.2f}")
    print(f"  AI-QROM full amplitude ratio e_ai / sqrt(L_ai + b1) verified across S_adv in 2^40..2^80 (2^80: {float(amp_ratio):.2f}x)")
    print("\nALL BLINCS-160 (PID = 0x5D) EXACT-RATIONAL ARITHMETIC LEDGER CHECKS PASSED.")
