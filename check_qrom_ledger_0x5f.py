#!/usr/bin/env python3
"""Exact-rational arithmetic upper-enclosure verification for BLINCS-128 (PID = 0x5F):
BLINCS-BLAKE3-q1e10-128-hc8-f16a10-soa-t3-7-7-7-14
(n = 128 b, w = 8, L = 48, Sigma = 108, FORS 16x2^10 SoA, 3-ary 64 B OTK/COMMIT, d = 4 [7,7,7,14]).

Certifies in exact Python Fractions (zero floating-point rounding):
  - Virtual-structure size q_2 for Theorem 1,
  - Section 4.1: exact single-user averaged-ITSR floor A_{1, alpha} and exact cumulative-Poissonization
    multi-user averaged-ITSR floor A_{U, 2^-35} up to U = 2^40, plus routing-bias & overuse floors,
  - Section 4.3: Theorem 2 direct ideal-compression classical ledger (64 B and 1 MiB, q_c = 2^64..2^126),
  - Section 5.3: Theorem 5 adaptive multi-user compression-QROM sharp & 3-term summary bounds + relocation ratio,
  - Appendix B / D.2: full-budget EO ledger point & classical AI-ROM single-point check,
  - Appendix C: Theorem C.1 adaptive multi-user corruptions sharp bound (dominated by the same 3-term summary),
  - Appendix D: Theorem D.3 single-user AI-QROM sample evaluations (S_adv = 2^40, 2^50, 2^60).

Certificate boundary (artifact manifest):
  - This script certifies closed-form rational upper enclosures for the formulas listed above; it does NOT
    independently verify wire-format conformance, HC8 unranking cardinality, or BLAKE3 KATs (see
    `verify_blincs128_0x5f_math.py` + `gen_kat.c`), nor proof-only theorems (Theorem 1, Appendix B.2/B.3,
    Proposition 3 thresholds, and Section 5.4).
"""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

N, D = 1 << 128, 1 << 256
HEIGHTS = (7, 7, 7, 14)
H_TOTAL = sum(HEIGHTS)
D_LAYERS = len(HEIGHTS)
M_BINS = 1 << H_TOTAL
A_FORS = 10
T_LEAVES = 1 << A_FORS
K_FORS = 16
W_WOTS = 8
L_WOTS = 48
SIGMA_WOTS = 108
Q_CAP = 10 ** 10
E_UB = F(272, 100)  # strict rational upper bound on Euler's number e < 2.72


def fold3_calls(n_leaves: int) -> int:
    """Exact compression count for 3-ary/2-ary Fold3 (3-ary triples, trailing singleton promoted, 2-ary root)."""
    cur, calls = n_leaves, 0
    while cur > 1:
        if cur == 2:
            calls += 1
            cur = 1
        else:
            q, r = divmod(cur, 3)
            calls += q
            cur = q + r
    return calls


FOLD3_OTK = fold3_calls(L_WOTS)      # 48 -> 16 -> 6 -> 2 -> 1 (24 calls)
FOLD3_COMMIT = fold3_calls(K_FORS)   # 16 -> 6 -> 2 -> 1 (8 calls)
WOTS_PRF = L_WOTS // 2
WOTS_PUB = L_WOTS * (W_WOTS - 1) + FOLD3_OTK
WOTS_LEAF = WOTS_PRF + WOTS_PUB
KG_PRF = (1 << HEIGHTS[-1]) * WOTS_PRF
KG_PUB = (1 << HEIGHTS[-1]) * WOTS_PUB + ((1 << HEIGHTS[-1]) - 1)
KG_COMPS = KG_PRF + KG_PUB
FORS_PRF = K_FORS * (T_LEAVES // 2)
FORS_PUB = K_FORS * (T_LEAVES + (T_LEAVES - 1)) + FOLD3_COMMIT
FORS_COMPS = FORS_PRF + FORS_PUB
LOW_PRF = sum((1 << h) * WOTS_PRF for h in HEIGHTS[:-1])
LOW_PUB = sum((1 << h) * WOTS_PUB + ((1 << h) - 1) for h in HEIGHTS[:-1])
LOW_SUBTREES = LOW_PRF + LOW_PUB
TOP_ACT_SIGN = WOTS_PRF + L_WOTS * (W_WOTS - 1) - SIGMA_WOTS
SIGN_FIXED = 6 + FORS_COMPS + LOW_SUBTREES + TOP_ACT_SIGN + WOTS_LEAF
C128 = K_FORS + K_FORS * A_FORS + FOLD3_COMMIT + D_LAYERS * FOLD3_OTK + H_TOTAL + D_LAYERS * SIGMA_WOTS
W128 = K_FORS + D_LAYERS * L_WOTS
V_BASE = 4 + C128  # 1 KDF_VK + 2 KDF_MSG + 1 H_SUBSET + C128 (Verify = V_BASE + c_M)
SIGN_VER_FIXED = SIGN_FIXED + V_BASE
WIRE_BYTES = 32 + K_FORS * (1 + A_FORS) * 16 + D_LAYERS * L_WOTS * 16 + H_TOTAL * 16
V_VIS_BASE = KG_PUB
V_VIS_PER_SIGN = FORS_PUB + LOW_PUB
Q1_PRIME_BASE = KG_PRF
Q1_PRIME_PER_SIGN = FORS_PRF + LOW_PRF + 1  # +1 for KDF_SALT (memoized KeyGen layer-3 PRF)
W_PRF_EXEC = FORS_PRF + LOW_PRF + 2 * WOTS_PRF  # executed PRF_PAIR tuples per sign (incl. layer-3 active+sib)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def sqrt_up(x: F, precision: int = 384) -> F:
    """Exact-rational upper enclosure (>= sqrt(x))."""
    x = F(x)
    scale = 1 << precision
    num = x.numerator * scale * scale
    den = x.denominator
    k = isqrt(num // den)
    k += k * k * den != num
    check(k * k * den >= num and (k == 0 or (k - 1) ** 2 * den < num), "sqrt enclosure")
    return F(k, scale)


def exact_floor_neg_log2_x100(val: F) -> int:
    """Certifies integer m = floor(-100*log2(val)) for 0 < val < 1; returns 0 (capped) when val >= 1."""
    check(val > 0, "positive probability")
    if val >= 1:
        return 0
    num, den = val.numerator, val.denominator
    k = max(0, den.bit_length() - num.bit_length() - 1)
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
    """Exact-rational dyadic upper enclosure (>= v)."""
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
    """Exact-rational upper enclosure (>= exp(-x)): degree-20 alternating Taylor for x <= 4,
    reciprocal positive Taylor sum + rounded powering + quadratic remainder for x > 4."""
    check(x >= 0, "x >= 0")
    if x == 0:
        return F(1)
    scale = 1 << 40
    x_lb = F((x.numerator * scale) // x.denominator, scale)
    if x_lb == 0:
        return F(1)
    if x_lb <= F(4):
        s, term = F(0), F(1)
        for j in range(21):
            s += term
            term = -term * x_lb / (j + 1)
        check(s > 0, "taylor positive")
        return round_up_sig(s, 128)
    q_int = int(x_lb)
    rem = x_lb - q_int
    e_lb = sum(F(1, factorial(j)) for j in range(21))
    e_inv_dyad = round_up_sig(F(1) / e_lb, 128)
    res, b, e = F(1), e_inv_dyad, q_int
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


def avg_itsr_u1_exact(n_val: int, alpha: F, c: int = 80, indep_trees: bool = True) -> F:
    c_eff = min(n_val, c)
    if indep_trees:
        total, bt = F(0), F(1)
        for r in range(1, c_eff + 1):
            bt = bt * (n_val - r + 1) * alpha / r
            e_ub = exp_neg_ub(alpha * (n_val - r))
            total = round_up_sig(total + bt * e_ub * round_up_sig(p_indep_frac(r), 256), 256)
        if c_eff < n_val:
            bt_next = bt * (n_val - c_eff) * alpha / (c_eff + 1)
            total = round_up_sig(total + bt_next, 256)
        return total
    total, bt, prev_p = F(0), F(1), F(0)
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
def avg_itsr_multi_user(U: int, n_val: int = Q_CAP) -> F:
    if U == 1:
        return avg_itsr_u1_exact(n_val, F(1, M_BINS), c=80, indep_trees=True)

    delta = 1 << 22
    n_p = n_val + delta
    lam_p = F(n_p, M_BINS)
    pois_err = exp_neg_ub(F(delta * delta, 2 * n_p))
    if n_val == Q_CAP:
        check(exact_floor_neg_log2_x100(pois_err) >= 126847, "Poisson lower-tail error must be < 2^-1268.47")
    e_neg_lam_ub = exp_neg_ub(lam_p)

    c_cut = 65
    tot = U * pois_err
    for r in range(1, c_cut + 1):
        s_tail = F(0)
        term = (lam_p ** r) / factorial(r)
        for j in range(r, r + 16):
            s_tail += term
            term = term * lam_p / (j + 1)
        check(lam_p < r + 17, "Poisson geometric remainder ratio must be < 1")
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
                if U * (nu / diff) * exp_neg_ub(X) <= target:
                    b = mid
                else:
                    a = mid + 1
            m0 = a
            diff = F(m0) - nu
            e_max = F(m0) + U * (nu / diff) * exp_neg_ub((diff * diff) / (F(m0) + nu))
        else:
            e_max, t_m = F(0), nu
            for m in range(1, 70):
                e_max += min(F(1), U * t_m)
                t_m = t_m * nu / (m + 1)
            check(nu < 71, "small-nu geometric remainder ratio must be < 1")
            e_max += U * t_m / (F(1) - nu / 71)
        tot = round_up_sig(tot + (dp / M_BINS) * round_up_sig(e_max, 256), 256)

    q_tail_ub = (lam_p ** (c_cut + 1)) / factorial(c_cut + 1)
    tot = round_up_sig(tot + (F(1) - p_max_frac(c_cut)) * U * q_tail_ub, 256)
    return tot


def thm2_classical(qc: int, qs: int, cm: int) -> tuple[F, F, F, F]:
    q0 = qc + 4 + cm
    R1 = 3 + qs * (2 * cm + 3)
    Rpriv = 2 + qs * (1 + cm)
    A1 = avg_itsr_multi_user(1, Q_CAP) if qs == Q_CAP else avg_itsr_u1_exact(qs, F(1, M_BINS), 180, True)
    t128 = F(2 * qc + C128 + W128, N)
    tfors = F(qc + 1, 1) * A1
    t256 = F(
        comb(R1, 2) + 2 * R1 + qs * qs * (cm + 2)
        + q0 * (Rpriv + qs * (cm + 2) + 3) + qs * (cm + 3) * qc,
        D,
    )
    return t128, tfors, t256, min(F(1), t128 + tfors + t256)


def cor4_mu_classical(U: int, qc: int, s: int, cm: int, n_val: int = Q_CAP) -> tuple[F, F, F, F, F]:
    q0 = qc + 4 + cm
    RU = 3 * U + s * (2 * cm + 3)
    Rpriv = 2 * U + s * (1 + cm)
    A_U = avg_itsr_multi_user(U, n_val)
    tpk = F(comb(U, 2), N)
    t128 = F(2 * qc + C128 + W128, N)
    tfors = F(qc + 1, 1) * A_U
    t256 = F(
        comb(RU, 2) + 2 * U * RU + s * s * (cm + 2)
        + q0 * (Rpriv + s * (cm + 2) + 3 * U) + s * (cm + 3) * qc,
        D,
    )
    return tpk, t128, tfors, t256, min(F(1), tpk + t128 + tfors + t256)


def thm5_sharp(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    check(1 <= U and 0 <= s <= U * n_val and Q >= 0 and cm >= 1, "caps")
    q = Q + V_BASE + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_val)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + 2 * U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (s * (cm + 2) + 3 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


def thm5_short(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    q = Q + V_BASE + cm
    q0 = Q + 4 + cm
    R = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_val)
    return min(
        F(1),
        F(comb(U, 2) + 10 * q * q, N)
        + 5 * q * q * A_U
        + F(2 * R * R + 64 * q0 * q0 * R + 110 * R * R * Q, D),
    )


def thm_c1_sharp(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    q = Q + V_BASE + cm
    q0 = Q + 4 + cm
    R_priv = 2 * U + s * (1 + cm)
    R_res = 3 * U + s * (2 * cm + 3)
    A_U = avg_itsr_multi_user(U, n_val)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + 2 * U * R_res + s * s * (cm + 2), D)
    L_msg = F(4 * q0 * q0 * (R_res + 2 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A_U + L_msg
    e0 = 2 * s * (5 + 2 * cm) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)


# Theorem C.1 shares the identical 3-term summary upper bound `thm5_short` (via the
# tighter algebraic check `7/6 * 4 * 5/3 + 56 <= 64` verified in section 0b below).


def ai_qrom_single(S_adv: int, n_val: int, s: int, Q: int, cm: int) -> F:
    r = max(1, S_adv)
    if r > N // 2:
        raise ValueError(f"r={r} exceeds Theorem D.3 domain N//2={N // 2}")
    q = Q + V_BASE + cm
    q0 = Q + 4 + cm
    R_priv = 2 + s * (1 + cm)
    R_res = 3 + s * (2 * cm + 3)
    A1 = avg_itsr_multi_user(1, n_val)
    M_prev = (r - 1) * (q + R_res + 2)
    K_prev = (r - 1) * (q + (KG_COMPS + 1) + s * (SIGN_VER_FIXED + 3 * cm))
    delta_seed = F((r - 1) * (q + R_res), N - (r - 1))
    delta_kv = F(M_prev, D)
    b1 = F(comb(R_res, 2) + 2 * R_res + s * s * (cm + 2), D)
    m_j = s * (cm + 2) + 3
    eta0 = F(K_prev * (s * (cm + 2) + 1), D) + F(K_prev, N - (r - 1)) + F(K_prev, N * (N - (r - 1)))
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + E_UB * q0 * sqrt_up(F(10 * m_j, D)) + sqrt_up(F(1, D))) ** 2)
    L_ai = F(4 * q * q, N) + (2 * q + sqrt_up(F(C128))) ** 2 / N + 4 * q * q * A1 + p_msg
    e_ai = 2 * (2 + s * (5 + 2 * cm)) * sqrt_up(F(Q + M_prev, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    p_j = min(
        F(1),
        (sqrt_up(min(F(1), L_ai + b1)) + e_ai + sqrt_up(min(F(1), delta_kv)) + sqrt_up(min(F(1), delta_seed))) ** 2,
    )
    return min(F(1), F(r - 1, N) + 2 * p_j)


if __name__ == "__main__":
    # 0a. Verify all architectural constants derived from layer sizes, HC8, FORS, and Fold3 recurrence
    check((FOLD3_OTK, FOLD3_COMMIT, WOTS_LEAF, WOTS_PUB) == (24, 8, 384, 360), "Fold3 / WOTS counts")
    check((KG_PRF, KG_PUB, KG_COMPS) == (393216, 5914623, 6307839), "KeyGen counts")
    check((FORS_PRF, FORS_PUB, FORS_COMPS) == (8192, 32760, 40952), "FORS counts")
    check((LOW_PRF, LOW_PUB, LOW_SUBTREES) == (9216, 138621, 147837), "Lower-subtree counts")
    check((TOP_ACT_SIGN, SIGN_FIXED, C128, W128, V_BASE, SIGN_VER_FIXED) == (252, 189431, 747, 208, 751, 190182), "Sign/Verify counts")
    check((WIRE_BYTES, V_VIS_BASE, V_VIS_PER_SIGN) == (6480, 5914623, 171381), "Wire & visited-tweak counts")
    check((Q1_PRIME_BASE, Q1_PRIME_PER_SIGN, W_PRF_EXEC) == (393216, 17409, 17456), "PRF_PAIR counts")

    # 0b. Verify algebraic summary constants in exact rationals (for all q >= 752)
    check(C128 * 729 < 752 * 752, "sqrt(C128) < q/27 for all q >= 752")
    check(F(7, 6) * (4 + (2 + F(1, 27)) ** 2) < 10, "Thm 5 1/N coeff < 10")
    check(F(7, 6) * 4 < 5, "A_U coeff < 5")
    check(F(7, 6) * (F(1, 2) + F(2, 3) + F(3, 25)) <= 2, "R^2 coeff <= 2")
    check(F(7, 6) * 4 + 56 <= 64, "Thm 5 q0^2 R coeff <= 64")
    check(F(7, 6) * 4 * F(5, 3) + 56 <= 64, "Thm C.1 q0^2 R coeff <= 64")
    check(56 * F(49, 25) <= 110, "R^2 Q coeff <= 110")

    # Virtual-structure size q_2 for Theorem 1 (public 06..0A calls across entire virtual tree)
    N_wots = sum(1 << s for s in (35, 28, 21, 14))
    q3_fors = M_BINS * K_FORS * T_LEAVES                 # 06 FORS_LEAF
    q3_step = N_wots * L_WOTS                            # 48 chains per WOTS key
    q3_wots = q3_step * (W_WOTS - 1)                     # 07 CHAIN_STEP (7 steps/chain)
    q_fors_nodes = M_BINS * (K_FORS * (T_LEAVES - 1) + FOLD3_COMMIT)  # 09 FORS NODE + 8-call 0A H_COMMIT_NODE
    q_ht_internal = sum((1 << (H_TOTAL - sum(HEIGHTS[:l + 1]))) * ((1 << HEIGHTS[l]) - 1) for l in range(D_LAYERS))
    check(q_ht_internal == M_BINS - 1, "HT internal nodes telescope to 2^35 - 1")
    q2_exact = q3_fors + q3_wots + q_fors_nodes + FOLD3_OTK * N_wots + q_ht_internal
    check(N_wots == 34630287360, "N_wots exact")
    check(q2_exact == 1138126292123647, "q_2 exact")
    check(q2_exact < q3_fors + q3_wots + q_fors_nodes + (FOLD3_OTK + 1) * N_wots, "Thm 1 q_2 upper bound")
    q2_bits = exact_floor_neg_log2_x100(F(1, q2_exact))
    check(q2_bits == 5001, "floor(100*log2(q_2)) == 5001")
    check(q2_exact ** 200 > (1 << 10003) and q2_exact ** 200 < (1 << 10005), "nearest-hundredth check: 50.015 < log2(q_2) < 50.025 (2^50.02)")
    print(f"Theorem 1 virtual-structure size q_2 = {q2_exact} (floor 2^{fmt_x100(q2_bits)}, certified nearest 2^50.02)")

    print("\n=== Section 4.1: Exact-Rational Averaged-ITSR Occupancy Floors (q_s = 10^10) ===")
    expected_occ = [
        ("U=1, n=10^10, exact i.i.d.",             avg_itsr_multi_user(1, Q_CAP), 13751),
        ("U=2^10, n=10^10, exact cum-Pois",        avg_itsr_multi_user(1 << 10, Q_CAP), 13684),
        ("U=2^20, n=10^10, exact cum-Pois",        avg_itsr_multi_user(1 << 20, Q_CAP), 13562),
        ("U=2^30, n=10^10, exact cum-Pois",        avg_itsr_multi_user(1 << 30, Q_CAP), 13340),
        ("U=2^40, n=10^10, exact cum-Pois",        avg_itsr_multi_user(1 << 40, Q_CAP), 13081),
        ("U=1, n=10^10, alpha=1.01*2^-35 (i.i.d.)", avg_itsr_u1_exact(Q_CAP, F(101, 100 * M_BINS), 80, True), 13744),
        ("U=1, n=10^10, alpha=1.10*2^-35 (i.i.d.)", avg_itsr_u1_exact(Q_CAP, F(11, 10 * M_BINS), 80, True), 13678),
        ("U=1, n=10^10, cond-only alpha=2^-35",     avg_itsr_u1_exact(Q_CAP, F(1, M_BINS), 80, False), 13711),
        ("U=1, n=2*10^10, exact i.i.d.",           avg_itsr_u1_exact(2 * Q_CAP, F(1, M_BINS), 90, True), 13185),
        ("U=1, n=3*10^10, exact i.i.d.",           avg_itsr_u1_exact(3 * Q_CAP, F(1, M_BINS), 95, True), 12811),
        ("U=1, n=4*10^10, exact i.i.d.",           avg_itsr_u1_exact(4 * Q_CAP, F(1, M_BINS), 100, True), 12525),
        ("U=1, n=16*10^10, exact i.i.d.",          avg_itsr_u1_exact(16 * Q_CAP, F(1, M_BINS), 130, True), 10842),
        ("U=1, n=36*10^10 (360B), exact i.i.d.",   avg_itsr_u1_exact(36 * Q_CAP, F(1, M_BINS), 180, True), 9616),
    ]
    for label, val, exp_x100 in expected_occ:
        got = exact_floor_neg_log2_x100(val)
        check(got == exp_x100, f"Table 2 mismatch for {label}: got {got}, expected {exp_x100}")
        print(f"  {label:42s}: {fmt_x100(got)} b")

    # Classical overrun inverse leading coeff check at 360B (|M| <= 1 MiB)
    qs_over = 360_000_000_000
    cm_1m = 17407
    lead_over = F(2, N) + avg_itsr_u1_exact(qs_over, F(1, M_BINS), 180, True) + F(
        (2 + qs_over * (1 + cm_1m)) + qs_over * (cm_1m + 2) + 3 + qs_over * (cm_1m + 3), D
    )
    check(exact_floor_neg_log2_x100(lead_over) == 9616, "360B overrun inv leading coeff must be 2^96.16")
    print(f"  Classical inv leading coeff @ 360B, 1 MiB : 2^{fmt_x100(exact_floor_neg_log2_x100(lead_over))} (== 2^96.16)")

    print("\n=== Section 4.3: Theorem 2 Classical Ideal-f_B3 Ledger (q_s = 10^10) ===")
    expected_thm2 = [
        (64, 1, 6299, 7351, 15561, 6299),
        (64, 17407, 6299, 7351, 14310, 6299),
        (80, 1, 4699, 5751, 13961, 4699),
        (96, 1, 3099, 4151, 12361, 3099),
        (112, 1, 1499, 2551, 10761, 1499),
        (120, 1, 699, 1751, 9961, 699),
        (120, 17407, 699, 1751, 8710, 699),
        (124, 1, 299, 1351, 9561, 299),
        (126, 1, 99, 1151, 9361, 99),
        (126, 17407, 99, 1151, 8110, 99),
    ]
    for qc_exp, cm, e128, efors, e256, etot in expected_thm2:
        t128, tfors, t256, tot = thm2_classical(1 << qc_exp, Q_CAP, cm)
        check(exact_floor_neg_log2_x100(t128) == e128, f"Table 3 128b mismatch at 2^{qc_exp}, cm={cm}")
        check(exact_floor_neg_log2_x100(tfors) == efors, f"Table 3 FORS mismatch at 2^{qc_exp}, cm={cm}")
        check(exact_floor_neg_log2_x100(t256) == e256, f"Table 3 256b mismatch at 2^{qc_exp}, cm={cm}")
        check(exact_floor_neg_log2_x100(tot) == etot, f"Table 3 TOT mismatch at 2^{qc_exp}, cm={cm}")
        print(f"  q_c=2^{qc_exp:3d} cm={cm:5d}: 128b={fmt_prob(t128):>10}  FORS={fmt_prob(tfors):>10}  256b={fmt_prob(t256):>11}  TOT={fmt_prob(tot):>10}")

    # Corollary 4 direct multi-user classical ledger (U = 2^40, s = 2^40 * 10^10, |M| <= 1 MiB)
    for qc_exp, cm, e_mu in [(64, 17407, 4899), (80, 1, 4659)]:
        _, _, _, _, mu_tot = cor4_mu_classical(1 << 40, 1 << qc_exp, (1 << 40) * Q_CAP, cm)
        check(exact_floor_neg_log2_x100(mu_tot) == e_mu, f"Corollary 4 MU mismatch at q_c=2^{qc_exp}, cm={cm}")
        print(f"  Cor 4 U=2^40 q_c=2^{qc_exp} cm={cm}: TOT={fmt_prob(mu_tot)}")

    print("\n=== Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 QROM Ledger (n = 10^10) ===")
    cases = [
        (1, Q_CAP, Q_CAP, 0, 1, 10586, 10556),
        (1, Q_CAP, Q_CAP, 1 << 40, 1, 4499, 4467),
        (1, Q_CAP, Q_CAP, 1 << 40, 17407, 4499, 4467),
        (1, Q_CAP, Q_CAP, 1 << 48, 1, 2899, 2867),
        (1, Q_CAP, Q_CAP, 1 << 60, 1, 499, 467),
        (1024, Q_CAP, 1024 * Q_CAP, 1 << 40, 1, 4499, 4467),
        (1 << 20, Q_CAP, (1 << 20) * Q_CAP, 1 << 40, 1, 4499, 4467),
        (1 << 40, Q_CAP, (1 << 40) * Q_CAP, 0, 1, 4900, 4900),
        (1 << 40, Q_CAP, (1 << 40) * Q_CAP, 1 << 40, 1, 4481, 4451),
        (1 << 40, Q_CAP, (1 << 40) * Q_CAP, 1 << 48, 1, 2890, 2857),
    ]
    for U, n_val, s_tot, Q, cm, esh, est in cases:
        sh, st = thm5_sharp(U, n_val, s_tot, Q, cm), thm5_short(U, n_val, s_tot, Q, cm)
        check(sh <= st, f"Thm 5 short < sharp at {U},{Q},{cm}")
        check(exact_floor_neg_log2_x100(sh) == esh, f"Table 4 sharp mismatch at {U},{Q},{cm}")
        check(exact_floor_neg_log2_x100(st) == est, f"Table 4 summary mismatch at {U},{Q},{cm}")
        ch = thm_c1_sharp(U, n_val, s_tot, Q, cm)
        check(sh <= ch <= st, f"Expected Thm5_sharp <= ThmC1_sharp <= shared_summary at {U},{Q},{cm}")
        check(exact_floor_neg_log2_x100(ch) == esh, f"Thm C.1 sharp differs from Table 4 at {U},{Q},{cm}")
        print(f"  U={U:>13} s={U}*10^10 Q={Q:>20} c={cm:>5}  Thm5 {fmt_prob(sh):>11}/{fmt_prob(st):>11}  Corr {fmt_prob(ch):>11}")

    print("\n=== Appendix D: Theorem D.3 AI-QROM Ledger (U=1, n=s=10^10, Q=2^40, c_max=1) ===")
    for S_adv, eai in [(1 << 40, 3616), (1 << 50, 2617), (1 << 60, 1617)]:
        p = ai_qrom_single(S_adv, Q_CAP, Q_CAP, 1 << 40, 1)
        check(exact_floor_neg_log2_x100(p) == eai, f"Appendix D AI-QROM mismatch at S_adv=2^{S_adv.bit_length()-1}")
        print(f"  S_adv=2^{S_adv.bit_length()-1:<2}  AI-QROM bound {fmt_prob(p):>11}")

    # Appendix B tightened full-budget EO ledger sanity checks (s = 10^10, short-message 3-pass cached Sign)
    sigma_hon = (KG_COMPS + 1) + Q_CAP * (SIGN_VER_FIXED + 3)
    N08 = (1 << 14) + 384 * Q_CAP
    check(exact_floor_neg_log2_x100(F(1, sigma_hon)) == 5075, "sigma_hon floor 50.75 (~50.76 nearest)")
    for qc_val, exp_eo in [(0, 5097), (1 << 40, 3265), (1 << 60, 518)]:
        q_ext = qc_val + (V_BASE + 1)
        sig_tot = sigma_hon + q_ext
        eo_bound = (
            thm2_classical(qc_val, Q_CAP, 1)[3]
            + F(6 * q_ext * (q_ext + 1) + 24 * q_ext * sigma_hon + 9 * sigma_hon + (q_ext + 4 * Q_CAP) * (q_ext + N08), N)
            + F(q_ext * (q_ext + Q_CAP) * Q_CAP, 1 << 195)
            + F(comb(sig_tot, 2) + 3 * sig_tot * (sig_tot + 1) + (Q_CAP + 1) * (qc_val + 2 * Q_CAP + 3) + 6144 * N08 * N08, D)
        )
        check(exact_floor_neg_log2_x100(eo_bound) == exp_eo, f"Appendix B tightened EO ledger mismatch at q_c={qc_val}: got {exact_floor_neg_log2_x100(eo_bound)}, expected {exp_eo}")

    # Appendix D.2 classical AI-ROM sanity check (S_adv = 2^40, q_c = 2^64, s = 10^10, cm = 1)
    r_d2 = 1 << 40
    sig_d2 = (1 << 64) + (KG_COMPS + 1) + Q_CAP * (SIGN_VER_FIXED + 3) + (V_BASE + 1)
    R_res_1 = 3 + Q_CAP * 5
    ai_rom_d2 = F(r_d2 - 1, N) + 2 * (
        thm2_classical(1 << 64, Q_CAP, 1)[3]
        + F((r_d2 - 1) * ((1 << 64) + (V_BASE + 1) + R_res_1), N - (r_d2 - 1))
        + F((r_d2 - 1) * sig_d2 * (sig_d2 + 1), D)
    )
    check(exact_floor_neg_log2_x100(ai_rom_d2) == 2299, "Appendix D.2 AI-ROM sanity check at S=2^40, q_c=2^64")

    # Section 5.3 relocation-term dominance & extreme-regime checks (U = 2^40, s = 2^40*10^10, Q = 2^40)
    U40, s40, Q40 = 1 << 40, (1 << 40) * Q_CAP, 1 << 40
    q40, q0_40 = Q40 + V_BASE + 1, Q40 + 5
    R_res40, R_priv40 = 3 * U40 + 5 * s40, 2 * U40 + 2 * s40
    A_U40 = avg_itsr_multi_user(U40, Q_CAP)
    b40 = F(comb(R_res40, 2) + 2 * U40 * R_res40 + 3 * s40 * s40, D)
    L40 = (F(4 * q40 * q40, N) + (2 * q40 + sqrt_up(F(C128))) ** 2 / N + 4 * q40 * q40 * A_U40
           + F(4 * q0_40 * q0_40 * (3 * s40 + 3 * U40), D))
    L40_lo = (F(4 * q40 * q40, N) + F(4 * q40 * q40, N) + 4 * q40 * q40 * A_U40
              + F(4 * q0_40 * q0_40 * (3 * s40 + 3 * U40), D))
    # 256-bit relocation e0 accounts for ~0.27% of sqrt(L+b); summary 256-bit term / (10 q^2 / N) ~ 8.9e-5
    # Two-sided exact-rational certificate:
    #   lower check: e0_lo^2 / (L40 + b40)     > 0.0025^2  (uses upper denominator L40 + b40)
    #   upper check: e0_hi^2 / (L40_lo + b40)  < 0.0029^2  (uses genuine lower denominator L40_lo + b40)
    sqrt_QD40_exact = F(1, 1 << 108)  # Q40 / D = 2^40 / 2^256 = 2^-216 is an exact square
    check(sqrt_QD40_exact * sqrt_QD40_exact == F(Q40, D), "Q40/D exact square root check")
    e0_hi = 2 * s40 * 7 * sqrt_QD40_exact + 2 * q0_40 * sqrt_up(F(R_priv40, D))
    e0_lo = 2 * s40 * 7 * sqrt_QD40_exact
    check(e0_lo * e0_lo > (F(25, 10000) ** 2) * (L40 + b40), "e0/sqrt(L+b) lower bound failed (must exceed 0.25%)")
    check(e0_hi * e0_hi < (F(29, 10000) ** 2) * (L40_lo + b40), "e0/sqrt(L+b) upper bound failed (must stay below 0.29%)")
    sum256_40 = F(2 * R_res40 * R_res40 + 64 * q0_40 * q0_40 * R_res40 + 110 * R_res40 * R_res40 * Q40, D)
    sum_ratio = sum256_40 / F(10 * q40 * q40, N)
    check(F(85, 1000000) < sum_ratio < F(93, 1000000), f"Expected ~8.9e-5 summary ratio, got {float(sum_ratio):.3e}")
    # Extreme regime c_max = 17,407: squared first relocation term (2 * s * (5 + 2*cm) * sqrt(Q/D))^2 <= 2^-37.38 (~2^-37.39)
    e0_first_sq_1m = F(4 * (s40 * (5 + 2 * 17407)) ** 2 * Q40, D)
    check(exact_floor_neg_log2_x100(e0_first_sq_1m) == 3738, "Extreme regime squared first relocation term floor 37.38 (~37.39 nearest)")

    # Admissible uniform-on-B biased-router lower-bound regression test (same router on fresh trial; alpha = 1.10 * 2^-35)
    B_bias = (10 * M_BINS + 10) // 11
    lb_cov = F(0)
    for l_load in range(1, 21):
        p_bin_lb = F(B_bias - Q_CAP, B_bias) * F(comb(Q_CAP, l_load)) * (F(1, B_bias) ** l_load)
        p_hit = (F(1) - F(T_LEAVES - 1, T_LEAVES) ** l_load) ** K_FORS
        lb_cov += p_bin_lb * p_hit
    ub_110 = avg_itsr_u1_exact(Q_CAP, F(11, 10 * M_BINS), 80, True)
    # Direct mathematical regression: summing loads 1..20 puts lb_cov strictly above (B_bias/M_BINS)*ub_110,
    # directly refuting any spurious B/M (< 0.91) prefactor in the routing-bias upper bound!
    check(F(B_bias, M_BINS) * ub_110 < lb_cov < ub_110, "Biased-router regression failed: expected (B/M)*ub < lb < ub")

    print("\nALL BLINCS-128 (PID = 0x5F, q_s = 10^10) EXACT-RATIONAL SECURITY CERTIFICATES PASSED.")
