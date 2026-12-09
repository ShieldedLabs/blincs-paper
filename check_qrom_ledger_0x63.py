#!/usr/bin/env python3
"""Exact-rational arithmetic upper-enclosure verification for BLINCS-128 (PID = 0x63):
BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16.

Certifies in exact Python Fractions (zero floating-point rounding):
  - All 13 structured 58-bit BLAKE3 counter-tweak layouts (0x1..0xD, t < 2^58, zero overlap),
  - Exact 6,520-byte wire format (with 24 B pk_seed in sig, 32 B vk = K_V),
  - Exact 64 B XOF PRF compression counts (KeyGen, Sign, Verify) and WOTS+C slice |S_{64,4,72}|,
  - Theorem 1 & Appendix E target/query counts (including 256-bit m-sec on 0x1 K_V),
  - Section 4.1: exact single-user averaged-ITSR floor (with 8-bit FORS grinding) and
    exact cumulative-Poissonization multi-user floor up to U = 10^15, plus routing-bias & budget curve,
  - Section 4.3: Theorem 2 classical ideal-compression ledger and Corollary 4 multi-user points
    (pairwise-distinct 192-bit pk_seed everywhere: a_1(10^15) = 2^-93.34, no bucket multiplicity!),
  - Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 sharp and 3-term summary bounds,
  - Appendix B: full-budget EO ledger points (s = 10^9, q_c = 0, 2^40, 2^60),
  - Appendix D: Theorem D.3 AI-QROM sample evaluations (S_adv = 2^40, 2^50, 2^60).
"""
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, isqrt, log2

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

N, P_SEED_SPACE, D = 1 << 128, 1 << 192, 1 << 256
HEIGHTS = (7, 8, 16)
H_TOTAL = sum(HEIGHTS)          # 31
D_LAYERS = len(HEIGHTS)         # 3
M_BINS = 1 << H_TOTAL           # 2^31
A_FORS = 10
T_LEAVES = 1 << A_FORS          # 1,024
K_FORS = 16
GF_BITS = 8
GF_INV = 1 << GF_BITS           # 256
W_WOTS = 4
L_WOTS = 64
SIGMA_WOTS = 72
CTR_W_BITS = 21
Q_CAP = 10 ** 9
PID = 0x63

# 4-ary single-block folds: 64 -> 16 -> 4 -> 1 (21); 16 -> 4 -> 1 (5)
FOLD4_OTK = 16 + 4 + 1
FOLD4_COMMIT = 4 + 1
assert (FOLD4_OTK, FOLD4_COMMIT) == (21, 5)

# Compression counts with 64 B XOF PRF (4 x 16 B per compression for 0x4 and 0x8)
WOTS_PRF = L_WOTS // 4                                             # 16 (0x8, 64 B XOF)
WOTS_PUB = L_WOTS * (W_WOTS - 1) + FOLD4_OTK                       # 64*3 + 21 = 213
WOTS_LEAF = WOTS_PRF + WOTS_PUB                                    # 229
KG_PRF = (1 << HEIGHTS[-1]) * WOTS_PRF                             # 1,048,576
KG_PUB = (1 << HEIGHTS[-1]) * WOTS_PUB + ((1 << HEIGHTS[-1]) - 1)  # 14,024,703
KG_TREE = KG_PRF + KG_PUB                                          # 15,073,279
KG_COMPS = KG_TREE + 1                                             # 15,073,280 (+1 for vk = K_V)
FORS_PRF = K_FORS * (T_LEAVES // 4)                                # 4,096 (0x4, 64 B XOF)
FORS_PUB = K_FORS * (T_LEAVES + (T_LEAVES - 1)) + FOLD4_COMMIT     # 32,757
FORS_COMPS = FORS_PRF + FORS_PUB                                   # 36,853
LOW_PRF = sum((1 << h) * WOTS_PRF for h in HEIGHTS[:-1])           # 6,144
LOW_PUB = sum((1 << h) * WOTS_PUB + ((1 << h) - 1) for h in HEIGHTS[:-1])  # 82,174
LOW_SUBTREES = LOW_PRF + LOW_PUB                                   # 88,318
TOP_ACT_SIGN = WOTS_PRF + L_WOTS * (W_WOTS - 1) - SIGMA_WOTS       # 136
SIGN_NONGRIND_BASE = 2 + FORS_COMPS + LOW_SUBTREES + TOP_ACT_SIGN + WOTS_LEAF  # 125,538 (+ 2 c_M = 125,540 on 64 B)
C128 = K_FORS + K_FORS * A_FORS + FOLD4_COMMIT + D_LAYERS + D_LAYERS * SIGMA_WOTS + D_LAYERS * FOLD4_OTK + H_TOTAL
W128 = K_FORS + D_LAYERS * L_WOTS                                  # 208
V_BASE = 3 + C128                                                  # 497 (Verify = 497 + c_M = 498 on 0..64 B)
WIRE_BYTES = 32 + 24 + 4 + 4 * D_LAYERS + (D_LAYERS + 1) * 16 + K_FORS * (1 + A_FORS) * 16 + D_LAYERS * L_WOTS * 16 + H_TOTAL * 16

assert (WOTS_LEAF, KG_PRF, KG_PUB, KG_TREE, KG_COMPS) == (229, 1048576, 14024703, 15073279, 15073280)
assert (FORS_PRF, FORS_PUB, FORS_COMPS, LOW_PRF, LOW_PUB, LOW_SUBTREES) == (4096, 32757, 36853, 6144, 82174, 88318)
assert (TOP_ACT_SIGN, SIGN_NONGRIND_BASE, C128, W128, V_BASE, WIRE_BYTES) == (136, 125538, 494, 208, 497, 6520)

def check_domain_packing(heights=HEIGHTS):
    h_tot = sum(heights)
    assert h_tot == 31
    max_j = (1 << h_tot) - 1
    max_tree = (1 << (h_tot - heights[0])) - 1          # 2^24 - 1
    max_h_ht = max(heights)                              # 16 (5 bits)
    max_u_ht = (1 << (max(heights) - 1)) - 1            # 2^15 - 1
    domains = {
        0x1: [("pid", 46, 0xFF)],
        0x2: [("pid", 46, 0xFF)],
        0x3: [("pid", 46, 0xFF), ("ctr_f", 0, (1 << 32) - 1)],
        0x4: [("pid", 46, 0xFF), ("j", 12, max_j), ("quad", 0, (K_FORS * T_LEAVES // 4) - 1)],
        0x5: [("j", 14, max_j), ("leaf", 0, K_FORS * T_LEAVES - 1)],
        0x6: [("j", 17, max_j), ("h", 13, A_FORS), ("u", 0, (K_FORS * T_LEAVES // 2) - 1)],
        0x7: [("j", 4, max_j), ("lvl", 2, 1), ("q", 0, 3)],
        0x8: [("pid", 46, 0xFF), ("l", 35, D_LAYERS - 1), ("gi", 4, max_j), ("quad", 0, WOTS_PRF - 1)],
        0x9: [("l", 39, D_LAYERS - 1), ("gi", 8, max_j), ("c", 2, L_WOTS - 1), ("step", 0, W_WOTS - 2)],
        0xA: [("l", 37, D_LAYERS - 1), ("gi", 6, max_j), ("lvl", 4, 2), ("q", 0, 15)],
        0xB: [("l", 44, D_LAYERS - 1), ("tree", 20, max_tree), ("h", 15, max_h_ht), ("u", 0, max_u_ht)],
        0xC: [("l", 52, D_LAYERS - 1), ("gi", 21, max_j), ("ctr_w", 0, (1 << CTR_W_BITS) - 1)],
        0xD: [("pid", 46, 0xFF)],
    }
    assert len(domains) == 13
    for dom, fields in domains.items():
        used = dom << 54
        assert (used >> 58) == 0 and (used >> 54) == dom
        for name, shift, maxv in fields:
            mask = ((1 << maxv.bit_length()) - 1) << shift
            assert (mask >> 54) == 0, f"dom 0x{dom:X} field {name} spills into dom nibble"
            assert (used & mask) == 0, f"dom 0x{dom:X} field {name} overlaps"
            used |= mask
        assert used < (1 << 58)
    assert ((K_FORS - 1) << (A_FORS - 2)) + ((T_LEAVES - 1) >> 2) == (K_FORS * T_LEAVES // 4) - 1
    assert ((K_FORS - 1) << A_FORS) + (T_LEAVES - 1) == K_FORS * T_LEAVES - 1
    assert max(((K_FORS - 1) << (A_FORS - h)) + ((T_LEAVES - 1) >> h) for h in range(1, A_FORS + 1)) == 8191
    assert max(((1 << hl) - 1) >> h for hl in heights for h in range(1, hl + 1)) == max_u_ht
    assert 4 * (WOTS_PRF - 1) + 3 == L_WOTS - 1

check_domain_packing()

def exact_wots_slice(length=L_WOTS, base=W_WOTS, target_sum=SIGMA_WOTS):
    dp = [0] * (target_sum + 1)
    dp[0] = 1
    for _ in range(length):
        ndp = [0] * (target_sum + 1)
        for s in range(target_sum + 1):
            if dp[s]:
                for d in range(base):
                    if s + d <= target_sum:
                        ndp[s + d] += dp[s]
        dp = ndp
    return dp[target_sum]

SLICE_WOTS = exact_wots_slice()
assert SLICE_WOTS == 410356077965267834847013187094862224
P_WOTS = F(SLICE_WOTS, N)
assert F(N, SLICE_WOTS) < 830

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

def avg_itsr_u1_raw(n_val: int, alpha: F, c: int = 120, indep_trees: bool = True) -> F:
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
def avg_itsr_multi_user_raw(U: int, n_val: int = Q_CAP) -> F:
    if U == 1:
        return avg_itsr_u1_raw(n_val, F(1, M_BINS), c=120, indep_trees=True)
    delta = 1 << 21
    n_p = n_val + delta
    lam_p = F(n_p, M_BINS)
    pois_err = exp_neg_ub(F(delta * delta, 2 * n_p))
    check(exact_floor_neg_log2_x100(pois_err) >= 316000, f"Poisson tail too large: {fmt_prob(pois_err)}")
    e_neg_lam_ub = exp_neg_ub(lam_p)
    c_cut = 110
    tot = U * pois_err
    for r in range(1, c_cut + 1):
        s_tail = F(0)
        term = (lam_p ** r) / factorial(r)
        for j in range(r, r + 24):
            s_tail += term
            term = term * lam_p / (j + 1)
        check(lam_p < r + 25, "Poisson ratio < 1")
        rem = term / (F(1) - lam_p / (r + 25))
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
            check(nu < 71, "small-nu ratio < 1")
            e_max += U * t_m / (F(1) - nu / 71)
        tot = round_up_sig(tot + (dp / M_BINS) * round_up_sig(e_max, 256), 256)
    q_tail_ub = (lam_p ** (c_cut + 1)) / factorial(c_cut + 1)
    tot = round_up_sig(tot + (F(1) - p_max_frac(c_cut)) * U * q_tail_ub, 256)
    return tot

def avg_itsr_eff(U: int, n_val: int = Q_CAP) -> F:
    return avg_itsr_multi_user_raw(U, n_val) / GF_INV

def pk_seed_event(U: int) -> F:
    """Pairwise-distinct 192-bit pk_seed event: a_1(U) = C(U, 2) / 2^192."""
    return F(comb(U, 2), P_SEED_SPACE)

def thm2_classical(qc: int, qs: int, cm: int):
    # +1 target on 0x1 K_V (256-bit m-sec) => 3 -> 4 in the 256-bit q_0 term
    q0 = qc + 3 + cm
    R1 = 2 + qs * (2 * cm + 2)
    Rpriv = 1 + qs * cm
    A1 = avg_itsr_eff(1, Q_CAP) if qs == Q_CAP else avg_itsr_u1_raw(qs, F(1, M_BINS), 600, True) / GF_INV
    t128 = F(2 * qc + C128 + W128, N)
    tfors = F(qc + 1, 1) * A1
    t256 = F(
        comb(R1, 2) + 2 * R1
        + q0 * (Rpriv + qs * (cm + 1) + 4) + qs * (cm + 2) * qc,
        D,
    )
    return t128, tfors, t256, min(F(1), t128 + tfors + t256)

def cor4_mu_classical(U: int, qc: int, s: int, cm: int, n_val: int = Q_CAP):
    q0 = qc + 3 + cm
    RU = 2 * U + s * (2 * cm + 2)
    Rpriv = U + s * cm
    A_U = avg_itsr_eff(U, n_val)
    tpk = pk_seed_event(U)
    t128 = F(2 * qc + C128 + W128, N)
    tfors = F(qc + 1, 1) * A_U
    t256 = F(
        comb(RU, 2) + 2 * U * RU
        + q0 * (Rpriv + s * (cm + 1) + 4 * U) + s * (cm + 2) * qc,
        D,
    )
    return tpk, t128, tfors, t256, min(F(1), tpk + t128 + tfors + t256)

def thm5_sharp(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    q0 = Q + 3 + cm
    q = Q + V_BASE + cm
    Rpriv = U + s * cm
    R = 2 * U + s * (2 * cm + 2)
    A_U = avg_itsr_eff(U, n_val)
    a = pk_seed_event(U)
    b = F(comb(R, 2) + 2 * U * R, D)
    L = F(4 * q * q, N) + (F(2 * q) + sqrt_up(F(C128))) ** 2 / N + F(4 * q * q) * A_U + F(4 * q0 * q0 * (s * (cm + 1) + 4 * U), D)
    e0 = F(2 * s * (4 + 2 * cm)) * sqrt_up(F(Q, D)) + F(2 * q0) * sqrt_up(F(Rpriv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0) ** 2)

def thm5_short(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    q0 = Q + 3 + cm
    q = Q + V_BASE + cm
    R = 2 * U + s * (2 * cm + 2)
    A_U = avg_itsr_eff(U, n_val)
    a = pk_seed_event(U)
    return min(F(1), a + F(10 * q * q, N) + F(5 * q * q) * A_U + F(2 * R * R + 45 * q0 * q0 * R + 105 * R * R * Q, D))

def thm_c1_sharp(U: int, n_val: int, s: int, Q: int, cm: int) -> F:
    q0 = Q + 3 + cm
    q = Q + V_BASE + cm
    Rpriv = U + s * cm
    R = 2 * U + s * (2 * cm + 2)
    A_U = avg_itsr_eff(U, n_val)
    a = pk_seed_event(U)
    b = F(comb(R, 2) + 2 * U * R, D)
    L_corr = F(4 * q * q, N) + (F(2 * q) + sqrt_up(F(C128))) ** 2 / N + F(4 * q * q) * A_U + F(4 * q0 * q0 * (R + 3 * U), D)
    e0 = F(2 * s * (4 + 2 * cm)) * sqrt_up(F(Q, D)) + F(2 * q0) * sqrt_up(F(Rpriv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L_corr + b)) + e0) ** 2)

# Verify short-form dominance inequalities for 0x63
assert F(7, 6) * (4 + (2 + F(1, 22)) ** 2) < 10 and C128 * 22 * 22 < (V_BASE + 1) ** 2
assert F(7, 6) * 4 < 5
assert F(7, 6) * (F(1, 2) + 1) < 2
assert F(7, 6) * 4 * 2 + F(35, 2) * 4 * F(1, 2) < 45
assert F(35, 3) * 4 * F(9, 4) <= 105

N_WOTS = sum(1 << (H_TOTAL - sum(HEIGHTS[:l])) for l in range(D_LAYERS))
assert N_WOTS == 2164326400

def ai_qrom_single(S_adv: int, n_val: int, s: int, Q: int, cm: int, B_f: int = 1 << 15, B_w: int = 1 << 17) -> F:
    r = max(1, S_adv)
    q = Q + V_BASE + cm
    q0 = Q + 3 + cm
    Rpriv1 = 1 + s * cm
    Rres1 = 2 + s * (2 * cm + 2)
    M_rm1 = (r - 1) * (q + Rres1 + 2)
    sign_cap = SIGN_NONGRIND_BASE + V_BASE + 3 * cm + B_f + 3 * B_w
    K_rm1 = (r - 1) * (q + KG_COMPS + s * sign_cap)
    delta_seed = F((r - 1) * (q + Rres1), P_SEED_SPACE - (r - 1))
    delta_kv = F(M_rm1, D)
    b1 = F(comb(Rres1, 2) + 2 * Rres1, D)
    eta0 = F(K_rm1 * (s * (cm + 1) + 1), D) + F(K_rm1, P_SEED_SPACE - (r - 1)) + F(K_rm1, P_SEED_SPACE * (N - (r - 1)))
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + F(272, 100) * q0 * sqrt_up(F(10 * (s * (cm + 1) + 4), D)) + sqrt_up(F(1, D))) ** 2)
    A1 = avg_itsr_eff(1, n_val)
    L_ai = F(4 * q * q, N) + (F(2 * q) + sqrt_up(F(C128))) ** 2 / N + F(4 * q * q) * A1 + p_msg
    e_ai = F(2 * (1 + s * (4 + 2 * cm))) * sqrt_up(F(Q + M_rm1, D)) + F(2 * q0) * sqrt_up(F(Rpriv1, D))
    p_cf = s * exp_neg_ub(F(B_f, GF_INV)) + N_WOTS * exp_neg_ub(P_WOTS * B_w)
    check(p_cf < F(1, 1 << 154), f"CapFail tail too large: {fmt_prob(p_cf)}")
    return min(F(1), F(r - 1, P_SEED_SPACE) + 2 * (sqrt_up(min(F(1), L_ai + b1 + p_cf)) + e_ai + sqrt_up(min(F(1), delta_kv)) + sqrt_up(min(F(1), delta_seed))) ** 2)

def eo_ledger(qc: int, s: int = Q_CAP, cm: int = 1) -> F:
    check(P_WOTS > F(1, 830), "P_wots > 1/830")
    check((1 << 18) * P_WOTS > 316, "k_w margin > 316")
    sig_hon = KG_COMPS + (1 << 16) + (1 << 18) + s * (SIGN_NONGRIND_BASE + 2 * cm + 2 * GF_INV + 2 * D_LAYERS * 830)
    p_eo_cap = exp_neg_ub(F(128)) + exp_neg_ub(F(158))
    check(p_eo_cap < F(1, 1 << 184), "p_eo_cap < 2^-184")
    qext = qc + V_BASE + cm
    sig = sig_hon + qext
    N0A = (1 << HEIGHTS[-1]) + sum(1 << h for h in HEIGHTS[:-1]) * s
    _, _, _, eps_suf = thm2_classical(qc, s, cm)
    t128 = F(6 * qext * (qext + 1) + 24 * qext * sig_hon + 5 * sig_hon + (qext + 2490 * s) * (qext + N0A), N)
    t189 = F(qext * (qext + s) * s, 1 << 189)
    t256 = F(comb(sig, 2) + 3 * sig * (sig + 1) + (s + 1) * (qc + 2 * s + 4) + 384 * N0A * N0A, D)
    return min(F(1), eps_suf + p_eo_cap + t128 + t189 + t256)

def main() -> None:
    ln2_ub = F(69314718056, 10 ** 11)
    p_f = F(1, GF_INV)
    check((1 << 32) * (p_f + p_f * p_f / 2) > 24250000 * ln2_ub, "FORS ctr_f exhaustion < 2^-24,250,000")
    check((1 << CTR_W_BITS) * (P_WOTS + P_WOTS * P_WOTS / 2) > F(3648, 1) * ln2_ub, "WOTS+C ctr_w exhaustion < 2^-3,648")
    q3_fors = M_BINS * K_FORS * T_LEAVES
    q3_wots = N_WOTS * L_WOTS * (W_WOTS - 1)
    q2_tcr = q3_fors + q3_wots + M_BINS * (K_FORS * (T_LEAVES - 1) + FOLD4_COMMIT) + (FOLD4_OTK + 1) * N_WOTS
    # Corollary 1 visited-structure public tweak bounds (derived from parameters)
    wots_pub = L_WOTS * (W_WOTS - 1) + FOLD4_OTK
    vis_top = (1 << HEIGHTS[-1]) * wots_pub + ((1 << HEIGHTS[-1]) - 1)
    vis_per_sig = (K_FORS * (2 * T_LEAVES - 1) + FOLD4_COMMIT) + sum((1 << h) * wots_pub + ((1 << h) - 1) for h in HEIGHTS[:-1]) + D_LAYERS
    check((vis_top, vis_per_sig) == (14024703, 114934), f"Cor 1 visited tweaks mismatch: {(vis_top, vis_per_sig)}")
    e_tries = float(F(N, SLICE_WOTS))
    print(f"N_wots = {N_WOTS:,}, q2_tcr = {q2_tcr:,} (~2^{log2(q2_tcr):.2f}), Cor1 vis = {vis_top:,} + {vis_per_sig:,}*q_s")
    print(f"|S_{{64,4,72}}| = {SLICE_WOTS:,} (~2^{log2(SLICE_WOTS):.2f}, density ~2^{log2(SLICE_WOTS)-128:.2f}, E[tries] = {e_tries:,.4f})")
    print(f"KeyGen = {KG_COMPS:,}, Sign(non-grind,64B) = {SIGN_NONGRIND_BASE+2:,}, Sign(mean,64B) = {SIGN_NONGRIND_BASE+2+GF_INV+round(D_LAYERS*e_tries):,}, Verify(64B) = {V_BASE+1}")

    occ_checks = [
        ("U=1, n=10^9 (exact i.i.d. + 8b)",         avg_itsr_eff(1, Q_CAP), 14177),
        ("U=2^10, n=10^9 (cum-Pois + 8b)",          avg_itsr_eff(1 << 10, Q_CAP), 14065),
        ("U=2^20, n=10^9 (cum-Pois + 8b)",          avg_itsr_eff(1 << 20, Q_CAP), 13847),
        ("U=2^30, n=10^9 (cum-Pois + 8b)",          avg_itsr_eff(1 << 30, Q_CAP), 13565),
        ("U=2^40, n=10^9 (cum-Pois + 8b)",          avg_itsr_eff(1 << 40, Q_CAP), 13307),
        ("U=10^15, n=10^9 (cum-Pois + 8b)",         avg_itsr_eff(10**15, Q_CAP), 13077),
        ("U=1, n=10^9, cond-only (+8b)",            avg_itsr_u1_raw(Q_CAP, F(1, M_BINS), 120, False) / GF_INV, 14113),
        ("U=1, n=10^9, alpha=1.01*2^-31 (+8b)",     avg_itsr_u1_raw(Q_CAP, F(101, 100 * M_BINS), 120, True) / GF_INV, 14168),
        ("U=1, n=10^9, alpha=1.10*2^-31 (+8b)",     avg_itsr_u1_raw(Q_CAP, F(110, 100 * M_BINS), 120, True) / GF_INV, 14096),
        ("U=1, n=10^8 (0.1x, +8b)",                 avg_itsr_u1_raw(10**8, F(1, M_BINS), 80, True) / GF_INV, 15716),
        ("U=1, n=2*10^9 (2x, +8b)",                 avg_itsr_u1_raw(2 * 10**9, F(1, M_BINS), 150, True) / GF_INV, 13549),
        ("U=1, n=10^10 (10x, +8b)",                 avg_itsr_u1_raw(10**10, F(1, M_BINS), 260, True) / GF_INV, 11642),
        ("U=1, n=10^11 (100x, +8b)",                avg_itsr_u1_raw(10**11, F(1, M_BINS), 1400, True) / GF_INV, 7681),
        ("U=1, n=10^12 (1000x, +8b)",               avg_itsr_u1_raw(10**12, F(1, M_BINS), 2000, True) / GF_INV, 3090),
    ]
    print("\n=== Section 4.1: Averaged-ITSR Floors (certified, 0x63) ===")
    for label, val, exp in occ_checks:
        got = exact_floor_neg_log2_x100(val)
        check(got == exp, f"{label}: got {got}, expected {exp}")
        print(f"  {label:40}: {fmt_x100(got):>6} b")

    print("\n=== Section 4.3: Theorem 2 & Corollary 4 (0x63) ===")
    for lgq, cm, exp_tot in [
        (64, 1, 6299), (64, 17407, 6299), (64, 278527, 6299), (80, 1, 4699), (96, 1, 3099),
        (112, 1, 1499), (120, 1, 699), (120, 17407, 699), (124, 1, 299),
        (126, 1, 99), (126, 17407, 99), (126, 278527, 99),
    ]:
        t128, tfors, t256, tot = thm2_classical(1 << lgq, Q_CAP, cm)
        check(exact_floor_neg_log2_x100(tot) == exp_tot, f"Thm2 q_c=2^{lgq} cm={cm}")
        print(f"  q_c=2^{lgq:3} cm={cm:5}: 128b={fmt_prob(t128):>10} FORS={fmt_prob(tfors):>10} 256b={fmt_prob(t256):>11} TOT={fmt_prob(tot):>10}")
    for U_val, lgq, cm, exp_tot in [
        (1 << 40, 64, 17407, 6297), (1 << 40, 80, 1, 4697), (1 << 40, 120, 17407, 697),
        (10**15, 64, 1, 6289), (10**15, 64, 17407, 6283), (10**15, 80, 17407, 4689), (10**15, 120, 17407, 689),
    ]:
        tpk, t128, tfors, t256, tot = cor4_mu_classical(U_val, 1 << lgq, U_val * Q_CAP, cm)
        check(exact_floor_neg_log2_x100(tot) == exp_tot, f"Cor4 U={U_val} q_c=2^{lgq}: {exact_floor_neg_log2_x100(tot)} != {exp_tot}")
        print(f"  Cor4 U={U_val:15} q_c=2^{lgq:3} cm={cm:5}: a1={fmt_prob(tpk):>10} TOT={fmt_prob(tot)}")

    print("\n=== Section 5.3 & Appendix C: Theorem 5 & Theorem C.1 (0x63) ===")
    for U, lgQ, cm, exp_sh, exp_sm in [
        (1, -1, 1, 10704, 10675), (1, 40, 1, 4499, 4467), (1, 40, 17407, 4499, 4467),
        (1, 48, 1, 2899, 2867), (1, 60, 1, 499, 467),
        (1 << 10, 40, 1, 4499, 4467), (1 << 20, 40, 1, 4499, 4467),
        (1 << 40, -1, 1, 10698, 10665), (1 << 40, 40, 1, 4497, 4465),
        (1 << 40, 48, 1, 2897, 2865), (1 << 40, 40, 17407, 4246, 3928),
        (10**15, -1, 1, 9244, 9118), (10**15, 40, 1, 4434, 4407),
        (10**15, 48, 1, 2886, 2857), (10**15, 60, 1, 489, 457), (10**15, 40, 17407, 2437, 1965),
    ]:
        Q = 0 if lgQ < 0 else (1 << lgQ)
        s = U * Q_CAP
        sh = thm5_sharp(U, Q_CAP, s, Q, cm)
        sm = thm5_short(U, Q_CAP, s, Q, cm)
        cr = thm_c1_sharp(U, Q_CAP, s, Q, cm)
        check(sh <= sm and cr <= sm, "summary dominates sharp and corr")
        check(exact_floor_neg_log2_x100(sh) == exp_sh, f"Thm5 sharp U={U} Q={Q} cm={cm}")
        check(exact_floor_neg_log2_x100(sm) == exp_sm, f"Thm5 short U={U} Q={Q} cm={cm}")
        check(exact_floor_neg_log2_x100(cr) == exp_sh, f"ThmC1 sharp U={U} Q={Q} cm={cm}")
        print(f"  U={U:15} Q={Q:19} cm={cm:5}  Thm5 {fmt_prob(sh):>11}/{fmt_prob(sm):>11}  C.1 {fmt_prob(cr):>11}")

    print("\n=== Appendix B: Full-budget EO Ledger (s = 10^9, 0x63) ===")
    for lgq, exp_eo in [(-1, 4833), (40, 3651), (60, 519)]:
        qc = 0 if lgq < 0 else (1 << lgq)
        val = eo_ledger(qc)
        check(exact_floor_neg_log2_x100(val) == exp_eo, f"EO qc={qc}")
        print(f"  EO q_c={qc:19}: {fmt_prob(val)}")

    print("\n=== Appendix D: Theorem D.3 AI-QROM (U=1, n=s=10^9, Q=2^40, cm=1, 0x63) ===")
    for lgS, exp_ai in [(40, 4399), (50, 4399), (60, 4399)]:
        val = ai_qrom_single(1 << lgS, Q_CAP, Q_CAP, 1 << 40, 1)
        check(exact_floor_neg_log2_x100(val) == exp_ai, f"AI-QROM S=2^{lgS}")
        print(f"  S_adv=2^{lgS}: {fmt_prob(val)}")

    print("\nALL EXACT-RATIONAL 0x63 CERTIFICATES PASSED.")

if __name__ == "__main__":
    main()
