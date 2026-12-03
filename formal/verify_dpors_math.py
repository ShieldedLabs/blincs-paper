#!/usr/bin/env python3
"""
Exact-rational mathematical verification script for D-PORS-PURE (Draft 3).

Zero `assert` statements (uses unconditional `check(...)`, active even under `python3 -O`).
Zero floating-point / `Decimal.sqrt()` / `Decimal.ln()` trust in ANY checked inequality OR
conservative display value: every printed `d.dd` lower bound on `-log2(B_U)` is computed
purely in exact integer arithmetic as the largest `m` satisfying `(B_U ** 100) * (1 << m) <= 1`.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def exact_floor_neg_log2_x100(x: Fraction) -> int:
    """Exact integer m = floor(-100 * log2(x)) using pure integer arithmetic:
    largest m >= 0 such that x^100 * 2^m <= 1 (i.e. num^100 * 2^m <= den^100).
    Guaranteed mathematically: x <= 2^{-m/100} < 2^{-(m-0)/100} and x > 2^{-(m+1)/100}."""
    check(x > 0 and x <= 1, f"x out of (0, 1]: {x}")
    num100 = x.numerator ** 100
    den100 = x.denominator ** 100
    # Upper bound on m via integer bit lengths:
    hi = den100.bit_length() - num100.bit_length() + 2
    lo = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (num100 << mid) <= den100:
            lo = mid
        else:
            hi = mid - 1
    check((num100 << lo) <= den100, "exact floor lower bound failed")
    check((num100 << (lo + 1)) > den100, "exact floor tightness failed")
    return lo


def fmt_x100(m: int) -> str:
    return f"{m // 100}.{m % 100:02d}"


def check_frac_le_pow2_neg(x: Fraction, bits_num: int, bits_den: int = 1) -> None:
    lhs = (x ** bits_den) * (1 << bits_num)
    check(lhs <= 1, f"Exact power check failed: x={float(x):.3e} > 2^{-bits_num}/{bits_den}")


# ---------------------------------------------------------------------------
# 1. Exact WOTS-CS* arithmetic, separate pos/neg IE accumulators, and width bounds
# ---------------------------------------------------------------------------

def exact_ways_pos_neg(L: int, w: int, V: int) -> tuple[int, int, int, int]:
    """Return (ways, pos_acc, neg_acc, max_mul_interm) for exact IE evaluation.
    Computes pos_acc = sum_{even j} term_j and neg_acc = sum_{odd j} term_j separately
    so unsigned arithmetic never underflows, and tracks the largest multiply-before-divide
    intermediate inside iterative binomial evaluation C(n, t)."""
    if V < 0 or V > L * (w - 1):
        return 0, 0, 0, 0
    pos_acc = 0
    neg_acc = 0
    max_mul = 0
    for j in range(V // w + 1):
        rem = V - j * w
        b1 = 1
        k1 = min(j, L - j)
        for t in range(1, k1 + 1):
            prod = b1 * (L - t + 1)
            if prod > max_mul:
                max_mul = prod
            b1 = prod // t
        n2 = rem + L - 1
        k2 = min(L - 1, rem)
        b2 = 1
        for t in range(1, k2 + 1):
            prod = b2 * (n2 - t + 1)
            if prod > max_mul:
                max_mul = prod
            b2 = prod // t
        term = b1 * b2
        if term > max_mul:
            max_mul = term
        if j & 1:
            neg_acc += term
        else:
            pos_acc += term
    check(pos_acc >= neg_acc, f"IE negative result at L={L}, w={w}, V={V}")
    return pos_acc - neg_acc, pos_acc, neg_acc, max_mul


def exact_ways(L: int, w: int, V: int) -> int:
    return exact_ways_pos_neg(L, w, V)[0]


def unrank_wots_cs(msg_int: int, L: int, w: int, V: int) -> list[int]:
    """Lexicographic unranking of msg_int in [0, 2^128) (little-endian 16-byte root)
    into the first 2^128 elements of {v in {0..w-1}^L : sum(v) = V}."""
    check(0 <= msg_int < (1 << 128), "msg_int out of 128-bit range")
    rem = msg_int
    s = V
    out: list[int] = []
    for i in range(L):
        m = L - 1 - i
        if m == 0:
            check(0 <= s < w and rem == 0, "final unrank digit invalid")
            out.append(s)
            break
        placed = False
        for v_i in range(min(w - 1, s) + 1):
            cnt = exact_ways(m, w, s - v_i)
            if rem < cnt:
                out.append(v_i)
                s -= v_i
                placed = True
                break
            rem -= cnt
        check(placed, f"unrank failed at coord {i}")
    check(len(out) == L and sum(out) == V, "unrank sum/length mismatch")
    return out


def rank_wots_cs(v: list[int], L: int, w: int, V: int) -> int:
    check(len(v) == L and sum(v) == V, "rank input invalid")
    rem = 0
    s = V
    for i in range(L - 1):
        m = L - 1 - i
        vi = v[i]
        check(0 <= vi < w and vi <= s, "rank digit out of bounds")
        for d in range(vi):
            rem += exact_ways(m, w, s - d)
        s -= vi
    check(0 <= v[-1] < w and v[-1] == s, "rank final digit invalid")
    return rem


def wots_spec(w: int) -> dict[str, int]:
    """Verify minimal-L, minimal-V WOTS-CS* spec and worst-case unsigned accumulator widths
    across ALL unranking subcalls (m in 1..L, u in 0..V).
    Monotonicity of IE terms and multiply-before-divide products in u guarantees u_hi = min(V, m*(w-1))
    upper-bounds every u <= u_hi."""
    L = 1
    while exact_ways(L, w, (L * (w - 1)) // 2) < (1 << 128):
        L += 1
    check(exact_ways(L - 1, w, ((L - 1) * (w - 1)) // 2) < (1 << 128), f"L not minimal for w={w}")

    lo, hi = 0, (L * (w - 1)) // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if exact_ways(L, w, mid) >= (1 << 128):
            hi = mid
        else:
            lo = mid + 1
    V = lo
    S = L * (w - 1) - V
    check(exact_ways(L, w, V) >= (1 << 128), f"W{w}-CS*: ways(V) < 2^128")
    check(exact_ways(L, w, V - 1) < (1 << 128), f"W{w}-CS*: V not minimal")

    max_acc = 0
    max_mul = 0
    for m in range(1, L + 1):
        u_hi = min(V, m * (w - 1))
        _, pa, na, mm = exact_ways_pos_neg(m, w, u_hi)
        max_acc = max(max_acc, pa, na)
        max_mul = max(max_mul, mm)
    analytic_ub = (1 << L) * math.comb(V + L - 1, L - 1)
    check(max_acc <= analytic_ub, "max_acc exceeded analytic upper bound")
    check(max(max_acc, max_mul).bit_length() <= 143, f"W{w}-CS* intermediate exceeds 143b regression cap")
    check(max(max_acc, max_mul).bit_length() <= 192, f"W{w}-CS* intermediate exceeds u192")

    # Cross-check: the inclusion-exclusion count equals the plain digit recurrence (the definition
    # used by `csWays` in DporsPure.lean) for EVERY (m, s) with m <= L, s <= V.
    row = [1] + [0] * V
    for m in range(1, L + 1):
        nxt = [0] * (V + 1)
        win = 0
        for s in range(V + 1):
            win += row[s]
            if s >= w:
                win -= row[s - w]
            nxt[s] = win
        row = nxt
        for s in range(V + 1):
            check(row[s] == exact_ways(m, w, s), f"IE != recurrence at m={m}, w={w}, s={s}")
    check(16 * (L + 1) <= 1024, f"OTK exceeds 1 BLAKE3 chunk for L={L}")
    otk_comp = (L + 1 + 3) // 4
    pk_comp = (L + 1) // 2 + L * (w - 1) + otk_comp
    ver_comp = V + otk_comp
    return {
        "w": w, "L": L, "V": V, "S": S, "wire_B": 16 * L,
        "ie_terms": V // w + 1,
        "max_acc_bits": max_acc.bit_length(),
        "max_mul_bits": max_mul.bit_length(),
        "analytic_ub_bits": analytic_ub.bit_length(),
        "otk_comp": otk_comp, "pk_comp": pk_comp, "ver_comp": ver_comp,
    }


# ---------------------------------------------------------------------------
# 2. Exact total 1-block 512-bit combinadic PORS subset sampler + u256 width check
# ---------------------------------------------------------------------------

def comb_max_mul_interm(n: int, k: int) -> int:
    """Largest multiply-before-divide intermediate in iterative C(n, k) evaluation."""
    b = 1
    mx = 1
    kk = min(k, n - k)
    for t in range(1, kk + 1):
        prod = b * (n - t + 1)
        if prod > mx:
            mx = prod
        b = prod // t
    check(b == math.comb(n, k), "iterative comb mismatch")
    return mx


def unrank_comb_asc(z: int, N: int, k: int) -> list[int]:
    """Deterministic total unranking of z in [0, C(N, k)) into strictly ascending
    0 <= s_0 < s_1 < ... < s_{k-1} < N (lexicographic / dual combinadic order)."""
    C = math.comb(N, k)
    check(0 <= z < C, "z out of [0, C(N, k))")
    rem = z
    out: list[int] = []
    start = 0
    for i in range(k):
        r = k - 1 - i
        base = math.comb(N - start, r + 1)
        target = base - rem
        lo, hi = start, N - 1 - r
        while lo < hi:
            mid = (lo + hi) // 2
            if math.comb(N - 1 - mid, r + 1) < target:
                hi = mid
            else:
                lo = mid + 1
        s = lo
        skipped = base - math.comb(N - s, r + 1)
        rem -= skipped
        out.append(s)
        start = s + 1
    check(rem == 0 and len(out) == k and all(out[i] < out[i + 1] for i in range(k - 1)), "combinadic unrank invalid")
    return out


def rank_comb_asc(S: list[int], N: int) -> int:
    k = len(S)
    check(all(0 <= S[i] < N for i in range(k)) and all(S[i] < S[i + 1] for i in range(k - 1)), "invalid S")
    z = 0
    start = 0
    for i, s in enumerate(S):
        r = k - 1 - i
        z += math.comb(N - start, r + 1) - math.comb(N - s, r + 1)
        start = s + 1
    return z


def pors_worst_auth(H: int, k: int) -> int:
    c = (k - 1).bit_length()
    check((1 << (c - 1)) < k <= (1 << c) if k > 1 else c == 0, "ceil_log2 check")
    if H <= c:
        return max(0, (1 << H) - k)
    return k * (H - c) + ((1 << c) - k)


def pors_multiproof_counts(H: int, leaves: list[int]) -> tuple[int, int]:
    """Return exact (auth_siblings_m, internal_node_hashes) for reconstructing a height-H
    binary Merkle tree from sorted distinct `leaves`.
    Verifies internal_node_hashes == len(leaves) + auth_siblings_m - 1."""
    cur = sorted(set(leaves))
    k = len(cur)
    auth_m = 0
    node_hashes = 0
    for _ in range(H):
        nxt: list[int] = []
        i = 0
        while i < len(cur):
            x = cur[i]
            if i + 1 < len(cur) and cur[i + 1] == (x ^ 1):
                nxt.append(x >> 1)
                node_hashes += 1
                i += 2
            else:
                auth_m += 1
                node_hashes += 1
                nxt.append(x >> 1)
                i += 1
        cur = nxt
    check(cur == [0], "multiproof did not reduce to root [0]")
    check(node_hashes == k + auth_m - 1, f"NODE hash identity violated: {node_hashes} != {k}+{auth_m}-1")
    return auth_m, node_hashes


# ---------------------------------------------------------------------------
# 3. Exact-rational Abel-summation occupancy + 512-bit modular-bias / pointwise FORS bounds
# ---------------------------------------------------------------------------

def exact_pors_pr_biased(N: int, k: int, r: int, xof_bits: int = 512) -> Fraction:
    """Exact pointwise upper bound on Pr[S* subset U_r] for total 1-block 512-bit modular sampler."""
    if r == 0:
        return Fraction(0)
    C = math.comb(N, k)
    u = min(N, r * k)
    if u < k:
        return Fraction(0)
    two512 = 1 << xof_bits
    max_hits_per_subset = (two512 + C - 1) // C
    return min(Fraction(1), Fraction(math.comb(u, k) * max_hits_per_subset, two512))


def exact_binom_tail_ub(b: int, r: int, qs: int, U: int = 1) -> Fraction:
    """Exact rational union bound on Pr[M_U >= r] using exact binomial C(qs, r)."""
    if r == 0:
        return Fraction(1)
    if r > qs:
        return Fraction(0)
    num = U * (1 << b)
    for j in range(r):
        num *= (qs - j)
    den = math.factorial(r) * (1 << (b * r))
    return Fraction(num, den)


def exact_abel_max_load_bound(b: int, N: int, k: int, qs_exp: int = 40, U: int = 1, xof_bits: int = 512) -> tuple[Fraction, int, int]:
    """100% exact-rational Abel-summation upper bound on E[p_bias(M_U)]."""
    qs = 1 << qs_exp
    tot = Fraction(0)
    prev_p = Fraction(0)
    dom_r = 0
    dom_term = Fraction(0)
    r_cut = 0
    for r in range(1, 200):
        cur_p = exact_pors_pr_biased(N, k, r, xof_bits=xof_bits)
        check(cur_p >= prev_p, "p(r) must be non-decreasing")
        tail_r = exact_binom_tail_ub(b, r, qs, U=U)
        if tail_r < Fraction(1, 1 << 220):
            tot += (Fraction(1) - prev_p) * tail_r
            r_cut = r - 1
            break
        diff_p = cur_p - prev_p
        term = diff_p * min(Fraction(1), tail_r)
        tot += term
        if term > dom_term:
            dom_term = term
            dom_r = r
        prev_p = cur_p
    check(r_cut > 0, "PORS tail cutoff not reached")
    return tot, dom_r, r_cut


def exact_fors_pr_pointwise(D: int, k: int, r: int) -> Fraction:
    """Exact POINTWISE upper bound on the marked fraction at ANY adversary-chosen leaf
    after r openings of that leaf in k-tree partitioned FORS (each partition size D = 2^a):
      After r openings, each partition i has at most d_i <= min(D, r) opened leaves,
      so prod_i (d_i / D) <= min(1, r / D)^k POINTWISE (valid under adversary leaf selection!)."""
    if r == 0:
        return Fraction(0)
    return Fraction(min(D, r), D) ** k


def exact_abel_fors_bound(b: int, D: int, k: int, qs_exp: int = 40, U: int = 1) -> tuple[Fraction, int]:
    """100% exact-rational pointwise Abel-summation bound for unrouted partitioned FORS."""
    qs = 1 << qs_exp
    tot = Fraction(0)
    prev_p = Fraction(0)
    r_cut = 0
    for r in range(1, 200):
        cur_p = exact_fors_pr_pointwise(D, k, r)
        check(cur_p >= prev_p, "FORS pointwise p(r) must be non-decreasing")
        tail_r = exact_binom_tail_ub(b, r, qs, U=U)
        if tail_r < Fraction(1, 1 << 220):
            tot += (Fraction(1) - prev_p) * tail_r
            r_cut = r - 1
            break
        tot += (cur_p - prev_p) * min(Fraction(1), tail_r)
        prev_p = cur_p
    check(r_cut > 0, "FORS tail cutoff not reached")
    return tot, r_cut


def suite_metrics(
    name: str,
    b: int,
    H_p: int,
    k: int,
    layers: list[tuple[int, int]],
    expected_wire: int,
    expected_sign_comp: int,
    expected_ver_comp: int,
    expected_kg_comp: int,
    expected_u_floors_x100: dict[int, int],
    strict_r_cap_u1: int | None = None,
) -> dict[str, object]:
    check(sum(h for h, _ in layers) == b, f"{name}: layer heights != b")
    N = 1 << H_p
    a_max = pors_worst_auth(H_p, k)
    j_bytes = (b + 7) // 8
    header_B = 16 + j_bytes + 16  # R(16) + J(j_bytes) + K_J(16)

    w_specs = [wots_spec(w) for _, w in layers]
    total_wire = header_B + 16 * (k + a_max) + 16 * b + sum(sp["wire_B"] for sp in w_specs)
    check(total_wire == expected_wire, f"{name}: wire {total_wire} != {expected_wire}")

    pors_build = (5 * (N >> 1)) - 1
    lower_build = sum((1 << h) * sp["pk_comp"] + ((1 << h) - 1) for (h, _), sp in zip(layers[:-1], w_specs[:-1]))
    h_top, _ = layers[-1]
    top_sp = w_specs[-1]
    top_active = (top_sp["L"] + 1) // 2 + top_sp["S"]
    top_sibling = top_sp["pk_comp"]

    # Worst-case verify compression count (64B M, 32B ctx32 -> H_MSG is 64+64=128B = 2 comp;
    # m = a_max -> k + a_max - 1 PORS NODE hashes)
    ver_comp = 1 + 2 + 1 + 1 + k + (k + a_max - 1) + 1 + b + sum(sp["ver_comp"] for sp in w_specs)
    # Cold two-stage salt derivation for a 64B message:
    #   KDF_SALT(0x06): key sk_seed, 96B = Block 0 (pid||0x06||0^14||pk_seed[0..15]||ctx32) || opt_rand(32) -> 2 comp
    #   H_SALT: key K_salt, input M (64B) -> 1 comp
    # KDF_SALT is finished before M arrives, so only 1 of these 3 compressions follows M.
    sign_pre_ver = 3 + 1 + 2 + 1 + 1 + 1 + pors_build + 1 + lower_build + top_active + top_sibling
    # Worst-case cold sign compression count (including worst-case m = a_max Verify-After-Sign!)
    sign_comp = sign_pre_ver + ver_comp
    kg_comp = (1 << h_top) * top_sp["pk_comp"] + ((1 << h_top) - 1)

    check(sign_comp == expected_sign_comp, f"{name}: sign_comp {sign_comp} != {expected_sign_comp}")
    check(ver_comp == expected_ver_comp, f"{name}: ver_comp {ver_comp} != {expected_ver_comp}")
    check(kg_comp == expected_kg_comp, f"{name}: kg_comp {kg_comp} != {expected_kg_comp}")

    # Exact layer-specific simulator target & work counts at q_s = 2^40 (1 user)
    qs = 1 << 40
    t_leaf = qs * N
    t_node = qs * ((N - 1) + sum((1 << h) - 1 for h, _ in layers[:-1])) + ((1 << h_top) - 1)
    t_otk = qs * sum((1 << h) for h, _ in layers[:-1]) + (1 << h_top)
    # Exact layer-specific chain-step count: sum_{l < d-1} (q_s * 2^{h_l} * L_l * (w_l - 1)) + 2^{h_top} * L_top * (w_top - 1)
    t_chain = (
        sum(qs * (1 << h) * sp["L"] * (sp["w"] - 1) for (h, _), sp in zip(layers[:-1], w_specs[:-1]))
        + (1 << h_top) * top_sp["L"] * (top_sp["w"] - 1)
    )
    sim_comp_full = kg_comp + qs * sign_comp

    # Exact conservative floor-to-hundredth certificates across ALL U in {1, 2^10, 2^20, 2^30, 2^40}
    u_table = {}
    for u_exp in (0, 10, 20, 30, 40):
        bu, dr, _ = exact_abel_max_load_bound(b, N, k, qs_exp=40, U=(1 << u_exp))
        fl = exact_floor_neg_log2_x100(bu)
        check(fl == expected_u_floors_x100[u_exp], f"{name} U=2^{u_exp}: exact floor {fl} != {expected_u_floors_x100[u_exp]}")
        check_frac_le_pow2_neg(bu, fl, 100)
        u_table[u_exp] = (bu, fl, dr)

    if strict_r_cap_u1 is not None:
        tail_cap = exact_binom_tail_ub(b, strict_r_cap_u1 + 1, 1 << 40, U=1)
        check_frac_le_pow2_neg(tail_cap, 129, 1)
        pr_cap = exact_pors_pr_biased(N, k, strict_r_cap_u1)
        check_frac_le_pow2_neg(pr_cap, 129, 1)

    return {
        "name": name, "b": b, "H_p": H_p, "k": k, "a_max": a_max, "layers": layers,
        "wire_B": total_wire, "cache_B": ((1 << h_top) - 1) * 16,
        "sign_comp": sign_comp, "sign_pre_ver": sign_pre_ver, "ver_comp": ver_comp, "kg_comp": kg_comp,
        "t_leaf": t_leaf, "t_node": t_node, "t_otk": t_otk, "t_chain": t_chain, "sim_comp_full": sim_comp_full,
        "u_table": u_table,
    }


def run_all() -> None:
    print("== 1. WOTS-CS* exact parameters, separate pos/neg IE width checks (<=143b <= u192), & round-trips ==")
    for w in (32, 64, 80, 128, 160, 256, 512, 1024):
        sp = wots_spec(w)
        test_msgs = [0, 1, (1 << 64) - 1, 1 << 64, 0x0123456789ABCDEF_FEDCBA9876543210, (1 << 128) - 2, (1 << 128) - 1]
        vecs = [unrank_wots_cs(m, sp["L"], w, sp["V"]) for m in test_msgs]
        for m, v in zip(test_msgs, vecs):
            check(rank_wots_cs(v, sp["L"], w, sp["V"]) == m, f"W{w}-CS* rank mismatch")
        for i in range(len(vecs)):
            for j in range(len(vecs)):
                if i != j:
                    check(any(vecs[j][c] > vecs[i][c] for c in range(sp["L"])), f"antichain failed w={w}")
        print(
            f"  W{w:4d}-CS*: L={sp['L']:2d} ({sp['wire_B']:3d}B) | V={sp['V']:4d} (S={sp['S']:4d}) | "
            f"IE_terms={sp['ie_terms']:2d} | max_acc={sp['max_acc_bits']:3d}b, max_mul={sp['max_mul_bits']:3d}b "
            f"(2^L*C ub={sp['analytic_ub_bits']:3d}b) | pk={sp['pk_comp']:5d} | ver={sp['ver_comp']:4d}"
        )

    print("\n== 2. Total 1-block 512-bit combinadic PORS sampler, bias, & DISTINCT u256 width certification ==")
    for H_p, k, exp_mul_bits in ((17, 13, 193), (17, 14, 206)):
        N = 1 << H_p
        C = math.comb(N, k)
        # Verify exact multiply-before-divide width for combinadic unranking: exceeds u192, fits in u256!
        mx_mul = comb_max_mul_interm(N, k)
        check(mx_mul.bit_length() == exp_mul_bits, f"combinadic mul bits {mx_mul.bit_length()} != {exp_mul_bits}")
        check(mx_mul.bit_length() > 192 and mx_mul.bit_length() <= 256, "combinadic width must be >192 and <=256 (u256)")
        check(C.bit_length() <= 202, "combinadic divisor C exceeds 202b")
        rel_bias = Fraction(C, 1 << 512)
        rb_fl = exact_floor_neg_log2_x100(rel_bias)
        check_frac_le_pow2_neg(rel_bias, 310, 1)
        for z in (0, 1, C // 3, C // 2, C - 2, C - 1):
            S = unrank_comb_asc(z, N, k)
            check(rank_comb_asc(S, N) == z, "combinadic roundtrip failed")
        print(
            f"  N=2^{H_p}, k={k}: C={C.bit_length()}b | max_comb_mul={mx_mul.bit_length()}b (>u192, <=u256!) | "
            f"rel_bias <= 2^-{fmt_x100(rb_fl)} (< 2^-310) | sample roundtrip OK"
        )

    print("\n== 3. PORS multiproof NODE-count identity regression (incl. full-tree m=0 & root=[0]) ==")
    for H in (3, 4, 5):
        N = 1 << H
        m_full, nh_full = pors_multiproof_counts(H, list(range(N)))
        check(m_full == 0 and nh_full == N - 1, f"full-tree regression failed at H={H}")
        for k in range(1, min(6, N)):
            worst_m = 0
            for comb in itertools.combinations(range(N), k):
                m_obs, nh_obs = pors_multiproof_counts(H, list(comb))
                check(nh_obs == k + m_obs - 1, "NODE count identity failed")
                if m_obs > worst_m:
                    worst_m = m_obs
            check(worst_m == pors_worst_auth(H, k), f"A_max mismatch at H={H}, k={k}")
    print("  Exhaustive A_max(H, k), root=[0], & (k + m - 1) NODE-hash identity verified!")

    print("\n== 4. D-PORS-PURE fixed-length suite certificates (Exact conservative floor -log2(B_U)) ==")
    u_k13 = {0: 13049, 10: 12750, 20: 12503, 30: 12258, 40: 12043}
    u_k14 = {0: 13903, 10: 13580, 20: 13314, 30: 13052, 40: 12819}
    u_b48 = {0: 15416, 10: 15015, 20: 14706, 30: 14495, 40: 14302}
    suites = [
        suite_metrics(
            "DPORS-42-S",
            b=42, H_p=17, k=13, layers=[(8, 64), (8, 64), (8, 64), (18, 64)],
            expected_wire=5142, expected_sign_comp=1460014, expected_ver_comp=2545, expected_kg_comp=384827391,
            expected_u_floors_x100=u_k13,
        ),
        suite_metrics(
            "DPORS-42-C",
            b=42, H_p=17, k=13, layers=[(8, 64), (7, 160), (7, 128), (20, 80)],
            expected_wire=5014, expected_sign_comp=1425946, expected_ver_comp=3564, expected_kg_comp=1841299455,
            expected_u_floors_x100=u_k13,
        ),
        suite_metrics(
            "DPORS-42-L",
            b=42, H_p=17, k=13, layers=[(8, 64), (7, 80), (7, 80), (7, 80), (13, 1024)],
            expected_wire=5318, expected_sign_comp=1409245, expected_ver_comp=8966, expected_kg_comp=117424127,
            expected_u_floors_x100=u_k13,
        ),
        suite_metrics(
            "DPORS-42-MU",
            b=42, H_p=17, k=14, layers=[(8, 64), (8, 64), (8, 64), (18, 64)],
            expected_wire=5350, expected_sign_comp=1460028, expected_ver_comp=2559, expected_kg_comp=384827391,
            expected_u_floors_x100=u_k14,
        ),
        suite_metrics(
            "DPORS-48-16TSR",
            b=48, H_p=17, k=14, layers=[(8, 64), (8, 64), (7, 64), (7, 64), (18, 80)],
            expected_wire=5798, expected_sign_comp=1461184, expected_ver_comp=3219, expected_kg_comp=460324863,
            expected_u_floors_x100=u_b48, strict_r_cap_u1=16,
        ),
    ]
    for s in suites:
        u0, u10, u20, u30, u40 = (fmt_x100(s["u_table"][e][1]) for e in (0, 10, 20, 30, 40))
        print(
            f"  {s['name']:15s} | wire={s['wire_B']:4d}B | cache={s['cache_B']/1024:7.1f}KiB | "
            f"sign_wc={s['sign_comp']:7d}c (pre={s['sign_pre_ver']:7d}c) | ver_wc={s['ver_comp']:4d}c | kg={s['kg_comp']:10d}c | "
            f"floor -log2(B_U): U=1:{u0} U=2^10:{u10} U=2^20:{u20} U=2^30:{u30} U=2^40:{u40}"
        )
        print(
            f"    q_s=2^40 counts: T_LEAF=2^{math.log2(s['t_leaf']):.2f} | T_NODE=2^{math.log2(s['t_node']):.2f} | "
            f"T_OTK=2^{math.log2(s['t_otk']):.2f} | T_CHAIN=2^{math.log2(s['t_chain']):.2f} | "
            f"sim_comp=2^{math.log2(s['sim_comp_full']):.2f}"
        )

    print("\n== 5. Exact over-budget degradation certificates (U=1, tight conservative floors) ==")
    over_budget_checks = [
        ("DPORS-42-S/C/L", 42, 13, {40: 13049, 41: 12678, 42: 12228, 44: 11056}),
        ("DPORS-42-MU",    42, 14, {40: 13903, 41: 13503, 42: 13018, 44: 11757}),
        ("DPORS-48-16TSR", 48, 14, {40: 15416, 41: 15294, 42: 14999, 44: 14384}),
    ]
    for name, b, k, exp_fl in over_budget_checks:
        row = []
        for qe in (40, 41, 42, 44):
            bu, dr, _ = exact_abel_max_load_bound(b, 1 << 17, k, qs_exp=qe, U=1)
            fl = exact_floor_neg_log2_x100(bu)
            check(fl == exp_fl[qe], f"{name} q_s=2^{qe}: floor {fl} != {exp_fl[qe]}")
            check_frac_le_pow2_neg(bu, fl, 100)
            row.append(f"2^{qe}:{fmt_x100(fl)}b(r={dr})")
        print(f"  {name:15s}: " + " | ".join(row))

    print("\n== 6. Unrouted Partitioned FORS Baselines (POINTWISE min(1, r/D)^k Abel certificates!) ==")
    w64 = wots_spec(64)
    ufors_specs = [
        ("UFORS-42-S",  15, 12, 5302, 1285926, 2547, {0: 13004, 10: 12672, 20: 12398, 30: 12127, 40: 11885}),
        ("UFORS-42-MU", 15, 13, 5542, 1439541, 2562, {0: 14504, 10: 14172, 20: 13898, 30: 13627, 40: 13385}),
    ]
    for uname, k_f, a_f, exp_wire, exp_sign, exp_ver, exp_u in ufors_specs:
        D = 1 << a_f
        check(k_f * a_f <= 256, f"{uname}: sampled bits exceed 1 single 32B BLAKE3 output!")
        fors_wire = 16 * k_f * (a_f + 1)
        ufors_wire = 38 + fors_wire + 16 * 42 + 4 * w64["wire_B"]
        check(ufors_wire == exp_wire, f"{uname} wire {ufors_wire} != {exp_wire}")
        fors_commit_comp = (16 + 16 + 16 * k_f + 63) // 64
        check(fors_commit_comp == 5, f"{uname} commit comp != 5")
        fors_build = k_f * ((5 * (D >> 1)) - 1)
        ufors_ver = 1 + 2 + 1 + 1 + k_f + k_f * a_f + fors_commit_comp + 42 + 4 * w64["ver_comp"]
        ufors_lower = 3 * (256 * w64["pk_comp"] + 255)
        ufors_sign = (
            3 + 1 + 2 + 1 + 1 + 1 + fors_build + fors_commit_comp + ufors_lower
            + ((w64["L"] + 1) // 2 + w64["S"]) + w64["pk_comp"] + ufors_ver
        )
        check(ufors_ver == exp_ver, f"{uname} ver {ufors_ver} != {exp_ver}")
        check(ufors_sign == exp_sign, f"{uname} sign {ufors_sign} != {exp_sign}")
        u_str = []
        for u_exp in (0, 10, 20, 30, 40):
            bf, _ = exact_abel_fors_bound(42, D, k_f, qs_exp=40, U=(1 << u_exp))
            fl = exact_floor_neg_log2_x100(bf)
            check(fl == exp_u[u_exp], f"{uname} U=2^{u_exp}: pointwise floor {fl} != {exp_u[u_exp]}")
            check_frac_le_pow2_neg(bf, fl, 100)
            u_str.append(f"U=2^{u_exp}:{fmt_x100(fl)}")
        print(
            f"  {uname:12s} ({k_f}x2^{a_f}, {k_f*a_f}b/32B): wire={ufors_wire}B | sign={ufors_sign}c | "
            f"ver={ufors_ver}c (CONST!) | pw floor -log2(B_U): " + " ".join(u_str)
        )

    print("\nALL D-PORS-PURE DRAFT-3 EXACT-RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    run_all()
