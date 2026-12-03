#!/usr/bin/env python3
"""
Exact-arithmetic checker for BLINCS (BLINCS-BLAKE3-q40-7-7-7-7-14, One-Pass).

No `assert` statements (uses `check(...)`, active under `python3 -O`).
Every checked inequality, every occupancy probability upper bound, and every bit floor uses exact
integers or `fractions.Fraction`. A printed floor `d.dd` is the largest multiple of 0.01 with
B <= 2^{-d.dd}, certified in pure integer arithmetic against both adjacent hundredths.
Floating-point conversions appear only for human-readable display of exact rationals and in the
clearly labelled orientation section (never asserted as proof bounds).
"""
from __future__ import annotations

from fractions import Fraction
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def exact_floor_neg_log2_x100(x: Fraction) -> int:
    """Exact integer m = floor(-100 * log2(x)) using pure integer arithmetic:
    largest m >= 0 such that x^100 * 2^m <= 1."""
    check(x > 0 and x <= 1, f"x out of (0, 1]: {x}")
    num100 = x.numerator ** 100
    den100 = x.denominator ** 100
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
# 1. Classic base-64 Winternitz checksum encoding (L = 24) & exact step distribution
# ---------------------------------------------------------------------------

def encode_checksum(y: int) -> list[int]:
    """Map y in [0, 2^128) to 24 base-64 digits v[0..23] (verifier step counts)."""
    check(0 <= y < (1 << 128), "y out of 128-bit range")
    v = [(y >> (6 * i)) & 63 for i in range(22)]
    check(0 <= v[21] <= 3, "top message digit exceeds 3")
    csum = sum(63 - d for d in v)
    check(60 <= csum <= 1386, f"checksum out of [60, 1386]: {csum}")
    v.append(csum & 63)
    v.append(csum >> 6)
    check(0 <= v[23] <= 21, f"high checksum digit exceeds 21: {v[23]}")
    return v


def exact_checksum_step_stats() -> dict[str, object]:
    """Exact distribution of verifier chain steps sum(v) over uniform 128-bit inputs (2^128 values)."""
    # Convolve 21 uniform digits in [0, 63] and 1 uniform digit in [0, 3]
    dp = [1]
    for width in [64] * 21 + [4]:
        nxt = [0] * (len(dp) + width - 1)
        win = 0
        for s in range(len(nxt)):
            if s < len(dp):
                win += dp[s]
            if s >= width:
                win -= dp[s - width]
            nxt[s] = win
        dp = nxt
    total = sum(dp)
    check(total == (1 << 128), f"dp sum {total} != 2^128")
    min_steps = 10**9
    max_steps = 0
    weighted_sum = 0
    for s, cnt in enumerate(dp):
        if cnt == 0:
            continue
        csum = 22 * 63 - s
        steps = s + (csum & 63) + (csum >> 6)
        check(steps == 22 * 63 - 63 * (csum >> 6), "step identity mismatch")
        if steps < min_steps:
            min_steps = steps
        if steps > max_steps:
            max_steps = steps
        weighted_sum += steps * cnt
    mean = Fraction(weighted_sum, total)
    check(min_steps == 63 and max_steps == 1386, f"unexpected min/max steps: {min_steps}/{max_steps}")
    # Exact closed form: 1386 - 63*(723 - 31.5)/64 = 90279/128 = 705.3046875
    check(mean == Fraction(90279, 128), f"unexpected exact mean {mean} != 90279/128")
    return {"min": min_steps, "max": max_steps, "mean": mean}


def fold_node_count(n: int) -> int:
    """Exact number of 48-byte binary-tree fold compressions for n leaves (L-tree rule)."""
    check(n >= 1, "n must be >= 1")
    cur = n
    comps = 0
    while cur > 1:
        comps += cur // 2
        cur = (cur + 1) // 2
    check(comps == n - 1, f"tree fold count {comps} != n-1")
    return comps


# ---------------------------------------------------------------------------
# 2. Occupancy and pointwise FORS coverage bound (unrouted worst-case proof, NO ITSR)
# ---------------------------------------------------------------------------

def exact_binom_tail_ub(b: int, r: int, qs: int, U: int = 1, alpha_mul: Fraction = Fraction(1)) -> Fraction:
    """Exact rational union bound on Pr[M_U >= r] when every novel opening hits any fixed leaf
    with conditional probability at most alpha = alpha_mul * 2^-b:
      Pr[M_U >= r] <= U * 2^b * C(qs, r) * alpha^r."""
    if r == 0:
        return Fraction(1)
    if r > qs:
        return Fraction(0)
    num = U * (1 << b)
    for j in range(r):
        num *= (qs - j)
    den = math.factorial(r) * (1 << (b * r))
    return Fraction(num, den) * (alpha_mul ** r)


def exact_fors_pr_pointwise(D: int, k: int, r: int) -> Fraction:
    """Exact POINTWISE upper bound on the marked fraction at ANY adversary-chosen leaf
    after r openings of that leaf in k-tree partitioned FORS (each partition size D = 2^a)."""
    if r == 0:
        return Fraction(0)
    return Fraction(min(D, r), D) ** k


def exact_abel_fors_bound(
    b: int, D: int, k: int, qs_exp: int = 40, U: int = 1, alpha_mul: Fraction = Fraction(1)
) -> tuple[Fraction, int]:
    """100% exact-rational pointwise Abel-summation bound for unrouted partitioned FORS."""
    qs = 1 << qs_exp
    tot = Fraction(0)
    prev_p = Fraction(0)
    r_cut = 0
    for r in range(1, 200):
        cur_p = exact_fors_pr_pointwise(D, k, r)
        check(cur_p >= prev_p, "FORS pointwise p(r) must be non-decreasing")
        tail_r = exact_binom_tail_ub(b, r, qs, U=U, alpha_mul=alpha_mul)
        if tail_r < Fraction(1, 1 << 220):
            tot += (Fraction(1) - prev_p) * tail_r
            r_cut = r - 1
            break
        tot += (cur_p - prev_p) * min(Fraction(1), tail_r)
        prev_p = cur_p
    check(r_cut > 0, "FORS tail cutoff not reached")
    return tot, r_cut


# ---------------------------------------------------------------------------
# 3. BLINCS One-Pass hash-call layouts, tags, alignment, and BLAKE3 compression counts
# ---------------------------------------------------------------------------

def b3comp_any(n: int) -> int:
    """Exact BLAKE3 compression count for an n-byte keyed-hash input of any length n >= 0."""
    check(n >= 0, "negative length")
    if n == 0:
        return 1
    blocks = (n + 63) // 64
    chunks = (n + 1023) // 1024
    return blocks + (chunks - 1)


# (tag_byte_or_None, key_name, fixed_input_field_widths, expected_len, output_bits, is_128b_public)
# Contiguous tags 0x01..0x0A grouped cleanly by key domain:
#   0x01..0x03: secret-keyed (sk_seed)
#   0x04..0x05: verifying-keyed (vk)
#   0x06..0x0A: 128-bit single-compression public tree/chain calls (pk_key32)
CALLS = {
    "PRF_PAIR":      (0x01, "sk_seed",  [1, 1, 1, 1, 8, 4],          16, 256, False),
    "PRF_KEY":       (0x02, "sk_seed",  [1, 1, 2, 8, 4],             16, 128, False),
    "KDF_SALT":      (0x03, "sk_seed",  [1, 1, 30, 32, 32, 32],      128, 256, False),  # 2 comps (incl. ctx32)
    "H_SALT":        (None, "K_salt",   [],                           0, 256, False),  # raw M -> full 32 B R
    "KDF_MSG":       (0x04, "vk",       [1, 1, 30, 32, 32],           96, 256, False),  # 2 comps (incl. ctx32)
    "H_MSG":         (None, "K_1",      [],                           0, 256, False),  # raw M -> 32 B mu
    "H_SUBSET":      (0x05, "vk",       [1, 1, 2, 8, 16, 32],        60, 256, False),  # 1 comp, R excluded!
    "FORS_LEAF":     (0x06, "pk_key32", [1, 1, 1, 1, 8, 4, 16],      32, 128, True),
    "CHAIN_STEP":    (0x07, "pk_key32", [1, 1, 1, 1, 8, 4, 16],      32, 128, True),
    "WOTS_OTK_NODE": (0x08, "pk_key32", [1, 1, 1, 1, 8, 4, 16, 16],  48, 128, True),
    "NODE":          (0x09, "pk_key32", [1, 1, 1, 1, 8, 4, 16, 16],  48, 128, True),
    "H_COMMIT_NODE": (0x0A, "pk_key32", [1, 1, 1, 1, 8, 4, 16, 16],  48, 128, True),
}


def check_layouts() -> None:
    check(len(CALLS) == 12, f"expected 12 calls, got {len(CALLS)}")
    seen_tags: set[int] = set()
    for name, (tag, key_name, fields, exp_len, out_bits, is_128_pub) in CALLS.items():
        check(sum(fields) == exp_len, f"{name}: field widths sum to {sum(fields)} != {exp_len}")
        check(exp_len % 4 == 0, f"{name}: length {exp_len} not 4-byte aligned")
        if tag is not None:
            check(tag not in seen_tags, f"duplicate tag 0x{tag:02x} on {name}")
            seen_tags.add(tag)
        if is_128_pub:
            # Single-compression invariant: EVERY 128-bit public hash is ONE compression <= 48 B!
            check(exp_len <= 48 and b3comp_any(exp_len) == 1,
                  f"{name}: 128-bit public hash is not a single <=48B compression")
            check(key_name == "pk_key32", f"{name}: 128-bit public hash key {key_name} != pk_key32")
    # Verify tags are exact contiguous 0x01..0x0A, H_SUBSET is 1 comp <= 60 B, and KDF_SALT/KDF_MSG are 2 comps!
    check(seen_tags == set(range(1, 11)), f"tags not contiguous 0x01..0x0A: {sorted(seen_tags)}")
    check(b3comp_any(CALLS["H_SUBSET"][3]) == 1, "H_SUBSET > 1 comp")
    check(b3comp_any(CALLS["KDF_SALT"][3]) == 2 and b3comp_any(CALLS["KDF_MSG"][3]) == 2, "KDF_SALT/KDF_MSG != 2 comps")
    # KDF_SALT static prefix (pid, tag, zeros, vk) is exactly one 64-byte block before (opt_rand, ctx32)
    check(sum(CALLS["KDF_SALT"][2][:4]) == 64, "KDF_SALT static prefix is not 64 bytes")
    # KDF_MSG block 0 is (pid, tag, 0^30, R) = 64 bytes before ctx32 (block 1 = 32 bytes)
    check(sum(CALLS["KDF_MSG"][2][:4]) == 64, "KDF_MSG block 0 is not 64 bytes")
    # Both message calls hash raw M from offset 0 (zero header copy)
    for mcall in ("H_SALT", "H_MSG"):
        check(CALLS[mcall][3] == 0, f"{mcall} has non-zero header")


# ---------------------------------------------------------------------------
# 4. UFORS-42 Draft 5.0 suite verification
# ---------------------------------------------------------------------------

def verify_ufors5_suite(step_stats: dict[str, object]) -> dict[str, object]:
    b, k, a = 42, 15, 12
    D = 1 << a
    heights = [7, 7, 7, 7, 14]
    d = len(heights)
    w, L = 64, 24
    r_len = 32
    check(sum(heights) == b, "layer heights != b")
    check(k * a <= 256, "FORS index bits exceed 256")
    check(k * D <= (1 << 32), "FORS global index exceeds u32")
    check(k + 1 == 16, "H_COMMIT leaves != 16")

    # Signature length: R(32) | K_J(16) | FORS 15*(16+12*16) | HT 5*(24*16) + 42*16 = 5,760 B (45 * 128 B)
    wire = r_len + 16 + 16 * k * (a + 1) + d * 16 * L + 16 * b
    check(wire == 5760, f"wire {wire} != 5760")

    # Change 2 tree-fold counts
    otk_comp = fold_node_count(L)       # 23
    commit_comp = fold_node_count(k + 1) # 15
    check(otk_comp == 23 and commit_comp == 15, "unexpected fold counts")

    # One WOTS keygen: 12 PRF_PAIR + 24*63 CHAIN_STEP + 23 WOTS_OTK_NODE = 1547
    pk_comp = (L // 2) + L * (w - 1) + otk_comp
    check(pk_comp == 1547, f"pk_comp {pk_comp} != 1547")

    # Keygen: top height 14 (16,384 keys + 16,383 internal nodes)
    h_top = heights[-1]
    kg = (1 << h_top) * pk_comp + ((1 << h_top) - 1)
    cache = ((1 << h_top) - 1) * 16
    check(kg == 25362431, f"kg {kg} != 25362431")
    check(cache == 262128, f"cache {cache} != 262128")

    # Fixed (message-length-independent) verification compressions excluding WOTS chains and H_MSG:
    # KDF_MSG(2) + H_SUBSET(1) + FORS_LEAF(15) + FORS NODE(15*12=180)
    # + H_COMMIT_NODE(15) + 5 * WOTS_OTK_NODE(5*23=115) + HT NODE(42) = 370
    ver_fixed = 2 + 1 + k + k * a + commit_comp + d * otk_comp + b
    check(ver_fixed == 370, f"ver_fixed {ver_fixed} != 370")

    # Exact verify min/mean/max for a given message length mlen:
    # ver = ver_fixed + b3comp_any(mlen) + sum_{layer=0..4} steps_layer
    ver_stats = {}
    for mlen in (0, 64, 1024, 4096):
        mc = b3comp_any(mlen)
        vmin = ver_fixed + mc + d * step_stats["min"]
        vmean = Fraction(ver_fixed + mc) + d * step_stats["mean"]
        vmax = ver_fixed + mc + d * step_stats["max"]
        ver_stats[mlen] = (vmin, vmean, vmax)

    # Signing compressions BEFORE optional pre-release self-verify (for a given mlen):
    # Preamble: KDF_SALT(2) + H_SALT(mc) + KDF_MSG(2) + H_MSG(mc) + PRF_KEY(1) + H_SUBSET(1) = 6 + 2*mc
    # FORS build: 15 * (2048 PRF_PAIR + 4096 FORS_LEAF + 4095 NODE) = 153,585
    # H_COMMIT: 15
    # Lower 4 layers (each h=7): 4 * (128 * 1547 + 127) = 792,572
    # Top layer: 24 PRF_PAIR (leaf + sib) + (L*(w-1) - v_top) active chain steps + L*(w-1) sib chain steps + 23 sib OTK
    #            = 24 + 2*1512 - v_top + 23 = 3071 - v_top
    # Core cached Sign (2-pass, without self-verify): 949,249 + 2*mc - v_top
    # Optional pre-release self-verify adds: ver_fixed + mc + (v_low_sum + v_top)
    # Notice v_top CANCELS between top_active and self-verify!
    # So total sign+self-verify compressions = 949,619 + 3*mc + sum_{layer=0..3} v_layer!
    fors_build = k * (D // 2 + D + (D - 1))
    lower_build = sum((1 << h) * pk_comp + ((1 << h) - 1) for h in heights[:-1])
    check(fors_build == 153585, f"fors_build {fors_build} != 153585")
    check(lower_build == 792572, f"lower_build {lower_build} != 792572")
    sign_nosv_base = 6 + fors_build + commit_comp + lower_build + (2 * (L // 2) + 2 * L * (w - 1) + otk_comp)
    check(sign_nosv_base == 949249, f"sign_nosv_base {sign_nosv_base} != 949249")
    sign_base = sign_nosv_base + ver_fixed
    check(sign_base == 949619, f"sign_base {sign_base} != 949619")

    sign_nosv_stats = {}
    sign_stats = {}
    for mlen in (0, 64, 1024, 4096):
        mc = b3comp_any(mlen)
        sign_nosv_stats[mlen] = (
            sign_nosv_base + 2 * mc - step_stats["max"],
            Fraction(sign_nosv_base + 2 * mc) - step_stats["mean"],
            sign_nosv_base + 2 * mc - step_stats["min"],
        )
        smin = sign_base + 3 * mc + (d - 1) * step_stats["min"]
        smean = Fraction(sign_base + 3 * mc) + (d - 1) * step_stats["mean"]
        smax = sign_base + 3 * mc + (d - 1) * step_stats["max"]
        sign_stats[mlen] = (smin, smean, smax)

    # Salt entropy checks (32 B = 256 bits, q_s = 2^40, U up to 2^40)
    salt_target_hit = Fraction(1 << 40, 1 << 256)
    check(exact_floor_neg_log2_x100(salt_target_hit) == 21600, "salt target hit != 2^-216")
    salt_mu_hit = Fraction(1 << 80, 1 << 256)
    check(exact_floor_neg_log2_x100(salt_mu_hit) == 17600, "multi-user salt hit != 2^-176")
    salt_bday = Fraction((1 << 40) * ((1 << 40) - 1), 1 << 257)
    check(exact_floor_neg_log2_x100(salt_bday) == 17700, "salt birthday != 2^-177")

    # Exact-floor FORS margins (WORST-CASE UNROUTED PROOF BOUND — zero ITSR assumption!)
    expected_u = {0: 13004, 10: 12672, 20: 12398, 30: 12127, 40: 11885}
    u_table = {}
    for u_exp, exp_fl in expected_u.items():
        bf, _ = exact_abel_fors_bound(b, D, k, qs_exp=40, U=(1 << u_exp))
        fl = exact_floor_neg_log2_x100(bf)
        check(fl == exp_fl, f"U=2^{u_exp}: floor {fl} != {exp_fl}")
        check_frac_le_pow2_neg(bf, fl, 100)
        u_table[u_exp] = fl

    expected_over = {41: 12593, 42: 12091, 44: 10771}
    over = {}
    for qe, exp_fl in expected_over.items():
        bf, _ = exact_abel_fors_bound(b, D, k, qs_exp=qe, U=1)
        fl = exact_floor_neg_log2_x100(bf)
        check(fl == exp_fl, f"q_s=2^{qe}: floor {fl} != {exp_fl}")
        check_frac_le_pow2_neg(bf, fl, 100)
        over[qe] = fl

    # Per-key address counts
    wots_addrs = 0
    rem_bits = b
    chain_inputs = 0
    for h in heights:
        n_keys = 1 << rem_bits
        wots_addrs += n_keys
        chain_inputs += n_keys * L * (w - 1)
        rem_bits -= h
    check(rem_bits == 0, "rem_bits != 0")
    fors_leaves_total = (1 << b) * k * D

    # Routing-bias sensitivity (Routing-to-Occupancy Lemma: alpha = (1 + eps) * 2^-42)
    expected_bias = {"0%": 13004, "1%": 13003, "10%": 12983}
    bias_floors = {}
    for label, mul in (("0%", Fraction(1)), ("1%", Fraction(101, 100)), ("10%", Fraction(11, 10))):
        bf, _ = exact_abel_fors_bound(b, D, k, qs_exp=40, U=1, alpha_mul=mul)
        fl = exact_floor_neg_log2_x100(bf)
        check(fl == expected_bias[label], f"bias eps={label}: floor {fl} != {expected_bias[label]}")
        check_frac_le_pow2_neg(bf, fl, 100)
        bias_floors[label] = fl

    # Lower-layer chain compression share
    lower_chains = 4 * (1 << 7) * L * (w - 1)
    check(lower_chains == 774144, f"lower_chains {lower_chains} != 774144")

    return {
        "wire": wire, "kg": kg, "cache": cache, "pk_comp": pk_comp,
        "fors_build": fors_build, "lower_build": lower_build, "lower_chains": lower_chains,
        "ver_fixed": ver_fixed, "ver_stats": ver_stats, "sign_nosv_stats": sign_nosv_stats, "sign_stats": sign_stats,
        "u_table": u_table, "over": over, "bias_floors": bias_floors,
        "wots_addrs": wots_addrs, "chain_inputs": chain_inputs,
        "fors_leaves_total": fors_leaves_total,
    }


# ---------------------------------------------------------------------------
# 5. Orientation estimates (floating point, printed only, never asserted)
# ---------------------------------------------------------------------------

def print_orientation(b: int, k: int, a: int) -> None:
    D = 1 << a
    lam = 2.0 ** (40 - b)  # 0.25
    # Poisson approximation for max-load tail at q_s = 2^40, b = 42
    tail10 = sum(math.exp(-lam) * (lam ** r) / math.factorial(r) for r in range(10, 30))
    pr_m1_ge10 = -math.expm1(-(2.0 ** b) * tail10)
    print(f"  Poisson orientation at q_s=2^40, b=42: E[#leaves load >= 10] ~ {(2.0**b)*tail10:.3f}, Pr[M_1 >= 10] ~ {pr_m1_ge10*100:.1f}%")
    # Defense-in-depth routed average 1-trial coverage under J = low_42(mu_1) (Poisson(0.25)):
    # both exact independent expectation [1 - (1 - 1/D)^r]^k and ceiling (r/D)^k
    routed_exp = sum(math.exp(-lam) * (lam ** r) / math.factorial(r) * ((1.0 - (1.0 - 1.0 / D) ** r) ** k) for r in range(1, 25))
    routed_ub = sum(math.exp(-lam) * (lam ** r) / math.factorial(r) * ((r / D) ** k) for r in range(1, 25))
    print(f"  Defense-in-depth routed avg 1-trial coverage (J = low_42(mu_1), Poisson(1/4)):")
    print(f"    independent-opening expectation: ~2^{math.log2(routed_exp):.2f}  |  ceiling (r/D)^k avg: ~2^{math.log2(routed_ub):.2f}")
    print(f"    (Compare illustrative load r=9: (9/4096)^15 = 2^{k * math.log2(9 / D):.2f}, r=10: (10/4096)^15 = 2^{k * math.log2(10 / D):.2f})")

    print("\n  Rough over-budget orientation (unrouted worst leaf, floating point):")
    rows = []
    for e in range(40, 60):
        lam_e = 2.0 ** (e - b)
        r_max = 1
        r = 1
        while True:
            log2_cnt = b + (-lam_e + r * math.log(lam_e) - math.lgamma(r + 1)) / math.log(2)
            if log2_cnt >= 0:
                r_max = r
            elif r > lam_e + 60:
                break
            r += 1
        frac = -math.expm1(-r_max / D)
        lp = k * math.log2(frac)
        lq = max(0.0, -32.0 - lp)
        rows.append((e, r_max, lp, lq))
    for e, r_max, lp, lq in rows:
        if e in (40, 42, 44, 46, 48, 50, 52, 54, 56, 58):
            print(f"    q_s=2^{e}: typical max load ~{r_max:6d} | one trial covered ~2^{lp:7.1f} | trials for 2^-32: ~2^{lq:5.1f}")
    for c in (10, 20, 30, 40):
        e, _, _, lq = min(rows, key=lambda x: 2.0 ** (x[0] + c) + 2.0 ** (x[3] + 2))
        tot = math.log2(2.0 ** (e + c) + 2.0 ** (lq + 2))
        print(f"    signer query cost 2^{c} c: ~2^{e} sigs, ~2^{lq:.0f} trials, total ~2^{tot:.0f}")

    print("\n  Stuck-RNG attack on an UNHEDGED signer (why hedged signing is recommended):")
    for r in (500, 2000, 4000):
        frac = 1.0 - (1.0 - 1.0 / D) ** r
        prep = math.log2(r) + b
        forge = b - k * math.log2(frac)
        tot = math.log2(2.0 ** prep + 2.0 ** forge)
        print(f"    r={r:4d} targeted msgs on leaf J=0: exposed {frac*100:4.1f}%/tree | prep ~2^{prep:.1f} | forge ~2^{forge:.1f} | total ~2^{tot:.1f}")


def check_address_encodings() -> None:
    """Concrete serialization and injectivity checks for all logical tweaks:
    - FORS parent height indexing t * 2^(11 - h) + floor(x / 2^(h+1)) across h = 0..11, t = 0..14
    - PRF_PAIR even/odd halves and disjointness between FORS (0xFF, 0) and WOTS (layer 0..4, 1)
    - Maximum index widths (J = 2^42 - 1, g = 61,439, kidx, pair, pos, height, chain)
    - Binary fold tweak uniqueness and odd-node promotion (WOTS_OTK_NODE len=24, H_COMMIT_NODE len=16)."""
    def hdr_bytes(tag: int, a: int, b: int, idx: int) -> bytes:
        check(0 <= tag < 256 and 0 <= a < 256 and 0 <= b < 256, "header byte overflow")
        check(0 <= idx < (1 << 64), "header idx64 overflow")
        return bytes([0x56, tag, a, b]) + idx.to_bytes(8, "little")

    J_max = (1 << 42) - 1
    # 1. FORS parent heights: verify global injectivity across (t, h, parent_idx) and root recovery at h=11
    fors_node_tweaks: set[bytes] = set()
    for t in range(15):
        for h in range(12):
            step = 1 << (h + 1)
            for x in (0, 1, 2047, 2048, 4094, 4095):
                g = (t << 12) + x
                pidx = g >> (h + 1)
                expected = t * (1 << (11 - h)) + (x // step)
                check(pidx == expected, f"FORS parent idx mismatch at t={t}, h={h}, x={x}")
                if h == 11:
                    check(pidx == t, f"FORS top parent idx {pidx} != tree {t}")
                tw = hdr_bytes(0x09, 0xFF, h, J_max) + pidx.to_bytes(4, "little")
                # Same logical parent (t, h, pidx) maps to same tweak; distinct (t, h, pidx) map to distinct tweaks
                fors_node_tweaks.add(tw)
    # Count distinct (t, h, pidx) sampled: h=11 -> 15*1; h=10 -> 15*2; h=9 -> 15*4; h<=8 -> 15*4 (from 6 boundary x's)
    # Specifically check that distinct (t1, h1, pidx1) != (t2, h2, pidx2) never collide:
    seen_fors: dict[bytes, tuple[int, int, int]] = {}
    for t in range(15):
        for h in range(12):
            for p_local in (0, (1 << (11 - h)) - 1):
                pidx = t * (1 << (11 - h)) + p_local
                tw = hdr_bytes(0x09, 0xFF, h, J_max) + pidx.to_bytes(4, "little")
                key = (t, h, pidx)
                if tw in seen_fors:
                    check(seen_fors[tw] == key, f"FORS NODE tweak collision: {seen_fors[tw]} vs {key}")
                seen_fors[tw] = key

    # 2. PRF_PAIR even/odd halves and disjointness between FORS and WOTS layers 0..4
    prf_slots: set[tuple[bytes, int]] = set()
    for g in (0, 1, 4095, 4096, 61438, 61439):
        tw = hdr_bytes(0x01, 0xFF, 0x00, J_max) + (g >> 1).to_bytes(4, "little")
        slot = (tw, g & 1)
        check(slot not in prf_slots, f"duplicate FORS PRF slot g={g}")
        prf_slots.add(slot)
    heights = (7, 7, 7, 7, 14)
    shift = 0
    for layer, h_l in enumerate(heights):
        kidx_max = J_max >> shift
        check(kidx_max < (1 << 42), "kidx_max overflow")
        for c in range(24):
            tw = hdr_bytes(0x01, layer, 0x01, kidx_max) + (c >> 1).to_bytes(4, "little")
            slot = (tw, c & 1)
            check(slot not in prf_slots, f"PRF slot collision at layer={layer}, c={c}")
            prf_slots.add(slot)
        # Check HT NODE tweaks never collide with FORS NODE tweaks (layer 0..4 vs 0xFF)
        tree_max = 0 if layer == 4 else (kidx_max >> h_l)
        leaf_max = kidx_max if layer == 4 else (kidx_max & ((1 << h_l) - 1))
        for h in range(h_l):
            tw = hdr_bytes(0x09, layer, h, tree_max) + (leaf_max >> (h + 1)).to_bytes(4, "little")
            check(tw not in seen_fors, f"HT NODE collided with FORS NODE at layer={layer}, h={h}")
        shift += h_l
    check(shift == 42, "layer shift sum != 42")

    # 3. Binary fold tweak uniqueness + L-tree odd-node promotion at height 3
    def trace_fold(tag: int, layer: int, init_len: int, idx64: int) -> tuple[list[int], set[bytes]]:
        cur = init_len
        h = 0
        lens = [cur]
        tweaks: set[bytes] = set()
        while cur > 1:
            pairs = cur // 2
            for i in range(pairs):
                tw = hdr_bytes(tag, layer, h, idx64) + i.to_bytes(4, "little")
                check(tw not in tweaks, f"duplicate fold tweak tag={tag:#x} h={h} i={i}")
                tweaks.add(tw)
            cur = (cur + 1) // 2
            h += 1
            lens.append(cur)
        return lens, tweaks

    wots_lens, wots_tw = trace_fold(0x08, 4, 24, (1 << 14) - 1)
    check(wots_lens == [24, 12, 6, 3, 2, 1], f"unexpected WOTS L-tree schedule {wots_lens}")
    check(len(wots_tw) == 23, f"WOTS L-tree tweaks {len(wots_tw)} != 23")
    commit_lens, commit_tw = trace_fold(0x0A, 0, 16, J_max)
    check(commit_lens == [16, 8, 4, 2, 1], f"unexpected H_COMMIT schedule {commit_lens}")
    check(len(commit_tw) == 15, f"H_COMMIT tweaks {len(commit_tw)} != 15")
    check(wots_tw.isdisjoint(commit_tw), "WOTS_OTK_NODE and H_COMMIT_NODE tweaks overlapped")


def check_theorem2_ledger() -> None:
    """Exact symbolic/rational regression checks for the 5-lemma Adaptive Classical ROM Theorem 2
    bad-event ledger (Lemmas 2–5 + Event 1) across edge and target regimes (q_s=0, 1, 2^40; q_h=0, 1, 2^40, 2^128)."""
    # Exact 128-bit verifier public-compression cap C_128 = 367 + max_wots_steps (strictly independent of |M*|)
    # 367 = 15 FORS_LEAF + 180 FORS NODE + 15 H_COMMIT_NODE + 5*23 WOTS_OTK_NODE + 42 HT NODE
    c128_fixed = 15 + 15 * 12 + 15 + 5 * 23 + 42
    check(c128_fixed == 367, f"c128_fixed {c128_fixed} != 367")
    c128_max = c128_fixed + 5 * 1386
    check(c128_max == 7297, f"c128_max {c128_max} != 7297")

    for n in (0, 1, 2, 17, 1 << 40):
        for h in (0, 1, 2, 19, 1 << 40, 1 << 128):
            # Lemma 5: Typed-to-single-RO coupling numerator over 2^256
            #   sk_seed in {vk, pk_key32}: 2
            #   A queries sk_seed or <= n distinct K_salt^(u): (n + 1) * h
            #   K_salt^(u) in {sk_seed, vk, pk_key32} or K_salt^(u) == K_salt^(v): 3*n + n*(n-1)//2
            #   Any of <= h + n + 1 evaluated K_1 hits {sk_seed, vk, pk_key32} or any K_salt^(u): (h + n + 1) * (n + 3)
            lem5 = 2 + (n + 1) * h + 3 * n + (n * (n - 1)) // 2 + (h + n + 1) * (n + 3)
            # Check exact algebraic expansion: 2*n*h + 4*h + (3*n^2 + 13*n)//2 + 5
            check(2 * lem5 == 4 * n * h + 8 * h + 3 * n * n + 13 * n + 10, f"lem5 mismatch at n={n}, h={h}")

            # Lemma 4: Adaptive presampling & programming conflicts in typed game G_tilde (numerator over 2^256)
            #   Fresh salt collision among <= n novel (opt_rand, M) draws: n*(n-1)//2
            #   A prequeried O_kdf(R_i): n * h
            #   Honest K_{1,i} hits earlier queried O_msg key or earlier honest K_{1,i'}: n*h + n*(n-1)//2
            #   Fresh mu_tilde_i hits earlier adversarial O_sub query or earlier mu_tilde_{i'}: n*h + n*(n-1)//2
            lem4_prog = 3 * n * h + 3 * (n * (n - 1)) // 2

            # Event 1 (msgTarget): <= (h + 1) first unprogrammed O_msg evaluations hitting <= n honest mu_tilde_i
            ev1 = (h + 1) * n

            # Exact combined 256-bit numerator: ALL halves cancel cleanly to exact integer!
            total_256 = lem5 + lem4_prog + ev1
            expected_256 = 6 * n * h + 4 * h + 3 * n * n + 6 * n + 5
            check(total_256 == expected_256, f"total_256 {total_256} != {expected_256} at n={n}, h={h}")

    # Verify concrete dominance at q_s = 2^40, q_h = 2^128
    n40, h128 = 1 << 40, 1 << 128
    term256 = Fraction(6 * n40 * h128 + 4 * h128 + 3 * n40 * n40 + 6 * n40 + 5, 1 << 256)
    check(term256 < Fraction(1, 1 << 85), f"256-bit term unexpectedly large: {float(term256)}")


def verify_comparator_sketches(step_stats: dict[str, object]) -> None:
    """Exact-rational verification of comparator sketches:
    (A) BLINCS-SHAKE128-q64 (matched budget & primitive family to SLH-DSA-SHAKE-128s at q_s = 2^64,
        with 12-byte le96 address index for b=66 -> max fixed public input 64 B, key+in = 96 B < 136 B!)
    (B) BLINCS-Keccak256-q32 (matched to leanSPHINCS at q_s = 2^32, Keccak-256 rate = 136 B)."""
    # For b=66 (q_s=2^64): widening idx from 8 B (le64) to 12 B (le96) adds +4 B to fixed headers:
    #   H_SUBSET = 1+1+2+12+16+32 = 64 B; NODE/WOTS_OTK/H_COMMIT = 1+1+1+1+12+4+16+16 = 52 B.
    #   Direct key-concatenation sponge input: 32 B key + <= 64 B = <= 96 B (< 136 B SHAKE256/Keccak-256 rate & < 168 B SHAKE128 rate!).
    check(32 + 64 < 136 and 32 + 64 < 168, "b=66 keyed public call exceeds sponge rate")
    # For b=35 (q_s=2^32): standard 8 B le64 index fits, 32 + 60 = 92 B < 136 B!
    check(32 + 60 < 136, "b=35 keyed public call exceeds Keccak-256 rate")

    # (A1) BLINCS-SHAKE128-q64 (W16 speed-matched): b=66, [9,9,9,9,9,9,12], W=16 L=35, FORS 16x2^12, |R|=32 B
    bf64, _ = exact_abel_fors_bound(66, 1 << 12, 16, qs_exp=64, U=1)
    fl64 = exact_floor_neg_log2_x100(bf64)
    check(fl64 == 13093, f"BLINCS-SHAKE128-q64 floor {fl64} != 13093")
    check_frac_le_pow2_neg(bf64, fl64, 100)
    sig_s64_w16 = 32 + 16 + 16 * (12 + 1) * 16 + 7 * 35 * 16 + 66 * 16
    check(sig_s64_w16 == 8352, f"sig_s64_w16 {sig_s64_w16} != 8352")
    pk_w16 = 18 + 35 * 15 + 34  # 18 PRF_PAIR (for 35 chains) + 525 chain + 34 L-tree = 577
    check(pk_w16 == 577, "pk_w16 != 577")
    sign_s64_w16 = 16 * (2048 + 4096 + 4095) + 16 + 6 * (512 * pk_w16 + 511)
    check(sign_s64_w16 == 1939450, f"sign_s64_w16 {sign_s64_w16} != 1939450")

    # (A2) BLINCS-SHAKE128-q64 (W64 size-matched): b=66, [7,7,7,7,7,7,10,14], W=64 L=24, FORS 16x2^12, |R|=32 B
    sig_s64_w64 = 32 + 16 + 16 * (12 + 1) * 16 + 8 * 24 * 16 + 66 * 16
    check(sig_s64_w64 == 7504, f"sig_s64_w64 {sig_s64_w64} != 7504")
    sign_s64_w64 = 16 * (2048 + 4096 + 4095) + 16 + (6 * (128 * 1547 + 127) + (1024 * 1547 + 1023))
    check(sign_s64_w64 == 2937849, f"sign_s64_w64 {sign_s64_w64} != 2937849")
    # (A3) Compact 7-layer W64 [9,9,9,9,9,9,12]: 7,120 B
    sig_s64_w64_7 = 32 + 16 + 16 * (12 + 1) * 16 + 7 * 24 * 16 + 66 * 16
    check(sig_s64_w64_7 == 7120, f"sig_s64_w64_7 {sig_s64_w64_7} != 7120")
    sign_s64_w64_7 = 16 * (2048 + 4096 + 4095) + 16 + 6 * (512 * 1547 + 511)
    check(sign_s64_w64_7 == 4919290, f"sign_s64_w64_7 {sign_s64_w64_7} != 4919290")

    # (B) BLINCS-Keccak256-q32: b=35, [7,7,7,14], W=64 L=24, FORS 16x2^11, |R|=32 B (uniform salt!)
    bf32, _ = exact_abel_fors_bound(35, 1 << 11, 16, qs_exp=32, U=1)
    fl32 = exact_floor_neg_log2_x100(bf32)
    check(fl32 == 13058, f"BLINCS-Keccak256-q32 floor {fl32} != 13058")
    check_frac_le_pow2_neg(bf32, fl32, 100)
    sig_k32 = 32 + 16 + 16 * (11 + 1) * 16 + 4 * 24 * 16 + 35 * 16
    check(sig_k32 == 5216, f"sig_k32 {sig_k32} != 5216")
    sign_k32 = 16 * (1024 + 2048 + 2047) + 16 + 3 * (128 * 1547 + 127)
    check(sign_k32 == 676349, f"sign_k32 {sign_k32} != 676349")
    ver_k32_mean = Fraction(2 + 16 * 12 + 16 + 4 * 23 + 35 + 1) + 4 * step_stats["mean"]
    print(f"  BLINCS-SHAKE128-q64 (q=2^64, b=66, FORS 16x2^12, |R|=32B, no ITSR): floor={fmt_x100(fl64)}")
    print(f"    W16 [9x6,12]: sig={sig_s64_w16:,} B (+496 B vs SLH-DSA-128s), cached lower+FORS={sign_s64_w16:,} perms")
    print(f"    W64 [7x6,10,14]: sig={sig_s64_w64:,} B (-352 B vs SLH-DSA-128s), cached lower+FORS={sign_s64_w64:,} perms")
    print(f"    W64 [9x6,12]: sig={sig_s64_w64_7:,} B (-736 B vs SLH-DSA-128s), cached lower+FORS={sign_s64_w64_7:,} perms")
    print(f"  BLINCS-Keccak256-q32 (q=2^32, b=35, [7,7,7,14], W64, FORS 16x2^11, |R|=32B, no ITSR): floor={fmt_x100(fl32)}")
    print(f"    sig={sig_k32:,} B, cached lower+FORS={sign_k32:,} perms, verify mean~{float(ver_k32_mean):.1f} perms")


def run_all() -> None:
    print("== 1. Classic base-64 Winternitz checksum encoding (L = 24) ==")
    test_msgs = [0, 1, 63, 64, (1 << 64) - 1, 1 << 64, 0x0123456789ABCDEF_FEDCBA9876543210, (1 << 128) - 2, (1 << 128) - 1]
    # Add 200 deterministic pseudorandom values
    st = 0x9E3779B97F4A7C15
    for _ in range(200):
        st = (st * 6364136223846793005 + 1442695040888963407) & ((1 << 128) - 1)
        test_msgs.append(st)
    vecs = [encode_checksum(m) for m in test_msgs]
    for i in range(len(vecs)):
        for j in range(len(vecs)):
            if test_msgs[i] != test_msgs[j]:
                check(any(vecs[j][c] > vecs[i][c] for c in range(24)), "checksum antichain failed")
    stats = exact_checksum_step_stats()
    print(f"  antichain verified on {len(test_msgs)} values ({len(test_msgs)*(len(test_msgs)-1)} distinct pairs)")
    print(f"  verifier chain steps per layer: min={stats['min']}, exact mean={float(stats['mean']):.4f}, max={stats['max']}")

    print("\n== 2. BLINCS One-Pass hash-call layouts, tags, alignment, address encodings, 1-block invariant ==")
    check_layouts()
    check_address_encodings()
    # Executable byte-for-byte PID = 0x56 (ctx32) known-answer serialization & singleton-promotion trace check
    # Uses check() (never stripped under python3 -O) and cross-checks blincs_0x56_kat.json directly.
    import json, pathlib, struct
    def _hdr(tag, a, b, idx):
        return bytes([0x56, tag, a, b]) + struct.pack("<Q", idx)
    _A = bytes(range(0x00, 0x10))
    _B = bytes(range(0x10, 0x20))
    _V = _A + _B
    _O = bytes(range(0x20, 0x40))
    _C = bytes(range(0x40, 0x60))
    _M = bytes([0x00, 0x80, 0xff])
    _J = 0x12345
    _g = 0x2005
    _i_l1 = _J >> 7
    _kat = [
        ("PRF_PAIR FORS g=0x2005",
         _hdr(0x01, 0xff, 0x00, _J) + struct.pack("<I", _g >> 1),
         bytes.fromhex("5601ff00452301000000000002100000")),
        ("PRF_PAIR WOTS chain 5",
         _hdr(0x01, 0x01, 0x01, _i_l1) + struct.pack("<I", 5 >> 1),
         bytes.fromhex("56010101460200000000000002000000")),
        ("PRF_KEY",
         _hdr(0x02, 0x00, 0x00, _J) + b"\x00" * 4,
         bytes.fromhex("56020000452301000000000000000000")),
        ("KDF_SALT",
         bytes([0x56, 0x03]) + b"\x00" * 30 + _V + _O + _C,
         bytes.fromhex("5603" + "00" * 30 + "000102030405060708090a0b0c0d0e0f"
                       "101112131415161718191a1b1c1d1e1f"
                       "202122232425262728292a2b2c2d2e2f"
                       "303132333435363738393a3b3c3d3e3f"
                       "404142434445464748494a4b4c4d4e4f"
                       "505152535455565758595a5b5c5d5e5f")),
        ("H_SALT raw M",
         _M,
         bytes.fromhex("0080ff")),
        ("KDF_MSG",
         bytes([0x56, 0x04]) + b"\x00" * 30 + _O + _C,
         bytes.fromhex("5604" + "00" * 30
                       + "202122232425262728292a2b2c2d2e2f"
                       + "303132333435363738393a3b3c3d3e3f"
                       + "404142434445464748494a4b4c4d4e4f"
                       + "505152535455565758595a5b5c5d5e5f")),
        ("H_SUBSET",
         bytes([0x56, 0x05, 0x00, 0x00]) + struct.pack("<Q", _J) + _A + _V,
         bytes.fromhex("560500004523010000000000"
                       "000102030405060708090a0b0c0d0e0f"
                       "000102030405060708090a0b0c0d0e0f"
                       "101112131415161718191a1b1c1d1e1f")),
        ("H_MSG raw M",
         _M,
         bytes.fromhex("0080ff")),
        ("FORS_LEAF",
         _hdr(0x06, 0x00, 0x00, _J) + struct.pack("<I", _g) + _A,
         bytes.fromhex("56060000452301000000000005200000"
                       "000102030405060708090a0b0c0d0e0f")),
        ("CHAIN_STEP c=5 p=9",
         _hdr(0x07, 0x01, 0x05, _i_l1) + struct.pack("<I", 9) + _A,
         bytes.fromhex("56070105460200000000000009000000"
                       "000102030405060708090a0b0c0d0e0f")),
        ("WOTS_OTK_NODE final pair",
         _hdr(0x08, 0x01, 0x04, _i_l1) + struct.pack("<I", 0) + _A + _B,
         bytes.fromhex("56080104460200000000000000000000"
                       "000102030405060708090a0b0c0d0e0f"
                       "101112131415161718191a1b1c1d1e1f")),
        ("NODE FORS h=2",
         _hdr(0x09, 0xff, 0x02, _J) + struct.pack("<I", _g >> 3) + _A + _B,
         bytes.fromhex("5609ff02452301000000000000040000"
                       "000102030405060708090a0b0c0d0e0f"
                       "101112131415161718191a1b1c1d1e1f")),
        ("H_COMMIT_NODE h=1 u=2",
         _hdr(0x0a, 0x00, 0x01, _J) + struct.pack("<I", 2) + _A + _B,
         bytes.fromhex("560a0001452301000000000002000000"
                       "000102030405060708090a0b0c0d0e0f"
                       "101112131415161718191a1b1c1d1e1f")),
    ]
    check(len(_kat) == 13, f"expected 13 KAT entries, got {len(_kat)}")
    for _name, _got, _exp in _kat:
        check(_got == _exp, f"KAT mismatch in {_name}: {_got.hex()} != {_exp.hex()}")
    _kat_json_path = pathlib.Path(__file__).with_name("blincs_0x56_kat.json")
    check(_kat_json_path.exists(), f"required KAT JSON file missing: {_kat_json_path}")
    _jdata = json.loads(_kat_json_path.read_text())
    check(_jdata["pid"] == "0x56", "blincs_0x56_kat.json pid mismatch")
    _jrows = _jdata["domain_kats"]["rows"]
    check(len(_jrows) == 13, f"expected 13 JSON domain rows, got {len(_jrows)}")
    _exp_outlens = [32, 32, 16, 32, 32, 32, 32, 32, 16, 16, 16, 16, 16]
    check(len(_exp_outlens) == len(_kat), "expected outlen table length mismatch")
    for _idx, ((_name, _got, _), _jrow, _exp_ol) in enumerate(zip(_kat, _jrows, _exp_outlens), start=1):
        check(str(_jrow["num"]) == str(_idx), f"JSON KAT row index mismatch on {_name}")
        check(_got.hex() == _jrow["inp"], f"JSON KAT input mismatch on {_name}")
        check(len(bytes.fromhex(_jrow["key"])) == 32, f"JSON KAT key len mismatch on {_name}")
        check(_jrow["outlen"] == _exp_ol, f"JSON KAT expected outlen mismatch on {_name}: {_jrow['outlen']} != {_exp_ol}")
        check(len(bytes.fromhex(_jrow["out"])) == _exp_ol, f"JSON KAT out bytes len mismatch on {_name}")
    # Three Winternitz digit vectors (0^16, ff^16, and non-palindromic 00..0f endianness check)
    _d0 = encode_checksum(0)
    check(_d0 == [0] * 22 + [42, 21], f"WOTS 0^16 digits mismatch: {_d0}")
    _df = encode_checksum((1 << 128) - 1)
    check(_df == [63] * 21 + [3, 60, 0], f"WOTS ff^16 digits mismatch: {_df}")
    _dend = encode_checksum(int.from_bytes(bytes(range(16)), "little"))
    check(_dend == [0, 4, 32, 0, 3, 16, 16, 1, 6, 28, 0, 2, 9, 40, 48, 2, 12, 52, 32, 3, 15, 0, 41, 16],
          f"WOTS endianness vector mismatch: {_dend}")
    check(sum(_dend) == 378, f"WOTS endianness V != 378: {sum(_dend)}")
    # Explicit ordered check of all 23 WOTS fold calls (24->12->6->3->2->1, promoting H(2,2) unchanged at h=3)
    _nodes = [f"n{k}".encode() for k in range(24)]
    _trace = []
    _h = 0
    while len(_nodes) > 1:
        _nxt = []
        _u = 0
        for _k in range(0, len(_nodes) - 1, 2):
            _trace.append((_h, _u, _nodes[_k], _nodes[_k + 1]))
            _nxt.append(f"H({_h},{_u})".encode())
            _u += 1
        if len(_nodes) % 2 == 1:
            _nxt.append(_nodes[-1])  # promoted unchanged!
        _nodes = _nxt
        _h += 1
    _exp_trace = (
        [(0, u, f"n{2*u}".encode(), f"n{2*u+1}".encode()) for u in range(12)]
        + [(1, u, f"H(0,{2*u})".encode(), f"H(0,{2*u+1})".encode()) for u in range(6)]
        + [(2, u, f"H(1,{2*u})".encode(), f"H(1,{2*u+1})".encode()) for u in range(3)]
        + [(3, 0, b"H(2,0)", b"H(2,1)")]
        + [(4, 0, b"H(3,0)", b"H(2,2)")]
    )
    check(_trace == _exp_trace, f"23-call fold trace mismatch: len={len(_trace)}")
    print("  all 12 calls checked: 10 tagged domains disjoint, 4-byte aligned, every 128-bit public hash <= 48 B, H_SUBSET = 60 B (1 comp)")
    print(f"  all {len(_kat)} PID = 0x56 domain-KAT serialized inputs & metadata (cross-checked against blincs_0x56_kat.json), 3 WOTS encodings, and all 23 ordered fold calls verified")
    print("  KDF_SALT = 128 B (2 comp, incl. ctx32); KDF_MSG = 96 B (2 comp, incl. ctx32); H_SALT and H_MSG hash raw M from offset 0")

    print("\n== 3. BLINCS-BLAKE3-q40-7-7-7-7-14 exact parameters, counts, and static occupancy floors ==")
    s = verify_ufors5_suite(stats)
    print(f"  wire={s['wire']} B ({s['wire']/1024:.3f} KiB) | keygen={s['kg']:,d} c | cache={s['cache']:,d} B ({s['cache']/1024:.2f} KiB)")
    print(f"  WOTS pk={s['pk_comp']} c (12 PRF + 1512 chain + 23 L-tree) | FORS build={s['fors_build']:,d} c | lower 4 layers={s['lower_build']:,d} c (chains={s['lower_chains']:,d}, {s['lower_chains']/float(s['sign_stats'][64][1])*100:.2f}% of mean sign)")
    for ml in (0, 64, 1024, 4096):
        vmin, vmean, vmax = s["ver_stats"][ml]
        nmin, nmean, nmax = s["sign_nosv_stats"][ml]
        smin, smean, smax = s["sign_stats"][ml]
        print(f"  msg={ml:4d} B: verify={vmin}/{float(vmean):.1f}/{vmax} | sign(2-pass)={nmin:,d}/{float(nmean):,.1f}/{nmax:,d} | sign+ver(3-pass)={smin:,d}/{float(smean):,.1f}/{smax:,d} c")
    print("  unrouted static occupancy floors (exact rational UB, U=1..2^40, q_s=2^40): " +
          "  ".join(f"U=2^{e}: {fmt_x100(s['u_table'][e])}" for e in (0, 10, 20, 30, 40)))
    print("  routing-bias sensitivity (U=1, q_s=2^40, alpha=(1+eps)*2^-42): " +
          "  ".join(f"eps={lbl}: {fmt_x100(fl)}" for lbl, fl in s["bias_floors"].items()))
    print("  unrouted over-budget (exact floor, U=1): " +
          "  ".join(f"q_s=2^{e}: {fmt_x100(s['over'][e])}" for e in (41, 42, 44)))
    print(f"  per key: WOTS addrs 2^{math.log2(s['wots_addrs']):.2f}, chain inputs 2^{math.log2(s['chain_inputs']):.2f}, "
          f"FORS leaves 2^{math.log2(s['fors_leaves_total']):.2f}")

    print("\n== 4. Theorem 2 five-lemma adaptive ROM ledger (exact-arithmetic regression on a grid) ==")
    check_theorem2_ledger()
    print("  C_128 <= 7,297 (independent of |M*|); exact 256-bit numerator = 6*q_s*q_h + 4*q_h + 3*q_s^2 + 6*q_s + 5 verified across edge/full regimes")

    print("\n== 5. Comparator sketches (exact rational floors, matched primitives & budgets) ==")
    verify_comparator_sketches(stats)

    print("\n== 6. Orientation estimates (floating point, not asserted) ==")
    print_orientation(42, 15, 12)

    print("\nALL BLINCS ONE-PASS EXACT CHECKS PASSED.")


if __name__ == "__main__":
    run_all()
