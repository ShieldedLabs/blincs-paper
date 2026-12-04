#!/usr/bin/env python3
"""
Exact-rational reproducibility verifier for selected counts, sizes, occupancy bounds,
and benchmark ratios in BLINCS_COMPARISON.tex (Tables 1, 4, 5, and 6).

Zero external dependencies (Python 3 stdlib only, exact integer and Fraction arithmetic).
Uses explicit check() guards (never stripped under python3 -O / -BO) to verify:
  1. Exact wire sizes (VK, Sig, VK+Sig) and top-tree cache sizes (internal-only vs. full).
  2. Exact WOTS+ verifier chain-step means (w = 16, 32, and 64) via exact DP in both
     BLINCS digit orientation (verifier walks d_c) and FIPS 205 orientation (verifier walks w-1-d_c).
  3. Table 4 platform-independent hash operation counts (64 B messages; Bonsai counts are from Valar Group's Bonsai spec):
     - BLINCS (BLAKE3, PID = 0x56: KeyGen, 2-pass cached Sign, 3-pass cached Sign+Verify, uncached, Verify)
     - BLINCS-144 (BLAKE3, PID = 0x57, n = 20 B, w = 32, 17x2^12 FORS: KeyGen, 2-pass/3-pass cached Sign, uncached, Verify)
     - SLH-DSA-B-128s / -128f (unkeyed BLAKE3 instantiation)
     - SLH-DSA-SHA2-128s (public-seed midstate SHA-256)
     - SLH-DSA-SHAKE-128s / -128f (Keccak-f[1600])
     - HSS/LMS (RFC 8554 32 B SHA-256 and SP 800-208 24 B SHA-256/192 at h = 20+20, w = 8)
  4. Table 5 matched-budget, matched-family SHAKE128 (q_s = 2^64) & Keccak-256 (q_s = 2^32) sketches,
     exact integer-rational FORS* occupancy bounds (130.93 / 130.04 / 130.58), and
     same-geometry q_s = 2^40 plain FIPS-orientation SLH-DSA-B-q40 controls (w = 16 and w = 64).
  5. Table 6 derived headline speed ratios across all 6 bare-metal CPUs + 1 ARM64 VM (exact Fraction).

Run with: python3 -BO check_comparison_counts.py
"""

from __future__ import annotations

import math
from fractions import Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def b3_comps(n: int) -> int:
    """Exact BLAKE3 64-byte compression count for an n-byte message."""
    if n == 0:
        return 1
    blocks = (n + 63) // 64
    chunks = (n + 1023) // 1024
    return blocks + (chunks - 1)


def sha256_comps(n: int) -> int:
    """Exact SHA-256 compression count for an n-byte input (9-byte padding overhead)."""
    return (n + 9 + 63) // 64


def shake_perms(n: int, rate: int) -> int:
    """Exact sponge absorb permutations (1-byte domain/pad overhead) for rate in {136, 168}."""
    return (n + 1 + rate - 1) // rate


def exact_wots_verifier_mean(n_bits: int, w: int) -> tuple[int, int, int, Fraction, Fraction]:
    """Exact WOTS verifier chain-step means for an n_bits uniform target over radix w.

    Returns (len1, len2, len_total, mean_blincs, mean_fips):
      - mean_blincs: BLINCS orientation (verifier walks d_c on message digits and c_j on checksum digits)
      - mean_fips:   FIPS 205 orientation (verifier walks w-1-d_c on message digits and w-1-c_j on checksum digits)
    Note: checksum asymmetry (and partial top digit at w=64) makes mean_blincs != mean_fips.
    """
    log2_w = int(round(math.log2(w)))
    check(1 << log2_w == w, f"radix {w} not power of 2")
    len1 = (n_bits + log2_w - 1) // log2_w
    top_bits = n_bits - (len1 - 1) * log2_w
    top_max = (1 << top_bits) - 1
    max_csum = len1 * (w - 1)
    len2 = int(math.floor(math.log(max_csum, w))) + 1

    # Exact distribution of checksum s = sum_{c=0}^{len1-1} (w-1 - d_c)
    dp: dict[int, int] = {0: 1}
    for c in range(len1):
        dmax = top_max if c == len1 - 1 else (w - 1)
        ndp: dict[int, int] = {}
        for s, cnt in dp.items():
            for d in range(dmax + 1):
                ns = s + ((w - 1) - d)
                ndp[ns] = ndp.get(ns, 0) + cnt
        dp = ndp

    total = sum(dp.values())
    check(total == (1 << n_bits), f"DP total {total} != 2^{n_bits}")

    num_blincs = 0
    num_fips = 0
    for s, cnt in dp.items():
        csum_digits = []
        rem = s
        for _ in range(len2):
            csum_digits.append(rem % w)
            rem //= w
        check(rem == 0, "checksum overflow")
        v_blincs = (len1 * (w - 1) - s) + sum(csum_digits)
        v_fips = s + sum((w - 1) - d for d in csum_digits)
        check(v_blincs + v_fips == (len1 + len2) * (w - 1), "pointwise orientation sum mismatch")
        num_blincs += cnt * v_blincs
        num_fips += cnt * v_fips

    return len1, len2, len1 + len2, Fraction(num_blincs, total), Fraction(num_fips, total)


def certify_fors_occupancy_floor(b: int, qs_exp: int, k: int, a: int, floor_x100: int) -> Fraction:
    """Certify -log2(B) >= floor_x100 / 100 per fresh FORS trial using pure exact integer arithmetic.

    Uses the exact tail upper bound Pr[max_load >= i] <= min(1, 2^b * lambda^i / i!) with lambda = 2^(qs_exp - b)
    and exact Fraction accumulation: E[N^k] <= sum_{i>=1} (i^k - (i-1)^k) * min(1, 2^b * lambda^i / i!).
    At the cutoff i_max, explicitly checks that the consecutive-term ratio including the polynomial
    growth factor ((i+1)/i)^k is strictly < 1/2 so 2 * term_i_max is a strict geometric tail upper bound,
    then certifies prob_ub^100 * 2^floor_x100 <= 1 in exact integers (zero float reliance).
    """
    lam = Fraction(1 << qs_exp, 1 << b)
    two_b = 1 << b
    two_ak = 1 << (a * k)
    bound = Fraction(0)
    lam_pow = Fraction(1)
    fact = 1
    closed = False
    for i in range(1, 300):
        lam_pow *= lam
        fact *= i
        tail_i = min(Fraction(1), Fraction(two_b) * lam_pow / fact)
        term = Fraction(i**k - (i - 1) ** k) * tail_i
        bound += term
        if i > 10 and tail_i < Fraction(1, 10**60):
            # Strict ratio bound on all subsequent terms j >= i:
            # ((j+1)^k - j^k) / (j^k - (j-1)^k) <= ((j+1)/j)^k <= ((i+1)/i)^k, and tail_{j+1}/tail_j <= lam/(i+1).
            ratio_ub = Fraction((i + 1) ** k, i**k) * lam / (i + 1)
            check(ratio_ub < Fraction(1, 2), f"tail ratio {ratio_ub} >= 1/2 at i={i}")
            # sum_{m>=1} ratio_ub^m = ratio_ub / (1 - ratio_ub) < 1, so adding `term` strictly bounds the infinite tail.
            bound += term
            closed = True
            break
    check(closed, "FORS tail cutoff not reached")
    prob_ub = bound / two_ak
    check(prob_ub > 0, "non-positive FORS bound")
    # Exact integer certificate: prob_ub <= 2^(-floor_x100 / 100)  <=>  num^100 * 2^floor_x100 <= den^100
    check(
        (prob_ub.numerator ** 100) * (1 << floor_x100) <= (prob_ub.denominator ** 100),
        f"exact integer certificate failed for floor {floor_x100/100:.2f}",
    )
    # Also check tightness: the next hundredth (floor_x100 + 1) is NOT certified
    check(
        (prob_ub.numerator ** 100) * (1 << (floor_x100 + 1)) > (prob_ub.denominator ** 100),
        f"floor {floor_x100/100:.2f} is not tight to 0.01 bits",
    )
    return prob_ub


def verify_blincs_and_slh_table4() -> None:
    print("== 1. Table 1 & Table 4: Exact wire sizes, caches, and 64 B operation counts ==")
    _, _, L64, mean_w64_blincs, mean_w64_fips = exact_wots_verifier_mean(128, 64)
    check(L64 == 24, f"L64 {L64} != 24")
    check(mean_w64_blincs == Fraction(90279, 128), f"BLINCS w=64 mean {mean_w64_blincs} != 90279/128")
    check(mean_w64_fips == Fraction(103257, 128), f"FIPS w=64 mean {mean_w64_fips} != 103257/128")

    _, _, L16, mean_w16_blincs, mean_w16_fips = exact_wots_verifier_mean(128, 16)
    check(L16 == 35, f"L16 {L16} != 35")
    check(mean_w16_blincs + mean_w16_fips == 35 * 15, "w=16 sum mismatch")

    # Active top-layer WOTS signature cost when the full top Merkle tree is cached:
    # signer computes L sk seeds + (L*(w-1) - V_ver) chain steps (no unused suffixes, no T_L).
    active_w16_fips = Fraction(L16 + L16 * 15) - mean_w16_fips
    active_w64_fips = Fraction(L64 + L64 * 63) - mean_w64_fips

    # --- BLINCS (PID = 0x56, ctx32) ---
    blincs_vk = 32
    blincs_sig = 32 + 16 + 15 * 16 * 13 + 5 * 24 * 16 + 42 * 16
    check(blincs_sig == 5760 and blincs_vk + blincs_sig == 5792, "BLINCS wire size mismatch")
    blincs_cache_int = ((1 << 14) - 1) * 16
    blincs_cache_full = ((1 << 15) - 1) * 16
    check(blincs_cache_int == 262128 and blincs_cache_full == 524272, "BLINCS cache mismatch")

    wots_pk_b3 = 12 + 24 * 63 + 23  # 1,547
    blincs_kg = (1 << 14) * wots_pk_b3 + ((1 << 14) - 1)
    check(blincs_kg == 25362431, f"BLINCS KG {blincs_kg} != 25,362,431")
    blincs_ver = Fraction(370 + 1) + 5 * mean_w64_blincs  # 64 B -> c_M = 1
    check(round(float(blincs_ver), 1) == 3897.5, f"BLINCS Verify {float(blincs_ver):.2f} != 3897.5")
    blincs_sign_cac_nosv = Fraction(949249 + 2) - mean_w64_blincs
    blincs_sign_cac_sv = Fraction(949619 + 3) + 4 * mean_w64_blincs
    check(round(float(blincs_sign_cac_nosv), 1) == 948545.7, f"BLINCS 2-pass sign {float(blincs_sign_cac_nosv):.1f}")
    check(round(float(blincs_sign_cac_sv), 1) == 952443.2, f"BLINCS 3-pass sign {float(blincs_sign_cac_sv):.1f}")
    # Uncached fused 2-pass Sign rebuilds the full height-14 top tree (saving separate active-leaf + sibling work):
    # total = FORS + layers 0..3 + layer-4 KeyGen + 5 (salt/msg/subset) = blincs_kg + blincs_sign_cac_nosv - wots_pk_b3 - (12 + 24*63 - mean_w64_blincs)
    blincs_sign_unc_fused = blincs_kg + blincs_sign_cac_nosv - wots_pk_b3 - (Fraction(12 + 24 * 63) - mean_w64_blincs)
    check(blincs_sign_unc_fused == 26308611, f"BLINCS fused unc {blincs_sign_unc_fused} != 26,308,611")
    check(round(float(blincs_sign_unc_fused) / 1e6, 1) == 26.3, "BLINCS unc rounded != 26.3M")
    print(f"  BLINCS: VK+Sig={blincs_vk+blincs_sig} B | cache={blincs_cache_int:,d} B int / {blincs_cache_full:,d} B full")
    print(f"          KG={blincs_kg:,d} | Sign(unc)={int(blincs_sign_unc_fused):,d} | Sign(2p)={float(blincs_sign_cac_nosv):,.1f} | Sign(3p)={float(blincs_sign_cac_sv):,.1f} | Ver={float(blincs_ver):.1f}")

    # --- BLINCS-144 (PID = 0x57, n = 20 B = 160 bits, w = 32, FORS 17x2^12, HT [7,7,7,7,14]) ---
    _, _, L32, mean_w32_blincs, _ = exact_wots_verifier_mean(160, 32)
    check(L32 == 34, f"L32 {L32} != 34")
    check(mean_w32_blincs == Fraction(33697, 64), f"BLINCS-144 w=32 mean {mean_w32_blincs} != 33697/64")
    b144_vk = 40
    b144_sig = 32 + 20 + 17 * 20 * 13 + 5 * 34 * 20 + 42 * 20
    check(b144_sig == 8712 and b144_vk + b144_sig == 8752, "BLINCS-144 wire size mismatch")
    b144_cache_int = ((1 << 14) - 1) * 20
    b144_cache_full = ((1 << 15) - 1) * 20
    check(b144_cache_int == 327660 and b144_cache_full == 655340, "BLINCS-144 cache mismatch")
    wots_pk_144 = 17 + 34 * 31 + 33  # 1,104
    b144_kg = (1 << 14) * wots_pk_144 + ((1 << 14) - 1)
    check(b144_kg == 18104319, f"BLINCS-144 KG {b144_kg} != 18,104,319")
    b144_ver = Fraction(449 + 1) + 5 * mean_w32_blincs  # 64 B -> c_M = 1
    check(round(float(b144_ver), 1) == 3082.6, f"BLINCS-144 Verify {float(b144_ver):.2f} != 3082.6")
    b144_sign_cac_nosv = Fraction(742018 + 2) - mean_w32_blincs
    b144_sign_cac_sv = Fraction(742467 + 3) + 4 * mean_w32_blincs
    check(round(float(b144_sign_cac_nosv), 1) == 741493.5, f"BLINCS-144 2-pass sign {float(b144_sign_cac_nosv):.1f}")
    check(round(float(b144_sign_cac_sv), 1) == 744576.1, f"BLINCS-144 3-pass sign {float(b144_sign_cac_sv):.1f}")
    b144_sign_unc_fused = b144_kg + b144_sign_cac_nosv - wots_pk_144 - (Fraction(17 + 34 * 31) - mean_w32_blincs)
    check(b144_sign_unc_fused == 18844164, f"BLINCS-144 fused unc {b144_sign_unc_fused} != 18,844,164")
    check(round(float(b144_sign_unc_fused) / 1e6, 2) == 18.84, "BLINCS-144 unc rounded != 18.84M")
    check(b144_sig - blincs_sig == 2952, "BLINCS-144 sig delta != +2952")
    check(round(100.0 * (b144_sig - blincs_sig) / blincs_sig, 1) == 51.2, "BLINCS-144 sig % != +51.2%")
    check(round(100.0 * (1.0 - b144_kg / blincs_kg), 1) == 28.6, "BLINCS-144 KG % != -28.6%")
    check(round(100.0 * (1.0 - float(b144_sign_unc_fused / blincs_sign_unc_fused)), 1) == 28.4, "BLINCS-144 unc % != -28.4%")
    check(round(100.0 * (1.0 - float(b144_sign_cac_nosv / blincs_sign_cac_nosv)), 1) == 21.8, "BLINCS-144 cac % != -21.8%")
    check(round(100.0 * (1.0 - float(b144_ver / blincs_ver)), 1) == 20.9, "BLINCS-144 ver % != -20.9%")
    check(round(100.0 * (b144_cache_int - blincs_cache_int) / blincs_cache_int, 1) == 25.0, "BLINCS-144 cache % != +25.0%")
    print(f"  BLINCS-144: VK+Sig={b144_vk+b144_sig} B | cache={b144_cache_int:,d} B int / {b144_cache_full:,d} B full")
    print(f"              KG={b144_kg:,d} | Sign(unc)={int(b144_sign_unc_fused):,d} | Sign(2p)={float(b144_sign_cac_nosv):,.1f} | Sign(3p)={float(b144_sign_cac_sv):,.1f} | Ver={float(b144_ver):.1f}")

    # --- SLH-DSA-B-128s / -128f (unkeyed BLAKE3: PK.seed(16) || ADRS(32) || data) ---
    slh_b = {}
    for label, h, d, a, k, exp_sig, exp_kg, exp_unc, exp_cac_disp, exp_ver in [
        ("SLH-DSA-B-128s", 63, 7, 12, 14, 7856, 292862, 2279391, "1.99M", 2422.9),
        ("SLH-DSA-B-128f", 66, 22, 6, 33, 17088, 4574, 109023, "104.7k", 6668.7),
    ]:
        hl = h // d
        sig = 16 + 16 * k * (a + 1) + d * 16 * L16 + 16 * h
        check(sig == exp_sig, f"{label} sig {sig} != {exp_sig}")
        tlen = b3_comps(48 + 16 * L16)  # 608 B -> 10
        tk = b3_comps(48 + 16 * k)      # 272 B -> 5 (-128s), 576 B -> 9 (-128f)
        wots_pk = L16 + L16 * 15 + tlen  # 570
        kg = (1 << hl) * wots_pk + ((1 << hl) - 1) * 2
        fors = k * ((1 << a) + (1 << a) + ((1 << a) - 1) * 2) + tk
        sign_unc = d * kg + fors + 4  # PRF_msg (2) + H_msg (2)
        # Intrinsic full top-tree cache: lower (d-1) trees + FORS + active top WOTS sig + PRF/H_msg
        sign_cac_full = Fraction((d - 1) * kg + fors + 4) + active_w16_fips
        ver = 2 + k + k * a * 2 + tk + d * (mean_w16_fips + tlen) + h * 2
        check(kg == exp_kg, f"{label} KG {kg} != {exp_kg}")
        check(sign_unc == exp_unc, f"{label} unc {sign_unc} != {exp_unc}")
        disp = f"{float(sign_cac_full)/1e6:.2f}M" if sign_cac_full >= 1_000_000 else f"{float(sign_cac_full)/1e3:.1f}k"
        check(disp == exp_cac_disp, f"{label} cac {disp} != {exp_cac_disp} (exact {float(sign_cac_full):.1f})")
        check(round(float(ver), 1) == exp_ver, f"{label} ver {float(ver):.1f} != {exp_ver}")
        slh_b[label] = (sig, kg, sign_unc, sign_cac_full, ver, ((1 << hl) - 1) * 16, ((1 << (hl + 1)) - 1) * 16)
        print(f"  {label}: VK+Sig={32+sig} B | cache={slh_b[label][5]:,d} B int / {slh_b[label][6]:,d} B full | KG={kg:,d} | unc={sign_unc:,d} | cac={float(sign_cac_full):,.1f} | Ver={float(ver):.1f}")

    # Check exact BLINCS vs SLH-DSA-B-128s ratios cited in text
    sb_sig, sb_kg, sb_unc, sb_cac, sb_ver, sb_cint, sb_cfull = slh_b["SLH-DSA-B-128s"]
    check(sb_sig - blincs_sig == 2096, "sig saving != 2096")
    check(round(100.0 * (sb_sig - blincs_sig) / sb_sig, 1) == 26.7, "sig saving % != 26.7%")
    check(round(100.0 * (1.0 - float(blincs_sign_cac_nosv / sb_cac))) == 52, "warm sign % != 52%")
    check(round(100.0 * (1.0 - float(blincs_sign_cac_sv / sb_cac))) == 52, "warm sign (sv) % != 52%")
    check(round(float(blincs_sign_unc_fused) / sb_unc, 1) == 11.5, "unc ratio != 11.5x")
    check(round(float(blincs_ver / sb_ver), 2) == 1.61, "ver ratio != 1.61x")
    check(round(blincs_kg / sb_kg, 1) == 86.6, "KG ratio != 86.6x")
    check(round(blincs_cache_int / sb_cint, 1) == 32.1 and round(blincs_cache_full / sb_cfull, 1) == 32.0, "cache ratio != 32x")
    check(round(100.0 * (1.0 - float(b144_sign_cac_nosv / sb_cac))) == 63, "BLINCS-144 vs SLH-DSA-B-128s sign % != 63%")
    check(b144_sig - sb_sig == 856, "BLINCS-144 vs SLH-DSA-128s sig delta != +856")
    check(round(float(blincs_sign_unc_fused / blincs_sign_cac_nosv), 1) == 27.7, "cold/warm ratio != 27.7x")

    # --- SLH-DSA-SHA2-128s (midstate on PK.seed || 0^48; SHA-256 only, no SHA-512) ---
    h, d, a, k, hl = 63, 7, 12, 14, 9
    tlen_s2 = sha256_comps(22 + 16 * L16)  # 10
    tk_s2 = sha256_comps(22 + 16 * k)      # 4
    wots_s2 = L16 + L16 * 15 + tlen_s2     # 570
    kg_s2 = (1 << hl) * wots_s2 + ((1 << hl) - 1)
    fors_s2 = k * (2 * (1 << a) + ((1 << a) - 1)) + tk_s2
    # H_msg = SHA-256(R(16)||PK.seed(16)||PK.root(16)||M(64) = 112 B -> 2 comps) + MGF1-SHA256(68 B -> 2 comps) = 4 comps
    hmsg_s2 = sha256_comps(48 + 64) + sha256_comps(16 + 16 + 32 + 4)  # 2 + 2 = 4
    prfmsg_s2 = 5  # HMAC-SHA-256(SK.prf, opt_rand || M) on 64 B -> 2 inner + 1 outer + 2 keypad = 5 comps
    sign_unc_s2 = d * kg_s2 + fors_s2 + prfmsg_s2 + hmsg_s2
    sign_cac_s2 = Fraction((d - 1) * kg_s2 + fors_s2 + prfmsg_s2 + hmsg_s2) + active_w16_fips
    ver_s2 = hmsg_s2 + k + k * a + tk_s2 + d * (mean_w16_fips + tlen_s2) + h
    check(hmsg_s2 == 4, f"SHA2 H_msg {hmsg_s2} != 4")
    check(kg_s2 == 292351 and kg_s2 + 1 == 292352 and round(sign_unc_s2 / 1e6, 2) == 2.22 and round(float(sign_cac_s2) / 1e6, 2) == 1.93, "SHA2-128s mismatch")
    check(round(float(ver_s2)) == 2193, f"SHA2-128s ver {float(ver_s2):.1f} != 2193")
    check(round(sign_unc_s2 / kg_s2, 1) == 7.6, "SHA2-128s sign/kg ratio != 7.6")
    # Without PK.seed midstate, every tweaked call (F/H/PRF/T_len/T_k) pays +1 compression for the 64 B PK.seed||0^48 block
    wots_s2_nm = 2 * L16 + 2 * L16 * 15 + (tlen_s2 + 1)
    kg_s2_nm = (1 << hl) * wots_s2_nm + ((1 << hl) - 1) * 2
    fors_s2_nm = k * (4 * (1 << a) + ((1 << a) - 1) * 2) + (tk_s2 + 1)
    sign_unc_s2_nm = d * kg_s2_nm + fors_s2_nm + prfmsg_s2 + hmsg_s2
    ver_s2_nm = hmsg_s2 + 2 * k + 2 * k * a + (tk_s2 + 1) + d * (2 * mean_w16_fips + (tlen_s2 + 1)) + 2 * h
    check(round(kg_s2_nm / 1e3) == 580 and round(sign_unc_s2_nm / 1e6, 2) == 4.40 and round(float(ver_s2_nm)) == 4316,
          f"SHA2-128s no-midstate mismatch: {kg_s2_nm}/{sign_unc_s2_nm}/{float(ver_s2_nm):.1f}")
    print(f"  SLH-DSA-SHA2-128s (given midstate): KG={kg_s2:,d} (incl. 1-comp setup: {kg_s2+1:,d}) | unc={sign_unc_s2:,d} | cac={float(sign_cac_s2):,.1f} | Ver={float(ver_s2):.1f} (no-mid: {kg_s2_nm:,d}/{sign_unc_s2_nm:,d}/{float(ver_s2_nm):.1f})")

    # --- SLH-DSA-SHAKE-128s / -128f (SHAKE256, rate = 136 B, exact 1-byte pad via shake_perms) ---
    for label, h, d, a, k, exp_kg, exp_unc, exp_cac_disp, exp_ver in [
        ("SLH-DSA-SHAKE-128s", 63, 7, 12, 14, 289791, 2200560, "1.91M", 2153.9),
        ("SLH-DSA-SHAKE-128f", 66, 22, 6, 33, 4527, 105904, "101.7k", 6289.7),
    ]:
        hl = h // d
        tlen_k = shake_perms(48 + 16 * L16, 136)  # 608 B -> 5
        tk_k = shake_perms(48 + 16 * k, 136)      # 272 B -> 3 (-128s), 576 B -> 5 (-128f)
        hmsg_k = shake_perms(48 + 64, 136)        # 112 B -> 1
        prfmsg_k = shake_perms(32 + 64, 136)      # 96 B -> 1
        wots_k = L16 + L16 * 15 + tlen_k          # 565
        kg_k = (1 << hl) * wots_k + ((1 << hl) - 1)
        fors_k = k * (2 * (1 << a) + ((1 << a) - 1)) + tk_k
        sign_unc_k = d * kg_k + fors_k + prfmsg_k + hmsg_k
        sign_cac_k = Fraction((d - 1) * kg_k + fors_k + prfmsg_k + hmsg_k) + active_w16_fips
        ver_k = hmsg_k + k + k * a + tk_k + d * (mean_w16_fips + tlen_k) + h
        check(kg_k == exp_kg and sign_unc_k == exp_unc, f"{label} mismatch: kg={kg_k}, unc={sign_unc_k}")
        disp = f"{float(sign_cac_k)/1e6:.2f}M" if sign_cac_k >= 1_000_000 else f"{float(sign_cac_k)/1e3:.1f}k"
        check(disp == exp_cac_disp, f"{label} cac {disp} != {exp_cac_disp} (exact {float(sign_cac_k):.1f})")
        check(round(float(ver_k), 1) == exp_ver, f"{label} ver {float(ver_k):.1f} != {exp_ver}")
        print(f"  {label}: KG={kg_k:,d} | unc={sign_unc_k:,d} | cac={float(sign_cac_k):,.1f} | Ver={float(ver_k):.1f}")

    # --- HSS/LMS (RFC 8554, h = 20 + 20, w = 8, 32 B SHA-256) ---
    lms_sig_32 = 4 + 4 + 32 + 34 * 32 + 4 + 20 * 32
    hss_vk_32 = 4 + 4 + 4 + 16 + 32
    hss_sig_32 = 4 + lms_sig_32 + (hss_vk_32 - 4) + lms_sig_32
    check(hss_vk_32 == 60 and hss_sig_32 == 3604, f"HSS-32 mismatch: {hss_vk_32}, {hss_sig_32}")
    lms_sig_24 = 4 + 4 + 24 + 26 * 24 + 4 + 20 * 24
    hss_sig_24 = 4 + 2 * lms_sig_24 + (4 + 4 + 16 + 24)
    check(hss_sig_24 == 2332, f"HSS-24 mismatch: {hss_sig_24}")
    hss_kg_steps = 2 * (1 << 20) * 34 * 255
    check(round(hss_kg_steps / 1e9, 1) == 18.2, "HSS KG steps != 18.2B")
    # Exact DP for LM-OTS SHA256_N32_W8 (32 bytes -> 32 msg digits + 2 base-256 checksum digits, verifier walks 255-d)
    dp_lm = [1]
    for _ in range(32):
        ndp = [0] * (len(dp_lm) + 255)
        pref = [0] * (len(dp_lm) + 1)
        for idx, val in enumerate(dp_lm):
            pref[idx + 1] = pref[idx] + val
        for s_val in range(len(ndp)):
            lo = max(0, s_val - 255)
            hi = min(len(dp_lm) - 1, s_val)
            ndp[s_val] = pref[hi + 1] - pref[lo]
        dp_lm = ndp
    check(sum(dp_lm) == (1 << 256), "LM-OTS DP total != 2^256")
    lm_v_mean = Fraction(sum(cnt * (s_val + (255 - (s_val >> 8)) + (255 - (s_val & 255))) for s_val, cnt in enumerate(dp_lm)), 1 << 256)
    # Per level: msg hash (54+64=118 B -> 2; child pk 54+56=110 B -> 2), chain steps (55 B -> 1 each),
    # PK hash (22+34*32=1110 B -> 18), leaf (54 B -> 1), 20 internal parents (86 B -> 2 each = 40)
    hss_ver_per_lvl = sha256_comps(54 + 64) + lm_v_mean + sha256_comps(22 + 34 * 32) + sha256_comps(54) + 20 * sha256_comps(86)
    hss_ver_exact = 2 * hss_ver_per_lvl
    check(round(float(lm_v_mean), 1) == 4447.1 and round(float(hss_ver_exact)) == 9016,
          f"HSS exact verify mismatch: lm={float(lm_v_mean):.2f}, tot={float(hss_ver_exact):.2f}")
    print(f"  HSS/LMS (20+20, w=8): 32 B VK={hss_vk_32} B, Sig={hss_sig_32} B | 24 B (SP 800-208) Sig={hss_sig_24} B | KG steps={hss_kg_steps:,d} | Ver={float(hss_ver_exact):.1f}")


def verify_table5_and_matched_q40() -> None:
    print("\n== 2. Table 5 sketches, FORS* occupancy bounds, & same-geometry q_s = 2^40 plain SLH-DSA-B controls ==")
    _, _, L16, mw16_b, mw16_f = exact_wots_verifier_mean(128, 16)
    _, _, L64, mw64_b, mw64_f = exact_wots_verifier_mean(128, 64)

    # Exact integer-certified FORS* occupancy lower bounds (zero float reliance)
    certify_fors_occupancy_floor(b=66, qs_exp=64, k=16, a=12, floor_x100=13093)
    certify_fors_occupancy_floor(b=42, qs_exp=40, k=15, a=12, floor_x100=13004)
    certify_fors_occupancy_floor(b=42, qs_exp=40, k=17, a=12, floor_x100=14736)
    certify_fors_occupancy_floor(b=35, qs_exp=32, k=16, a=11, floor_x100=13058)
    print("  FORS* exact integer-certified occupancy floors: q64 >= 130.93, q40(0x56) >= 130.04, q40(BLINCS-144) >= 147.36, q32 >= 130.58")

    # Exact Table 5 q_s = 2^64 SHAKE128 sketches (matching verify_ufors_math.py):
    # b=66 (requires >64-bit address field), FORS 16x2^12, R=32, K_J=16 (H_COMMIT folds 17 leaves -> 16 calls).
    base_sig = 7856
    pk_w16 = 18 + 35 * 15 + 34  # 577
    pk_w64 = 12 + 24 * 63 + 23  # 1,547
    q64_rows = [
        ("SHAKE128-q64 w=16 [9^6,12]",    [9, 9, 9, 9, 9, 9, 12],     35, pk_w16, mw16_b, 8352,  +496, 1939450, 2336.1),
        ("SHAKE128-q64 w=64 [7^6,10,14]", [7, 7, 7, 7, 7, 7, 10, 14], 24, pk_w64, mw64_b, 7504,  -352, 2937849, 6119.4),
        ("SHAKE128-q64 w=64 [9^6,12]",    [9, 9, 9, 9, 9, 9, 12],     24, pk_w64, mw64_b, 7120,  -736, 4919290, 5391.1),
    ]
    for label, hs, L, pk_c, mv, exp_sig, exp_delta, exp_part, exp_ver in q64_rows:
        d = len(hs)
        check(sum(hs) == 66, f"{label} sum != 66")
        sig = 32 + 16 + 16 * 16 * 13 + d * L * 16 + 66 * 16
        part = 16 * (2048 + 4096 + 4095) + 16 + sum((1 << h) * pk_c + ((1 << h) - 1) for h in hs[:-1])
        ver = 3 + 16 + 16 * 12 + 16 + d * (mv + (L - 1)) + 66
        check(sig == exp_sig and sig - base_sig == exp_delta, f"{label} sig={sig} != {exp_sig}")
        check(part == exp_part, f"{label} part={part} != {exp_part}")
        check(round(float(ver), 1) == exp_ver, f"{label} ver={float(ver):.1f} != {exp_ver}")
        print(f"  {label}: sig={sig:,d} B ({exp_delta:+d} B) | L+F={part:,d} | Ver={float(ver):.1f}")

    check(8352 - 7120 == 1232 and 7120 - 5760 == 1360 and +496 - 1232 - 1360 == -2096, "q64->q40 decomposition mismatch")
    check(round(4919290 / 1939450, 2) == 2.54 and round(5391.1 / 2336.1, 2) == 2.31, "w16->w64 ratios mismatch")
    check(round(2937849 / 1939450, 2) == 1.51, "8-layer w64 ratio mismatch")

    # Keccak-256 q32 sketch: b=35, d=4 [7,7,7,14], w=64 (L=24), FORS 16x2^11, R=32, K_J=16
    sig_q32 = 32 + 16 + 16 * 16 * 12 + 4 * 24 * 16 + 35 * 16
    part_q32 = 16 * (1024 + 2048 + 2047) + 16 + 3 * (128 * pk_w64 + 127)
    ver_q32 = 3 + 16 + 16 * 11 + 16 + 4 * (mw64_b + 23) + 35
    check(sig_q32 == 5216 and part_q32 == 676349 and round(float(ver_q32), 1) == 3159.2, "q32 sketch mismatch")
    print(f"  Keccak256-q32 w=64 [7^3,14]: sig={sig_q32:,d} B | L+F={part_q32:,d} | Ver={float(ver_q32):.1f}")

    # Same-geometry q_s = 2^40 plain FIPS-orientation SLH-DSA-B-q40 controls
    # (same h=42, [7^4,14], FORS 15x2^12, R=16 B, no K_J, 512 KiB full top-tree cache, FIPS 205 WOTS orientation).
    # Note: this is a geometry-matched control, NOT a security-matched ITSR-size-optimized control.
    blincs_sign_2p = Fraction(949249 + 2) - mw64_b
    blincs_ver_64 = Fraction(371) + 5 * mw64_b
    for label, w, L, mv_f, exp_sig, exp_cac_disp, exp_ver in [
        ("SLH-DSA-B-q40 (w=16, FIPS dir, [7^4,14], 15x2^12)", 16, L16, mw16_f, 6608, "538.9k", 1851.6),
        ("SLH-DSA-B-q40 (w=64, FIPS dir, [7^4,14], 15x2^12)", 64, L64, mw64_f, 5728, "1.04M",  4534.5),
    ]:
        sig = 16 + 15 * 16 * 13 + 5 * L * 16 + 42 * 16
        tlen = b3_comps(48 + 16 * L)
        tk = b3_comps(48 + 16 * 15)
        wots_pk = L + L * (w - 1) + tlen
        active_wots_sig = Fraction(L + L * (w - 1)) - mv_f
        kg = (1 << 14) * wots_pk + ((1 << 14) - 1) * 2
        fors = 15 * (2 * (1 << 12) + ((1 << 12) - 1) * 2) + tk
        lower = 4 * ((1 << 7) * wots_pk + ((1 << 7) - 1) * 2)
        sign_cac = Fraction(fors + lower + 4) + active_wots_sig
        ver = 2 + 15 + 15 * 12 * 2 + tk + 5 * (mv_f + tlen) + 42 * 2
        check(sig == exp_sig, f"{label} sig {sig} != {exp_sig}")
        disp = f"{float(sign_cac)/1e6:.2f}M" if sign_cac >= 1_000_000 else f"{float(sign_cac)/1e3:.1f}k"
        check(disp == exp_cac_disp, f"{label} cac {disp} != {exp_cac_disp} (exact {float(sign_cac):.1f})")
        check(round(float(ver), 1) == exp_ver, f"{label} ver {float(ver):.1f} != {exp_ver}")
        if w == 64:
            sign_pct = round(100.0 * float((sign_cac - blincs_sign_2p) / blincs_sign_2p), 1)
            ver_pct = round(100.0 * float((ver - blincs_ver_64) / blincs_ver_64), 1)
            check(sign_pct == 9.4 and ver_pct == 16.3, f"w=64 q40 deltas: sign +{sign_pct}%, ver +{ver_pct}%")
        print(f"  {label}: sig={sig:,d} B (delta vs BLINCS={sig-5760:+d} B) | KG={kg:,d} | Sign(512KiB cac)={float(sign_cac):,.1f} | Ver={float(ver):.1f}")


def verify_table6_ratios() -> None:
    print("\n== 3. Table 6 derived headline benchmark ratios (exact Fraction, 6 bare-metal CPUs + 1 VM) ==")
    F = Fraction
    # (host, is_bm, b_sign_us, s_sign_us, m_sign_us, f_sign_us, b_ver_us, s_ver_us, m_ver_us, f_ver_us, b_1m_us, m_1m_us, f_1m_us, b_16m_ms, m_16m_ms)
    rows = [
        ("Ryzen 9700X",  True,  F("4170"),  F("77100"),  F("37.0"),  F("1340"), F("32.9"),  F("119"), F("11.1"), F("1120"), F("92.9"),  F("1360"), F("2560"), F("7.11"), F("21.6")),
        ("EPYC 9255",    True,  F("5260"),  F("97600"),  F("46.7"),  F("1680"), F("41.8"),  F("151"), F("13.9"), F("1410"), F("116.0"), F("1710"), F("3230"), F("8.90"), F("27.3")),
        ("Xeon 6330",    True,  F("12900"), F("219000"), F("116.0"), F("4500"), F("90.3"),  F("373"), F("33.0"), F("3720"), F("349.0"), F("3750"), F("7300"), F("25.70"), F("59.6")),
        ("2x EPYC 7443", True,  F("12100"), F("137000"), F("64.2"),  F("3040"), F("62.0"),  F("208"), F("19.1"), F("2440"), F("272.0"), F("1980"), F("4410"), F("22.40"), F("31.5")),
        ("Apple M6",     True,  F("6830"),  F("246000"), F("29.3"),  F("1820"), F("48.3"),  F("247"), F("9.2"),  F("1490"), F("184.0"), F("847"),  F("2210"), F("13.50"), F("13.4")),
        ("Apple M4",     True,  F("7880"),  F("283000"), F("32.9"),  F("2200"), F("53.9"),  F("281"), F("10.5"), F("1810"), F("205.0"), F("965"),  F("2630"), F("16.00"), F("15.3")),
        ("AmpereOne VM", False, F("32000"), F("590000"), F("93.1"),  F("7240"), F("146.0"), F("586"), F("28.4"), F("5600"), F("828.0"), F("2060"), F("9130"), F("69.30"), F("32.9")),
    ]
    bm = [r for r in rows if r[1]]
    vm = [r for r in rows if not r[1]][0]
    x86 = bm[:4]

    def rnd(x: Fraction, digits: int = 0) -> Fraction:
        scale = 10**digits
        return Fraction(round(x * scale), scale)

    ml_sign_bm = [r[2] / r[4] for r in bm]
    ml_ver_bm = [r[6] / r[8] for r in bm]
    ml_1m_bm = [r[11] / r[10] for r in bm]
    faest_sign_bm = [r[2] / r[5] for r in bm]
    faest_ver_all = [r[9] / r[6] for r in rows]
    faest_1m_bm = [r[12] / r[10] for r in bm]
    slh_sign_x86 = [r[3] / r[2] for r in x86]
    slh_ver_x86 = [r[7] / r[6] for r in x86]
    ml_16m_x86 = [r[14] / r[13] for r in x86]

    check(rnd(min(ml_sign_bm)) == 111 and rnd(max(ml_sign_bm)) == 240, "ML sign BM mismatch")
    check(rnd(vm[2] / vm[4]) == 344, "ML sign VM mismatch")
    check(rnd(min(ml_ver_bm), 2) == F("2.74") and rnd(max(ml_ver_bm), 2) == F("5.25"), "ML ver BM mismatch")
    check(rnd(min(ml_1m_bm), 1) == F("4.6") and rnd(max(ml_1m_bm), 1) == F("14.7"), "ML 1M BM mismatch")
    check(rnd(vm[11] / vm[10], 1) == F("2.5"), "ML 1M VM mismatch")
    check(rnd(min(faest_sign_bm), 1) == F("2.9") and rnd(max(faest_sign_bm), 1) == F("4.0"), "FAEST sign BM mismatch")
    check(rnd(vm[2] / vm[5], 1) == F("4.4"), "FAEST sign VM mismatch")
    check(rnd(min(faest_ver_all)) == 31 and rnd(max(faest_ver_all)) == 41, "FAEST ver all mismatch")
    check(rnd(min(faest_1m_bm), 1) == F("12.0") and rnd(max(faest_1m_bm), 1) == F("27.8"), "FAEST 1M BM mismatch")
    check(rnd(vm[12] / vm[10], 1) == F("11.0"), "FAEST 1M VM mismatch")
    check(rnd(min(slh_sign_x86), 1) == F("11.3") and rnd(max(slh_sign_x86), 1) == F("18.6"), "SLH sign x86 mismatch")
    check(rnd(min(slh_ver_x86), 1) == F("3.4") and rnd(max(slh_ver_x86), 1) == F("4.1"), "SLH ver x86 mismatch")
    check(rnd(min(ml_16m_x86), 1) == F("1.4") and rnd(max(ml_16m_x86), 1) == F("3.1"), "ML 16M x86 mismatch")
    check(rnd(vm[13] / vm[14], 1) == F("2.1"), "ML 16M VM mismatch")
    print(f"  All 14 Table 6 derived displayed-median ratio assertions verified via exact Fraction (ML-DSA 64B sign {float(min(ml_sign_bm)):.1f}-{float(max(ml_sign_bm)):.1f}x, ver {float(min(ml_ver_bm)):.2f}-{float(max(ml_ver_bm)):.2f}x, 1MiB ver {float(min(ml_1m_bm)):.2f}-{float(max(ml_1m_bm)):.2f}x).")


if __name__ == "__main__":
    verify_blincs_and_slh_table4()
    verify_table5_and_matched_q40()
    verify_table6_ratios()
    print("\nALL BLINCS_COMPARISON EXACT COUNTS, SIZES, FORS BOUNDS, AND RATIO ASSERTIONS PASSED.")
