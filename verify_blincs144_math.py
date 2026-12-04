#!/usr/bin/env python3
"""Exact-rational & independent pure-Python conformance verifier for BLINCS-144:
  Suite: BLINCS-BLAKE3-q40-160-w32-7-7-7-7-14 (PID = 0x57, n = 20 B = 160 b, w = 32, FORS 17 x 2^12).

Independently verifies (zero floating-point reliance in security bounds):
  1. Base-32 Winternitz DP (min/exact mean/max, checksum identity, sampled antichain).
  2. Self-contained pure-Python BLAKE3 + BLINCS-144 verifier checking all 14 domain KAT rows
     (exact keys, inputs, outlens, and computed outputs), CtxHash, 5 multi-chunk KATs,
     keypair K_v, all 3 full 8,712-byte signatures (vec_a/vec_b/vec_c) with BLAKE3-256 & SHA-256
     digests, 33 finite negative checks, and 3 Winternitz boundary/endianness vectors against
     blincs144_0x57_kat.json.
  3. Exact 33-call WOTS_OTK_NODE and 17-call H_COMMIT_NODE odd-promotion folds, wire/cache sizes,
     and exact compression counts for KeyGen, cached Sign, Sign+Verify, and Verify.
  4. Exact-rational FORS occupancy bound B_{U,alpha} matching BLINCS144_SECURITY_REDUCTION.tex §4.1
     verbatim (a_r = U * 2^42 * C(n, r) * alpha^r, cutoff a_{c+1} < 2^-220, exact remainder
     (1 - p(c)) * a_{c+1}) with integer-certified hundredths floor assertions.
  5. Exact-rational Theorem 2 direct ideal-compression ledger with regression assertions on all
     displayed table rows.
"""

from fractions import Fraction
import hashlib
import json
import pathlib
import struct

IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START = 1 << 0
CHUNK_END = 1 << 1
PARENT = 1 << 2
ROOT = 1 << 3
KEYED_HASH = 1 << 4
DERIVE_KEY_CONTEXT = 1 << 5
DERIVE_KEY_MATERIAL = 1 << 6
M32 = 0xFFFFFFFF


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & M32


def _g(s: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & M32
    s[d] = _rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32
    s[d] = _rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 7)


def _compress(cv: list[int], block_words: list[int], counter: int, block_len: int, flags: int) -> list[int]:
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3], counter & M32, (counter >> 32) & M32, block_len, flags,
    ]
    m = list(block_words)
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1])
        _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5])
        _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9])
        _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13])
        _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _words(b: bytes) -> list[int]:
    return list(struct.unpack("<16I", b + b"\x00" * (64 - len(b))))


def _blake3_core(key_words: list[int], data: bytes, base_flags: int, outlen: int = 32) -> bytes:
    n = len(data)
    if n == 0:
        out_cv, out_blk, out_cnt, out_len, out_flg = key_words, _words(b""), 0, 0, base_flags | CHUNK_START | CHUNK_END
    else:
        stack: list[list[int]] = []
        nchunks = (n + 1023) // 1024
        for ci in range(nchunks):
            chunk = data[ci * 1024 : (ci + 1) * 1024]
            cv = list(key_words)
            nblocks = (len(chunk) + 63) // 64
            for bi in range(nblocks):
                blk = chunk[bi * 64 : (bi + 1) * 64]
                fl = base_flags | (CHUNK_START if bi == 0 else 0) | (CHUNK_END if bi == nblocks - 1 else 0)
                if nchunks == 1 and bi == nblocks - 1:
                    out_cv, out_blk, out_cnt, out_len, out_flg = cv, _words(blk), 0, len(blk), fl
                else:
                    cv = _compress(cv, _words(blk), ci, len(blk), fl)[:8]
            if nchunks > 1:
                if ci < nchunks - 1:
                    total = ci + 1
                    while (total & 1) == 0:
                        left = stack.pop()
                        cv = _compress(key_words, left + cv, 0, 64, base_flags | PARENT)[:8]
                        total >>= 1
                    stack.append(cv)
                else:
                    while len(stack) > 1:
                        left = stack.pop()
                        cv = _compress(key_words, left + cv, 0, 64, base_flags | PARENT)[:8]
                    left = stack.pop()
                    out_cv, out_blk, out_cnt, out_len, out_flg = key_words, left + cv, 0, 64, base_flags | PARENT
    res = bytearray()
    oc = 0
    while len(res) < outlen:
        w = _compress(out_cv, out_blk, oc, out_len, out_flg | ROOT)
        res.extend(struct.pack("<16I", *w))
        oc += 1
    return bytes(res[:outlen])


def b3_hash(data: bytes, outlen: int = 32) -> bytes:
    return _blake3_core(IV, data, 0, outlen)


def b3_keyed(key32: bytes, data: bytes, outlen: int = 32) -> bytes:
    check(len(key32) == 32, "key must be 32 B")
    return _blake3_core(list(struct.unpack("<8I", key32)), data, KEYED_HASH, outlen)


def b3_derive_key(context_str: str, material: bytes, outlen: int = 32) -> bytes:
    ck = list(struct.unpack("<8I", _blake3_core(IV, context_str.encode("utf-8"), DERIVE_KEY_CONTEXT, 32)))
    return _blake3_core(ck, material, DERIVE_KEY_MATERIAL, outlen)


def ctx_hash(ctx: bytes) -> bytes:
    check(len(ctx) <= 255, "ctx > 255")
    return b"\x00" * 32 if len(ctx) == 0 else b3_derive_key("BLINCS-ctx32-v1", ctx, 32)


def b3_comps(mlen: int) -> int:
    if mlen == 0:
        return 1
    return (mlen + 63) // 64 + (mlen + 1023) // 1024 - 1


def encode_w32(y_int: int) -> list[int]:
    digits = [(y_int >> (5 * c)) & 31 for c in range(32)]
    s = sum(31 - d for d in digits)
    digits.append(s & 31)
    digits.append(s >> 5)
    return digits


def hdr16(tag: int, a: int, b: int, i: int, u: int) -> bytes:
    return struct.pack("<BBBBQI", 0x57, tag, a, b, i, u)


def fold_binary(P: bytes, tag: int, layer: int, tree_id: int, leaves: list[bytes]) -> tuple[bytes, int]:
    cur = list(leaves)
    h = 0
    comps = 0
    while len(cur) > 1:
        nxt = []
        for u in range(len(cur) // 2):
            nxt.append(b3_keyed(P, hdr16(tag, layer, h, tree_id, u) + cur[2 * u] + cur[2 * u + 1], 20))
            comps += 1
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
        h += 1
    return cur[0], comps


def verify_blincs144(v: bytes, ctx32: bytes, M: bytes, sig: bytes, trace: dict | None = None) -> tuple[bool, int]:
    if len(v) != 40 or len(ctx32) != 32 or len(sig) != 8712:
        return False, 0
    P = v[:20] + b"\x00" * 12
    root = v[20:40]
    comps = 0
    K_v = b3_keyed(P, bytes([0x57, 0x0B]) + b"\x00" * 14 + root, 32); comps += 1
    R, K_J = sig[:32], sig[32:52]
    K_1 = b3_keyed(K_v, bytes([0x57, 0x04]) + b"\x00" * 30 + R + ctx32, 32); comps += 2
    mu = b3_keyed(K_1, M, 32); comps += b3_comps(len(M))
    J = struct.unpack("<Q", mu[:8])[0] & ((1 << 42) - 1)
    X = b3_keyed(K_v, bytes([0x57, 0x05, 0x00, 0x00]) + struct.pack("<Q", J) + K_J + mu, 32); comps += 1
    x_int = int.from_bytes(X, "little")
    xs = [(x_int >> (12 * r)) & 0xFFF for r in range(17)]

    off = 52
    fors_roots = []
    for r in range(17):
        g = (r << 12) + xs[r]
        s_leaf = sig[off : off + 20]; off += 20
        cur = b3_keyed(P, hdr16(0x06, 0, 0, J, g) + s_leaf, 20); comps += 1
        for h in range(12):
            sib = sig[off : off + 20]; off += 20
            u = g >> (h + 1)
            if (g >> h) & 1:
                cur = b3_keyed(P, hdr16(0x09, 0xFF, h, J, u) + sib + cur, 20)
            else:
                cur = b3_keyed(P, hdr16(0x09, 0xFF, h, J, u) + cur + sib, 20)
            comps += 1
        fors_roots.append(cur)
    val, c_fold = fold_binary(P, 0x0A, 0, J, [K_J] + fors_roots); comps += c_fold
    vals = [val]
    l0_digits = None

    heights = [7, 7, 7, 7, 14]
    shifts = [0, 7, 14, 21, 28]
    for ell in range(5):
        i_idx = J >> shifts[ell]
        hl = heights[ell]
        tree_id = i_idx >> hl
        kl = i_idx & ((1 << hl) - 1)
        vs = encode_w32(int.from_bytes(val, "little"))
        if ell == 0:
            l0_digits = vs
        ends = []
        for c in range(34):
            z = sig[off : off + 20]; off += 20
            for p in range(31 - vs[c], 31):
                z = b3_keyed(P, hdr16(0x07, ell, c, i_idx, p) + z, 20); comps += 1
            ends.append(z)
        cur, c_otk = fold_binary(P, 0x08, ell, i_idx, ends); comps += c_otk
        for h in range(hl):
            sib = sig[off : off + 20]; off += 20
            u = kl >> (h + 1)
            if (kl >> h) & 1:
                cur = b3_keyed(P, hdr16(0x09, ell, h, tree_id, u) + sib + cur, 20)
            else:
                cur = b3_keyed(P, hdr16(0x09, ell, h, tree_id, u) + cur + sib, 20)
            comps += 1
        val = cur
        vals.append(val)
    check(off == 8712, f"offset mismatch {off}")
    if trace is not None:
        trace["fors_root_0"] = fors_roots[0].hex()
        trace["fors_root_16"] = fors_roots[16].hex()
        trace["vals"] = [x.hex() for x in vals]
        trace["l0_digits"] = l0_digits
        trace["l0_s"] = sum(31 - d for d in l0_digits[:32])
        trace["l0_V"] = sum(l0_digits)
    return (val == root), comps


def verify_wots32_dp() -> dict:
    dp = [1]
    for _ in range(32):
        ndp = [0] * (len(dp) + 31)
        for s, cnt in enumerate(dp):
            for d in range(32):
                ndp[s + (31 - d)] += cnt
        dp = ndp
    total = 1 << 160
    check(sum(dp) == total, "DP sum != 2^160")

    vmin, vmax, vsum = 10**9, -1, 0
    for s, cnt in enumerate(dp):
        v = 992 - 31 * (s // 32)
        check(v == (992 - s) + (s & 31) + (s >> 5), "checksum step identity failed")
        vmin = min(vmin, v)
        vmax = max(vmax, v)
        vsum += v * cnt
    vmean = Fraction(vsum, total)
    check(vmin == 31 and vmax == 992 and vmean == Fraction(33697, 64), f"unexpected stats {vmin}/{vmean}/{vmax}")

    # Reduced-instance exhaustive antichain check (all 32^2 = 1,024 2-digit base-32 targets + 2 checksum digits)
    # plus full-width 160-bit sampled sanity check (general mathematical proof is in Lemma 1)
    red = [(a, b, (31 - a) + (31 - b)) for a in range(32) for b in range(32)]
    red_vecs = [(a, b, s & 31, s >> 5) for a, b, s in red]
    for i in range(len(red_vecs)):
        vi = red_vecs[i]
        for j in range(i + 1, len(red_vecs)):
            vj = red_vecs[j]
            check(any(x > y for x, y in zip(vi, vj)) and any(y > x for x, y in zip(vi, vj)), "reduced antichain violated")

    # Full-width 160-bit sampled sanity check using SHA-256 expansion so all 32 digits vary uniformly
    samples = [encode_w32(int.from_bytes(hashlib.sha256(struct.pack("<I", i)).digest()[:20], "little")) for i in range(350)]
    samples.extend([encode_w32(0), encode_w32((1 << 160) - 1), encode_w32(int.from_bytes(bytes(range(20)), "little"))])
    pairs = 0
    for i in range(len(samples)):
        for j in range(i + 1, len(samples)):
            if samples[i] != samples[j]:
                check(any(a > b for a, b in zip(samples[i], samples[j])), "antichain violated")
                check(any(b > a for a, b in zip(samples[i], samples[j])), "antichain violated")
                pairs += 1
    return {"min": vmin, "mean": vmean, "max": vmax, "pairs": pairs}


def exact_floor_neg_log2_x100(p: Fraction) -> int:
    """Exact integer floor(100 * (-log2(p))), certified via 2^m * N^100 <= D^100 < 2^(m+1) * N^100."""
    check(p > 0, "p must be > 0")
    if p >= 1:
        return 0
    N, D = p.numerator, p.denominator
    N100, D100 = N ** 100, D ** 100
    m = D100.bit_length() - N100.bit_length()
    while (N100 << m) > D100:
        m -= 1
    while (N100 << (m + 1)) <= D100:
        m += 1
    check((N100 << m) <= D100 < (N100 << (m + 1)), "exact log2 enclosure failed")
    return m


def fmt_x100(m: int) -> str:
    return f"{m // 100}.{m % 100:02d}"


def exact_abel_fors_bound(h_bits: int, t: int, k: int, n_exp: int, U: int = 1, alpha_mult: Fraction = Fraction(1)) -> tuple[Fraction, int]:
    """Exact-rational evaluation of BLINCS144_SECURITY_REDUCTION.tex §4.1:
      a_r = U * 2^{h_bits} * C(n, r) * alpha^r,   p(r) = (min(r, t)/t)^k,
      B_{U,alpha} = sum_{r=1}^{c} (p(r) - p(r-1)) * min(1, a_r) + (1 - p(c)) * a_{c+1},
    stopping at the first r with unclipped a_r < 2^-220 (c = r - 1).
    """
    n = 1 << n_exp
    alpha = alpha_mult * Fraction(1, 1 << h_bits)
    cutoff = Fraction(1, 1 << 220)
    a_r = Fraction(U << h_bits, 1)  # r = 0
    total = Fraction(0)
    p_prev = Fraction(0)
    for r in range(1, min(t, n) + 1):
        a_r = a_r * (n - r + 1) * alpha / r
        if a_r < cutoff:
            total += (Fraction(1) - p_prev) * a_r
            return total, exact_floor_neg_log2_x100(total)
        p_r = Fraction(r, t) ** k
        dp = p_r - p_prev
        total += dp * (a_r if a_r < 1 else Fraction(1))
        p_prev = p_r
    return total, exact_floor_neg_log2_x100(total)


def verify_domains_kats_and_sigs() -> None:
    A = bytes(range(0x00, 0x14))
    B = bytes(range(0x14, 0x28))
    V40 = A + B
    O32 = bytes(range(0x28, 0x48))
    C32 = bytes(range(0x48, 0x68))
    S0 = bytes(range(0x80, 0xA0))
    P0 = A + b"\x00" * 12
    M0 = bytes([0x00, 0x80, 0xFF])
    J = 0x12345
    i_l1 = J >> 7
    g = 4096 * 2 + 5
    Kv0 = b3_keyed(P0, bytes([0x57, 0x0B]) + b"\x00" * 14 + B, 32)

    kat_entries = [
        ("PRF_PAIR FORS g=0x2005",     S0,  hdr16(0x01, 0xFF, 0x00, J, g >> 1), 40),
        ("PRF_PAIR WOTS l=1 c=5",      S0,  hdr16(0x01, 0x01, 0x01, i_l1, 5 >> 1), 40),
        ("PRF_KEY J=0x12345",          S0,  hdr16(0x02, 0x00, 0x00, J, 0), 20),
        ("KDF_SALT 128 B",             S0,  bytes([0x57, 0x03]) + b"\x00" * 22 + V40 + O32 + C32, 32),
        ("H_SALT raw M0",              O32, M0, 32),
        ("KDF_VK 36 B",                P0,  bytes([0x57, 0x0B]) + b"\x00" * 14 + B, 32),
        ("KDF_MSG 96 B",               Kv0, bytes([0x57, 0x04]) + b"\x00" * 30 + O32 + C32, 32),
        ("H_SUBSET 64 B",              Kv0, bytes([0x57, 0x05, 0x00, 0x00]) + struct.pack("<Q", J) + A + O32, 32),
        ("H_MSG raw M0",               C32, M0, 32),
        ("FORS_LEAF 36 B",             P0,  hdr16(0x06, 0x00, 0x00, J, g) + A, 20),
        ("CHAIN_STEP l=1 c=5 p=9",     P0,  hdr16(0x07, 0x01, 0x05, i_l1, 9) + A, 20),
        ("WOTS_OTK_NODE l=1 h=5 u=0",  P0,  hdr16(0x08, 0x01, 0x05, i_l1, 0) + A + B, 20),
        ("NODE FORS h=2",              P0,  hdr16(0x09, 0xFF, 0x02, J, g >> 3) + A + B, 20),
        ("H_COMMIT_NODE h=4 u=0",      P0,  hdr16(0x0A, 0x00, 0x04, J, 0) + A + B, 20),
    ]
    check(len(kat_entries) == 14, "expected 14 domain KAT entries (13 domains, 2 PRF_PAIR roles)")

    for name, _, inp, outlen in kat_entries:
        if "KDF_SALT" in name:
            check(len(inp) == 128 and b3_comps(len(inp)) == 2, f"{name} len != 128")
        elif "KDF_MSG" in name:
            check(len(inp) == 96 and b3_comps(len(inp)) == 2, f"{name} len != 96")
        elif "raw M0" not in name:
            check(len(inp) <= 64 and b3_comps(len(inp)) == 1, f"{name} exceeds 1 block")
            check(len(inp) % 4 == 0 and outlen <= 64, f"{name} alignment/outlen error")

    # Mandatory full-value cryptographic verification against blincs144_0x57_kat.json
    kat_json_path = pathlib.Path(__file__).with_name("blincs144_0x57_kat.json")
    check(kat_json_path.exists(), f"required KAT JSON missing: {kat_json_path}")
    raw_json = kat_json_path.read_bytes()
    check(
        hashlib.sha256(raw_json).hexdigest() == "5cf3c6ba1cb9ccc63e33ef06cee68dbd466c9a01bc61ea2b027fd283b902a641",
        "blincs144_0x57_kat.json SHA-256 mismatch",
    )
    jdata = json.loads(raw_json.decode("utf-8"))
    check(jdata["suite"] == "BLINCS-BLAKE3-q40-160-w32-7-7-7-7-14", "suite mismatch")
    check(jdata["pid"] == "0x57", "pid mismatch")

    jrows = jdata["domain_kats"]["rows"]
    check(len(jrows) == 14, f"expected 14 JSON rows, got {len(jrows)}")
    for idx, ((name, key, inp, exp_ol), jrow) in enumerate(zip(kat_entries, jrows), start=1):
        computed = b3_keyed(key, inp, exp_ol)
        check(str(jrow["num"]) == str(idx), f"row num mismatch on {name}")
        check(key.hex() == jrow["key"], f"key mismatch on {name}")
        check(inp.hex() == jrow["inp"], f"inp mismatch on {name}")
        check(jrow["outlen"] == exp_ol, f"outlen mismatch on {name}")
        check(computed.hex() == jrow["out"], f"EXACT OUTPUT mismatch on {name}")

    # CtxHash KATs
    check(ctx_hash(b"").hex() == jdata["ctx_hash"]["empty"], "CtxHash empty mismatch")
    check(ctx_hash(b"example-context").hex() == jdata["ctx_hash"]["example_context_ctx32"], "CtxHash example mismatch")

    # 5 multi-chunk raw-message KATs (explicitly assert exact set of 5 lengths)
    mc_list = jdata["multi_chunk_kats"]
    check([mc["len"] for mc in mc_list] == [0, 64, 65, 1024, 1025], "unexpected multi-chunk lengths")
    for mc in mc_list:
        msg = bytes(k % 251 for k in range(mc["len"]))
        check(b3_comps(mc["len"]) == mc["comps"], f"comps mismatch len={mc['len']}")
        check(b3_keyed(C32, msg, 32).hex() == mc["out"], f"multi-chunk output mismatch len={mc['len']}")

    # Keypair: recompute layer-4 leaf_0 and leaf_1 directly from S & pk_seed, plus K_v from v,
    # and assert exact equality against BLINCS144_SPEC.tex §6.2 literals
    kp = jdata["keypair"]
    S_kp = bytes.fromhex(kp["S"])
    v40 = bytes.fromhex(kp["v"])
    check(S_kp == bytes(range(32)) and v40[:20] == bytes(range(0x20, 0x34)), "keypair S/pk_seed fixture mismatch")
    check(len(v40) == 40 and v40[:20].hex() == kp["pk_seed"] and v40[20:].hex() == kp["root"], "keypair v mismatch")
    check(kp["root"] == "601389c3d4a496640cb22ee115772487b1732384", "spec §6.2 root literal mismatch")
    check(kp["K_v"] == "c2f6b3f4cfc1c0d3ebe1224628fa893bd8733cd8b1504c1e6e3021638bb3645d", "spec §6.2 K_v literal mismatch")
    P_kp = v40[:20] + b"\x00" * 12
    check(b3_keyed(P_kp, bytes([0x57, 0x0B]) + b"\x00" * 14 + v40[20:], 32).hex() == kp["K_v"], "keypair K_v mismatch")
    for leaf_idx, exp_hex in [
        (0, "85df92362f0b87445dcb3c7fad946d08e6c03c43"),
        (1, "b8381d292aefe9f8c9b43be8854ddbe77ad201bb"),
    ]:
        ends = []
        for pair in range(17):
            out40 = b3_keyed(S_kp, hdr16(0x01, 4, 1, leaf_idx, pair), 40)
            for half in range(2):
                c = 2 * pair + half
                z = out40[20 * half : 20 * (half + 1)]
                for p in range(31):
                    z = b3_keyed(P_kp, hdr16(0x07, 4, c, leaf_idx, p) + z, 20)
                ends.append(z)
        leaf_pk, c_otk = fold_binary(P_kp, 0x08, 4, leaf_idx, ends)
        check(c_otk == 33 and leaf_pk.hex() == exp_hex == kp[f"leaf_{leaf_idx}"], f"layer-4 leaf_{leaf_idx} mismatch")

    # Full 8,712-byte signature verification + signer preamble recomputation from S + 33 finite negative tests
    spec_sig_digests = {
        "vec_a": ("b2b5211bc3dca24b85e886175af26a91f98e0ea702e050d3cec12df0d1908a48",
                  "717dea1b234ce77a9aa27140e438f85a2d3fbe87ea4876470936b55c5bd88d81", 3085),
        "vec_b": ("d830c13c5eb17ecb6c32024f3500f13a6278c2b541a75a10e7a8ef75636893a6",
                  "874991c57ae413ddaf89c58c56da51f49a96ba26e74ce891bf47ab9256bbab71", 3178),
        "vec_c": ("31d4f970822ffa73e6adb272653a9f34c0382a48f8424d06036923b0c16dca65",
                  "f7aeebaf37b531e74969e6f3d8e9dc4f0ceb2a1066de5e0688bec77e919909a7", 3288),
    }
    neg_count = 0
    for vname in ("vec_a", "vec_b", "vec_c"):
        vec = jdata["end_to_end"][vname]
        opt_rand = bytes.fromhex(vec["opt_rand"])
        ctx32 = bytes.fromhex(vec["ctx32"])
        msg = bytes.fromhex(vec["message_hex"])
        sig = bytes.fromhex(vec["sig_hex"])
        check(len(sig) == 8712, f"{vname} sig len != 8712")
        # Recompute signer preamble directly from secret seed S_kp
        K_salt = b3_keyed(S_kp, bytes([0x57, 0x03]) + b"\x00" * 22 + v40 + opt_rand + ctx32, 32)
        R_calc = b3_keyed(K_salt, msg, 32)
        K_v_calc = b3_keyed(P_kp, bytes([0x57, 0x0B]) + b"\x00" * 14 + v40[20:], 32)
        K_1_calc = b3_keyed(K_v_calc, bytes([0x57, 0x04]) + b"\x00" * 30 + R_calc + ctx32, 32)
        mu_calc = b3_keyed(K_1_calc, msg, 32)
        J_calc = struct.unpack("<Q", mu_calc[:8])[0] & ((1 << 42) - 1)
        K_J_calc = b3_keyed(S_kp, hdr16(0x02, 0, 0, J_calc, 0), 20)
        X_calc = b3_keyed(K_v_calc, bytes([0x57, 0x05, 0x00, 0x00]) + struct.pack("<Q", J_calc) + K_J_calc + mu_calc, 32)
        xs_calc = [(int.from_bytes(X_calc, "little") >> (12 * r)) & 0xFFF for r in range(17)]
        check(K_salt.hex() == vec["K_salt"] and R_calc.hex() == vec["R"] and R_calc == sig[:32], f"{vname} K_salt/R mismatch")
        check(K_v_calc.hex() == vec["K_v"] and K_1_calc.hex() == vec["K_1"] and mu_calc.hex() == vec["mu"], f"{vname} K_v/K_1/mu mismatch")
        check(J_calc == vec["J"] and K_J_calc.hex() == vec["K_J"] and K_J_calc == sig[32:52], f"{vname} J/K_J mismatch")
        check(X_calc.hex() == vec["X"] and xs_calc == vec["xs"], f"{vname} X/xs mismatch")
        exp_b3, exp_s2, exp_vc = spec_sig_digests[vname]
        check(b3_hash(sig, 32).hex() == vec["sig_blake3"] == exp_b3, f"{vname} BLAKE3(sig) mismatch")
        check(hashlib.sha256(sig).hexdigest() == vec["sig_sha256"] == exp_s2, f"{vname} SHA-256(sig) mismatch")
        tr: dict = {}
        ok, vc = verify_blincs144(v40, ctx32, msg, sig, trace=tr)
        check(ok and vc == vec["verify_comps"] == exp_vc, f"{vname} verify failed: ok={ok}, vc={vc} vs {exp_vc}")
        check(tr["fors_root_0"] == vec["fors_root_0"] and tr["fors_root_16"] == vec["fors_root_16"], f"{vname} FORS roots mismatch")
        check(tr["vals"] == vec["vals"] and tr["l0_digits"] == vec["l0_digits"] and tr["l0_s"] == vec["l0_s"] and tr["l0_V"] == vec["l0_V"], f"{vname} transcript vals/l0 mismatch")

        # 11 finite negative checks per vector (33 total)
        check(not verify_blincs144(v40, ctx32, msg, sig[:-1])[0], f"{vname} accepted 8711 B"); neg_count += 1
        check(not verify_blincs144(v40, ctx32, msg, sig + b"\x00")[0], f"{vname} accepted 8713 B"); neg_count += 1
        for off in (0, 32, 52, 4472, 7752, 8711):
            bad = bytearray(sig); bad[off] ^= 1
            check(not verify_blincs144(v40, ctx32, msg, bytes(bad))[0], f"{vname} accepted flip @{off}"); neg_count += 1
        bad_ctx = bytearray(ctx32); bad_ctx[0] ^= 1
        check(not verify_blincs144(v40, bytes(bad_ctx), msg, sig)[0], f"{vname} accepted bad ctx32"); neg_count += 1
        bad_v = bytearray(v40); bad_v[39] ^= 1
        check(not verify_blincs144(bytes(bad_v), ctx32, msg, sig)[0], f"{vname} accepted bad v"); neg_count += 1
        bad_m = msg + b"\x00" if len(msg) == 0 else bytes([msg[0] ^ 1]) + msg[1:]
        check(not verify_blincs144(v40, ctx32, bad_m, sig)[0], f"{vname} accepted altered M"); neg_count += 1
    check(neg_count == 33, f"expected 33 negative checks, ran {neg_count}")

    # 3 Winternitz boundary + endianness vectors
    wvecs = jdata["winternitz_vectors"]
    for label, y_bytes, exp_s, exp_v in [
        ("zero", b"\x00" * 20, 992, 31),
        ("max", b"\xff" * 20, 0, 992),
        ("endianness", bytes(range(20)), 750, 279),
    ]:
        ds = encode_w32(int.from_bytes(y_bytes, "little"))
        s = sum(31 - d for d in ds[:32])
        check(s == exp_s and sum(ds) == exp_v, f"WOTS {label} mismatch")
        check(wvecs[label]["digits"] == ds and wvecs[label]["s"] == s and wvecs[label]["V"] == exp_v, f"JSON WOTS {label} mismatch")

    # 33-call WOTS L-tree & 17-call H_COMMIT fold schedules
    for label, nleaves, exp_calls, exp_promotes in [
        ("WOTS_OTK_NODE (34 leaves)", 34, 33, [1, 2, 3, 4]),
        ("H_COMMIT_NODE (18 leaves)", 18, 17, [1, 2, 3]),
    ]:
        nodes = list(range(nleaves))
        calls, promotes, h = 0, [], 0
        while len(nodes) > 1:
            nxt = []
            for idx in range(0, len(nodes) - 1, 2):
                calls += 1
                nxt.append((h, idx >> 1))
            if len(nodes) & 1:
                promotes.append(h)
                nxt.append(nodes[-1])
            nodes = nxt
            h += 1
        check(calls == exp_calls and promotes == exp_promotes, f"{label} fold mismatch")


def verify_suite_and_theorem2(wstats: dict) -> None:
    nB, L, w, k, a, b = 20, 34, 32, 17, 12, 42
    check(32 + nB + k * (a + 1) * nB + 5 * L * nB + b * nB == 8712, "wire != 8712")
    check(2 * nB == 40, "vk != 40")
    check(((1 << 14) - 1) * nB == 327660, "cache != 327660")

    wots_pk = 17 + 34 * 31 + 33
    check(wots_pk == 1104, "wots_pk != 1104")
    kg = (1 << 14) * wots_pk + ((1 << 14) - 1)
    check(kg == 18104319, "kg != 18,104,319")
    fors_build = k * (2048 + 4096 + 4095) + k
    check(fors_build == 174080, "fors_build != 174,080")
    lower_build = 4 * (128 * wots_pk + 127)
    check(lower_build == 565756, "lower_build != 565,756")
    ver_fixed = 1 + 2 + 1 + 17 + 17 * 12 + 17 + 5 * 33 + 42
    check(ver_fixed == 449, "ver_fixed != 449")
    sign_2p_base = 7 + fors_build + lower_build + (17 + 1054) + wots_pk
    check(sign_2p_base == 742018, "sign_2p_base != 742,018")
    sign_3p_base = sign_2p_base + ver_fixed
    check(sign_3p_base == 742467, "sign_3p_base != 742,467")

    vmin, vmean, vmax = wstats["min"], wstats["mean"], wstats["max"]
    print("== 3. BLINCS-144 (PID = 0x57) exact parameters, counts, and FORS occupancy floors ==")
    print(f"  VK=40 B | Sig=8,712 B (8.508 KiB) | cache=327,660 B (319.98 KiB)")
    print(f"  WOTS pk={wots_pk} c | KeyGen={kg:,d} c | FORS={fors_build:,d} c | lower 4={lower_build:,d} c")
    expected_44 = {
        0:    (605, Fraction(197285, 64), 5410, 741028, Fraction(47455583, 64), 741989, 742594, Fraction(11913217, 16), 746438),
        64:   (605, Fraction(197285, 64), 5410, 741028, Fraction(47455583, 64), 741989, 742594, Fraction(11913217, 16), 746438),
        1024: (620, Fraction(198245, 64), 5425, 741058, Fraction(47457503, 64), 742019, 742639, Fraction(11913937, 16), 746483),
        4096: (671, Fraction(201509, 64), 5476, 741160, Fraction(47464031, 64), 742121, 742792, Fraction(11916385, 16), 746636),
    }
    for ml in (0, 64, 1024, 4096):
        cm = b3_comps(ml)
        ver_min, ver_mean, ver_max = ver_fixed + cm + 5 * vmin, ver_fixed + cm + 5 * vmean, ver_fixed + cm + 5 * vmax
        s2_min, s2_mean, s2_max = sign_2p_base + 2 * cm - vmax, sign_2p_base + 2 * cm - vmean, sign_2p_base + 2 * cm - vmin
        s3_min, s3_mean, s3_max = sign_3p_base + 3 * cm + 4 * vmin, sign_3p_base + 3 * cm + 4 * vmean, sign_3p_base + 3 * cm + 4 * vmax
        check((ver_min, ver_mean, ver_max, s2_min, s2_mean, s2_max, s3_min, s3_mean, s3_max) == expected_44[ml],
              f"§4.4 compression table mismatch at msg={ml}")
        print(f"  msg={ml:4d} B (c={cm:2d}): Verify={ver_min}/{float(ver_mean):.1f}/{ver_max} | Sign(2p)={s2_min:,d}/{float(s2_mean):,.1f}/{s2_max:,d} | Sign+Ver(3p)={s3_min:,d}/{float(s3_mean):,.1f}/{s3_max:,d}")

    # Exact-rational FORS occupancy floor assertions (matching §4.1 verbatim)
    expected_u = {0: 14736, 10: 14358, 20: 14048, 30: 13743, 40: 13469}
    u_floors = {}
    for e, exp_fl in expected_u.items():
        ub, fl = exact_abel_fors_bound(42, 4096, 17, 40, U=1 << e)
        check(fl == exp_fl, f"U=2^{e} floor {fl} != {exp_fl}")
        u_floors[e] = (ub, fl)
    print("  unrouted occupancy floors (exact §4.1 recurrence, q_s=2^40): " +
          "  ".join(f"U=2^{e}: {fmt_x100(u_floors[e][1])}" for e in (0, 10, 20, 30, 40)))

    for qe, exp_fl in [(41, 14269), (42, 13700), (44, 12207)]:
        _, fl = exact_abel_fors_bound(42, 4096, 17, qe, U=1)
        check(fl == exp_fl, f"over-budget q_s=2^{qe} floor {fl} != {exp_fl}")
    for mult, exp_fl in [(Fraction(101, 100), 14735), (Fraction(105, 100), 14726), (Fraction(11, 10), 14710)]:
        _, fl = exact_abel_fors_bound(42, 4096, 17, 40, U=1, alpha_mult=mult)
        check(fl == exp_fl, f"routing-bias {mult} floor {fl} != {exp_fl}")

    # Theorem 2 direct ideal-compression ledger + exact table regressions
    B1 = u_floors[0][0]
    C_160 = 5405
    N160, D256 = 1 << 160, 1 << 256
    print("\n== 4. Theorem 2 direct ideal-compression ledger (exact table regression assertions) ==")
    expected_t2 = [
        (64, 1,     9441, 8336, 14883, 8336),
        (80, 1,     7841, 6736, 13283, 6736),
        (128, 1,    3041, 1936,  8483, 1936),
        (128, 17407, 3041, 1936, 7232, 1936),
        (144, 1,    1441,  336,  6883,  336),
        (144, 17407, 1441,  336, 5632,  336),
    ]
    for qc_exp, cm, e160, efors, e256, etot in expected_t2:
        qc = 1 << qc_exp
        qs = 1 << 40
        q0 = qc + 3 + cm
        R1 = 2 + qs * (2 * cm + 3)
        Rpriv = 2 + qs * (1 + cm)
        t160 = Fraction(3 * qc + C_160 + 187, N160)
        tfors = Fraction(qc + 1, 1) * B1
        t256 = Fraction(
            R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm + 2) + q0 * Rpriv + qs * (cm + 3) * qc + q0 * (qs * (cm + 2) + 2),
            D256,
        )
        tot = t160 + tfors + t256
        f160 = exact_floor_neg_log2_x100(t160)
        ffors = exact_floor_neg_log2_x100(tfors)
        f256 = exact_floor_neg_log2_x100(t256)
        ftot = exact_floor_neg_log2_x100(tot)
        check((f160, ffors, f256, ftot) == (e160, efors, e256, etot),
              f"Thm 2 mismatch at q_c=2^{qc_exp}, c={cm}: got {(f160, ffors, f256, ftot)}")
        print(f"  q_c=2^{qc_exp:<3d}, c_max={cm:5d}: 160b={fmt_x100(f160)} | FORS={fmt_x100(ffors)} | 256b(direct)={fmt_x100(f256)} => total <= 2^(-{fmt_x100(ftot)})")


if __name__ == "__main__":
    print("== 1. Classic base-32 Winternitz checksum encoding (n = 20 B = 160 b, L = 34) ==")
    wstats = verify_wots32_dp()
    print(f"  sampled antichain OK on {wstats['pairs']:,d} distinct pairs; V min={wstats['min']}, exact mean={float(wstats['mean']):.6f} ({wstats['mean']}), max={wstats['max']}")
    print("\n== 2. Independent pure-Python BLAKE3 + BLINCS-144 KAT & signature verification ==")
    verify_domains_kats_and_sigs()
    print(
        "  14 domain KATs, CtxHash, 5 multi-chunk KATs, pure-Python KeyGen leaf_0/leaf_1 + K_v + "
        "signer preambles (vec_a/b/c) from S, 3 full 8,712 B signatures + spec hex literals, "
        "33 negative checks, 3 WOTS vectors, & 33/17-call folds VERIFIED"
    )
    verify_suite_and_theorem2(wstats)
    print("\nALL BLINCS-144 (PID = 0x57) EXACT & CRYPTOGRAPHIC CHECKS PASSED.")
