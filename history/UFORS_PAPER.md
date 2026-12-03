# UFORS-42: A Fixed-Length Stateless Hash-Based Signature on BLAKE3

**Version:** `5.1-draft` (pre-implementation design paper; candidate architecture for next-generation BLINCS)
**Signing budget:** $q_s \le 2^{40}$ signatures per key
**Primitive:** keyed BLAKE3 (`BLAKE3_KEYED_HASH`, 32-byte key, 32-byte output; no XOF)
**Companion artifacts:** `verify_ufors_math.py`, `Ufors.lean`, `SIMD_M33_REPORT.md`, `ufors.tex` / `ufors.pdf`, `impl/`

---

## Abstract

`UFORS-42` is a stateless, fixed-length hash-based signature built solely from keyed BLAKE3 for keys budgeted to at most $q_s = 2^{40}$ signatures. A signature is **5,752 bytes (`5.617 KiB`)**, a verifying key is **32 bytes**, a secret seed is **32 bytes**, and the optional public top-tree cache is **262,128 bytes (`255.98 KiB`)**. Signing performs no algorithmic rejection sampling in a fault-free run (it aborts only on failure of mandatory verify-after-sign).

The design isolates the security properties asked of BLAKE3, keeps specifications and microcontroller implementations small, and avoids free collision resistance:

1. **Every 128-bit public hash uses one single BLAKE3 compression ($\le 48$ bytes).** Both Winternitz public-key compression (`WOTS_OTK_NODE`, a 24-leaf L-tree) and leaf commitment (`H_COMMIT_NODE`, a 16-leaf 4-level binary tree) are folded from 48-byte single-compression nodes keyed by `pk_seed ‖ 0^16`. Multi-block BLAKE3 appears only in the 96-byte `KDF_SALT` call and the variable-length message hashes (`H_SALT`, `H_MSG1`, `H_MSG2`, with 192-bit or 256-bit outputs).
2. **Two-pass message pipeline with forced leaf routing and salt quarantine.** Mandatory hedged signing derives a 24-byte (192-bit) salt `R` from `(sk_seed, vk, opt_rand, M)`. Pass 1 hashes `M` under `K_1 = BLAKE3(vk; R)` and forces the 42-bit leaf address `J = mu_1 mod 2^42` (`J` is omitted from the signature, leaving zero unused padding bits). Pass 2 re-hashes `M` under `K_2 = BLAKE3(vk; J, K_J, R)`, binding the hypertree-committed per-leaf key `K_J` into the 256-bit digest `mu_2`. The FORS index function `H_SUBSET` is keyed solely by `K_sub = BLAKE3(vk; J, K_J)` — `R` never enters `H_SUBSET`. Because the FORS forest ($15 \times 2^{12}$ leaves) is sized for the worst-case leaf load alone, the **static coverage bound** does not rely on any routing advantage (ITSR), while forced leaf routing provides ~28–30 extra bits of defense-in-depth in orientation estimates.
3. **Classic base-64 Winternitz checksum encoding ($L = 24$).** Replacing draft 4's constant-sum unranking removes lookup tables, multi-word division, and ~600 lines of combinatorial formalization, cutting Cortex-M33 encoding cost to **326 instructions** (`96 B` of code under `-Os`).
4. **Five uniform W64 hypertree layers `[7, 7, 7, 7, 14]`.** Measured single-threaded on an Apple M6 using Signet's `blake3-servil-core 0.11.0` engine (prototype, not constant-time audited): key generation takes **0.217 s** (`25,362,431` compressions), signing with mandatory self-verification takes **8.27 ms** median (`952,447` uniform-root mean compressions), and verification takes **51.0 µs** median (`3,900` uniform-root mean compressions). An independent portable C verifier with hand-scheduled Thumb-2 BLAKE3 assembly cross-verifies Rust test vectors across all four tested message lengths (`0 B`, `64 B`, `1,024 B`, `4,096 B`) on bare-metal emulated Cortex-M33 in **2,375,452–3,014,120 retired instructions** (`1,160–1,216 B` call stack for single-chunk messages, `2,496 B` for multi-chunk, `10.5–11.2 KiB` code, zero tables).

This paper reports **three distinct results** that do **not** yet compose into a full adaptive EUF-CMA or QROM unforgeability theorem (§4.6): (i) a machine-checked **structural forgery classification** (`Ufors.lean`: Lean 4.36.0, 2,222 lines, 53 theorems, 0 errors/warnings/`sorry`), (ii) an **ideal static occupancy and search bound** (`verify_ufors_math.py`, exact rational arithmetic), and (iii) **measured prototype timings and MCU instruction counts** (`SIMD_M33_REPORT.md`).

### Status of claims

| Result / Claim | Scope & Status | Where checked |
|---|---|---|
| **Structural classification** (`Ufors.lean`): checksum antichain, single-compression `FoldTreeMerge`, `ChainMerge`, `ClimbMerge`, `EarlierHonestState`, completeness, local honest-false regressions, used/unused WOTS address split, 6-event classification, concrete non-vacuity | Machine-checked in Lean 4.36.0 (0 `sorry`, standard axioms only); deterministic per-transcript implication, **no** probability/adversary/serialization | `Ufors.lean` |
| **Declared-layout & exact compression counts** (`5,752 B` sig, `262,128 B` cache, disjoint tags, Change-2 1-block invariant, exact keygen/sign/verify formulas) | Exact integer arithmetic on declared widths & formulas (not a wire parser or BLAKE3 evaluator); verification counts cross-checked integer-for-integer by Rust and C across 4 message lengths | `verify_ufors_math.py`, `draft5_bench`, `host_test5` |
| **Ideal static occupancy floors $B_U$** ($U \in \{1, 2^{10}, 2^{20}, 2^{30}, 2^{40}\}$, $q_s \in \{2^{40}, 2^{41}, 2^{42}, 2^{44}\}$, plus routing-bias sensitivity $\varepsilon \in \{0\%, 1\%, 10\%\}$) | Exact rational upper bounds (`Fraction`, no `assert`) under independent uniform novel draws (or conditional ceiling $\alpha = (1+\varepsilon)2^{-42}$) and ideal `H_SUBSET` | `verify_ufors_math.py` |
| **Apple M6 1T prototype timings** (`0.217 s` keygen, `8.27 ms` sign, `51.0 µs` verify) | **Measured** (`blake3-servil-core 0.11.0`, NOT constant-time audited) | `draft5_bench`, `SIMD_M33_REPORT.md` |
| **Cortex-M33 QEMU verification** (`2.38M–3.01M` retired insns across `0–4,096 B`; `1,160–1,216 B` single-chunk stack, `10.5–11.2 KiB` `.text`, 0 tables) | **Measured** retired instructions under QEMU `mps2-an505` (not hardware cycles; stack excludes caller input buffers) | `impl/m33/build_run5.sh`, `SIMD_M33_REPORT.md` |
| **Routed defense-in-depth ($2^{-161.0}$), Poisson max-load, over-budget table, stuck-RNG $2^{54}$ attack** | Analytical / floating-point orientation (not proof bounds) | §4.4, §5.1, §5.4 |
| **Full adaptive classical & QROM EUF-CMA reduction; routing-to-occupancy coupling** | **Not proved** (reduction sketch in §4.2, explicit gaps in §4.6) | §4.2, §4.4–4.6 |
| **Constant-time audit & production zeroization** | **Not done** (deferred until design settles) | §5.5, §7 |

---

## 1. Design goals and architecture

### 1.1 Goals and design rule

`UFORS-42` targets keys budgeted to at most $q_s = 2^{40}$ signatures (35 years at 1,000 signatures/second, or 12.7 days at 1,000,000/second), with **single-threaded Apple M6 key generation under 1 second**, **single-threaded signing under 10 ms**, **compact fixed-length signatures** (`5,752 B` = `5.617 KiB`), and **table-free microcontroller verification**.

Every architectural choice follows one principle:

> **Minimise assumptions on BLAKE3, isolate attacker-controlled inputs where there is slack, and never rely on free collision resistance.**

Concretely:
- **Zero free collision resistance:** Every message hash is keyed by a fresh per-signature 24-byte (192-bit) salt `R` derived from `(sk_seed, vk, opt_rand, M)`. For independent uniform salt draws, the chance that a pre-selected `R` recurs across $2^{40}$ signatures is $2^{40}/2^{192} = 2^{-152}$ (and the any-pair birthday bound is $\le 2^{-113}$).
- **Static coverage bound needs no ITSR:** The FORS forest ($15 \times 2^{12}$) is sized so that under independent uniform novel leaf draws, even granting the adversary free choice of the single most-loaded leaf $M_1$, the expected pointwise one-trial FORS coverage bound is at most $2^{-130.04}$. Forcing `J = low_42(mu_1)` is layered on top at zero extra compression cost as defense-in-depth and to eliminate `J` as an explicit malleable signature field. (Bridging actual Pass-1 routing to the independent-draw schedule requires a routing lemma; see §4.4.)
- **Salt quarantine (`R` excluded from `H_SUBSET`):** The salt `R` is the forger's sole unauthenticated signature field. It enters only `KDF_MSG1`/`H_MSG1` and `KDF_MSG2`/`H_MSG2` (256-bit outputs, 128 bits above our 128-bit output width). The tight FORS index function `H_SUBSET` is keyed solely by `K_sub = BLAKE3(vk; J, K_J)`. At fixed `(vk, J)` with honest `K_J` (which holds unless another classified event in §4.3 occurs), changing `R` cannot change `K_sub`.
- **Single-compression 128-bit public hashes:** Every 128-bit public hash (`FORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`) is a single $\le 48$-byte BLAKE3 compression keyed by `pk_key32 = pk_seed ‖ 0^16`.
- **Zero algorithmic rejection sampling and zero tables:** No proof-of-work counter grinding, no forced multiproof pruning, and no unranking lookup tables.
- **Compatible with Signet's stateful RNG:** Signing takes a caller-supplied 32-byte `opt_rand` (which may be drawn from an in-process stateful RNG before `M` arrives) and **mandatorily** hedges it with `sk_seed`, `vk`, and `M` via `KDF_SALT`/`H_SALT` (§5.1 explains why unhedged signing is unsafe).

### 1.2 Why `pk_seed` and `vk.root` both live in `vk`

Every internal tree hash is 16 bytes (128 bits) wide to keep signatures at `5,752 B` rather than ~11.5 KB. Without a per-key domain separator, an attacker targeting $U$ keys could test one tree compression against all $U$ keys simultaneously. Because `vk.root` is unknown while building the top tree, key generation samples a uniform 16-byte `pk_seed` and keys all internal tree hashes with `pk_key32 = pk_seed ‖ 0^16`. Once `vk.root` exists, the verifying key is the 32-byte concatenation `vk = pk_seed ‖ vk.root`, which directly fills the 32-byte BLAKE3 key slot of `KDF_MSG1`, `KDF_MSG2`, and `KDF_SUB`.

*(Note on `vk.root` vs. `K_J`: `vk.root` is the Merkle root of the top Winternitz subtree, not a flat Merkle root built over all $2^{42}$ keys `K_J`; each `(J, K_J)` is authenticated on demand by the 5-layer hypertree path committing to `C_J`.)*

### 1.3 Evolution from Draft 4.0

Empirical Apple M6 SIMD and bare-metal Cortex-M33 measurements plus Round-4 adversarial review produced five changes from Draft 4.0:

1. **Hypertree `[8, 8, 8, 18]` → `[7, 7, 7, 7, 14]` (single suite `UFORS-42`):** Cuts 1T M6 keygen `15.3×` (`3.32 s → 0.217 s`), shrinks the public top cache `16×` (`4 MiB → 256 KiB`), and speeds up 1T signing (`11.0 ms → 8.27 ms`).
2. **Winternitz encoding: constant-sum unranking (`L = 23`) → classic base-64 checksum (`L = 24`):** Draft 4's table-free inclusion–exclusion unranking took `66.6 µs`/call isolated on M6 and `531k–557k` insns/call on Cortex-M33 (doubling verification to `3.94M` insns). Classic checksum encoding takes 9 lines of C, zero tables, **326 instructions** (`96 B` code under `-Os`) on Cortex-M33, and removes ~600 lines of combinatorial formalization from `Ufors.lean`.
3. **Packed 16/32/48-byte layouts + Change 2 binary tree folds:** Merging `(tree, leaf)` into one 8-byte `kidx` fits `CHAIN_STEP` into `blake3-servil-core`'s 32-byte `Packed<32>` fast path (`11.10 → 8.54 ns/comp`). Folding `WOTS_OTK` (24-leaf L-tree) and `H_COMMIT` (16-leaf 4-level binary tree) eliminates all multi-block 128-bit hashes, cuts M6 keygen (`0.231 s → 0.217 s`, via SME2 `Packed<48>`), and trims single-chunk MCU call stack by ~800 B (`~2.0 KiB → 1,160–1,216 B`).
4. **Drop `ctx32`; full 32-byte `vk` key; 24-byte `R`; two-pass message pipeline (`J = low_42(mu_1)`, Pass 2 with `K_J`):** Removes `ctx32` (applications needing protocol domain separation prefix `M`, which is safe under fresh per-signature randomized hashing), binds every 1 KiB chunk of `M` to the full `vk` and hashes raw `M` from byte 0, eliminates `J` and its unused padding bits from the wire format, and requires a simultaneous break of Pass 1 and `K_J`-bound Pass 2 to reuse a recorded FORS opening on a new message.
5. **Tighter Lean & security analysis:** Upgraded `Ufors.lean` with single-step `ChainMerge` + `EarlierHonestState`, per-leaf `msgTarget`/`subsetCover`, and `HtEventSplit` (used vs. unused WOTS signing addresses); mandated hedged signing after quantifying the `~2^54` stuck-RNG attack (§5.1); corrected off-path fault analysis (§5.2) and independent sign-twice hardening.

---

## 2. Parameters and data structures

### 2.1 Suite parameters (`UFORS-42`, `pid = 0x55`)

| Parameter | Symbol | Value | Notes |
|---|---|---:|---|
| Protocol identifier | `pid` | `0x55` | Byte 0 of every tagged hash input |
| Signing budget | $q_s$ | $2^{40}$ | Stateless; operator enforces budget across all copies |
| Node / secret width | $n$ | 16 B | 128-bit tree nodes, chain values, FORS secrets, `K_J` |
| Salt length | $|R|$ | 24 B | 192-bit hedged salt (preselected repeat $\le 2^{-152}$; birthday $\le 2^{-113}$) |
| Hypertree height | $b$ | 42 | $2^{42}$ virtual FORS keypairs (`J` derived from Pass 1) |
| Hypertree layers | $d$, $[h_0,\dots,h_4]$ | 5, `[7, 7, 7, 7, 14]` | Uniform W64; top-tree internal cache: `262,128 B` (`255.98 KiB`) |
| Winternitz base & chains | $w$, $L$ | 64, 24 | 22 six-bit digits (top digit in `0..3`) + 2 checksum digits |
| FORS trees & height | $k$, $a$ | 15, 12 | 15 trees × 4,096 leaves per leaf `J` (`15 × 12 = 180` bits) |
| Verifying key | `vk` | **32 B** | `pk_seed` (16 B) ‖ `root` (16 B) |
| Secret seed | `sk_seed` | **32 B** | Single master seed (no separate `sk_prf`) |
| Signature length | `SIG_LEN` | **5,752 B** | **`5.617 KiB`** (`5.752 kB`), fixed length, zero padding bits |

### 2.2 Architecture and wire layout

```text
                        vk.root (16 B)              [in 32 B vk = pk_seed || vk.root]
                              │
                ┌─────────────┴─────────────┐
       Layer 4  │   Top tree, height 14     │  16,384 W64 keys (cached: 256 KiB)   [384 + 224 = 608 B]
                └─────────────┬─────────────┘
                ┌─────────────┴─────────────┐
       Layer 3  │    height 7  (128 keys)   │  W64 L=24 + 7 Merkle siblings        [384 + 112 = 496 B]
                └─────────────┬─────────────┘
       Layer 2  │    height 7  (128 keys)   │  W64 L=24 + 7 Merkle siblings        [384 + 112 = 496 B]
                └─────────────┬─────────────┘
       Layer 1  │    height 7  (128 keys)   │  W64 L=24 + 7 Merkle siblings        [384 + 112 = 496 B]
                └─────────────┬─────────────┘
       Layer 0  │    height 7  (128 keys)   │  W64 L=24 + 7 Merkle siblings        [384 + 112 = 496 B]
                └─────────────┬─────────────┘
                              │ signs C_J (16 B)
              ┌───────────────┴───────────────┐
              │  H_COMMIT_NODE (4-level tree) │  15 single 48 B compressions (16 = 2^4 leaves)
              └─┬──────┬──────┬──────────┬────┘
               K_J   root_0 root_1 ... root_14     K_J (16 B) + 15 FORS trees of 2^12 leaves
                      (each: 1 secret + 12 siblings = 208 B  =>  15 × 208 = 3,120 B)
```

**Signature wire format (`5,752` bytes total; zero padding bits; every section boundary 8-byte aligned):**

| Byte offset | Length | Field | Description |
|---|---:|---|---|
| `0 .. 24` | 24 B | `R` | Per-signature 192-bit hedged salt |
| `24 .. 40` | 16 B | `K_J` | Per-leaf subset key for leaf `J = low_42(mu_1)` |
| `40 .. 3160` | 3,120 B | `FORS` | For `t = 0..14`: `secret_t` (16 B) ‖ 12 Merkle siblings (192 B), height 0 → 11 |
| `3160 .. 5752` | 2,592 B | `HT` | For `layer = 0..4`: 24 W64 chain values (384 B) ‖ `h_layer` siblings (`112 B` × 4, `224 B` × 1) |

### 2.3 Classic base-64 Winternitz checksum encoding ($w = 64, L = 24$)

Given a 16-byte value `val` interpreted as a little-endian unsigned 128-bit integer $Y = \sum_{i=0}^{15} \text{val}[i]\cdot 2^{8i}$:
1. Extract 22 six-bit digits $v_i = \lfloor Y / 64^i \rfloor \bmod 64$ for $i = 0, \dots, 21$ (so $v_0, \dots, v_{20} \in [0, 63]$ and $v_{21} \in [0, 3]$).
2. Compute the checksum $C = \sum_{i=0}^{21} (63 - v_i) \in [60, 1386]$.
3. Set $v_{22} = C \bmod 64 \in [0, 63]$ and $v_{23} = \lfloor C / 64 \rfloor \in [0, 21]$.

For each chain $c \in \{0, \dots, 23\}$, the **signer** advances from secret position `0` by `63 - v_c` steps and outputs the value at position `63 - v_c`; the **verifier** advances that value by `v_c` steps (from `63 - v_c` to `63`) to recover the chain top. For a uniform 128-bit input, verifier steps per layer satisfy $v_{\text{sum}} = 1386 - 63\lfloor C / 64 \rfloor$ with combinatorial minimum `63`, exact rational mean **`705.3046875`** (`verify_ufors_math.py`), and combinatorial maximum `1,386`. For any $Y' \ne Y$, at least one coordinate $c < 24$ satisfies $63 - v'_c < 63 - v_c$ (`encodeChecksum_no_forward_forge` in `Ufors.lean`).

---

## 3. Complete specification

All multi-byte integers are little-endian. `BLAKE3_keyed(K, X)` denotes standard keyed BLAKE3 with 32-byte key `K` and 32-byte output; `first16(·)` takes bytes `0..16`. Define the 12-byte packed header:
$$\mathsf{hdr}(\text{tag}, a, b, \text{idx64}) = \texttt{0x55} \parallel \text{tag} \parallel a \parallel b \parallel \text{le64}(\text{idx64}).$$

### 3.1 Hash calls and domain separation

Every tagged call has a unique byte in position 1 (`0x01`–`0x0D`, `0x07` reserved/unused), and every fixed-length input is a multiple of 4 bytes. Every 128-bit public hash (marked `★`) fits in **one single compression ($\le 48$ bytes)** keyed by `pk_key32 = pk_seed ‖ 0^16`.

| Tag | Name | Key (32 B) | Input layout (bytes) | Len | Comps | Output |
|---|---|---|---|---:|---:|---|
| `0x01` | `PRF_PAIR` | `sk_seed` | `hdr(01, layer, role, key) ‖ le32(pair)` | 16 B | 1 | 32 B (two 16 B secrets) |
| `0x02` | `FORS_LEAF` ★ | `pk_key32` | `hdr(02, 0, 0, J) ‖ le32(g) ‖ secret(16)` | 32 B | 1 | 16 B |
| `0x03` | `CHAIN_STEP` ★ | `pk_key32` | `hdr(03, layer, chain, kidx) ‖ le32(pos) ‖ val(16)` | 32 B | 1 | 16 B |
| `0x04` | `WOTS_OTK_NODE` ★ | `pk_key32` | `hdr(04, layer, height, kidx) ‖ le32(idx) ‖ left(16) ‖ right(16)` | 48 B | 1 | 16 B |
| `0x05` | `NODE` ★ | `pk_key32` | `hdr(05, layer, height, tree) ‖ le32(idx) ‖ left(16) ‖ right(16)` | 48 B | 1 | 16 B |
| `0x06` | `KDF_SALT` | `sk_seed` | `55 ‖ 06 ‖ 0^30 ‖ vk(32) ‖ opt_rand(32)` | 96 B | 2 | 32 B (`K_salt`) |
| — | `H_SALT` | `K_salt` | `M` (raw message from offset 0) | `|M|` | var | 24 B (`R = out[0..24]`) |
| `0x08` | `H_SUBSET` | `K_sub` | `55 ‖ 08 ‖ 0^2 ‖ le64(J) ‖ mu_2(32)` | 44 B | 1 | 32 B (`X`) |
| `0x09` | `KDF_MSG1` | `vk` | `55 ‖ 09 ‖ 0^6 ‖ R(24)` | 32 B | 1 | 32 B (`K_1`) |
| — | `H_MSG1` | `K_1` | `M` (raw message from offset 0) | `|M|` | var | 32 B (`mu_1`) |
| `0x0A` | `KDF_SUB` | `vk` | `55 ‖ 0A ‖ 0^6 ‖ le64(J) ‖ K_J(16)` | 32 B | 1 | 32 B (`K_sub`) |
| `0x0B` | `PRF_KEY` | `sk_seed` | `hdr(0B, 0, 0, J) ‖ 0^4` | 16 B | 1 | 16 B (`K_J`) |
| `0x0C` | `H_COMMIT_NODE` ★ | `pk_key32` | `hdr(0C, 0, height, J) ‖ le32(idx) ‖ left(16) ‖ right(16)` | 48 B | 1 | 16 B |
| `0x0D` | `KDF_MSG2` | `vk` | `55 ‖ 0D ‖ 0^6 ‖ le64(J) ‖ K_J(16) ‖ R(24)` | 56 B | 1 | 32 B (`K_2`) |
| — | `H_MSG2` | `K_2` | `M` (raw message from offset 0) | `|M|` | var | 32 B (`mu_2`) |

**Address conventions:**
- **FORS:** global index `g = (t << 12) + x` (`t ∈ [0, 14]`, `x ∈ [0, 4095]`). `PRF_PAIR` uses `layer = 0xFF, role = 0x00, key = J, pair = g >> 1` (even `g` → bytes `0..16`, odd → `16..32`). `NODE` uses `layer = 0xFF, height ∈ [0, 11], tree = J, idx = g >> (height + 1)` (preserving partition `t` in the high bits of `idx`).
- **Hypertree:** for `layer ∈ [0, 4]`, let `shift = sum_{j < layer} h_j`, `kidx = J >> shift`, `tree = (layer == 4 ? 0 : kidx >> h_layer)`, `leaf = kidx mod 2^{h_layer}` (so at fixed `layer`, `kidx = 2^{h_layer}·tree + leaf` is injective in `(tree, leaf)`). `PRF_PAIR` uses `layer, role = 0x01, key = kidx, pair = c >> 1` (`c ∈ [0, 23]`). `CHAIN_STEP` advances `pos ∈ [0, 62]` to `pos + 1`. `NODE` uses `layer, height ∈ [0, h_layer - 1], tree, idx = leaf >> (height + 1)`.
- **Change-2 binary tree folds (`WOTS_OTK_NODE` and `H_COMMIT_NODE`):** Given `len` 16-byte nodes `cur[0..len]` and `height = 0`: while `len > 1`, replace `cur[i] = F(height, i, cur[2i], cur[2i+1])` for `i = 0 .. (len/2) - 1`; if `len` is odd, promote `cur[len/2] = cur[len - 1]` unchanged (never duplicated); set `len = ceil(len/2)` and `height += 1`.
  - `WOTS_OTK_NODE` (`L = 24`): lengths `24 → 12 → 6 → 3 → 2 → 1` across `height = 0..4` (`12 + 6 + 3 + 1 + 1 = 23` single compressions).
  - `H_COMMIT_NODE` (`16` inputs `[K_J, root_0, ..., root_14]`): exact 4-level binary tree `16 → 8 → 4 → 2 → 1` across `height = 0..3` (`8 + 4 + 2 + 1 = 15` single compressions).

### 3.2 Message-to-FORS pipeline

```text
[Signer only — mandatory hedged salt]
  sk_seed, vk, opt_rand ──KDF_SALT (2c)──► K_salt (secret!) ──H_SALT(M)──► R (24 B) [in sig]
                                                                              │
[Signer & Verifier]                                                           ▼
  Pass 1:  vk, R ──KDF_MSG1 (1c)──► K_1 ──H_MSG1(M)──► mu_1 ──low 42 bits──► J (not in sig)
                                                                              │
             [Signer: K_J = PRF_KEY(sk_seed; J); Verifier: reads K_J from sig]│
                                                                              ▼
  Pass 2:  vk, J, K_J, R ──KDF_MSG2 (1c)──► K_2 ──H_MSG2(M)──► mu_2 (32 B)    │
                                                                 │            │
  Subset:  vk, J, K_J ──KDF_SUB (1c)──► K_sub (NO R!) ───────────┼──H_SUBSET──► X (32 B)
                                                                 │              │
                                                      15 × 12-bit FORS indices (x_0..x_14)
```

- **Replayable immutable message input:** Because signing makes three passes over `M` (`H_SALT`, `H_MSG1`, `H_MSG2`) and verification makes two (`H_MSG1`, `H_MSG2`), callers must supply `M` from an immutable, replayable buffer (or rewindable stream whose contents cannot mutate between passes).
- **Pre-compression & secret hygiene:** `KDF_SALT`'s first 64 bytes `[0x55, 0x06, 0^30, vk]` depend only on `(sk_seed, vk)`. If an implementation caches the resulting 32-byte chaining value to save one compression per signature, it must treat that cached chaining value as **long-term secret key material** (equivalent in sensitivity to `sk_seed` for salt derivation, since it derives `K_salt` for arbitrary `opt_rand`) and zeroize it on key destruction. Ephemeral `K_salt` must be erased immediately after `R` is computed.
- **Index extraction:** `x_t = (X >> (12 * t)) & 0xFFF` for `t = 0..14` (little-endian bit extraction from 32-byte `X`).

### 3.3 Algorithms and exact compression counts

- **`KeyGen()`:** Sample uniform 32-byte `sk_seed` and 16-byte `pk_seed`. Build all $2^{14} = 16,384$ layer-4 Winternitz public keys (`1,547` compressions each: `12 PRF_PAIR + 1,512 CHAIN_STEP + 23 WOTS_OTK_NODE`), build the height-14 Merkle tree (`16,383` `NODE` compressions), retain the `16,383` internal nodes (`262,128 B`) as the public cache, and output `vk = pk_seed ‖ root`. **Exact total: `25,362,431` compressions.**
- **`Sign(sk_seed, vk, cache, opt_rand, M)`:**
  1. Compute `K_salt`, `R = H_SALT(K_salt; M)[0..24]` (erase `K_salt`), Pass 1 (`mu_1`, `J = low_42(mu_1)`), `K_J = PRF_KEY(sk_seed; J)`, Pass 2 (`mu_2`), and `H_SUBSET` (`x_0..x_14`).
  2. Build all 15 FORS trees at leaf `J` (`153,585` compressions), copy the 15 openings, and fold `[K_J, root_0..root_14]` via `H_COMMIT_NODE` (`15` compressions) to obtain `C_J`.
  3. Build the four lower hypertree subtrees on the path of `J` (`4 × (128 × 1,547 + 127) = 792,572` compressions), capturing the path key's chain values and emitting the four Winternitz signatures and height-7 paths.
  4. On top layer 4: compute the active Winternitz signature and its uncached height-0 sibling public key (`3,071 - v_4` compressions), reading the remaining 13 siblings from the `256 KiB` cache.
  5. **Mandatory Verify-After-Sign:** run `Verify(vk, M, sig)` and abort (zeroizing the signature) if verification fails.
- **`Verify(vk, M, sig)`:** Reject unless `|sig| = 5,752`. Run Pass 1 (`J`), Pass 2 (`mu_2`), `H_SUBSET` (`x_0..x_14`), recompute all 15 FORS roots and fold `C_J`, then climb all 5 hypertree layers (`encodeChecksum`, `CHAIN_STEP`, `WOTS_OTK_NODE`, `NODE`), accepting iff the recovered top root equals `vk[16..32]` in constant time.

**Exact compression formulas (`verify_ufors_math.py`; $c(M)$ = BLAKE3 compressions for raw $M$):**
- Verify: $371 + 2\,c(M) + \sum_{\ell=0}^{4} v_\ell$.
- Sign (incl. mandatory self-verify, charging both `KDF_SALT` blocks): $949{,}621 + 5\,c(M) + \sum_{\ell=0}^{3} v_\ell$ (the top-layer step sum $v_4$ cancels exactly between top-layer signing and self-verification).

| Message length ($c(M)$) | Verify comb. min / uniform-root mean / comb. max | Sign (incl. self-verify) min / uniform-root mean / max |
|---:|---:|---:|
| 0 B or 64 B (`1`) | `688` / **`3,899.5`** / `7,303` | `949,878` / **`952,447.2`** / `955,170` |
| 1,024 B (`16`) | `718` / **`3,929.5`** / `7,333` | `949,953` / **`952,522.2`** / `955,245` |
| 4,096 B (`67`) | `820` / **`4,031.5`** / `7,435` | `950,208` / **`952,777.2`** / `955,500` |

*(The means assume uniform marginal 128-bit signed roots across layers; the extrema are combinatorial bounds, not claims that one concrete key attains every layer extremum simultaneously.)*

---

## 4. Security analysis

We deliberately separate three distinct results: the **structural classification** proved in Lean (§4.3), the **ideal static occupancy and search bounds** checked in exact rational arithmetic (§4.4–4.5), and the **unproved adaptive/QROM reductions** needed to compose them into a full EUF-CMA proof (§4.2, §4.6).

### 4.1 Assumptions on keyed BLAKE3

None of the properties below assumes free collision resistance between adversary-chosen inputs:

1. **PRF security** for secret-keyed calls under `sk_seed` (`PRF_PAIR`, `PRF_KEY`, `KDF_SALT`) and for `H_SALT` under the derived secret `K_salt`.
2. **Two-pass randomized message-hash security (M-eTCR at 256 bits) + routing balance:**
   - Finding a fresh `(R*, M*)` at an opened leaf `J*` (with honest `K_{J*}`) whose Pass-2 digest `mu_2*` matches an earlier `mu_2` at `J*` requires breaking multi-target enhanced target-collision resistance of the composed keyed hash (`KDF_MSG2` + `H_MSG2`, while simultaneously matching `J*` in Pass 1). Note that `H_SALT`, `H_MSG1`, and `H_MSG2` hash untagged `M`; domain separation across roles rests on their derived 32-byte keys (`K_salt`, `K_1`, `K_2`) produced under distinct tags (`0x06`, `0x09`, `0x0D`). Unlike `K_salt`, `K_1`, `K_2`, and `K_sub` are **public** outputs of keyed BLAKE3 — ordinary secret-key PRF security does not turn them into independent random functions, so a full proof must model the keyed-oracle interface explicitly. For orientation only, an ideal 256-bit multi-target search over $2^{40}$ targets has generic cost $2^{216}$ (not a theorem on composed variable-length BLAKE3).
   - For the honest signer's leaf loads, Pass-1 routing `low_42(H_MSG1(KDF_MSG1(vk; R); M))` under fresh secret-derived `R` must satisfy a conditional per-leaf balance bound $\alpha$ on novel openings (formalized in §4.4).
3. **Multi-target tweaked preimage and second-preimage resistance at 128 bits**, exclusively for **single-compression ($\le 48$ B)** calls (`FORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`). Each call outputs 128 bits, setting the 128-bit output width of the entire scheme.
4. **Per-leaf subset resilience** for `H_SUBSET` keyed by `K_sub = KDF_SUB(vk; J, K_J)`. The static coverage calculation in §4.4 does not rely on any routing advantage (ITSR); an adaptive proof remains open (§4.6).

### 4.2 Subset game and reduction sketch

**Setup.** The challenger samples uniform 16-byte `pk_seed` and gives it to the adversary, who registers a 16-byte `root` forming `vk = pk_seed ‖ root`. (In the signing simulator, the top tree depends only on top Winternitz public keys — never on any value those keys later sign — so the simulator builds the top tree before any signing query and registers its genuine root. A chosen-root game allowing adversarial precomputation before registration is stronger and would require explicit oracle modeling.)

**Opening oracle** ($\le q_s$ queries). On message `M`, the challenger samples uniform 24-byte `R`, computes `mu_1 = H_MSG1(KDF_MSG1(vk; R); M)` and `J = low_42(mu_1)`. If leaf `J` has no key yet, it samples uniform 16-byte `K_J` and stores it. It computes `mu_2 = H_MSG2(KDF_MSG2(vk; J, K_J, R); M)` and `(x_0, ..., x_14) = H_SUBSET(KDF_SUB(vk; J, K_J); J, mu_2)`, records `(J, mu_2, x_0..x_14)`, and returns `(R, J, K_J, x_0..x_14)`. (Under constant `opt_rand`, repeated `M` replays the stored answer and does not add a novel opening.)

**Win.** The adversary outputs `(R*, M*)` whose derived `J* = low_42(mu_1*)` was opened, whose Pass-2 digest `mu_2*` differs from every recorded `mu_2` **at leaf `J*`** (under honest `K_{J*}`), and whose 15 indices `(x_0*, ..., x_14*)` are each covered by some earlier opening at `J*`.

**Reduction sketch.** Replace secret-keyed calls (`PRF_PAIR`, `PRF_KEY`, `KDF_SALT`, `H_SALT`) by independent random functions (note that once replaced by random functions, disjoint tag bytes give exact independence; before that, a joint master-seed PRF hybrid followed by independent reintroduction of `PRF_PAIR` is required). Charge two events in the salt hybrid: repeated `(vk, opt_rand, M)` inputs ($\le q_s^2/2^{257}$ under uniform `opt_rand`; exact replay under constant `opt_rand`), and distinct `KDF_SALT` inputs colliding on `K_salt` ($\le \binom{n_D}{2}/2^{256}$ for $n_D$ distinct inputs). The simulator builds the top tree, registers `vk.root`, and answers signing queries via the opening oracle plus real FORS/hypertree computation (~$2^{60.0}$ evaluations over $2^{40}$ queries). Event 6 of `Ufors.lean` implies a win in this game directly. *This is a sketch; it does not yet couple the Pass-1 routing schedule to §4.4 or bound adaptive prequeries (§4.6).*

### 4.3 What `Ufors.lean` machine-checks (structural classification)

`Ufors.lean` (Lean 4.36.0, core `Init` only, **2,222 lines, 53 theorems, 37 `#print axioms`**, 0 errors/warnings/`sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) models 16-byte values as `Hash16 := Fin (2 ^ 128)`, 24-byte salts as `Hash24 := Fin (2 ^ 192)`, and 32-byte keys/digests/messages as abstract `Hash32 := Nat` / `Nat`.

1. **Concrete checksum antichain:** Defines `encodeChecksum : Hash16 → List Nat` (length 24, every digit $\le 63$) and proves `msgDigits22_inj` (via `2^128 < 64^22`), `encodeChecksum_antichain`, and `encodeChecksum_no_forward_forge`, removing Draft 4's abstract `UnrankSpec`.
2. **Localized single-compression merge lemmas (Change 2 & chains):**
   - `foldTree` / `FoldTreeMerge` (`foldTree_merge`, `foldTreeMerge_irrefl`): proves that differing equal-length leaf lists with equal fold root merge at a concrete `(height, idx)` with differing child pairs — instantiated for BOTH `wotsOtk` (24-leaf L-tree over `wotsOtkNode`) and `hCommit` (16-leaf 4-level tree over `commitNode`).
   - `ChainMerge` (`walkChain_merge`, `chainMerge_irrefl`): proves that differing chain states at the same position reaching the same chain top merge at a concrete single step `pos` of `O.chainStep`.
   - `ClimbMerge` (`climbMerkle_merge`, `climbMerge_irrefl`): proves that differing Merkle climbs reaching the same root merge at a concrete `(height, idx)` of `O.node`.
3. **Constructed fixtures, completeness, local honest-false regressions, and non-vacuity:** Constructs `honestHtOfSecrets` and `honestForsOfSecrets` for arbitrary oracles and secrets; proves `honestSig_verifies` (completeness), `honest_record_valid`, `paramsUfors42_height_sum` (`7+7+7+7+14 = 42`), `classification_hypotheses_satisfiable`, and concrete `paramsUfors42_classification_inhabited`. Proves **local honest-false regressions** for every structural comparison predicate: `foldStepMerge_irrefl`, `foldTreeMerge_irrefl`, `chainMerge_irrefl`, `climbMerge_irrefl`, `wotsEvent_honest_false`, `htEvent_honest_false`, and `forsTreeEvent_honest_false`. (By contrast, transcript-level constructors such as `msgTarget` or `unopenedSecret` can hold on honest signatures under degenerate oracles or an empty transcript, as `paramsUfors42_classification_inhabited` explicitly uses.)
4. **Six-event forgery classification (`ufors_forgery_classification`, plus EUF-shaped specialization `ufors_fresh_message_classification`):** Any verifying `(mStar, sigStar)` differing from every honest transcript record triggers at least one of six definite-valued events (not necessarily mutually exclusive):
   1. `msgTarget`: at the **same leaf `rec.leafJ = J*`** and with **honest `sigStar.keyKJ = honKeyKJ J*`**, Pass-2 digest `mu_2* = rec.mu2` although `(mStar, R*) ≠ (rec.msg, rec.saltR)`.
   2. `hypertree`: `HtEventSplit` along the path of `J*`, explicitly tagged with `htAddrUsed` (whether an honest record used that layer's WOTS signing address `(l, tr, lf)`). Each layer's event is cleanly separated into **single-compression second-preimage merges** (`FoldTreeMerge` on `wotsOtkNode`, `ChainMerge` on `chainStep`, or `ClimbMerge` on `node`) versus **exact hidden-state recovery** (`xS ≠ xH` with `63 - ds < 63 - dh` and `e = walkChain 0 (63 - ds) skc`, which needs no compression collision).
   3. `commit`: a single-compression `FoldTreeMerge` on `commitNode` in the 4-level commit tree over `K_J :: forsRoots`.
   4. `forsTree`: a single-compression `forsLeaf` second preimage or `ClimbMerge` in one FORS tree.
   5. `unopenedSecret`: exact hidden-state recovery of an unopened FORS leaf secret `HF.sk J* (t * 2^a + x)` (with honest `K_J*`).
   6. `subsetCover`: leaf `J* = hMsg1(vk, R*, mStar) % 2^b` was visited, `mu_2*` is fresh **among all records at leaf `J*`**, `K_J*` is honest, and every index in `hSubset(vk, J*, K_J*, mu_2*)` was opened at `J*`.

**Explicit limits of `Ufors.lean`:** It is a deterministic per-transcript structural implication with no probability, adversary, or runtime; `pkKey`, `vk`, and `root` are separate parameters rather than parsed from one serialized 32-byte key; `Hash32 := Nat` and messages as `Nat` are abstract; BLAKE3 flags, byte serialization, KDFs, and bit slicing are outside the model (so `VerifySpec` assumes `hSubset` yields `k` indices `< 2^a`); the specification — not Lean — ensures each abstract node function is one BLAKE3 compression; and `htAddrUsed` tracks whether a WOTS signing address was used in `transcript`, **not** whether Merkle siblings in that subtree were disclosed via other paths or the public top cache.

### 4.4 Ideal static occupancy & Routing-to-Occupancy Lemma

We state the occupancy arithmetic cleanly in two steps so the honest routing assumption is never hidden:

1. **Exact occupancy bound for a bounded-bias schedule (Routing-to-Occupancy Lemma).** Consider $U$ keys each making at most $q_s$ **novel** openings (repeated deterministic replays of the same `(opt_rand, M)` do not add new openings). Suppose that on every novel opening, conditioned on the key and all prior history, every fixed leaf $j \in [0, 2^b)$ has conditional probability at most $\alpha = (1 + \varepsilon)\cdot 2^{-b}$ (with $\varepsilon = 0$ for an independent uniform draw). Then by union bound over keys, leaves, and $r$-subsets of novel draws, the maximum load $M_U$ across all $U\cdot 2^b$ leaves satisfies
$$\Pr[M_U \ge r] \le \tau_{U,\alpha}(r) = \min\!\Big(1,\; U\cdot 2^b \binom{q_s}{r}\alpha^r\Big).$$
2. **Exact-rational Abel summation (`verify_ufors_math.py`).** After $r$ openings of a leaf, each of its $k = 15$ FORS trees exposes at most $\min(r, 2^a)$ leaves, so one **fresh independent ideal** 180-bit `H_SUBSET` output is covered with probability at most $p(r) = (\min(r, 2^a)/2^a)^k$ pointwise for every leaf simultaneously (even if the forger freely picks the most-loaded leaf $M_U$). Abel summation yields a conservative exact rational upper bound $B_{U,\alpha} \ge \mathbb{E}[p(M_U)]$.

**Exact floors $\lfloor -100 \log_2 B_{U,\alpha} \rfloor / 100$ at the listed points (`verify_ufors_math.py`, exact `Fraction` arithmetic; zero routing advantage assumed for the forger):**

| Multi-user ($q_s = 2^{40}$, $\varepsilon = 0$) | $U = 1$ | $U = 2^{10}$ | $U = 2^{20}$ | $U = 2^{30}$ | $U = 2^{40}$ |
|---|---:|---:|---:|---:|---:|
| `UFORS-42` (`15 × 2^12`, conservative rational UB) | **130.04** | 126.72 | 123.98 | 121.27 | 118.85 |

| Over-budget ($U = 1$, $\varepsilon = 0$) & Routing-bias sensitivity ($U = 1, q_s = 2^{40}$) | Value |
|---|---:|
| Over-budget $q_s = 2^{40}$ / $2^{41}$ / $2^{42}$ / $2^{44}$ | **130.04** / 125.93 / 120.91 / 107.71 |
| Per-leaf conditional bias $\varepsilon = 0\%$ / $1\%$ / $10\%$ ($\alpha = (1+\varepsilon)2^{-42}$) | **130.04** / **130.03** / **129.83** |

*Important distinction:* Granting the **forger** free choice of leaf is conservative, but does **not** prove that the **honest signer's** Pass-1 routing satisfies $\alpha = (1+\varepsilon)2^{-42}$ for a concrete `vk` and adversarially chosen `M`. Bridging Pass-1 routing `H_MSG1(KDF_MSG1(vk; R); M)` to $\alpha$ requires either an explicit routing-balance hypothesis or a lazy-sampling random-oracle coupling (§4.6).

**Orientation estimates (floating-point, not proof bounds):**
- In a Poisson($1/4$) approximation of $2^{40}$ uniform draws into $2^{42}$ leaves, $\mathbb{E}[\#\text{leaves with load}\ge 10] \approx 0.921$ and $\Pr[M_1 \ge 10] \approx 60.2\%$. Illustrative worst-leaf pointwise ceilings: at $r = 9$, $(9/4096)^{15} = 2^{-132.45}$; at $r = 10$, $(10/4096)^{15} = 2^{-130.17}$.
- Under Pass-1 forced routing (`J = low_42(mu_1)`), ~78% of fresh `(R*, M*)` trials hit unopened leaves immediately; averaging over Poisson($1/4$) loads yields an independent-opening expected 1-trial coverage of **`~2^-160.97`** (and `~2^-160.96` using the $(r/D)^k$ ceiling). This ~28–30 bit gap is treated strictly as defense-in-depth, never as a formal ITSR claim.

**Warning:** None of these numbers is a whole-scheme "bit security level." Every node, chain value, and `vk.root` has 128-bit output width.

### 4.5 Static search bound and limits

In the static experiment (all honest leaf schedules, `K_J`, and openings revealed first; `H_SUBSET` modelled as an independent random function on fresh inputs):
- **Classical static bound:** an adversary making $Q$ evaluations of `H_SUBSET` on fresh inputs and outputting one (possibly unqueried) candidate wins with probability at most $\min(1, (Q + 1)\cdot B_{U,\alpha})$ (or $\min(1, Q \cdot B_{U,\alpha})$ when $Q$ counts testing the output).
- **Proposed quantum static bound (conjectural):** applying Hülsing–Rijneveld–Song (2016, Theorem 1) conditionally suggests $\min(1, 8(Q+1)^2 B_{U,\alpha})$ for $Q$ quantum queries with classical signing queries. **Caveats:** (i) this is a *proposed* bound until the search lemma is formally proved for leaf-dependent marked sets with explicit oracle/address registers; (ii) the multi-user experiment assumes inputs are labeled by `(vk, J)`, whereas real `H_SUBSET` separates users only through derived `K_sub` (for independent ideal KDF outputs across $U$ distinct verifying keys, a union bound over all $2^{42}$ leaves for a same-`J` `K_sub` collision is $2^{42}\binom{U}{2}/2^{256}$, and for `pk_seed` alone the birthday term at $U=2^{40}$ is $\approx 2^{-49}$); (iii) this static model does **not** cover adaptive attacks.

### 4.6 What a full proof still needs

1. **Adaptive subset & routing coupling:** In an adaptive signing game, an early adversarial `H_SUBSET` query can become covered *later* as more signatures land on that leaf — without its input ever becoming an honest input. Closing this requires a coupling to presampled independent honest routes and openings, proving that the adaptive simulation realizes those arrays except on explicitly charged bad events (prequery hits on unopened `K_J`, Pass-1 routing deviations, and salt/KDF collisions), and bounding coverage by the final arrays.
2. **Concrete multi-target primitive games:** Turning the localized Lean witnesses (`FoldTreeMerge`, `ChainMerge`, `ClimbMerge`, `forsLeaf` SPR, `EarlierHonestState`, `unopenedSecret`) into concrete PRE/SPR reductions with exact target distributions and auxiliary simulator disclosures (especially distinguishing used vs. unused WOTS addresses and shared Merkle siblings).
3. **Keyed-oracle & QROM analysis:** Explicitly modeling public KDF outputs (`K_1`, `K_2`, `K_sub`), key-registration order, message/block budgets, and quantum queries across every component.

For orientation on virtual address-space size (not simulator query counts or public target counts), one `UFORS-42` key spans $2^{42} + 2^{35} + 2^{28} + 2^{21} + 2^{14} \approx 2^{42.01}$ Winternitz addresses, $2^{52.57}$ distinct chain-step inputs, and $2^{57.91}$ FORS leaves.

---

## 5. Misuse, faults, timing, and weakened primitives

### 5.1 Misuse and operational failures (mandatory hedging)

**Hedged signing (`R = H_SALT(KDF_SALT(sk_seed; vk, opt_rand); M)[0..24]`) is mandatory in `UFORS-42`.** Unhedged (pure-RNG) signing is **not** permitted — even if the RNG never repeats — because a **predictable** next salt (not only a stuck salt) exposes `K_1 = KDF_MSG1(vk; R)` before the attacker submits `M`.

| Situation | Effect | What remains |
|---|---|---|
| `opt_rand` constant, zero, or repeating (VM rollback), **hedged signer** | `K_salt` repeats, but `R = H_SALT(K_salt; M)` remains a secret-keyed PRF of `M` | Full analysis holds; repeated `M` yields identical signature (does not count as a novel opening) |
| **Unhedged** signer with stuck or predictable `R` (orientation only!) | **Broken (~$2^{54}$ routing trials with ideal BLAKE3):** attacker knows `K_1(R)` in advance, finds 4,000 messages routing to `J = 0` (~$2^{54.0}$ trials), gets them signed (expected exposed fraction $1-(1-1/4096)^{4000} \approx 62.3\%$ per tree at `J = 0`), then forges in ~$2^{52.2}$ trials | **Why hedging is mandatory** (never omit `H_SALT`) |
| Ephemeral `K_salt` leaked **and** reused across messages | Attacker predicts `R(M)` and therefore `J(M)` offline, enabling leaf-targeting | Erase `K_salt` immediately after computing `R` |
| Cached `KDF_SALT` prefix CV (`[55, 06, 0^30, vk]`) leaked | Derives `K_salt` for arbitrary `opt_rand` | Treat cached prefix CV as long-term secret material on par with `sk_seed` |
| `opt_rand` public or adversarial (`sk_seed` secret) | Attacker triggers distinct signatures on one `M`, counting against $q_s$; cannot steer `J` | Normal analysis |
| `sk_seed` disclosed | Total break | None |
| Signing past $q_s = 2^{40}$ | Leaves fill gradually | Smooth degradation (§4.4, §5.4) |
| Large fleet of $U$ keys | `pk_seed` birthday term $\binom{U}{2}/2^{128}$ ($\approx 2^{-49}$ at $U = 2^{40}$); unluckiest leaf degrades per §4.4 | Check fleet size against §4.4 |

### 5.2 Faults (corrected from Draft 4.0)

Mandatory **Verify-After-Sign** catches any fault that produces an invalid signature (a corrupted active-path chain step, corrupted `R`/`mu_1`/`mu_2`, or a corrupted sibling that breaks consistency with `vk.root`).

**Critical caveat (Castelnovi–Martinelli–Prest 2018):** Verify-After-Sign does **not** catch coherent **off-path tree faults** in any recomputed subtree:
1. A fault in `K_J` or any off-path FORS node/leaf at leaf `J`: the faulted commitment `C_J'` is consistently signed by the layer-0 Winternitz key at `J` and verifies against `vk.root`. A later fault-free visit to `J` signs `C_J ≠ C_J'` under the same layer-0 one-time key.
2. A fault in any **off-path leaf or internal node of lower hypertree layers 0, 1, 2, or 3** (including a corrupted sibling consistently absorbed into the child root signed by layer `l + 1`): verification passes, and a second visit to that parent subtree signs two different roots under the layer `l + 1` Winternitz key — and upper layers are visited far more frequently than bottom leaves.
3. A fault during `KDF_SALT`/`H_SALT` biasing `R`, or a fault skipping the final root comparison.

**Transient-fault hardening:** Environments exposed to fault injection should run **independent sign-twice hardening**: starting from the same immutable `(M, opt_rand)`, independently rederive `R`, all subtrees, and the signature twice, compare the two full signatures byte-for-byte on a fault-hardened comparison/release path (~16.5 ms on M6 1T), and abort on any mismatch. *(Sharing a single precomputed `R` between the two runs would miss a fault in `R` itself. Persistent hardware faults and identical common-mode faults remain outside transient-fault detection.)*

### 5.3 Weakened BLAKE3 properties

| Hypothetical weakness | Consequence |
|---|---|
| Free collisions cheap (128 or 256 bits) | No step in §4 relies on free collision resistance; `H_MSG1` and `H_MSG2` are freshly randomized per signature by hedged 192-bit `R` |
| Pass-1 `H_MSG1` routing controllable by forger (honest routing stays balanced) | Graceful degradation to the static unrouted $2^{-130.04}$ bound; if Pass 1 concentrates *honest* leaves, the §4.4 bias bound $\alpha$ degrades accordingly |
| Pass-1 `H_MSG1` target-collision broken alone | Still cannot replay recorded FORS openings on a new `M*` without simultaneously colliding Pass 2 `mu_2` under `K_2` (which binds `K_J` and `R`) |
| Single-compression 128-bit preimage/2nd-preimage drops below $2^{128}$ | Whole-scheme security drops directly; every 128-bit public hash is one $\le 48$ B compression |
| Multi-block BLAKE3 chaining quirks | Affects only `KDF_SALT` (2 blocks) and variable-length 192/256-bit `H_SALT`, `H_MSG1`, `H_MSG2`; never affects any 128-bit tree hash |
| Subset resilience of `H_SUBSET` fails | Forgery at opened leaves; unused leaves still hide `K_J` |

### 5.4 Rough over-budget attack cost (orientation only)

Floating-point estimates ignoring Pass-1 routing (`verify_ufors_math.py`; not a bound):

| $q_s$ | Illustrative max load $r$ | Unrouted 1-trial cover chance | Trials for $2^{-32}$ success |
|---:|---:|---:|---:|
| $2^{40}$ | 9 (or 10: $\Pr[M_1\ge 10]\approx 60\%$) | $2^{-132.5}$ ($2^{-130.2}$) | $2^{100.5}$ ($2^{98.2}$) |
| $2^{44}$ | 25 | $2^{-110.4}$ | $2^{78.4}$ |
| $2^{46}$ | 52 | $2^{-94.6}$ | $2^{62.6}$ |
| $2^{48}$ | 129 | $2^{-75.2}$ | $2^{43.2}$ |
| $2^{50}$ | 377 | $2^{-52.6}$ | $2^{20.6}$ |
| $2^{52}$ | 1,256 | $2^{-28.8}$ | $1$ |

For scale, $2^{46}$ signatures of `5,752 B` occupy ~`0.40 EB`.

### 5.5 Timing and side-channel status

`enc_checksum` uses only bit shifts, masks, and additions (zero branches, zero lookup tables, zero variable-time division). In our prototype, lower-layer Winternitz trees advance all 63 steps for every leaf; a production constant-time signer must extract `capbuf[c][63 - digits[c]]` via constant-time masking, protect withheld signatures on failed self-checks, zeroize all secrets (`sk_seed`, cached `KDF_SALT` CV, `K_salt`, FORS/WOTS leaves, intermediate chain states), and undergo a full side-channel audit. Verifier work varies with the public checksum step sum (`688`–`7,303` compressions for a 64 B message, uniform-root mean `3,899.5`), which depends solely on public signature bytes.

---

## 6. Measured prototype performance (Apple M6 1T & Cortex-M33)

All `UFORS-42` numbers below are **measured** on the Draft 5 prototypes (`impl/rs/src/draft5.rs`, `impl/ufv5.h`, `impl/m33/b3_m33.S`), cross-verified across Rust, portable C, and bare-metal emulated Cortex-M33 for `0 B`, `64 B`, `1,024 B`, and `4,096 B` messages. Full toolchains, build commands, and SHA-256/BLAKE3 vector receipts appear in `SIMD_M33_REPORT.md`.

### 6.1 Apple M6 single-threaded measurements (`blake3-servil-core 0.11.0`)

| Operation (64 B message) | Measured 1T | Compressions | Rate / notes |
|---|---:|---:|---|
| **Key generation (1T, $n=5$)** | **0.217 s** median (`0.217 s` min) | `25,362,431` | `8.54 ns/comp` (SME2 16-lane bulk; 12T ref: `0.038 s`) |
| **Signing (1T, $n=200$, incl. self-verify)** | **8.27 ms** median (`8.32 ms` P99, `8.22 ms` min) | `952,447.1` avg (`951,831–952,902`) | Lower-layer `CHAIN_STEP` loops = `81.3%` of mean signing |
| **Verification (1T, $n=200$, NEON)** | **51.0 µs** median (`56.2 µs` P99, `43.8 µs` min) | `3,896.3` avg (`3,334–4,342`) | 11-lane on-core NEON; scalar C (`host_test5`, 64 B vec): `207.9 µs` |

### 6.2 Bare-metal Cortex-M33 QEMU measurements (`ufv5.h` + `b3_m33.S`)

`region 2` times **only** one successful `ufors5_verify` call (separate tamper checks pass outside the timed region). QEMU counts **retired instructions**, not hardware cycles; stack depth excludes caller-owned `vk`, `sig`, and `msg` buffers.

| Vector / Build | Comps | `region 2` retired insns | Code `.text` | Verifier stack | Tables |
|---|---:|---:|---:|---:|---:|
| `tv_d5_m0` (0 B), Thumb-2 asm `-O3` | `3,397` | **2,375,452** | `11,492 B` | `1,216 B` | `0 B` |
| `tv_d5_m64` (64 B), Thumb-2 asm `-O3` | `3,523` | **2,460,647** (`~2.71M` scaled to mean `3,900` c; `~27 ms` @ 100 MHz assuming 1.0 CPI) | `11,492 B` | **`1,216 B`** | `0 B` |
| `tv_d5_m64` (64 B), Thumb-2 asm `-Os` | `3,523` | **2,468,428** | `10,788 B` | **`1,160 B`** | `0 B` |
| `tv_d5_m64` (64 B), Portable C `-O3` | `3,523` | 3,276,003 | `6,322 B` | `1,328 B` | `0 B` |
| `tv_d5_m1024` (1,024 B), Thumb-2 asm `-O3` | `4,057` | **2,827,232** | `11,492 B` | `1,216 B` | `0 B` |
| `tv_d5_m4096` (4,096 B), Thumb-2 asm `-O3` | `4,285` | **3,014,120** | `11,492 B` | `2,496 B` | `0 B` |

`b3_compress_asm` takes `805` insns (`2,908 B`), `b3_chain_asm` takes `675.2` insns/step (`2,564 B`), and `enc_checksum` (`-Os`) takes **326 insns** (`96 B`).

### 6.3 Comparison with other stateless hash-based schemes

| Scheme | Budget | Sig size | M6 1T keygen | M6 1T sign | M6 1T verify | Static-bound / structural profile |
|---|---:|---:|---:|---:|---:|---|
| **`UFORS-42` (Draft 5.1)** | $2^{40}$ | **5,752 B** (`5.617 KiB`) | **0.217 s** (meas.) | **8.27 ms** (meas.) | **51.0 µs** (meas.) | Single-block 128-bit hashes; static coverage needs no ITSR; adaptive proof open (§4.6) |
| BLINCS 0.7 (earlier study) | $2^{40}$ | 3,862 B | — | 4.53 ms (earlier meas.) | 49.6 µs (earlier meas.) | Forced multiproof pruning + counter grinding + ITSR |
| SLH-DSA-SHAKE-128s | $2^{64}$ | 7,856 B | — | ~285 ms (earlier meas.) | 291 µs (earlier meas.) | Mature NIST FIPS 205 proof (ITSR) |
| Pure 1-tree `b=168` (`w=64`, 23 layers) | $2^{40}$ | ~11,560 B (calc) | ~0.87 s (est) | ~36 ms (est) | ~230 µs (est) | Drops FORS entirely (~2× larger sig) |

### 6.4 Recommended `blake3-servil-core` kernel upgrade for Signet

Because `CHAIN_STEP` loops account for `97.7%` of keygen compressions and `81.3%` of mean signing compressions (from the four lower layers alone), adding two narrow in-register 32-byte chain-advance kernels (`chain_advance_32` with optional lane capture and `chain_varlen_32` with 11-lane on-core NEON refill; specified in `SIMD_M33_REPORT.md` §5) would eliminate per-step Rust dispatch and buffer-copy overhead in Signet.

---

## 7. Review history and open work

Drafts 1–3 (PORS) underwent three adversarial reviews (`REVIEW_DPORS_R1…R3_ASTRA_DJB.md`), and Draft 5.0 (`UFORS-42`) underwent Round 4 adversarial review (`REVIEW_UFORS_R4_ASTRA_DJB.md`, Verdict: Major Revision, finding no packet-format flaw or forgery). Draft 5.1 resolves every Round-4 structural, proof-honesty, operational, and measurement finding:

- **Lean single-step chain extraction & per-leaf digest matching:** added `ChainMerge`, `walkChain_merge`, `chainMerge_irrefl`, and `EarlierHonestState`; tightened `msgTarget` and `subsetCover` to per-leaf matching with honest `K_J`; scoped honest-false regressions strictly to local structural predicates.
- **Routing vs. occupancy separation:** added the Routing-to-Occupancy Lemma and exact bias-sensitivity checks ($\varepsilon = 0\%, 1\%, 10\%$) in `verify_ufors_math.py`; separated the three published results cleanly.
- **Mandatory hedging & fault hardening:** deleted the unsafe pure-RNG exception (adding the predictable-salt analysis), fixed independent sign-twice rederivation, flagged cached `KDF_SALT` prefix CV sensitivity, and specified immutable replayable message input.
- **Complete 4-length M33 verification & reproducibility:** ran Cortex-M33 QEMU on all four vector lengths (`0 B`, `64 B`, `1,024 B`, `4,096 B`) with dual SHA-256/BLAKE3 receipts, exact toolchain versions, `1.0 CPI` qualification, and corrected `81.3%` chain share.

**Still open before production:**
- Round-5 and Round-6 independent reviews from diverse simulated expert cryptographers (SPHINCS+/QROM specialist and implementation/side-channel auditor).
- Adaptive classical subset/routing coupling, multi-target primitive games, and full QROM analysis (§4.6).
- Constant-time audit, secret zeroization, and native `blake3-servil-core` chain-advance kernels in Signet.
