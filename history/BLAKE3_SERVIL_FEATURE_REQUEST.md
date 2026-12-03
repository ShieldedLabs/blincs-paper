# Feature Request for `blake3-servil-core`: In-Register 32-Byte Hash-Chain Kernels (`chain_advance_32` / `chain_varlen_32`) for BLINCS

*(Prepared for submission to `blake3-servil`; `gh` is not authenticated on this account yet, so this issue draft is saved ready to file via `gh issue create`.)*

## Summary

`BLINCS` (`BLINCS-BLAKE3-q40-7-7-7-7-14`, a stateless hash-based signature built purely on keyed BLAKE3) spends **97.7% of key generation** (`24,772,608 / 25,362,431` compressions) and **81.3% of mean signing** (`774,144 / 952,441.2` compressions from the four lower hypertree layers alone) in tight 63-step Winternitz hash chains on packed 32-byte single-block inputs (`[hdr(12), pos_u32_le(4), val(16)]`, output truncated to first 16 bytes, `pos` incremented each step).

Today on `blake3-servil-core 0.11.0`, callers must re-enter `TreeHasher::hash_many` once per step (63 times per subtree), copying `out[i][0..16]` back into `msgs[i][16..32]` and incrementing `msgs[i][12..16]` in memory between calls. Verification and top-layer signing similarly run 24–48 variable-length 32-byte chains (`0..=63` steps) where lockstep batching wastes SIMD lanes on the tail.

Adding two narrow `TreeHasher` methods — following the same `Mode`, `on_this_core()`, and `Sme2Turn` conventions as `TreeHasher::hash_counter_range` — keeps chain state in SIMD/SME2 registers across all iterations, eliminates per-step memory traffic and Rust dispatch overhead, and removes tail-lane waste in verification.

---

## Workload Profile in BLINCS (`blake3-servil-core 0.11.0`, Apple M6 1T)

All 128-bit public calls in BLINCS are single compressions (`<= 48 B`) under `Mode::Keyed(pk_key32)` (`pk_seed || 0^16`):

| Operation | Hot kernel | Batch shape per call | Share of total compressions | Current M6 1T median |
|---|---|---|---:|---:|
| **Keygen** | 63-step `CHAIN_STEP` (32 B) | `256 × 24 = 6,144` lanes × 63 steps (SME2 bulk) | **97.7%** (`24.77M / 25.36M`) | `0.217 s` (`8.55 ns/c`) |
| **Sign** (incl. self-verify) | 63-step `CHAIN_STEP` (32 B) + capture 24 active lanes | 4 layers × `128 × 24 = 3,072` lanes × 63 steps (SME2 bulk) | **81.3%** (`774k / 952k`) | `8.28 ms` |
| **Verify** | Variable-step `CHAIN_STEP` (32 B, `0..=63` steps) | 5 layers × `24` chains (`mean 705.3` steps/layer, on-core NEON) | **90.5%** (`3,526 / 3,897`) | `51.3 µs` |
| **FORS + Merkle + Folds** | 32 B leaves, 48 B parent nodes | `61,440` leaves + `61,425` nodes; 23-node L-tree; 15-node commit | **16.1%** of sign | *(already well-served by `hash_many` on `[[u8; 32]]` / `[[u8; 48]]`)* |

*(Note: `PRF_PAIR` 16-byte calls already fit `TreeHasher::hash_counter_range` directly!)*

---

## Proposed API on `blake3_servil_core::throughput::TreeHasher`

### 1. Fixed-step bulk chain advance (with optional lane capture)

```rust
impl TreeHasher {
    /// Advance `msgs.len()` packed 32-byte single-block messages in place by `steps`
    /// keyed-BLAKE3 compressions in this `TreeHasher`'s mode.
    ///
    /// On each step `s` in `1..=steps`:
    /// 1. Compress `msgs[i]` (32-byte single block, `CHUNK_START | CHUNK_END | ROOT | mode_flags`,
    ///    counter `0`, words `8..16` implicitly zero) to get `out[0..32]`.
    /// 2. Replace `msgs[i][16..32]` with `out[0..16]`.
    /// 3. Increment the little-endian `u32` at `msgs[i][12..16]` via `wrapping_add(1)`.
    ///
    /// If `capture` is `Some((range, cap))`:
    /// - For each `k` in `0..range.len()` (lane `i = range.start + k`):
    ///   - `cap[k][0]` receives the initial value `msgs[i][16..32]` before step 1.
    ///   - `cap[k][s]` receives the post-compression value `out[0..16]` after step `s`
    ///     (for `1 <= s <= steps`).
    ///
    /// Respects [`Self::on_this_core`] and acquires `Sme2Turn` when `msgs.len() >= 16`.
    ///
    /// # Panics
    /// Always panics (even if `msgs.is_empty()` or `steps == 0`) if `capture` is `Some((range, cap))`
    /// and any of: `steps >= W as u32`, `range.start > range.end`, `range.end > msgs.len()`, or
    /// `cap.len() != range.len()`.
    ///
    /// # Security
    /// `msgs` commonly holds raw Winternitz secret chain starts (and `cap` holds every intermediate
    /// preimage). Execution time is data-independent (depends only on `msgs.len()`, `steps`, and
    /// `capture.as_ref().map(|(r, _)| r.clone())`). Implementations MUST zeroize all internal
    /// stack spill buffers and clobber/zeroize SIMD/SME2 ZA tiles holding chain state before
    /// returning.
    pub fn chain_advance_32<const W: usize>(
        &self,
        msgs: &mut [[u8; 32]],
        steps: u32,
        capture: Option<(core::ops::Range<usize>, &mut [[[u8; 16]; W]])>,
    );
}
```

**Why this exact shape is ideal for BLINCS:**
- **Zero caller copies:** On SME2 16-lane / AVX-512 / AVX2 / NEON, words `0..3` (`[pid, 0x03, layer, chain, kidx_lo, kidx_hi]`) stay constant across all 63 iterations, word `3` (`pos`) increments by `1` in registers, words `4..8` receive `out[0..4]` directly in registers, and words `8..16` stay identically zero (allowing the zero-word round simplifications already used in `b3_chain_asm`).
- **Clean capture for signing:** While building a 128-key lower subtree (`3,072` lanes), only ONE key (`24` contiguous lanes, `range = leaf * 24 .. (leaf + 1) * 24`) needs its intermediate states captured (`W = 64`, `steps = 63`). Keeping capture opt-in and range-restricted avoids touching 127× unnecessary cache lines while keeping keygen (`capture: None`) completely memory-free inside the loop.
- **Generic `const W: usize`:** Avoids hardcoding `W = 64` so `W = 16` or `W = 256` Winternitz callers can use the exact same API with compile-time buffer widths and checked bounds.

### 2. Continuous-refill variable-length chain advance (for verification & top-layer signing)

```rust
impl TreeHasher {
    /// Advance each packed 32-byte message `msgs[i]` by `steps[i]` iterations (same step rule
    /// as [`Self::chain_advance_32`]: truncate output to `out[0..16]`, wrapping-increment
    /// little-endian word 3) and write the final 16-byte state into `out[i]`.
    ///
    /// If `steps[i] == 0`, copies `msgs[i][16..32]` directly to `out[i]` without compressing.
    /// Does not mutate `msgs`.
    ///
    /// On on-core SIMD targets (AArch64 NEON 8+3=11 lanes, AVX-512 16 lanes, AVX2 8 lanes),
    /// implementations should continuously refill finished lanes from the remaining queue
    /// rather than stalling until the longest chain in a fixed group finishes.
    ///
    /// Respects [`Self::on_this_core`].
    ///
    /// # Panics
    /// Panics unless `msgs.len() == steps.len()` and `msgs.len() == out.len()`.
    ///
    /// # Security
    /// **Execution time, lane scheduling, and memory access order depend on `steps`.**
    /// Callers MUST pass only public (or public-upon-release) step counts, and MUST zeroize
    /// any secret inputs/outputs if an operation is aborted before release.
    pub fn chain_varlen_32(
        &self,
        msgs: &[[u8; 32]],
        steps: &[u8],
        out: &mut [[u8; 16]],
    );
}
```

**Why this exact shape is ideal for BLINCS:**
- In verification, each of the 5 layers runs 24 chains with heterogeneous public step counts `v[0..24] ∈ [0, 63]` (mean sum `705.3` steps, mean `29.4` steps/chain). With continuous 11-lane NEON refill, all 24 chains finish with near-100% lane occupancy instead of wasting ~35–45% of slots in sorted tail rounds.
- In top-layer signing, the signer runs 48 chains (`24` active with `63 - v[c]` steps + `24` height-0 sibling with `63` steps) — one single `chain_varlen_32` call covers both in lockstep with full lane utilization.
- Taking `msgs: &[[u8; 32]]` immutably avoids aliasing/mutation surprises when callers reuse or zeroize input buffers separately.

### 3. Optional nice-to-have: 48-byte indexed binary Merkle level (`merkle_level_48`)

Not strictly required (already fast via `hash_many` on `[[u8; 48]]`), but worth considering if convenient:
- Given `children: &[[u8; 16]]` (even length `2n`), a 12-byte header prefix `[pid, tag, layer, height, tree_u64_le]`, and `start_idx: u32`, compute `n` parent nodes `[hdr(12), (start_idx + i)_u32_le, children[2i], children[2i+1]]` → `parents: &mut [[u8; 16]]` without allocating/stamping a `48 * n`-byte staging buffer.
- Covers FORS tree builds (`61,425` nodes/sig), hypertree Merkle levels, and both binary folds (`WOTS_OTK_NODE` 23 nodes, `H_COMMIT_NODE` 15 nodes).

---

## Complete Sequence of Hashing Operations in BLINCS

Every 128-bit public hash in BLINCS uses `Mode::Keyed(pk_key32)` where `pk_key32 = pk_seed || 0^16` (last 4 key words are identically zero!). Secret calls use `Mode::Keyed(sk_seed)`. Only `KDF_MSG` (40 B) and `H_SUBSET` (60 B) use `Mode::Keyed(vk)`.

### A. Key generation (`25,362,431` compressions; `256 KiB` top-tree cache)
1. **16,384 layer-4 Winternitz public keys** (processed in tiles of 256 keys = `6,144` chains):
   - `16,384 × 12 = 196,608` calls to `PRF_PAIR` (**16 B** input, `Mode::Keyed(sk_seed)`, **32 B** output) — contiguous `pair` counter → fits `hash_counter_range` directly!
   - `16,384 × 24 = 393,216` chains × **63 steps** (`24,772,608` compressions = **97.7%** of keygen) of `CHAIN_STEP` (**32 B** input `[hdr(12), pos_u32(4), val(16)]`, **16 B** truncated output).
   - `16,384 × 23 = 376,832` calls to `WOTS_OTK_NODE` (**48 B** input `[hdr(12), idx_u32(4), L(16), R(16)]`, **16 B** output) folding 24 tops per key (`24 → 12 → 6 → 3 → 2 → 1`).
2. **Height-14 Merkle tree** (`16,383` calls to `NODE`, **48 B** input, **16 B** output, widths `8192 → 4096 → ... → 1`).

### B. Signing (`~952,441` mean compressions on 64 B msg, incl. mandatory self-verification)
1. **Preamble (serial, `5 + 2·c(M)` compressions):** `KDF_SALT` (96 B, 2 c; first 64 B static), `H_SALT` (raw `M`, 32 B out), `KDF_MSG` (40 B, 1 c), `H_MSG` (raw `M`, 32 B out), `PRF_KEY` (16 B, 1 c), `H_SUBSET` (60 B, 1 c).
2. **FORS forest at leaf `J` (`153,585` compressions = 16.1% of sign):**
   - `30,720` `PRF_PAIR` (**16 B**, contiguous `pair = 0..30720` → `hash_counter_range`!).
   - `61,440` `FORS_LEAF` (**32 B**, **16 B** output).
   - `61,425` `NODE` (**48 B**, **16 B** output, 12 levels: widths `30,720 → 15,360 → ... → 15`).
   - `15` `H_COMMIT_NODE` (**48 B**, **16 B** output, 4-level binary fold `16 → 8 → 4 → 2 → 1`).
3. **Four lower hypertree subtrees (layers 0–3, each height 7 = 128 keys; `792,572` compressions = 83.2% of sign):**
   - Per layer: `1,536` `PRF_PAIR` (16 B), **`3,072` chains × 63 steps (`193,536` compressions; `774,144` across 4 layers = 81.3% of sign!)** capturing intermediate states of just 1 active key (`24` contiguous lanes), `2,944` `WOTS_OTK_NODE` (48 B), `127` `NODE` (48 B).
4. **Top layer 4 (`3,071 - v_4` compressions = 0.3%):** `24` `PRF_PAIR` (16 B), `48` variable-step `CHAIN_STEP` chains (`24` active `0..=63` + `24` height-0 sibling `63` steps), `23` `WOTS_OTK_NODE` (48 B), 13 siblings read from cache.
5. **Mandatory Verify-After-Sign (`~3,897` mean compressions = 0.4%).**

### C. Verification (`~3,897` mean compressions on 64 B msg; single-pass streaming over `M`)
1. **Preamble:** `KDF_MSG` (40 B, 1 c), `H_MSG` (raw `M`, `c(M)` c), `H_SUBSET` (60 B, 1 c).
2. **FORS (`210` compressions):** `15` `FORS_LEAF` (32 B) + `12` lockstep levels of `15` `NODE` (48 B) + `15` `H_COMMIT_NODE` (48 B, `8 → 4 → 2 → 1`).
3. **Five hypertree layers (`~3,685` mean compressions, serial across layers):**
   - Per layer: **`24` variable-step `CHAIN_STEP` chains (`0..=63` steps, mean `705.3` steps/layer = 90.5% of total verify!)**, `23` `WOTS_OTK_NODE` (48 B, `12 → 6 → 3 → 2 → 1`), and `7` (or `14`) serial `NODE` climbs (48 B).

---

## Specific Microarchitectural Optimization Ideas for `blake3-servil-core`

1. **Transpose once, stay in SIMD/SME2 registers for all 63 iterations:**
   Currently, 63 calls to `hash_many` perform `63×` SoA transpose-in and `63×` transpose-out across L1/L2 memory. In `chain_advance_32`, transposing 16 lanes (SME2 / AVX-512) or 8/11 lanes (AVX2 / NEON) **once** before step 1 and **once** after step 63 eliminates `124` transposes and all intermediate DRAM/L1 traffic per group — words `0..3` stay invariant in vector registers, word `3` adds `1` in-place, and `out[0..4]` moves straight into `m[4..8]`!
2. **Zero-word folding for `<= 32 B` inputs (`m[8..15] == 0`) and `<= 48 B` inputs (`m[12..15] == 0`):**
   Every `CHAIN_STEP` and `FORS_LEAF` has `m[8..15] == 0` (50% of message words are compile-time zero!), and every `NODE`, `WOTS_OTK_NODE`, and `H_COMMIT_NODE` has `m[12..15] == 0` (25% zero!). Specialized round unrolls that omit zero-word additions (the exact trick that cut our Thumb-2 `b3_chain_asm` from 805 to 675 insns/step, **-16%**) directly shave arithmetic instructions on SME2, NEON, AVX2, and AVX-512 as well!
3. **Skip half of the final feed-forward XOR (`out[4..7]`) when only 16-byte output is needed:**
   Every 128-bit public call (`FORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`) truncates BLAKE3 output to `out[0..16]`. Skipping `v4^v12 .. v7^v15` (and writing 16 B instead of 32 B per lane) halves writeback bandwidth and avoids computing unused output halves on every step.
4. **Zero-tail key specialization (optional):**
   Every 128-bit public call uses `pk_key32 = pk_seed || 0^16` (`cv[4..7] == 0`), so initializing `v4..v7 = 0` at the start of every compression avoids 4 vector loads from the key struct.
5. **Continuous-refill queue in `chain_varlen_32` for small `N = 24` / `48` batches:**
   On Apple M6 on-core NEON (8+3 = 11 lanes), sorting 24 chains and running lockstep batches wastes ~35–45% of lane-steps on tail differences. Maintaining a lightweight active-slot array (replacing any lane whose `rem == 0` immediately from the next unstarted chain before the next compression) keeps all 11 lanes busy until the final `< 11` chains, directly accelerating verification (`~51 µs → ~30–35 µs` estimated).

---

## Reference Correctness Contract

For any `TreeHasher` in `Mode::Keyed(key)` (or `Mode::Plain` / `Mode::DeriveKeyWith`), both `chain_advance_32` and `chain_varlen_32` must match the exact scalar specification:

```rust
fn chain_ref(mode: Mode, mut msg: [u8; 32], steps: u32) -> ([u8; 32], Vec<[u8; 16]>) {
    let mut trace = Vec::with_capacity(steps as usize + 1);
    trace.push(msg[16..32].try_into().unwrap());
    for _ in 0..steps {
        let out = *convenience::hash_with_mode(mode, &msg).as_bytes(); // keyed_hash when Mode::Keyed
        let pos = u32::from_le_bytes(msg[12..16].try_into().unwrap()).wrapping_add(1);
        msg[12..16].copy_from_slice(&pos.to_le_bytes());
        msg[16..32].copy_from_slice(&out[..16]);
        trace.push(out[..16].try_into().unwrap());
    }
    (msg, trace)
}
```

Test cases to include in `blake3-servil-core`:
1. `steps == 0` (no-op; capture writes `cap[k][0] = msgs[i][16..32]`).
2. `pos == u32::MAX` wrapping to `0` (`wrapping_add(1)`).
3. Non-multiple-of-SIMD-width batch lengths (`msgs.len() ∈ {0, 1, 7, 11, 15, 16, 17, 24, 31, 48, 3072}`).
4. Capture slice spanning a SIMD group boundary (e.g., `range = 10..34` across a 16-lane SME2 boundary).
5. `chain_varlen_32` with mixed `0`, `1`, `63`, and `255` step counts across `msgs.len() ∈ {0, 1, 11, 24, 48}`.
