## Executive Verdict

**Verdict (Prototype & Spec Readiness): Minor Revision**

The cryptographic core of `UFORS-42` Draft 5.1 is cleanly engineered and remarkably consistent across the specification (`UFORS_PAPER.md`), Rust prototype (`impl/rs/src/draft5.rs`), and standalone C verifier (`impl/ufv5.h`). Line-by-line verification of all 15 hash domains, byte offsets, BLAKE3 chunk/parent/root flags, `encodeChecksum`, `WOTS_OTK_NODE` L-tree fold, `H_COMMIT_NODE` 4-level fold, FORS `15×12`-bit slicing, and `5,752 B` wire parsing found **zero spec-conformance bugs** and **zero memory-safety bugs for messages up to 8 TiB**.

However, before freezing the spec and moving into production Signet implementation, there are **0 Critical**, **4 Major**, and **6 Minor** findings across 64-bit multi-chunk stack bounds, fault-injection severity under `[7,7,7,7,14]`, Cortex-M33 CPI/benchmarking methodology, and the proposed `blake3-servil-core` kernel API.

---

## Audit Findings

### Major Findings

#### M1. 64-bit stack buffer overflow in multi-chunk BLAKE3 (`stack[32][8]`) and wasted M33 stack
- **Location:** `impl/ufv5.h`, `uf_keyed_long` (`u32 stack[32][8], cv[8], m[16];`)
- **Issue:** The header claims *"Supports arbitrary message lengths (single-chunk and multi-chunk BLAKE3)."* In BLAKE3's left-balanced merge loop, `sp` equals `popcount(ctr)`. On 64-bit targets (`size_t` up to $2^{64}-1$, $2^{54}$ chunks), `sp` reaches `33` at `ctr = 2^33 - 1` (`len > (2^33 - 1) * 1024 ≈ 8 TiB`), causing an out-of-bounds stack write into `stack[32]`. Conversely, on 32-bit targets like Cortex-M33 (`size_t` up to $2^{32}-1 < 2^{22}\cdot 1024$), `sp` can never exceed `22`, so `stack[32][8]` wastes `10 × 32 = 320 B` of MCU stack (`2,496 B` instead of `2,176 B`).
- **Fix:** Size the CV stack from `SIZE_MAX`:
  ```c
  #if SIZE_MAX > 0xFFFFFFFFu
  #define UF_CV_STACK_MAX 54u
  #else
  #define UF_CV_STACK_MAX 22u
  #endif
  u32 stack[UF_CV_STACK_MAX][8];
  ```

#### M2. Understated layer-3 grafting-tree fault severity under `[7, 7, 7, 7, 14]` and missing fault models
- **Location:** `UFORS_PAPER.md` §5.2
- **Issue:** Shrinking the top tree from Draft 4's height 18 to Draft 5's height 14 (`16,384` keys) makes Castelnovi–Martinelli–Prest grafting attacks **$16\times$ easier**:
  1. **Single layer-3 off-path fault = full key compromise:** A single transient fault anywhere in the `128`-key layer-3 subtree (~20% of signing time) produces a faulted `root_3' ≠ root_3` that is signed by the layer-4 WOTS key and **passes Verify-After-Sign**. Because there are only $2^{14} = 16,384$ layer-4 keys, after ~$2^{14}$ normal signatures the signer visits the same layer-4 key and signs the honest `root_3`. With just those two WOTS signatures on the same layer-4 key, the attacker can grind a self-chosen fake layer-3 subtree root `root_3*` dominated by $\min(s_c, s'_c)$ across all 24 chains in roughly $2^{16}$–$2^{20}$ hashes, grafting $2^{28}$ forged leaves directly under `vk.root`.
  2. **Persistent fault in cached `KDF_SALT` prefix CV:** §3.2 permits caching the 32-byte chaining value of `KDF_SALT` block 0 (`[55, 06, 0^30, vk]`). A persistent bit-flip or zeroing of that cached CV in RAM is **invisible to both Verify-After-Sign and independent sign-twice** (both runs reuse the same corrupted CV).
  3. **Faulting `Verify-After-Sign` / `sign-twice` release gate:** A single instruction-skip glitch on `if (!verify(...))` or `memcmp(sig1, sig2)` lets a faulted `top_layer` step count (`steps[c] = 0`) leak raw WOTS secret chain starts directly in the output buffer.
- **Fix:** Document the exact `[7,7,7,7,14]` layer-3 grafting cost in §5.2; forbid sharing any mutable cached `KDF_SALT` prefix CV across the two runs of sign-twice (or MAC/integrity-check it); specify concrete release-gate hardening (redundant non-trivial status tokens, e.g., `0xA5A55A5A`, verified both by `verify(sig1)` and `ct_eq(sig1, sig2)` before copying out of an internal buffer).

#### M3. Unrealistic `1.0 CPI` Cortex-M33 cycle projection and unoptimized flash/RAM footprint
- **Location:** `SIMD_M33_REPORT.md` §4 and `UFORS_PAPER.md` §6.2
- **Issue:** Scaling `~2.71M` QEMU retired instructions to `~27 ms @ 100 MHz at assumed 1.0 CPI` materially underestimates real Cortex-M33 hardware latency:
  1. `b3_compress_asm` and `b3_chain_asm` rely heavily on `LDRD`/`STRD` for spilled `c, d` state words. On Cortex-M33, `LDRD`/`STRD` take **2 cycles** (not 1), and taken branches/load-use hazards add further stalls — even from zero-wait-state SRAM, true CPI for unrolled BLAKE3 with `LDRD`/`STRD` spills is typically **1.15–1.30**.
  2. At 100 MHz, real Cortex-M33 MCUs (STM32L5/U5, nRF5340, LPC55S69) have 3–5 flash wait states; running `~5.5 KiB` of unrolled assembly (`2,908 B` + `2,564 B`) without a ≥8 KiB I-cache typically pushes effective CPI to **1.3–2.0+** (`~35–55 ms` at 100 MHz).
  3. `impl/ufv5.h` pulls in `2,808 B` of `.text` for `b3_compress_ctr_c` solely for `ctr > 0` (`mlen > 1,024 B`), inflating code size by ~25%.
- **Fix:** Qualify the M33 projection with a realistic hardware range (e.g., `1.2–1.6 CPI` → `~33–43 ms` from SRAM/cached flash, higher with uncached flash wait states) until measured on physical silicon (e.g., STM32L5/nRF5340 via DWT `CYCCNT`). Optionally pass `u64 ctr` into `b3_compress_asm` to drop the `2,808 B` C fallback, and note that `ufors5_verify` can stream `sig` sequentially (keeping only `R` and `K_J`, 40 B) to avoid requiring `5,752 B` of caller RAM on tiny MCUs.

#### M4. `blake3-servil-core` kernel API hazards (`chain_advance_32` / `chain_varlen_32`)
- **Location:** `SIMD_M33_REPORT.md` §5
- **Issue:**
  1. `chain_advance_32` takes `steps: u32` alongside `capture: Option<(Range<usize>, &mut [[[u8; 16]; 64]])>`. The hardcoded `64` silently couples the engine to `W = 64`, leaves unspecified whether step `0` (initial state) is written into `[0]` (requiring `steps < 64`) or only steps `1..=steps`, and invites out-of-bounds panics if `steps >= 64` or `range.len() != cap.len()`.
  2. `chain_varlen_32(&self, msgs: &mut [[u8; 32]], steps: &[u8], out: &mut [[u8; 16]])` takes `msgs` as `&mut` even though outputs go to `out`, does not specify slice-length equality checks, and does not document that it is **variable-time in `steps`** (unsafe if ever called with secret step counts).
  3. Neither signature specifies **zeroization** of internal SME2 ZA tiles / NEON registers / stack spill buffers, even though `chain_advance_32` processes raw WOTS secret chain starts.
- **Fix:** Parameterize capture by `const W: usize` (or flat `&mut [[u8; 16]]` of length `cap_len * (steps + 1)`), document exact step-0 vs step-`s` indexing and `u32` word-3 wrapping, take `msgs: &[[u8; 32]]` immutably in `chain_varlen_32` (with `assert_eq!` on slice lengths and a `# Security` doc warning that `steps` must be public), and mandate zeroization of internal scratch buffers on return.

---

### Minor Findings

#### m1. Non-constant-time root comparison in `draft5.rs` contradicts spec §3.3
- **Location:** `impl/rs/src/draft5.rs`, `verify` (`val == root`) vs `UFORS_PAPER.md` §3.3
- **Issue:** Spec §3.3 requires *"accepting iff the recovered top root equals `vk[16..32]` in constant time."* `impl/ufv5.h` implements constant-time XOR-OR, whereas `draft5.rs` uses `val == root` (which LLVM may lower to an early-exit compare).
- **Fix:** Replace `val == root` with a constant-time XOR-OR fold (`subtle::ConstantTimeEq` or manual `fold(0u8, |a, (x, y)| a | (x ^ y)) == 0`).

#### m2. Missing `tile` validation in `keygen`
- **Location:** `impl/rs/src/draft5.rs`, `keygen` (`let ntiles = leaves_n / tile;`)
- **Issue:** If `tile == 0` it panics; if `leaves_n % tile != 0`, trailing leaves of the top tree silently remain all-zeros, producing an invalid `vk.root`.
- **Fix:** Add `assert!(tile > 0 && leaves_n.is_multiple_of(tile));`.

#### m3. `main5.c` does not explicitly unit-test `B3_CHAIN(..., 0)`
- **Location:** `impl/m33/main5.c`, `main` (`B3_CHAIN(key, c8, 63);`)
- **Issue:** `ufors5_verify` invokes `B3_CHAIN(pk_key, c8, v[c])` where `v[c]` can be `0`. While the 4 test vectors almost certainly hit `v[c] == 0` statistically, `main5.c` only unit-tests `steps = 63` directly. A regression in `b3_chain_asm` missing an early `cbz r2, done` would be caught immediately by an explicit `steps = 0` check.
- **Fix:** Add a `B3_CHAIN(key, c8, 0)` assertion in `main5.c` verifying `c8[3..8]` is unchanged.

#### m4. `ufv5.h` `UF_COUNT` uses `u32` and `ufors5_verify` can shrink single-chunk stack below 1 KiB
- **Location:** `impl/ufv5.h`, `uf_ncompress` and `ufors5_verify`
- **Issue:** `u32 uf_ncompress` wraps on 64-bit hosts for messages >128 GiB (minor, instrumentation only). Also, `ufors5_verify` declares separate `k1[8]`, `mu1[8]`, `k2[8]`, `mu2[8]`, `ksub[8]` arrays (160 B) whose lifetimes barely overlap; reusing two 32-byte temporaries trims MCU stack further.
- **Fix:** Use `u64` for `uf_ncompress` (or keep `u32` on 32-bit) and coalesce `k1`/`k2`/`ksub` into one `u32 ktmp[8]`.

#### m5. Clarify public vs. secret indexing in `UFORS_PAPER.md` §5.5
- **Location:** `UFORS_PAPER.md` §5.5
- **Issue:** §5.5 states *"a production constant-time signer must extract `capbuf[c][63 - digits[c]]` via constant-time masking."* Note that for any released signature, `J`, `idx[0..15]`, and `digits[0..24]` are **publicly derivable** from `(vk, M, sig)`; constant-time extraction is still valuable defense-in-depth (protecting aborted/withheld signatures and simplifying automated CT verification), so §5.5 should distinguish between **truly secret material** (`sk_seed`, `K_salt`, unopened FORS leaves, unused WOTS leaves, pre-signature WOTS chain states `0..62-v[c]`) and **public-upon-release indices** (`J`, `idx`, `digits`).
- **Fix:** Add one sentence in §5.5 making this distinction explicit.

#### m6. Verify `b3_compress_asm` input/output pointer aliasing (`out == cv`)
- **Location:** `impl/ufv5.h`, `uf_chunk_cv` (`B3_COMPRESS(cv, cv, m, 64, fl)`)
- **Issue:** `uf_chunk_cv` aliases `out == cv`. `b3_compress_c` is safe by construction; `b3_compress_asm` (not included in this audit bundle) must document and maintain `out == cv` aliasing safety.
- **Fix:** Add an explicit aliasing contract comment above `b3_compress_asm` in `ufv5.h` and `b3_m33.S`.

---

## Side-Channel & Secret-Handling Summary (`impl/rs/src/draft5.rs`)

Acceptable in a **measurement prototype** (explicitly disclaimed in `draft5.rs`), **MUST be fixed for production Signet**:

1. **Massive lingering heap secrets in `Signer`:** `Signer` is reused across calls and retains unzeroized:
   - `ForsBuf.secrets` (**960 KiB** of raw FORS secrets for `J`) and `ForsBuf.l32` (**1.92 MiB** containing all 61,440 FORS leaf secrets in bytes `16..32`).
   - `LayerBuf.capbuf` (**24 KiB × 4 layers = 96 KiB** containing *every* chain preimage `0 .. 62 - v[c]` of the active WOTS keys on layers 0..3).
   - `LayerBuf.s.o32` / `LayerBuf.s.c32` (raw WOTS secret chain starts for all 128 keys per lower subtree).
2. **Unzeroized stack secrets:** `k_salt` and `r_full` in `preamble`; `so` (48×16 B raw top-layer WOTS secrets) and `init` in `top_layer`; `sk_seed` in `Keys` (and any copy held inside `TreeHasher`); `sig` on `assert!` panic if verify-after-sign fails.
3. **Timing / cache:** All secret-dependent computation (`KDF_SALT`, `H_SALT`, `PRF_PAIR`, `PRF_KEY`, lower-layer `wots_pks` which always runs all 63 steps) is ARX-only and data-independent. `chains_varlen` (sorting + variable-length loops), `capbuf[c][63 - digits[c]]`, and `ForsBuf::build` leaf selection depend only on `J`, `idx`, and `digits` — which are **public once the signature is released** (only sensitive if a signature is aborted/withheld).

---

## Production Hardening Checklist for Signet

- [ ] **Zeroization (`ZeroizeOnDrop`):** Wrap `sk_seed`, `K_salt`, any cached `KDF_SALT` prefix CV, `ForsBuf` (`secrets`, `l32`), `LayerBuf` (`capbuf`, `Scratch`), `top_layer` (`so`, `init`), `TreeHasher` keyed state, and aborted `sig` buffers in `zeroize`; wipe `Signer` scratch at the end of every `sign()` call (including error paths).
- [ ] **No panics in signing/verification:** Replace `assert!(verify(...))` in `Signer::sign` with `Result<[u8; SIG_LEN], SignError>`, zeroizing the output buffer before returning `Err`.
- [ ] **Constant-time extraction & comparison:** Mask-select `capbuf[c][63 - digits[c]]` (defense-in-depth for aborted signatures / CT tooling) and use constant-time equality in `verify` (`val` vs `root`).
- [ ] **Replayable immutable message API:** Enforce `&[u8]` (or a verified-immutable/hashed-once-? no, 3-pass immutable slice) so `M` cannot mutate between `H_SALT`, `H_MSG1`, `H_MSG2`, and `Verify-After-Sign`.
- [ ] **Fault-hardened signing mode:** Provide an opt-in `sign_hardened` implementing independent sign-twice (recomputing `R` from scratch without sharing mutable `KDF_SALT` CV state) + `verify(sig1)` + constant-time `sig1 == sig2` with redundant non-trivial status tokens before releasing `sig`.
- [ ] **Kernel upgrade safety (`blake3-servil-core`):** Implement `chain_advance_32` and `chain_varlen_32` with `const W` / checked slice bounds, zeroized internal scratch/spill buffers, immutable `msgs` in `chain_varlen_32`, and explicit `# Security` docs warning that `chain_varlen_32` is variable-time in `steps`.
- [ ] **Standalone C verifier (`ufv5.h`):** Fix `stack[UF_CV_STACK_MAX][8]` (`54` on 64-bit, `22` on 32-bit), add explicit `B3_CHAIN(..., 0)` test in `main5.c`, and benchmark on physical Cortex-M33 silicon (`DWT->CYCCNT`) to replace the `1.0 CPI` QEMU estimate.
