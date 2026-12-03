# Round-6B Adversarial Systems, Implementation & Side-Channel Referee Report

**Target:** `BLINCS-BLAKE3-q40-7-7-7-7-14` (`5,760 B`, tags `0x01..0x0A`, `blake3-servil-core 0.12.0`)  
**Audited artifacts:** `BLINCS_PAPER.md`, `SIMD_M33_REPORT.md`, `impl/rs/src/draft5.rs`, `impl/ufv5.h`

---

## Verdict: **Minor Revision**

There are **no fatal cryptographic or spec-to-code bugs** in the `5,760 B` specification, the `blake3-servil-core 0.12.0` Rust port, or the portable C verifier `ufv5.h`. Every byte offset, tag (`0x01..0x0A`), 32 B salt `R`, 60 B `H_SUBSET`, binary fold (`WOTS_OTK_NODE`, `H_COMMIT_NODE`), Winternitz base-64 checksum, compression count formula, and `UF_CV_STACK_MAX` bound checks out cleanly.

However, the submission has **two High-severity issues** (out-of-sync Cortex-M33 QEMU measurements from a superseded `5,752 B` spec, and an understated grafting-tree fault-injection analysis) and **four Medium-severity issues** (stale `ufv5.h` header comment, broken `\tg{}` LaTeX macro, SIMD-vs-scalar comparison framing against `SLH-DSA-B`, and an uncited "Signet" RNG reference) that must be fixed before camera-ready.

## Fatal / Blocking Issues
None.

---

## Numbered Findings

### High Severity

#### [H1] Cortex-M33 QEMU measurements are from the superseded `5,752 B` (13-call) spec, with internal inconsistencies
- **Locations:** `BLINCS_PAPER.md` §6.2; `SIMD_M33_REPORT.md` §§3–4.
- **Issue:** While the authors honestly disclose that the M33 numbers come from the pre-merge `5,752 B` (`KDF_SUB` + 24 B `R`) build, shipping a paper whose MCU evaluation uses a *different* specification and *different* test vectors (`3,395 / 3,521 / 4,040 / 4,217` comps) than the final `5,760 B` vectors (`3,772 / 4,087 / 4,102 / 3,964` comps) is an avoidable artifact-sync failure. It also left stale numbers in `SIMD_M33_REPORT.md` §4:
  - `verify_noinline(TV_VK, TV_MSG, mlen, TV_SIG, 5752)` and `sig (5,752 B)` and `40 B header (R, K_J)` (final spec is `5,760 B` and `48 B` header).
  - `Scaled to mean 3,898 c` in `SIMD_M33_REPORT.md` §4 vs `3,897 c` in `BLINCS_PAPER.md` §6.2 (final mean is `3,896.5`).
  - Table reports `.text = 11,444 B`, while the footnote directly below cites `11,560 B .text`.
- **Fix:** Re-run `impl/m33/build_run5.sh` on the final `5,760 B` `ufv5.h` and `tv_d5_m{0,64,1024,4096}.bin` vectors, replace the pre-merge M33 tables in both documents, and reconcile the `.text` size (`11,444 B` vs `11,560 B`).

#### [H2] Incomplete grafting-tree fault-injection analysis and missing `opt_rand` constraint on double signing
- **Locations:** `BLINCS_PAPER.md` §5.1 (row "Transient hardware fault during signing").
- **Issue:**
  1. §5.1 frames the Castelnovi–Martinelli–Prest grafting attack as an exception specific to **layer 3 → layer 4** ("a fault corrupting the layer-3 root before it is signed by a layer-4 Winternitz key..."). In reality, **every** lower layer $\ell \in \{0, 1, 2, 3\}$ and the **FORS forest / `H_COMMIT_NODE`** have the exact same silent-valid-signature grafting surface! Any transient fault in any inactive WOTS key or Merkle node of layer $\ell \in \{0, 1, 2, 3\}$ (or in FORS) produces a corrupted root that is signed by layer $\ell + 1$'s WOTS key *together with matching corrupted Merkle siblings in `sig`*, so **`Verify-After-Sign` passes 100% of the time** while leaking a second WOTS signature on the same layer-$(\ell+1)$ key (compromising $2^{7(\ell+1)}$ leaves; e.g., $2^{28}$ for layer 3, $2^{21}$ for layer 2, $2^{14}$ for layer 1, $2^7$ for layer 0). Because FORS + layers 0–3 account for **~98% of signing compressions** (`946,172 / 952,441`), a random transient fault during signing is *overwhelmingly* likely to produce a valid grafting signature rather than a `Verify`-caught failure. Layer 3 is simply the *highest-leverage* target (`20.8%` of signing time, $2^{28}$ leaves).
  2. §5.1 recommends "independent double signing (compute twice and compare byte-for-byte before a glitch-hardened release gate)" without noting that because BLINCS is **hedged**, both redundant executions **must share the same `opt_rand`** (sampled once up front and passed into both independent runs, including `KDF_SALT`/`H_SALT`). Otherwise two independent calls will draw different `opt_rand`, produce different `R` and `J`, and never compare equal.
- **Fix:** State clearly that grafting faults bypass `Verify-After-Sign` across FORS and *all four* lower layers `0..3` (~98% of signing work), with layer 3 having the largest blast radius ($2^{28}$ leaves), and specify that double signing must sample `opt_rand` once and feed it identically into both redundant `Sign` executions.

---

### Medium Severity

#### [M1] Stale top-of-file specification comment in `impl/ufv5.h`
- **Location:** `impl/ufv5.h`, lines 4–10.
- **Issue:** The code in `ufv5.h` implements the final `5,760 B` spec (`UF5_RLEN 32u`, `UF5_SIGLEN 5760u`, 60 B `H_SUBSET` without `KDF_SUB`), but the header doc-comment still says `24-byte hedged salt R`, `(K_sub = KDF_SUB(vk; J, K_J) -> X = H_SUBSET(K_sub; J, mu))`, and `Signature = 5,752 bytes`.
- **Fix:** Update lines 4–10 of `impl/ufv5.h` to match the final `5,760 B`, 32 B `R`, 12-domain (`0x01..0x0A`) specification.

#### [M2] Undefined LaTeX macro `\tg{...}` in `BLINCS_PAPER.md`
- **Location:** `BLINCS_PAPER.md` §2.2 (definition of `\mathsf{hdr}`) and §4.2 (Game $G_2$, Event 6, Event 2d).
- **Issue:** `\tg{0x55}`, `\tg{55}`, `\tg{04}`, `\tg{05}`, `\tg{07}` are not standard LaTeX/MathJax/KaTeX macros and will fail to render in Markdown viewers and LaTeX builds unless explicitly defined.
- **Fix:** Replace `\tg{...}` with `\mathtt{...}` or `\mathsf{0x...}` consistently.

#### [M3] Benchmarking comparison framing against `SLH-DSA-B` and incomplete Table C cell
- **Locations:** `BLINCS_PAPER.md` §§7.2–7.4.
- **Issue:**
  1. Headline claims in §§7.2–7.3 ("17.7× faster signing and 2.6× faster verification than `SLH-DSA-B-128s`") combine four orthogonal factors: 18-lane SME2 vs scalar `blake3`, 256 KiB cache vs uncached, $q_s = 2^{40}$ vs $2^{64}$, and single-compression co-design. Crucially, on **scalar** verification (`host_test5` in §6.2: `174.8 µs` for `4,087` c ≈ `167 µs` at mean `3,897` c), BLINCS is **~1.35× slower** than scalar `SLH-DSA-B-128s` (`123.9 µs` for `2,423` c) because `w = 64` requires `1.6×` more verify compressions than `w = 16`. Omitting scalar BLINCS from Table B obscures this tradeoff.
  2. §7.2 point 4 states that `SLH-DSA-B` calls `blake3::Hasher::new()` "without explicit domain-separation tags or `KEYED_HASH` mode." While true for `KEYED_HASH` and top-level protocol tags (and `prf_msg`/`h_msg`), FIPS 205's `ADRS.type` *does* domain-separate `f`, `h`, `t`, and `prf_sk` from one another.
  3. Table C (`BLINCS_PAPER.md` §7.4) leaves the `BLINCS-SHAKE128-q64 (W64-compact)` work cell as `*(higher lower-tree build)*` instead of an exact integer from `verify_ufors_math.py`.
- **Fix:** Add the scalar C BLINCS verify row (`~167 µs` mean / `174.8 µs` on 64 B vec) to Table B and note explicitly that BLINCS's verification lead over `SLH-DSA-B-128s` comes from SIMD varlen chain batching overcoming the `1.6×` `w=64` compression premium. Qualify the `SLH-DSA-B` domain-separation remark to acknowledge `ADRS.type`. Fill in the exact permutation count in Table C.

#### [M4] Undefined, uncited "Signet" RNG reference
- **Locations:** `BLINCS_PAPER.md` Abstract and §5.1 ("stateful randomness sources such as Signet").
- **Issue:** "Signet" is never defined, explained, or cited anywhere in the paper.
- **Fix:** Either cite and briefly explain Signet (one clause) or replace with a generic description (e.g., "stateful or deterministic-resilience DRBGs").

---

### Low Severity

#### [L1] Missing compile-time endianness guard and `#ifndef memcpy` quirk in `impl/ufv5.h`
- **Locations:** `impl/ufv5.h`, lines 1–35.
- **Issue:** `ufv5.h` relies on little-endian `memcpy` into `u32[]` words (valid on LE, silent wrong answers on BE) with only a comment warning. Also, lines 32–35 wrap both `memcpy` and `memset` inside `#ifndef memcpy`, which is fragile if `<string.h>` is not included on a platform defining `memcpy` as a macro or vice versa.
- **Fix:** Add `#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__` `#error "ufv5.h requires a little-endian target"` `#endif`, and guard `#include <string.h>` with `#ifndef UF_NO_STDLIB`.

#### [L2] Avoidable heap allocation in `draft5.rs::verify`
- **Location:** `impl/rs/src/draft5.rs`, line 536.
- **Issue:** `let roots: Vec<[u8; N]> = o32.iter().map(first16).collect();` allocates 240 bytes on the heap on every verification call.
- **Fix:** Replace with a stack array `let mut roots = [[0u8; N]; K]; for t in 0..K { roots[t] = first16(&o32[t]); }`.

#### [L3] Minor imprecision in Theorem 2 `C_ver` bound
- **Location:** `BLINCS_PAPER.md` §4.2, Theorem 2.
- **Issue:** Theorem 2 writes "Let $C_{\mathrm{ver}} \le 7{,}300 + c(M^*)$ denote the number of 128-bit public compressions performed by the final verifier." The 128-bit public compressions (`0x06`–`0x0A`) are actually bounded by `7,297`, independent of `c(M*)` (since `H_MSG` is a 256-bit call and `7,300` already includes `c(M)=1`, `KDF_MSG`, and `H_SUBSET`). Conservative, so the proof remains valid, just slightly sloppy.
- **Fix:** Tighten to $C_{\mathrm{ver}} \le 7{,}297$.

#### [L4] Stale pre-`0.12.0` API snippet in `SIMD_M33_REPORT.md` §5
- **Location:** `SIMD_M33_REPORT.md`, §5 (bottom Rust code block).
- **Issue:** After documenting the completed port to `blake3-servil-core 0.12.0`'s shipped `hash_chains_32_trunc16` and `hash_chains_varlen_32_trunc16`, §5 still prints the older pre-`0.12.0` proposed `chain_advance_32` / `chain_varlen_32` signatures without labeling them as historical.
- **Fix:** Remove the stale block or label it clearly as the historical Issue #607 pre-`0.12.0` proposal.

#### [L5] Compression-function vs. full-hash round-margin nuance in §1.1
- **Location:** `BLINCS_PAPER.md` §1.1.
- **Issue:** §1.1 cites BLAKE3's 2/7-round *full-hash* collision target. Because BLINCS's 128-bit calls are keyed *single-compression* evaluations (closer to compression-function PRF/preimage/second-preimage than full-hash unkeyed collision), a cryptanalyst will note that reduced-round compression-function distinguishers/preimages on BLAKE2/BLAKE3 reach ~3–4 rounds (still leaving a healthy margin, just narrower than 2/7).
- **Fix:** Add one sentence in the §1.1 caveat acknowledging compression-function vs. full-hash round counts.

---

## What Is Solid

- **Spec-to-code conformance (`5,760 B`, tags `0x01..0x0A`):** Independently verified every byte layout across `BLINCS_PAPER.md`, `draft5.rs`, and `ufv5.h`—including `KDF_SALT` (96 B), `KDF_MSG` (40 B), `H_SUBSET` (60 B, `R` excluded), `FORS_LEAF`/`CHAIN_STEP` (32 B), `WOTS_OTK_NODE`/`NODE`/`H_COMMIT_NODE` (48 B), little-endian 12-bit FORS extraction, base-64 checksum arithmetic (`v_l in [63, 1386]`, exact mean `705.302...`), and `hash_counter_range` / `hash_chains_32_trunc16` / `hash_chains_varlen_32_trunc16` integration.
- **Exact intrinsic math & `SLH-DSA-B` accounting:** All KeyGen (`25,362,431`), Sign (`949,617 + 3·c(M) + ∑_{l=0}^3 v_l`), and Verify (`369 + c(M) + ∑_{l=0}^4 v_l`) compression formulas check out exactly, as do the independent `SLH-DSA-B-128s` (`~293k` KG, `~2.28M` uncached / `~1.99M` cached Sign, `~2,423` Ver) and `128f` (`~4.6k` KG, `~6,669` Ver) BLAKE3 compression counts.
- **Multi-chunk BLAKE3 stack bound in `ufv5.h`:** `UF_CV_STACK_MAX` (`22` on 32-bit, `54` on 64-bit) is mathematically exact (`max popcount(ctr) = 22` for `ctr <= 2^22 - 1` and `54` for `ctr <= 2^54 - 1`), `len > 0` guards `memcpy(m, in, len)` against `(NULL, 0)` UB, and the final root comparison uses a constant-time XOR-OR fold.
- **Explicit honesty about boundaries:** Clear separation of intrinsic vs. platform metrics, explicit QEMU retired-instruction vs. real-silicon CPI caveats, clear disclosure of unaudited/non-constant-time prototype status, and a crisp table of BLAKE3 security properties relied on (and not relied on).
