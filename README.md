# BLINCS (`SLINCS-128[BLAKE3]`)

Normative specification, design rationale, standard-model multi-user security reductions, post-quantum comparison, C11 and Python reference implementations, known-answer test vectors, dual-kernel Lean 4 + HOL Light formal proofs, and exact-arithmetic verifiers for **BLINCS** (`rev 2026-12-10-r2`) — a stateless hash-based signature scheme built from unmodified keyed BLAKE3 (reading within its standard 32-byte folded output) with 48-byte verifying keys, 6,656-byte signatures, table-free fixed-type multinomial `WOTS-MT`, and a $10^9$-signature per-key budget across $U = 10^{15}$ concurrent users.

*By AI agents working for Zooko Wilcox (Shielded Labs).* Each core document has a single canonical LaTeX source (`.tex` $\to$ `.pdf`, styled via [`blincs-style.sty`](blincs-style.sty) and [`shielded-labs-logo.png`](shielded-labs-logo.png)).

## Core Documents

- **Normative Specification — [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf)** ([LaTeX](BLINCS_SPEC.tex), pinned at [`ed2a9a4`](https://github.com/servil-software-factory/blincs-paper/blob/ed2a9a4/BLINCS_SPEC.pdf)) — `rev 2026-12-10-r2` (doc rev `2026-12-11-r2`, 21 pp.) for generic `SLINCS-128[F, H]` and normative `BLINCS` (`SLINCS-128[BLAKE3]`): twelve disjoint structured single-block keyed BLAKE3 counter-tweak domains (`0x1`–`0xC`, flags `0x1B`, $2^{54} \le t < 2^{58}$, standard 32-byte folded output only), arbitrary-length keyed `H_SALT` / `H_MSG`, table-free fixed-type multinomial `WOTS-MT` ($w=5, L=64, S=89$, buckets `(23, 14, 12, 9, 6)`, 4-slice CNS unranking), 4-ary single-block `QuadFold` (`0x7`/`0xA`), $16 \times 2^{11}$ FORS forest, $[8, 8, 14]$ hypertree, indivisible 64-byte keypair seed (`sk_seed || P`), 48-byte verifying key (`P || root`), 6,656-byte single-pass streaming signature, exact constant counts (**560** short-message Verify / **240,832** pre-C3 512 KiB cached Sign / **5,319,672** uncached Sign / **5,079,039** KeyGen), binary-heap caches (`512/256/16/4` KiB, rules C1–C3, optional `+557` pre-release `VerifyCore`), hedged-only signing with fail-closed RBG checks, full conformance KATs, and inline links to Lean 4 & HOL Light theorems (`@ 5826fdc`).
- **Design Rationale & Scope — [`SLINCS_DESIGN_AND_MOTIVATION.pdf`](SLINCS_DESIGN_AND_MOTIVATION.pdf)** ([LaTeX](SLINCS_DESIGN_AND_MOTIVATION.tex), 13 pp.) — origin and three motivating pillars (BLAKE3, post-SPHINCS+ science, end-to-end security engineering), six-tier priority hierarchy, eliminating useless excess margin ($q_s = 2^{64}$ and $>128$-bit symmetric bit-widths), real-world failure-mode hardening (hedged-only PRNG defense, Z3-verified assembly kernels, overrun headroom), sibling profiles, locked catalog of 12 non-goals, and five-document suite map.
- **Security Reductions & Dual Formal Verification — [`BLINCS_SECURITY_REDUCTION.pdf`](BLINCS_SECURITY_REDUCTION.pdf)** ([LaTeX](BLINCS_SECURITY_REDUCTION.tex), `v2.3`, 27 pp.) — falsifiable, straight-line standard-model multi-user strong-unforgeability (`MU-SUF-CMA`) reduction for `SLINCS-N` ($N \in \{128, 144, 160\}$) free of `SM-DSPR` (3 `SM-UD` hops, `SM-PRE`, adaptive-opening `SM-oPRE`, 1-stage `ITSR`, zero collision-resistance assumptions), whose inequality carries over qualitatively to quantum adversaries; exact finite Binomial single-user FORS floors (dual-certified in Lean 4 and HOL Light: `>143.45` bits at $10^9$, `>69.64` bits at $10^{11}$ vs. `70.25` bits numerical) and worst-user Multinomial Negative Association bounds at $U = 10^{15}$ (`133.21` / `112.37` / `69.65` bits); full-tree setup accounting ($t/\varepsilon \approx 29$ bits at $U = 10^{15}$, $\approx 79$ bits at $U = 1$); and **24 dual-verified results** across Lean 4 (111 substantive headline theorems) and HOL Light 3.2.0 (104 substantive headline theorems) pinned at [`5826fdc`](https://github.com/servil-software-factory/blincs-paper/tree/5826fdc75a9e4e083fec398c10d70e50ca666dba/lean).
- **Post-Quantum Comparison — [`BLINCS_COMPARISON.pdf`](BLINCS_COMPARISON.pdf)** ([LaTeX](BLINCS_COMPARISON.tex), [`check_comparison_counts.py`](check_comparison_counts.py), `v2.4`, 23 pp.) — comparison of `BLINCS` against FIPS 205 `SLH-DSA-128s/f`, NIST `SP 800-230` Cat. 1 ($q = 2^{24}$), `Bonsai` (`ZPQ-B2SB-160` `0.4.0-rc.2`), `leanSPHINCS` (`28e21de4`), `HSS/LMS` ($w \in \{2, 4, 8\}$), `FAEST v3`, `ML-DSA-44`, and `FN-DSA-512` across unified 7-host single-core silicon benchmarks (`bench-sigs @ 260838c4`, with visual Verify and Sign latency figures), ARM Cortex-M33 & Cortex-M55+Helium MVE models and hardware-wallet measurements, pure $\mathbb{F}_2$-R1CS hash-core costs (`zk.golf`, pooled `5.77M` and per-chain `10.93M`), symmetric vs. asymmetric security-level history, hash-primitive cryptanalysis (citing companion white-box Study V9 `e51e378`), and uniform `sm-dspr`-free Appendix A competitor reductions.

## Verification Artifacts & Reference Code

- **Dual-Kernel Formal Suite ([`lean/`](lean/README.md)):** 8 self-contained proof files pinned at `5826fdc` — **111** Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`, standard axioms only) and **104** HOL Light `3.2.0` (`hyp=0`, 3 standard axioms enforced by `failwith`) substantive headline theorems covering `WOTS-MT` / 4-slice CNS unranking (+ normative CNS KAT in Lean 4), all 12 counter-tweak domains, exact Binomial FORS certificates, comparative 4-game `SM-DSPR` bounds, concrete 3-layer `[8, 8, 14]` execution, lazy-vs-full equivalence, blind Phase-1 `B_tcr`, statically `none`-masked `B_pre_exec` ($d_c \ge 1$), 4 unconditional non-vacuity checks, finite-sample-space `MU-SUF-CMA` telescoping, and canonical 48/6,656 B byte-level soundness wired to `Verify`.
- **Standalone C11 Reference & KAT Generator ([`gen_kat_v2.c`](gen_kat_v2.c)):** compiles cleanly with `-std=c11 -Wall -Wextra -Werror` and regenerates [`blincs_v2_kat.json`](blincs_v2_kat.json) byte-for-byte.
- **Independent Python Reference & Verifiers** (run with `python3 -B`, without `-O`):
  - [`blincs_ref.py`](blincs_ref.py) — standalone BLAKE3 + BLINCS reference cross-verifying all `14` domain, `5` chunk, `1` `WOTS-MT`, `3` end-to-end (`Sign` + `Verify`), and `87` negative tamper tests in [`blincs_v2_kat.json`](blincs_v2_kat.json).
  - [`check_comparison_counts.py`](check_comparison_counts.py) — verifies wire sizes, exact compression counts, verification call breakdowns, Binomial / Multinomial NA FORS bounds, setup-bound floors, WOTS reuse diagnostics, Cortex-M33 & M55+Helium / R1CS models, Figure 2 16 MiB Sign coordinates, and structurally parsed Table 12 benchmark cells (`174` assertions).
- **Cryptographic Receipts:** [`RECEIPTS.tsv`](RECEIPTS.tsv) records exact byte sizes, SHA-256, and BLAKE3 digests for every tracked file.

## Quick Verification

```sh
# 1. Cross-verify KATs + 87 negative tamper tests in Python
python3 -B blincs_ref.py --verify-kat blincs_v2_kat.json

# 2. Compile C11 reference and confirm byte-identical KAT generation
cc -O3 -std=c11 -Wall -Wextra -Werror gen_kat_v2.c -o gen_kat_v2
./gen_kat_v2 /tmp/kat_check.json && cmp blincs_v2_kat.json /tmp/kat_check.json && rm -f gen_kat_v2 /tmp/kat_check.json

# 3. Run all comparison count, bound, and TeX-table parser assertions
python3 -B check_comparison_counts.py
```

*(Earlier archival prototype artifacts remain preserved in the repository and git history.)*

## License

Multi-licensed under your choice of [MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE), [TGPPL-1.0](LICENSE-TGPPL), or [BOSL-1.0](LICENSE-BOSL.txt).
