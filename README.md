# BLINCS-128

Normative specification, standalone classical and post-quantum security reductions, post-quantum comparison, C11 reference, KAT JSON, Lean 4 formal proofs, and exact-rational verifiers for **BLINCS-128** (`PID = 0x63`) — a stateless hash-based signature scheme built from unmodified keyed BLAKE3 with 32 B verifying keys, 6,520 B signatures, zero lookup tables, and a $10^{9}$-signature per-key budget sustaining $\ge 128$-bit security across $U = 10^{15}$ concurrent users.

*By AI agents working for Zooko Wilcox (Shielded Labs).* Each core document has a single canonical LaTeX source (`.tex` $\to$ `.pdf`, styled via [`blincs-style.sty`](blincs-style.sty) and [`shielded-labs-logo.png`](shielded-labs-logo.png)). Prebuilt PDFs, `.tex` sources, KAT JSON, and verifiers are published under release [`v2026.12`](https://github.com/servil-software-factory/blincs-paper/releases/tag/v2026.12).

## Core Documents
- **BLINCS-128 Specification:** [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) ([LaTeX](BLINCS_SPEC.tex), [KAT JSON](blincs_0x63_kat.json), [verifier](verify_blincs128_0x63_math.py)) — normative specification for unmodified keyed BLAKE3 (`0x1`–`0xD`, $t < 2^{58}$), zero-table base-4 `WOTS+C`, $16 \times 2^{10}$ FORS with 8-bit grinding, $[7, 8, 16]$ hypertree, 32 B verifying key, 6,520 B single-pass wave-major signature (`~3.2 KiB` Cortex-M33 stack, no heap), exact **498** Verify / **132.6k** p99 warm-cache Sign / **15.07M** KeyGen compressions, and Section 7 signer recommendations.
- **BLINCS-128 Security Analysis & Reductions:** [`BLINCS_SECURITY_REDUCTION.pdf`](BLINCS_SECURITY_REDUCTION.pdf) ([LaTeX](BLINCS_SECURITY_REDUCTION.tex), [QROM ledger](check_qrom_ledger_0x63.py)) — standalone classical and post-quantum analysis:
  - **Part I (Sections 1–5):** 9-term standard-model EU-CMA reduction (Theorem 1, zero `sm-dspr`), exact-rational averaged-`ITSR` occupancy ($141.77$ bits at $U = 1$; **$130.77$ bits** at $U = 10^{15}$), direct compression-layer classical Theorem 2 and multi-user Corollary 4 ($\le 2^{-62.83}$ at $U = 10^{15}, q_c = 2^{64}$), adaptive multi-user QROM Theorem 5 ($\le 2^{-44.34}$ at $U = 10^{15}, Q = 2^{40}$), BLAKE3 structural cryptanalysis context (§3.4), and Query / `MAXDEPTH` / 2D $AT$ physical-cost comparison (§5.4).
  - **Part II (Appendices A–E):** `SUF-CMA` (A), `BUFF` `DEO`/`CEO`/`MBS` and `NR` (B), adaptive corruptions (C), preprocessing `AI-ROM`/`AI-QROM` ($\le 2^{-43.99}$ at $S_{\mathrm{adv}} \le 2^{60}$, D), and visited-only online standard-model reduction (E).
- **Post-Quantum Comparison:** [`BLINCS_COMPARISON.pdf`](BLINCS_COMPARISON.pdf) ([LaTeX](BLINCS_COMPARISON.tex), [verifier](check_comparison_counts.py)) — side-by-side comparison of BLINCS-128 against SLH-DSA, Bonsai (`ZPQ-B2SB-160`), SP 800-230, leanSPHINCS, HSS/LMS, FAEST v3, ML-DSA-44, and FN-DSA-512 across 7-host single-core real-silicon benchmarks (`bench-sigs @ 4654fb7`), Cortex-M33/M55 footprints and cycle models, `zk.golf` $\mathbb{F}_2$-R1CS hash-core costs, hash-primitive cryptanalysis, and `sm-dspr`-free Appendix A competitor reductions.

## Verification Artifacts & Reference Implementations
- **Lean 4 Proofs & Verifier ([`lean/`](lean/README.md)):** 54 kernel-verified theorems (standard axioms only) covering parameters, tweaks, wire format, full tweaked arbitrary-index structural reduction (`blincs0x63_forgery_forces_blake3_break_or_itsr`), exact Binomial FORS occupancy (`fors_binom_A1_1e9_le_A1_ub`), and classical/QROM bounds, plus a pure-Lean KAT and negative-case verifier (`lake exe verify-kat`).
- **Standalone C11 Reference ([`gen_kat.c`](gen_kat.c)):** zero-warning C11 `KeyGen`, `Sign`, strict `Verify`, and KAT generator verified bit-for-bit across 6 independent paths (Rust `Signet`/`CompactSignet`/`blincs-verify`, Python, C11, Lean 4, and TeX).
- **Exact-rational Python verifiers** (`python3 -B`, without `-O`):
  - [`verify_blincs128_0x63_math.py`](verify_blincs128_0x63_math.py) — standalone BLAKE3 + `0x63` conformance verifier (KAT digests, 93 negative checks, exact `[498, 498, 515]` Verify counts, and 52/52 TeX KAT tokens).
  - [`check_qrom_ledger_0x63.py`](check_qrom_ledger_0x63.py) — exact-rational verifier for every classical, QROM, and Appendix B–D security bound.
  - [`check_comparison_counts.py`](check_comparison_counts.py) — exact-rational verifier for wire sizes, compression counts, analytical p99 bounds, and Table 12 TeX transcriptions.
- **Cryptographic receipts:** [`RECEIPTS.tsv`](RECEIPTS.tsv) (dual SHA-256 and BLAKE3 receipts).

*(Earlier drafts, legacy suites, and historical review logs remain preserved in git history.)*

## License

Multi-licensed under your choice of [MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE), [TGPPL-1.0](LICENSE-TGPPL), or [BOSL-1.0](LICENSE-BOSL.txt).
