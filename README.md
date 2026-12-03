# BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56`)

Normative specification, security reductions, post-quantum comparison, machine-checked proofs, and audit history for **BLINCS** (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56` with fixed 32-byte application context `ctx32`, lifetime budget $q_s \le 2^{40}$).

Each core document has a single canonical LaTeX source (`.tex` $\to$ `.pdf`); historical `PID = 0x55` drafts live under [`history/`](history/). Prebuilt PDFs are published under release [`v2026.12`](https://github.com/servil-software-factory/blincs-paper/releases/tag/v2026.12).

## Core Documents
- **Specification (`PID = 0x56`, `ctx32`, Version 1.0):** [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) ([LaTeX](BLINCS_SPEC.tex), [3-way KATs](blincs_0x56_kat.json)) — 12 pp (Sections 1–6 normative specification, exact compression counts, and KATs; Section 7 non-normative signer recommendations: hedged signing, Signet-style persisted-pool fresh-RNG, pre-release self-verify, and optional double signing).
- **Security Analysis & Reductions (`PID = 0x56`, `ctx32`):** [`BLINCS_SECURITY_REDUCTION.pdf`](BLINCS_SECURITY_REDUCTION.pdf) ([LaTeX](BLINCS_SECURITY_REDUCTION.tex)) — 49 pp:
  - **Part I (Sections 1–5):** Core EU-CMA reductions — standard-model Theorem 1 (honest-seed `m-etcr`, honest-seed lazy-key `u-tsr`, `sm-ow`/`sm-ow-open` with no `sm-dspr`), Proposition 1 (standard primitive implications & `u-tsr` boundary), exact-rational occupancy ceiling, direct classical ideal-compression Theorem 2 (`EU-CMA` + `SUF-CMA`), sharpened adaptive multi-user ideal-compression QROM Theorem 5, and Bernstein SHARCS '09 physical $A\cdot T$ cost comparison (§5.4).
  - **Part II (Appendices A–E, segregated):** `SUF-CMA` (A), `BUFF` `DEO`/`CEO`, `MBS`, `NR` (B), adaptive multi-user corruptions `MU-EUF-CMA-Corr` (C), preprocessing `AI-ROM` & `AI-QROM` (D), and visited-only online standard-model reduction (E).
- **Post-Quantum Comparison (`PID = 0x56`):** [`BLINCS_COMPARISON.pdf`](BLINCS_COMPARISON.pdf) ([LaTeX](BLINCS_COMPARISON.tex)) — 7 pp architectural, security-margin, size/work, and 7-host benchmark comparison against SLH-DSA, SLH-DSA-B (including matched $q_s = 2^{40}$ plain `SLH-DSA-B-q40` controls), FAEST, ML-DSA, FN-DSA, XMSS/LMS, and Ed25519.

## Executable Verification & Formalization
- **Zero-dependency exact-rational checkers (run with `python3 -BO`):**
  - [`verify_ufors_math.py`](verify_ufors_math.py) — exact integer-rational FORS occupancy bounds ($-\log_2 B_{1, 2^{-42}} \ge 130.04$), `PID = 0x56` (`ctx32`) compression counts, Winternitz boundary vectors, and cross-check of all 13 serialized domain-KAT inputs and metadata against [`blincs_0x56_kat.json`](blincs_0x56_kat.json).
  - [`check_qrom_ledger.py`](check_qrom_ledger.py) — exact rational upper enclosures and table-regression assertions for Theorem 5, Appendix C Theorem C.1, and Appendix D Theorem D.3.
  - [`check_comparison_counts.py`](check_comparison_counts.py) — exact-rational verifier for BLINCS, SLH-DSA, and HSS/LMS wire sizes, caches, and 64 B operation counts (Tables 1 and 4; Bonsai counts from [4]), Table 5 sponge sketches, FORS occupancy floors, and same-geometry $q_s = 2^{40}$ plain `SLH-DSA-B-q40` controls, plus Table 6 derived benchmark ratio ranges in [`BLINCS_COMPARISON.tex`](BLINCS_COMPARISON.tex).
- **Lean 4 formalizations:** [`formal/Ufors.lean`](formal/Ufors.lean) (Lean 4.36.0 standalone formalization for `PID = 0x56`, 57 kernel-checked axiom reports, zero `sorry`: `CtxMsg` context separation, base-64 Winternitz antichain and exact verifier step-sum formula $V = 1386 - 63\lfloor s/64\rfloor \in [63, 1386]$, standalone `PID = 0x56` layout injectivity and tag disjointness, deterministic `EUF-CMA`/`SUF-CMA` forgery classification, and `MBS` distinct-input collision classification) and [`formal/DporsPure.lean`](formal/DporsPure.lean) / [`formal/verify_dpors_math.py`](formal/verify_dpors_math.py).
- **Cryptographic receipts:** [`RECEIPTS.tsv`](RECEIPTS.tsv) (dual SHA-256 and BLAKE3 receipts).

## Audit History & Archived Drafts
- [`reviews/`](reviews/) — complete chronological trail of 26 independent adversarial cryptographic review reports from DPORS R1 through the four-round dual independent fresh-context audits of `PID = 0x56` (`REVIEW_BLINCS_V56_R4_DELTA_ASTRA_MAX.md` and `REVIEW_BLINCS_V56_R4_STANDALONE_ASTRA_MAX.md`, zero blocking soundness defects in either).
- [`history/`](history/) — archived `PID = 0x55` full paper (`blincs_0x55.{tex,bib,pdf}`, `BLINCS_PAPER_0x55.md`), earlier drafts (`DPORS_PAPER.md`, `UFORS_PAPER.md`, `ufors.{tex,bib,pdf}`), and technical working notes (`QROM_COMPRESSION_WORKING.md`, `SIMD_M33_REPORT.md`, `BLAKE3_SERVIL_FEATURE_REQUEST.md`, editorial notes).
