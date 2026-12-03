# BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56`)

Normative specification, security reductions, formal verification artifacts, and audit history for **BLINCS** (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56` with fixed 32-byte application context `ctx32`, usage budget $q_s \le 2^{40}$).

## Core Documents
- **Specification (`PID = 0x56`, `ctx32`, Version 1.0):** [`BLINCS_SPEC.pdf`](BLINCS_SPEC.pdf) ([Markdown](BLINCS_SPEC.md), [LaTeX](BLINCS_SPEC.tex), [3-way KATs](blincs_0x56_kat.json)) — 12 pp (Sections 1–6 specification & KATs; Section 7 non-normative recommendations), release [`v2026.12`](https://github.com/servil-software-factory/blincs-paper/releases/tag/v2026.12).
- **Security Analysis & Reductions (`PID = 0x56`, `ctx32`):** [`BLINCS_SECURITY_REDUCTION.pdf`](BLINCS_SECURITY_REDUCTION.pdf) ([Markdown](BLINCS_SECURITY_REDUCTION.md), [LaTeX](BLINCS_SECURITY_REDUCTION.tex)) — 49 pp:
  - **Part I (Sections 1–5):** Core EU-CMA reductions — standard-model Theorem 1 (honest-seed `m-etcr`, honest-seed lazy-key `u-tsr`, `sm-ow`/`sm-ow-open` with no `sm-dspr`), Proposition 1 (standard primitive implications & `u-tsr` boundary), exact-rational occupancy ceiling, direct classical ideal-compression Theorem 2 (`EU-CMA` + `SUF-CMA`), sharpened adaptive multi-user ideal-compression QROM Theorem 5, and Bernstein SHARCS '09 physical $A\cdot T$ cost comparison (§5.4).
  - **Part II (Appendices A–E, segregated):** `SUF-CMA` (A), `BUFF` `DEO`/`CEO`, `MBS`, `NR` (B), adaptive multi-user corruptions `MU-EUF-CMA-Corr` (C), preprocessing `AI-ROM` & `AI-QROM` (D), and visited-only online standard-model reduction (E).
- **Post-Quantum Comparison (draft, `PID = 0x55` baseline):** [`BLINCS_COMPARISON.pdf`](BLINCS_COMPARISON.pdf) ([LaTeX](BLINCS_COMPARISON.tex)) — 12 pp comparative draft (still tagged `PID = 0x55` pending update).
- **Earlier Unified Full Paper (`PID = 0x55`):** [`blincs.pdf`](blincs.pdf) ([Markdown](BLINCS_PAPER.md), [LaTeX](blincs.tex), [BibTeX](blincs.bib)).

## Executable Verification & Formalization
- **Exact-rational occupancy & QROM ledger checkers (run with `python3 -BO`):**
  - [`verify_ufors_math.py`](verify_ufors_math.py) — exact integer-rational occupancy bounds ($-\log_2 B_{1, 2^{-42}} \ge 130.04$), parameter checks, and serialization vector checks.
  - [`check_qrom_ledger.py`](check_qrom_ledger.py) — exact rational upper enclosures and table-regression assertions for Theorem 5, Appendix C Theorem C.1, and Appendix D Theorem D.3.
- **Lean 4 formalizations:** [`formal/Ufors.lean`](formal/Ufors.lean) (Lean 4.36.0 machine-checked deterministic forgery classification Lemma 1, zero `sorry`) and [`formal/DporsPure.lean`](formal/DporsPure.lean) / [`formal/verify_dpors_math.py`](formal/verify_dpors_math.py).
- **Cryptographic receipts:** [`RECEIPTS.tsv`](RECEIPTS.tsv) (dual SHA-256 and BLAKE3 receipts).

## Audit History & Earlier Drafts
- [`reviews/`](reviews/) — complete chronological trail of 26 independent adversarial cryptographic review reports from DPORS R1 through the four-round dual independent fresh-context audits of `PID = 0x56` (`REVIEW_BLINCS_V56_R4_DELTA_ASTRA_MAX.md` and `REVIEW_BLINCS_V56_R4_STANDALONE_ASTRA_MAX.md`, zero blocking soundness defects in either).
- [`history/`](history/) — predecessor drafts (`DPORS_PAPER.md`, `UFORS_PAPER.md`, `ufors.{tex,bib,pdf}`) and technical working notes (`QROM_COMPRESSION_WORKING.md`, `SIMD_M33_REPORT.md`, `BLAKE3_SERVIL_FEATURE_REQUEST.md`, editorial notes).
