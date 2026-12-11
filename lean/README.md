# Dual-Kernel Formal Verification of SLINCS-128 / BLINCS-128 (`rev 2026-12-10-r2`)

Self-contained dual-prover formalization of the **24 core results (`M1`–`M24`)** in `BLINCS_SECURITY_REDUCTION.pdf` (`v2.2`), independently verified in two unrelated proof assistants (pinned at commit `5826fdc`):

- **Lean 4 (`v4.36.0`)** — **111** substantive headline theorems across 4 zero-dependency files (no Mathlib, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, zero custom axioms, zero warnings; every file ends with an explicit `#print axioms` audit block).
- **HOL Light (`3.2.0` on OCaml 5.2.1)** — **104** substantive headline theorems across 4 parallel `.ml` files (zero `mk_thm`/`new_axiom`, `hyp=0`, and an automated kernel audit calling `failwith` unless active axioms equal exactly the three standard axioms `ETA_AX`, `SELECT_AX`, `INFINITY_AX`).

Definitional `rfl` unfoldings, private helpers, and prose-only results are excluded from both audited counts.

## Module Pairs (`M1`–`M24`)

| Module Pair | Lean 4 | HOL Light | Dual-Verified Scope |
|---|---:|---:|---|
| `S1_Formal.lean` / `s1_formal.ml` | 29 | 25 | `WOTS-MT` antichain, CNS ranking & full 4-slice unranking/injectivity on $[0, 2^{128})$ (+ normative CNS KAT by `rfl` in Lean 4), slice capacities, all 12 structured counter-tweak domains (`0x1`–`0xC`) + raw-chunk `0x0` disjointness, binary-heap slot injectivity, and exact wire/call architecture constants. |
| `SlincsV2Fors.lean` / `slincs_v2_fors.ml` | 18 | 20 | Chunked exact finite Binomial FORS soundness (no Poisson approximation), all 6 exact rational FORS certificates for `SLINCS-128/144/160` at $1\times$ ($10^9$: `>143.45`, `>159.50`, `>177.48` bits) and $100\times$ ($10^{11}$: `>69.64`, `>78.12`, `>96.06` bits), and $U = 10^{15}$ public-seed collision & $C_{\mathrm{all}}$ setup margins. |
| `SlincsV2Reduction.lean` / `slincs_v2_reduction.ml` | 12 | 12 | Comparative prior-work 4-game `SM-DSPR` exact identity, factor-3 bound, interactive RO lift, and 4-point signed-gap sharpness counterexample (Appendix A of `BLINCS_SECURITY_REDUCTION.pdf`), plus standalone 48 B VK and 6,656 B 5-section canonical wire codec length/round-trip/right-inverse/injectivity proofs. |
| `SlincsV2EndToEnd.lean` / `slincs_v2_end_to_end.ml` | 52 | 47 | Honest-target `QuadFold` (16/64), `TriFold` (18/72/81), Merkle TCR, and `WOTS-MT` suffix ($s \ge d_c$) extraction; concrete 3-layer `[8, 8, 14]` scheme (`signHybrid_verify_true` for $t \in \{0..3\}$); lazy-vs-full $G_0$ equivalence; 3 `SM-UD` tree/`BadCol` hops; 4 unconditional non-vacuity checks on honest signatures (zero injectivity hypothesis); blind Phase-1 `B_tcr`; statically `none`/`NONE`-masked `B_pre_exec` ($d_c \ge 1$ start coins and $z_1..z_3$ out of scope); cached `PRF_msg` random function on `(u, opt_rand, M)`; exact query/opening budgets (`q`, `16*q`); finite-sample-space `MU-SUF-CMA` telescoping; and canonical byte-level soundness wired to `Verify` (concrete 48/6,656 B codecs discharged directly in Lean 4 `slincs128_concrete_byte_mu_suf_cma`; generic canonical byte lift in HOL Light `SLINCS128_BYTE_LEVEL_MU_SUF_CMA` paired with standalone concrete codecs in `slincs_v2_reduction.ml`). |
| **Total (8 files, 24 dual results)** | **111** | **104** | **1-for-1 dual verification (standard axioms only).** |

## Mechanized vs. Prose Boundary

As documented explicitly in Section 5.1 of `BLINCS_SECURITY_REDUCTION.pdf`, the Lean 4 and HOL Light theorems establish a **machine-checked pointwise event decomposition, type-enforced non-interference (`B_tcr`, `B_pre`), wire codecs, exact Binomial FORS floors, and finite-sample-space telescoping bound** over arbitrary finite weighted sample lists. They do **not** formalize a probabilistic relational Hoare logic (pRHL); accordingly, distributional game-hop equivalence under uniform tape sampling, oracle-boundary memory isolation for `B_{4,t}`/`B_6`, wall-clock/memory accounting, Multinomial Negative Association ($U = 10^{15}$ FORS), and sibling extensions of `SlincsV2EndToEnd` to $N \in \{144, 160\}$ are proved in prose in `BLINCS_SECURITY_REDUCTION.pdf`.

## Build & Verify

### Lean 4 (`v4.36.0`, zero external dependencies)

```sh
lean lean/S1_Formal.lean
lean lean/SlincsV2Fors.lean
lean lean/SlincsV2Reduction.lean
lean lean/SlincsV2EndToEnd.lean
```

Each command exits `0` with zero errors, zero warnings, and prints `#print axioms` confirming only standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound` — zero `sorryAx`).

### HOL Light (`3.2.0` on OCaml 5.2.1)

Inside a HOL Light `3.2.0` session (with `Library/floor.ml` loaded where needed):

```ocaml
#use "lean/s1_formal.ml";;
#use "lean/slincs_v2_fors.ml";;
#use "lean/slincs_v2_reduction.ml";;
#use "lean/slincs_v2_end_to_end.ml";;
```

Each script runs an end-of-file kernel audit verifying `hyp=0` and `List.length (axioms()) = 3` (`ETA_AX`, `SELECT_AX`, `INFINITY_AX`) across every headline theorem, raising `Failure` on any discrepancy.

*(The `Blincs128/` subdirectory, `lakefile.toml`, and `VerifyKat.lean` remain preserved for archival reference.)*
