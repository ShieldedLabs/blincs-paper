# Rust-to-Lean correspondence

[Browse by Rust function](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust) · [Review the translation boundary](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/T04)

Start in the parent `verification` directory. The first two steps replay the proofs independently of a Rust installation. They need network access for the pinned dependencies on first use. The second step has a large Mathlib dependency and used about 8 GB here.

```sh
bash tools/check.sh
bash tools/hax.sh
```

To additionally reproduce the translations on x86-64 Linux with rustup and Cargo, use the following commands. The extractor uses hax 0.5.1, Charon nightly-2026.12.03, the Rust nightly of 2026-11-25 and Aeneas build-cfd79c8. The Lean package manifest pins Aeneas to cfd79c8 and hax-lean to 4ab7afa. Official Lean 4.36.0 checks each source with warnings as errors, restricts the named axiom reports and replays each module with leanchecker against its imports. This check trusts the pinned dependencies and the translation boundary.

```sh
cargo install cargo-hax --version '=0.5.1' --locked
cargo hax tools install
bash tools/extract.sh
```

[The extractor](../tools/extract.sh) works on isolated archives of the pinned Servil Rust tree. It compares each generated Funs file against the reviewed raw bytes. [The adapter](../tools/adapter.py) separately pins each raw digest and applies explicit changes. The proof driver regenerates the edited Lean sources into the build directory and requires exact equality with the committed files. Review the exact versions of the diff, translator and compiler before relying on this result.

| Raw output | Compiled module | Scope and changes |
|---|---|---|
| [Selector](Selector.raw) | [RustSelector](RustSelector.lean) | Replace empty generated imports and two iterator calls. The bundled iterator trait drops a mutable element’s backward function. [IterMut](IterMut.lean) retains CoreModels' existing mutable-slice step and composes that function with an enumeration counter. The body of `ht_coords` is unchanged. |
| [Verifier](Verifier.raw) | [RustVerifier](RustVerifier.lean) | Remove unused generated imports. Fully qualify the target of Rust’s `super::H_L2` re-export to avoid a self-reference. Disable a naming lint for that one Rust identifier. All eight counter bodies are unchanged. |
| [Signer](Signer.raw) | [RustSigner](RustSigner.lean) | Import the verifier's generated constants and wrap its pure height value in a successful result at the cross-crate read. All four counter bodies are unchanged. |

The [selector proof](HaxSelector.lean) covers every 32-byte array including all checked conversions, reads and the 16-element write-back. [The combined proof](HaxMessage.lean) ties it and [the coordinate proof](HaxCoordinates.lean) to the paper via the Lean message digest. It includes successful termination. The Rust hash call is outside this theorem.

[Each counter](HaxCounters.lean) has a translation equality for every machine input, including values outside the protocol domains. A second theorem on the protocol domains shows agreement with the paper and the result of the verified stack compiler. The generator [builds the statements](../tools/hax_counters.py) from the Rust signatures and the protocol widths. [Heap addressing](HaxHeap.lean) covers valid layer-two nodes, decoding and bounds.

## Full crate status

[The diagnostic summary](../evidence/full-crate.txt) records an independent run of `cargo hax into lean` without entry filters, once in the verifier crate and once at the root. Failures include returns and breaks inside loops, lifetime constraints, higher-order functions and dynamic trait types. All partial translations from those runs are excluded. The proofs give no whole-crate refinement, memory-safety, timing, panic-freedom or binary-equivalence guarantee. The release checklist is centralized in the [audit register](../site/audit.txt).
