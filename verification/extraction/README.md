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
| [Stack](Stack.raw) and [types](StackTypes.raw) | [RustStack](RustStack.lean) and [types](RustStackTypes.lean) | Reuse identical engine definitions, lift the verifier node length into a success result and keep the [mutable node iterator](IterNodes.lean) write-back. The closure types use the existing Aeneas models. |
| [Range](Range.raw) and [types](RangeTypes.raw) | [RustRange](RustRange.lean) | Reuse identical types, engine constructor and counters. The [range interface](RangeView.lean) provides the mutable slice views and consecutive hash outputs. |
| [CoreRange](CoreRange.raw) and [types](CoreRangeTypes.raw) | [RustCoreRange](RustCoreRange.lean) and [types](RustCoreRangeTypes.lean) | Keep the narrower dispatch type and separate compact methods with distinct Lean names. Share the identical records, counters and empty-input wrapper. |
| [Keys](Keys.raw) and [types](KeysTypes.raw) | [RustKeys](RustKeys.lean) and [types](RustKeysTypes.lean) | Import the two identical signer PRF counter definitions. Wrap the pure key length in a successful result. Use [KeyView](KeyView.lean) for initialization, keyed construction, dispatch and shared slice conversion. |
| [Exports](Exports.raw) | [RustExports](RustExports.lean) | Qualify verifier constants and import the same coordinate calculation used in the selector proof. |
| [Tree](Tree.raw) and [types](TreeTypes.raw) | [RustTree](RustTree.lean) and [types](RustTreeTypes.lean) | Keep the reader’s updated slice and use an inclusive iterator step in [TreeView](TreeView.lean). Import identical counter and ordering definitions from the earlier extractions. |
| [Quad](Quad.raw) | [RustQuad](RustQuad.lean) | Import identical counter and truncation definitions. Model flattening, chunking and batch hashing in [TreeView](TreeView.lean). |
| [Pair](Pair.raw) | [RustPair](RustPair.lean) | The three Rust bodies are unchanged. Import a [functional interface](HashView.lean) for the external byte wrapper and its equality call. [The bridge](HaxCompare.lean) matches that interface to the [isolated compiled helper](../generated/BlincsEqObject.lean) on all three targets. |
| [Shape](Shape.raw) | [RustShape](RustShape.lean) | Add a [32-bit trailing-zero count](Trailing.lean) using Lean’s fixed-width operation. Adapt the byte loop’s two mutable enumeration calls with [IterBytes](IterBytes.lean). The translated arithmetic, checks and ordering of all 143 mask updates are unchanged. |
| [Selector](Selector.raw) | [RustSelector](RustSelector.lean) | Replace empty generated imports and two iterator calls. The bundled iterator trait drops a mutable element’s backward function. [IterMut](IterMut.lean) retains CoreModels' existing mutable-slice step and composes that function with an enumeration counter. The body of `ht_coords` is unchanged. |
| [Verifier](Verifier.raw) | [RustVerifier](RustVerifier.lean) | Remove unused generated imports. Fully qualify the target of Rust’s `super::H_L2` re-export to avoid a self-reference. Disable a naming lint for that one Rust identifier. All eight counter bodies are unchanged. |
| [Signer](Signer.raw) | [RustSigner](RustSigner.lean) | Import the verifier's generated constants and wrap its pure height value in a successful result at the cross-crate read. All four counter bodies are unchanged. |

[The stack step](HaxStackStep.lean) proves the two checked writes in sibling order, low-bit test, index shift, parent-height addition and root case. [The loop](HaxStackRule.lean) and [push method](HaxStackPush.lean) preserve the exact sequence of calls to an arbitrary writer in the Aeneas computation. Each push takes a writer by value. Its final local state is discarded. State captured outside a writer and the persistence of cache storage need independent review. The [driver](HaxStackDrive.lean) supplies a writer state per insertion, an explicit parent counter closure and reference leaves. For a responsive writer, it produces the expected stack.

[The frame invariant](HaxStackPrefix.lean) relates that driver to the tree in the paper. [Completion order](HaxStackOrder.lean) and [uniqueness](HaxStackOnce.lean) enforce exactly one write per completed coordinate. [The addresses](HaxStackAddress.lean) match the relevant Rust counters on all used inputs, including shifted leaf offsets in subtrees. [Sibling selection](HaxStackAuth.lean) and [cache layout](HaxStackTop.lean) operate on the resulting event list. The value proofs use successful writers, heights 1 to 16 and the modeled keyed hash call. Production heights are at most 14.

The default desktop build of [the paired generator](RustRange.lean) chooses bulk dispatch at 16 pairs. The [compact build](RustCoreRange.lean) uses only the current core. The top-level hax Cargo option did not reach Charon in the pinned Lean backend. For the compact extraction only, the driver changes the isolated archive’s default feature list from `["std"]` to `[]`. The Rust sources stay byte-identical. Inspect both translations and match feature choices to production builds before relying on them.

The [write-back proof](HaxRangeShape.lean) verifies the lengths needed by the two mutable views. A Rust borrow cannot resize the underlying allocation. [The fill proof](HaxRangeFill.lean) uses an explicit interface for the external hash call with successive counters. [Half selection](HaxRangeLanes.lean) and the [FORS](HaxRangeFors.lean) and [WOTS](HaxRangeWots.lean) address proofs give the reference node at every offset, including across tree or leaf boundaries. [Batch theorems](HaxRangeUse.lean) specialize these results to host and compact call shapes. They assume the caller provides the stated ranges and sizes. The external hash implementation, scratch lifetimes, CPU dispatch and callers remain separate obligations.

The [key engine](HaxKeyEngine.lean) proves the modeled hash output for both dispatch choices, the salt-key output, all 32-bit coordinate inputs and the signer equality wrapper. The [split proof](HaxKeySplit.lean) ties the two checked 32-byte copies and the secret PRF to the paper. The [identifier proof](HaxIdBytes.lean) covers construction, both mutable writes, both borrowed reads and decoding. [Composition](HaxKeyInputs.lean) uses the reference top root and successful draws in the entropy model. The dispatch and initialization assumptions are recorded in [K09](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K09).

The [selector proof](HaxSelector.lean) covers every 32-byte array including all checked conversions, reads and the 16-element write-back. [The combined proof](HaxMessage.lean) ties it and [the coordinate proof](HaxCoordinates.lean) to the paper via the Lean message digest. It includes successful termination. The Rust hash call is outside this theorem.

[Each counter](HaxCounters.lean) has a translation equality for every machine input, including values outside the protocol domains. A second theorem on the protocol domains shows agreement with the paper and the result of the verified stack compiler. The generator [builds the statements](../tools/hax_counters.py) from the Rust signatures and the protocol widths. [Heap addressing](HaxHeap.lean) covers valid layer-two nodes, decoding and bounds.

## WOTS mask computation

[The theorem](HaxMasks.lean) starts from a Rust 16-byte array. [Block loading](HaxBlock.lean) accounts for all sixteen bounds checks, two little-endian words and the corresponding natural number. [The rank proof](HaxRanks.lean) checks the four bit slices and the fallible conversions. [The multiplicative loop proof](HaxComb.lean) checks the initial binomial coefficients. It covers all `n ≤ 63` and 32-bit `k` with `min(k, n − k) ≤ 23`, using truncated subtraction. The proof includes checked multiplication, division and termination.

[The schedule](HaxSchedule.lean) is definitionally equal to the actual hax function, including the interleaved macro expansion. [The four phase proofs](HaxPhases.lean) track the success and remaining output of each accumulator. [Both translated updates](HaxStep.lean) are connected to the [arithmetic model](../src/BlincsCns.lean), with [exact constants](HaxOdd.lean), [wrapping operations](HaxWrapping.lean) and [the final conversions](HaxScans.lean). The output is four masks of the occupied positions in the reference unrankings, in local bucket coordinates.

The target branch is the macro-unrolled implementation shared by x86-64 and AArch64. The 32-bit ARM-specific loop is outside this result. [The active-list theorem](HaxActive.lean) covers the slice verifier for every digest. [Ordered partitions](../src/BlincsBuckets.lean) are connected to the paper by its inverse merge. [The first loop](HaxFirst.lean) keeps 41 of 64 indices. [The next three loops](HaxSplits.lean) use [the same transition rule](HaxScatter.lean) with different buffer sizes and result layouts. Each write is checked including the spare slot at the end of each buffer, and the [slice iterator](HaxTake.lean) consumes only the initialized prefix. [The final copies](HaxPaste.lean) and [count assertions](HaxPartition.lean) produce the ordered list of channels with digits 4, 3, 2 and 1, preserving original channel order within each group.

[The streaming verifier](HaxDigits.lean) builds 64 digits using a [mutable iterator](HaxMutable.lean), [two in-place updates](HaxRewrite.lean) and a [last loop](HaxLast.lean) over the remaining 15 entries. The [pointwise proof](HaxPaint.lean) identifies each final byte. The theorem `Blincs.Direct.paths_agree` relates these digits to the slice path, with counts and sum. The host table implementation and the batch hashing calls remain separate obligations. See the [central WOTS audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V06).

## Streaming path and FORS root fold

[The single-call theorem](HaxCompress.lean) identifies the first 16 bytes of a keyed block for every input of at most 64 bytes. [The parent calculation](HaxHtStep.lean) combines this result with the translated sibling writes and parent counter. The [path proof](HaxHtPath.lean) accepts any successful [read trace](HaxReads.lean) of the specified length, or a prefix followed by an error. It handles heights through 14, a 14-bit initial leaf, a 22-bit tree coordinate and a two-bit layer. [The sample reader](HaxHtWire.lean) consumes 16 bytes per level, retaining the remaining suffix. A partial final request preserves that tail.

For the FORS fold, [the grouping proof](HaxQuadBlock.lean) accounts for every byte from 16 input roots. [Four lane counters](HaxQuadCounter.lean) and [four short outputs](HaxQuadLanes.lean) feed a [final compression](HaxQuad.lean) equal to the paper’s fold for any 30-bit selector. This theorem starts with the roots. Separate extraction attempts on the pinned verifier stop in `stream_fors` at lines 649–673 (outer loop breaks), `verify_wots_chunk16` at 707–709 (a nested scatter loop), and `verify_wots_slice_with` at 983 (the slice batch schedule).

The callback adapter keeps the result, state and borrowed output buffer. The generic trait available in the pinned dependencies would discard that buffer. The standard library model also needs an inclusive range step, flattening and fixed-width chunking. The keyed hash contract uses the Lean BLAKE3 definition for both scalar and batched inputs. These adapters remain part of the [reader](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V08) and [hash](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/H07) review.

The [driver](../tools/hax_build.py) rebuilds every listed module. It orders compilation by imports and runs a separate official checker process per module. Set `HAX_JOBS=1` for a sequential build on machines with less memory.

## Full crate status

[The diagnostic summary](../evidence/full-crate.txt) records an independent run of `cargo hax into lean` without entry filters, once in the verifier crate and once at the root. Failures include returns and breaks inside loops, lifetime constraints, higher-order functions and dynamic trait types. All partial translations from those runs are excluded. The proofs give no whole-crate refinement, memory-safety, timing, panic-freedom or binary-equivalence guarantee. The release checklist is centralized in the [audit register](../site/audit.txt).
