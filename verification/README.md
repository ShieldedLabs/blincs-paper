# Executable BLINCS-128 v2

This directory extends the Servil proofs for the 2026-12-10-r2 wire format. The Lean sources at the [paper revision](https://github.com/servil-software-factory/blincs-paper/tree/196261e6a4633b43a2255c387f21d16375d6c47f/lean) are fetched separately because this branch starts from an older mirror.

Run from this directory with Git, Bash, Python 3 and elan installed.

```sh
bash tools/fetch.sh
bash tools/check.sh
```

The official Lean 4.36.0 kernel checks all 13 active upstream modules and the new files, including the definitions in [BlincsHash](src/BlincsHash.lean). The driver checks the axiom reports and replays the root with leanchecker. Leap can be used to iterate on proofs. Its output is excluded from the official build.

[Blincs](src/Blincs.lean) defines the executable key, signer and Boolean verifier. The verifier is equivalent to the paper predicate on every input. Honest signatures are accepted for every seed pair, salt input and message shorter than 2^64 bytes. The bounded multi-user theorem is an inequality with primitive-dependent terms. It does not establish a numerical security level. Checking the short and tree hash definitions against BLAKE3, entropy, implementation correspondence, side channels and deployment conditions requires separate evidence. This is a research reference with explicit coins and no constant-time claim. Never supply operational keys.

## Reproduce the functional comparisons

On Linux with a C toolchain and Rust 2024 support, run after the proof check.

```sh
bash tools/native.sh
python3 tools/vectors.py
bash tools/rust.sh
bash tools/compare.sh
```

* The native driver compiles the checked Lean definitions. Three proof-only enumerations would eagerly materialize astronomically large distributions. In generated C only, the build leaves these symbols undefined and links with section garbage collection. A remaining reference from the runner must fail at link time. The kernel replay uses the original sources. The compiler simplifier uses the proved equalities in BlincsFast and BlincsPad to compute the WOTS digits by dynamic programming and read zero padding explicitly.
* The paper and Rust pins must have byte-identical vectors. The compiled Lean code checks all 14 domain and five chunk fixtures plus the full public key, signing and verification fixtures. The Rust gate follows the upstream feature matrix and planted-fault tests.
* The differential driver runs the same compact signer, slice verifier and stream verifier against two backends. The production profile uses locked Servil core 0.20.0. The scalar test profile replaces only the backend with an adapter over official blake3 1.8.9, with assembly and SIMD disabled. This adapter is test infrastructure. Inputs are public synthetic fixtures. Successful comparisons establish agreement only on those fixtures.

## Assembly evidence

The pinned [Servil core](https://github.com/servil-software-factory/BLAKE3/tree/b11ce5e5f98016088c3c23edce871816207e6ec9) supplies C2SP Blake3.lean and its symbolic bridge. The driver checks these with Lean 4.36.0 and regenerates the exact compression graph read by the assembly checker. Run `bash tools/assembly.sh` with Clang, LLVM objdump, LLD and Python z3-solver installed. The x86 harness quantifies over symbolic data for specified shapes. Trust still includes the Python ISA model, solver, assembler, ABI assumptions, dispatch, memory contracts and integration with Rust. It does not prove the binary of a particular BLINCS build.

## Rust source correspondence and generated code

[Rust function index](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust) · [Rebuild the hax translations](extraction/README.md)

Run `bash tools/hax.sh` after the main kernel suite. The separate [translation proofs](extraction/) cover all twelve domain constructors, heap addressing, the complete selector loop, three-layer coordinate conversion, WOTS masks, streaming digits, ordered slice indices, sibling order, 16-, 32- and 48-byte equality, signer seed and salt-key derivation, public identifier reads and writes, keyed compression wrappers, single WOTS public keys, the streaming hypertree path and the FORS root fold. The hash wrapper, path and fold use an explicit model of the external hash interface. The loop uses an explicit mutable enumeration adapter and heap addressing uses the verifier’s exported height constant. A full unfiltered extraction [did not complete](evidence/full-crate.txt). The strong Rust equivalence claim remains open.

[Streaming verifier](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/SignetId.verify_streaming) · [Every input length](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.rust_stream_all) · [Framing audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V14) · [Game audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/M07)

[The streaming result](extraction/HaxTopConcrete.lean) covers any 48-byte identifier, every message shorter than 2^64 bytes and every stream of signature bytes. A short stream gives a reader error. The first full 6,656 bytes give the paper decision and any suffix stays outside that decision. The general [driver proof](extraction/HaxTopRun.lean) permits stateful readers and message producers with the stated contracts, including failure branches. [The public wrapper](extraction/HaxTopWrapper.lean) has the same decision.

[The conditional bound](extraction/HaxTopGame.lean) transfers the reference security theorem to both translated compact KeyGen configurations and the public streaming verifier **with an exact-length check**. It still uses the reference signing oracle. The paper’s primitive terms and budgets are unchanged. This result assumes the translation and library models described below.

[Compact KeyGen](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/CompactSignet.from_seed) · [Cache writer](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/CompactSignet.from_seed_with_cache_writer) · [Restore](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/CompactSignet.from_seed_and_root) · [Constructor audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K13)

[The translated CompactSignet constructors](extraction/HaxWriterKey.lean) derive the paper identifier for every seed, including the full top-tree iteration and WOTS leaves. A successful writer receives [exactly 255 calls](extraction/HaxWriterSlots.lean), each with the correct 16-byte node. [Restoring](extraction/HaxRestore.lean) with the same seed and the emitted root produces the same signer. The proof links the emitted cache to the reference signing algorithm. It assumes the modeled library calls and the [borrowed closure translation](extraction/README.md#compact-key-construction). It does not establish storage durability.

[Signer keys](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/from_keypair_seed) · [Key encoding](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/SignetId.from_parts) · [Key audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K09)

[The input proofs](extraction/HaxKeyInputs.lean) connect two successful model draws to the translated secret-key constructor and salt key for every permitted message. The digest uses the Lean keyed hash. The translated identifier constructor takes the reference tree root and gives the public key bytes. The [inverse direction](extraction/HaxIdBytes.lean) covers every 48-byte array. A [library adapter](extraction/KeyView.lean) assumes successful initialization and represents both dispatch modes by the same keyed operation. The entropy source, dispatch and computation of the tree root in the production signer need separate evidence.

[FORS secrets](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/fors_prf_range) · [WOTS secrets](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/wots_prf_range) · [Range audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K10)

[The paired-secret proofs](extraction/HaxRangeUse.lean) check the desktop and compact range functions, including the desktop bulk threshold. Every requested secret has its expected tree, leaf or chain address and digest half. The [write-back model](extraction/RangeView.lean) uses consecutive empty-input keyed digests, one full digest per pair. The [translation notes](extraction/README.md) explain how the isolated Cargo configuration selects the compact code.

[Message recheck](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.rust_recheck) · [Sink updates](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/Sink.update) · [Callback audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V13)

[The Rust message wrappers](extraction/HaxMsgResult.lean) return the modeled keyed digests and byte count for arbitrary chunk partitions of the same message. The proof covers producer errors and the documented length-overflow panic. [The incremental BLAKE3 contract](extraction/MessageView.lean) is a trust boundary.

[Streaming FORS](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/stream_fors) · [FORS bytes](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.rust_fors_bytes) · [Loop review](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V11)

[The translated FORS verifier](extraction/HaxFors.lean) consumes 192 reads in the order specified by the paper, recovers the paper key and preserves the suffix. All 3,072 incomplete prefix lengths produce a reader error with the reference reader. [The control-flow proof](extraction/Flow.lean) covers the bounded loop expansion used to translate this code. The compiler-to-tree mapping and the Rust semantics of the translation remain human review items.

[Rust WOTS round trip](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.rust_wots_roundtrip) · [Streaming WOTS layer](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/stream_wots_layer) · [Reader audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V10)

[The combined theorem](extraction/HaxLayerAgree.lean) reads the exact buffer produced by the translated no_std signer through the translated streaming verifier. For every digest the returned 16-byte keys agree and any suffix remains unread. Every prefix shorter than 1,024 bytes fails with the reference reader. [The layer theorem](extraction/HaxLayer.lean) also covers arbitrary blocks and stateful readers. [The complete streaming driver](extraction/HaxTopRun.lean) combines these layers with the message processing, FORS records, all three paths and final equality.

[WOTS verification chunk](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/verify_wots_chunk16) · [Checking temporary references](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V09)

[The 16-chain verifier proof](extraction/HaxChunk.lean) covers an arbitrary 256-byte input at any of four positions. Given the correct digits, all endpoints and both levels of the returned hash match the paper. It covers every valid address, every initial scratch value and all active counts including zero. [The extraction tool](tools/llbc.py) checks and shortens seven temporary reference lifetimes in Charon’s output before Aeneas translation. That transformation remains a human review item.

[Compact FORS signing](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/fors_sign_compact) · [Paper agreement](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.fors_sign_paper) · [Streaming readback](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.fors_sign_stream) · [FORS audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K16)

[The FORS signer proof](extraction/HaxFSignWire.lean) follows the translated selector through all 16 trees. For every initial signature buffer, the 3,072 bytes written match the paper and the 16-byte result is the digest passed to the first WOTS layer. The 32-byte salt and the last 3,552 bytes stay unchanged. [The readback proof](extraction/HaxFSign.lean) connects this region to the translated Rust streaming verifier.

[Compact signing subtree](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/stream_subtree_compact) · [All three outputs](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.subtree_paper) · [Subtree audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K15)

[The subtree theorem](extraction/HaxSubPaper.lean) covers the 1,024-byte WOTS signature, sibling array and subtree root of the translated no_std signing operation. It works for any starting contents of the signature region and every permitted target. [The offset proof](extraction/HaxSubAlign.lean) identifies the global siblings and root for ranges aligned to their size, including the height-seven range in the cached top tree. The caller’s cache checks, field selection and final signature still need separate evidence.

[Compact WOTS signature](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/wots_sign_capture_single) · [Readback](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#property/Blincs.Direct.capture_readback) · [Signing audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K14)

[The no_std WOTS signing theorem](extraction/HaxCapture.lean) checks every signature byte and the returned public key for any valid address, digest, key inputs and initial buffer of the required size. [The readback theorem](extraction/HaxCaptureRead.lean) proves that using those 64 blocks with the paper’s verification rule recovers the returned key. A buffer of the wrong size fails the Rust assertion. Desktop digit tables and the surrounding signer remain separate obligations.

[Single WOTS key](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/wots_pk_single) · [Chain and batch audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K12)

[The single-key theorem](extraction/HaxWots.lean) checks every byte of the 16-byte WOTS public key for any valid layer, tree, leaf and key inputs in both configurations. It combines the translated [loop](extraction/HaxWotsLoop.lean), [four-lane chain computation](extraction/HaxWotsBatch.lean) and [upper fold](extraction/HaxWotsFold.lean). The strided and multi-block BLAKE3 calls use explicit library contracts. This proof covers the single-key routine, leaving the desktop tile scheduler and physical hash backends for separate checks.

[Compact Merkle stack](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/MerkleStack.push) · [Stack audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/K11)

[One Rust push](extraction/HaxStackPush.lean) is equivalent to an ordered list of writer calls followed by precise slot and root updates, including the effects of arbitrary stateful callbacks. The [repeated driver](extraction/HaxStackDrive.lean) invokes the translated constructor and push method with supplied leaves, a parent address function and a closure for each insertion. [After every prefix](extraction/HaxStackOnce.lean), each completed coordinate appears exactly once and the unfinished coordinates have no values. [FORS and subtree paths](extraction/HaxStackAuth.lean) agree with the paper when selected from this list. The [top-tree proof](extraction/HaxStackTop.lean) uses reference WOTS public leaves and gives exact KeyGen bytes and valid cache slots for both reference cached signers. The outer loop, producer and actual callback implementations remain separate from these results.

The driver parses the 12 top-level unsigned `t_*` constructors of the pinned signer and verifier. [The reader](tools/counters.py) accepts their constant, zero-extension, shift and OR subset, checks parameter widths and records original lines. [The generated Lean](generated/BlincsRust.lean) proves equality to the arithmetic functions of S1_Formal over every value of the stated field widths. The widths are explicit preconditions. Showing that *all* Rust callers satisfy them is separate work.

[BlincsCodegen](src/BlincsCodegen.lean) proves that lowering every such expression to stack instructions preserves its value, including arbitrary continuations. [The printer](tools/EmitCounters.lean) emits [standalone Rust](generated/counters.rs). The reader and printer remain trusted. The proof covers expression semantics and lowering, without formal semantics for arbitrary Rust. The object comparison also compiles the original and generated constructors in isolation with matching export attributes and checks complete assembly equality.

The assembly script additionally checks the AArch64 NEON and SME2 models. Install the Rust standard library targets x86_64-unknown-linux-gnu, aarch64-unknown-linux-gnu and aarch64-apple-darwin and LLVM tools including llvm-ar and llvm-objcopy. The script looks for an exact match of each standalone packed text section in the corresponding Rust archive object members. Matching is before linking and does not verify the final image or host execution. See [recorded runs](evidence/).

## Audit and interactive evidence

[Proof map](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rules) · [All human audit items](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit) · [Formal properties](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#properties)

The [audit register](site/audit.txt) is the source of the read-only checklist and CSV. Each item has a stable ID. No reviewer decisions have been recorded. The proof graphs select direct edges from the Lean environment. Individual declaration views list all in-scope type and value references and support path search. After both `tools/check.sh` and `tools/hax.sh`, run `python3 tools/site.py build/public` at a committed revision and serve the resulting directory over HTTP.

## Staged verification and framing

[BlincsSelector](src/BlincsSelector.lean) proves bit-exact correspondence between three-byte FORS windows, the four-byte index read and the paper selector. This includes read bounds, shift counts, narrowing and the three hypertree coordinates. [BlincsStream](src/BlincsStream.lean) models the verifier's path order, WOTS lane activation, 16-lane reductions, three layers and 235 signature reads. Its root agrees for all decoded inputs. A complete frame agrees with the Boolean verifier and preserves any suffix. Short frames fail. An application requiring a single signature must independently require EOF.

These two modules are hand-transcribed functional models. The additional [Rust selector proof](extraction/HaxSelector.lean) establishes equality with the translated Rust selector. The proof uses a read transcript and makes no claim about peak memory. For development after an official build, set Leap on PATH and run `bash tools/leap.sh BlincsStream`. That directory is independent of the final kernel build.

[BlincsCns](src/BlincsCns.lean) verifies both arithmetic strategies for WOTS digit recovery. A kernel evaluation of 1,512 position and bucket-size combinations certifies the table-free verifier’s modular updates. The proof handles arbitrary ranks in range, including the transition to 32-bit words. The host proof covers the paired choices and represents a final lookup by its generation rule. Both proofs use the paper’s final merge. The additional [mask proof](extraction/HaxMasks.lean) checks all four masks returned by the translated verifier from any 16-byte input. It uses a local model for the count of trailing zeros. The [active-chain proof](extraction/HaxActive.lean) additionally matches the slice verifier’s 41 indices to a stable grouping of the paper’s digits. The [streaming digit proof](extraction/HaxDigits.lean) follows the mutable iterator and three further loops. For every digest `paths_agree` relates both Rust outputs to one another, including all 64 digits, their sum and their multiplicities. The host table contents, host stores and batch hash calls remain separate obligations.

The differential suite signs each of 19 deterministic messages in Lean and with both Rust backends. For each Rust run it compares in-memory signing with a restored CompactSignet streaming two passes with different chunk schedules. It checks all 255 cache writes, nine cache read positions, 235 frame reads, a retained three-byte suffix and truncation. The fixture size range is zero to 65,537 bytes.

After `tools/compare.sh`, install the Rust target `aarch64-unknown-linux-musl` and set `QEMU_AARCH64` to a QEMU user-mode executable. Run `python3 tools/arm.py` for the Linux AArch64 comparison against x86-64 Linux on all three paper vectors. The [emulated run](evidence/arm-run.txt) tests functional compatibility under QEMU. It cannot establish behavior on physical Arm cores or macOS.

## Cache and randomness contracts

[BlincsCache](src/BlincsCache.lean) checks the one-based binary-heap layout, sibling reads, the compact 7+7 path split and the C1/C2/C3 predicates. Given stable, correct cache contents, both host and compact paths preserve every signature byte. The root checks alone do not establish cache provenance.

[BlincsEntropy](src/BlincsEntropy.lean) models keypair packing, the Linux fill loop, Darwin response, startup conditions and serialized ratchet updates using C2SP keyed BLAKE3. It proves the bytes returned on a successful fill, output sizes, key selection, counter encoding and counter uniqueness across arbitrary successful serialized traces. Startup models a successful file publication with a Boolean and takes the clock encoding as an input. The OS, locking, crash recovery, seed-file permissions and entropy quality remain external. A counter proof cannot justify uniform independent randomness.

After the kernel and native builds, run `python3 tools/entropy.py`. It appends [a unit test](compare/ratchet.rs) to an isolated archive of the pinned Rust module, exercises public test hooks, and compares updated keys, counters and outputs against compiled Lean on deterministic inputs. The stop condition is observed in tests only. See [the traces](evidence/ratchet.txt).

[BlincsStack](src/BlincsStack.lean) proves the invariant of a streaming Merkle accumulator after every prefix. For all tree heights and leaf functions it agrees with recursive construction at the root and at every stored coordinate. It records callbacks mathematically to relate the compact writer and reader. The key and signing result follows with the modeled writer, starting from the keypair seed.

[BlincsRuntime](src/BlincsRuntime.lean) checks cumulative message lengths, chunking independence, producer errors, the length and salt recheck, and the precomputed-selector release check. The hardened check compares BLAKE3 digests of the two passes. The honest execution uses the same deterministic candidate twice. Its output theorem covers both settings. The wipe theorem describes the modeled final buffer on a failed check. Review actual crash behavior, compiler optimizations and physical erasure separately.

## Desktop signing and entropy integration

[BlincsHost](src/BlincsHost.lean) composes host key generation, full-cache initialization, a signing draw, the two-pass message check, digest mixing, signing and release. For valid caches and successful serialized operations the signature is exact and verifies. The counter advances once at key generation and twice per successful host signature. An error on either message pass consumes only the signing draw. Counter exhaustion blocks release.

After the native and comparison builds run the following commands. Rebuild the inputs after a binary changes. The last command uses the same QEMU and Rust target as the compact Arm run.

```sh
python3 tools/host_inputs.py
python3 tools/host.py
python3 tools/host.py --arm
```

The [input driver](tools/host_inputs.py) runs three keys with 30 signatures, including a synthetic ratchet sequence of 11 messages. Each compiled Lean host result must agree with the production CompactSignet harness, including all shared upper nodes. The [test script](tools/host.py) appends a [unit test](compare/host.rs) to isolated Rust archives. It substitutes only the operating-system input with a public test queue behind cfg(test) and exposes the test counter. The source checkout is untouched. For each configuration it compares 98,301 host nodes and both signing and verification routes. The public ratchet calls are replayed from the expected prior state at every step. A producer error is injected separately on both passes of each of the 11 calls. This tests serialization and state evolution, with no assumption about seed quality or scheduling. The [native run](evidence/host-native.txt) uses both the scalar adapter and production backend. The [emulated Arm run](evidence/host-arm.txt) uses production Rust. Both test standard and hardened builds.

## Object bytes and linked fixtures

[Counter machine proofs](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/t_wots_chain) · [Decoder and ABI audit](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/T05)

[The capture tool](tools/capture.py) compiles both versions of the twelve standalone constructors under identical Rust flags. It rejects text relocations and compares function sections on Linux and symbol intervals on Darwin. All 36 original and generated symbol bodies agree within their target. The Arm Linux and Darwin compilers emit different instructions for eight constructors, so each target has its own proof.

The official Lean build takes the [recorded bytes](generated/counter-bytes.json), decodes their register instructions in [BlincsDecode](src/BlincsDecode.lean) and checks [generated equalities](generated/BlincsObject.lean) against the running register model by kernel reduction. For each initial register file, the low input bits interpreted at Rust widths determine the complete 64-bit return value. [The translation bridge](extraction/HaxObject.lean) proves that each captured routine and hax function agree. The low-level proof does not require caller arguments to satisfy the narrower protocol widths. Those restrictions enter the separate equality to the mathematical counter.

After the main kernel build, run the following with the same rustc and targets as [the recorded capture](evidence/counter-objects.txt).

```sh
python3 tools/capture.py
cmp build/counter-bytes.json generated/counter-bytes.json
```

After the comparison, Arm execution and assembly builds, run `python3 tools/linked.py`. It checks the standalone packed code against the linked test images and checks every exported entry and end offset. The [image report](evidence/linked.txt) covers x86-64 Linux and AArch64 Linux executables plus a cross-linked [Apple Silicon fixture](compare/macos.rs) built using ld64.lld. The Mach-O library uses dynamic lookup for system imports and has not been run on macOS. Rebuild and test a release on the actual devices. The ISA model, symbol extraction, ABI, call/return behavior, register preservation, dispatch and inlined uses require independent review.

## Comparison code

[Identifier comparison](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#rust/ct_eq_48) · [All comparison review items](https://blincs-128-verification.charmingblueberry4096.chatgpt.site/#audit/V07)

The translated Rust proofs cover [sibling order](extraction/HaxPair.lean), [16-byte equality](extraction/HaxEquality.lean) and [48-byte equality](extraction/HaxIdEq.lean). They use the external [Servil Hash interface](extraction/HashView.lean). The [interface proof](extraction/HaxCompare.lean) relates its equality result to three captured implementations. To reproduce these with the [recorded Rust compiler](evidence/comparison.txt) and the three targets above, run

```sh
python3 tools/comparison.py --capture
cmp build/comparison.json generated/comparison.json
```

[The capture](tools/comparison.py) checks the two forwarding definitions in the pinned core crate and imports its unmodified `ct.rs` into a standalone wrapper. The [decoder](src/BlincsEqDecode.lean) recognizes this subset of x86-64 and AArch64 integer instructions and accepts only a terminal return with no trailing bytes. [Kernel evaluation](generated/BlincsEqObject.lean) covers all 51 bytes in the x86 symbol and all 64 in each Arm symbol. Arm ELF and Mach-O use the same bytes here.

The [result theorem](src/BlincsEquality.lean) gives the low eight return bits and the exact list of logical 64-bit load addresses, for every initial register file and memory. Loads are little endian and both ranges must be readable. The model allows overlapping buffers. It counts both words of a paired load. Modelled traces do not capture hardware timing, exceptions or speculation. The return marker ends execution. Review the ABI, memory semantics, inlining in the released program and both decoders against the [Intel manuals](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html) and [Arm instruction reference](https://developer.arm.com/documentation/ddi0602/latest/).
