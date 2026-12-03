`EDITOR_BLINCS_NARRATIVE.md`

# BLINCS: A Stateless Hash-Based Signature with One-Pass Verification and Single-Compression Tree Hashes

## Abstract

A BLINCS verifier never rewinds the message. Its security proof never asks a 128-bit tree hash to resist an arbitrary collision. BLINCS is a stateless signature scheme built entirely from keyed BLAKE3, with a 5,752-byte signature, a 32-byte verifying key, and a limit of \(2^{40}\) signatures per key. One keyed digest selects the signing address and supplies the input to subset selection. Verification reads the message and signature once; every public 128-bit tree or chain hash uses one compression. A machine-checked classification identifies what a successful forgery must witness. An adaptive classical random-oracle reduction then bounds those events without assuming interleaved target subset resilience. Even granting the forger its choice of address, the static one-trial subset-coverage probability is at most \(2^{-130.04}\). We also prove a static quantum search bound, not an adaptive quantum random-oracle reduction or a proof for concrete BLAKE3. Mandatory hedging addresses repeated signer randomness; verification before release detects invalid signatures, but not every harmful fault. On one Apple M6 core, a prototype signs a 64-byte message in 8.26 ms, including self-verification, and verifies in 50.8 µs. Comparisons separate fixed costs from timings and expose the trade among signature length, signing work, and proof assumptions.

## 1. Introduction — opening

Reading the same bytes twice is easy in pseudocode. In a bootloader, a second read means keeping a copy of the image or trusting the source to supply the same bytes again. A public prehash can make the storage problem disappear, but it changes what is signed: two images with the same prehash are now interchangeable. BLINCS starts from a different requirement. Give the verifier a public key, a signature, and one traversal of the original message. That should suffice to recover the root and decide whether to accept.

The first 24 bytes of the signature explain how. They are a salt, derived by the signer from its secret, a randomness input, and the message itself. The verifier uses the salt and verifying key to derive a key *before* reading the message. It then hashes the message from byte zero. The low 42 bits of the resulting digest select an address in the signing tree; the full digest feeds a separate, address-keyed subset computation. There is no address on the wire, no second message scan, and no application-defined prehash. This is a one-pass **verification** rule. The signer must see the same message for salt derivation and for the subsequent keyed digest.

The address also frames the security question. After many signatures, some addresses will have been used more often than others. At the most heavily used address, how much of a fresh challenge could the revealed secrets already answer? We bound that fraction even if the forger chooses the address after seeing the signatures. At \(2^{40}\) signing queries the static one-trial bound is \(2^{-130.04}\). This is a bound on one route to forgery, not a claim of 130-bit security for the whole scheme. Other routes require a message target, a merge into an honest computation, or recovery of a hidden value; each gets its own term.

The resulting construction spends 5,752 signature bytes and, for a 64-byte message, a model mean of 3,897.5 BLAKE3 compressions at verification. It uses ordinary checksum arithmetic rather than a decoding table. The signer needs no persistent counter, but the key still has a usage limit; a release check adds signing work, but does not make faulty hardware trustworthy. These are the comparisons that matter: which obligation disappears, which cost replaces it, and under what assumptions the exchange is worthwhile.

## 2. Section-by-section narrative arc

| Section | Hook | Bridge |
|---|---|---|
| **1 · One message, one verification pass** | Start at the bootloader: what must it retain, and which bytes does it authenticate? | Follow the first 24 signature bytes to see why a second message read is unnecessary. |
| **2 · From salt to root** | Account for every byte of the signature and all thirteen hash domains on one verifier data-flow diagram. | Now run the diagram backward from an accepted root: where could a fresh computation first differ from an honest one? |
| **3 · What a forgery must witness** | The Lean classification turns acceptance into a short list of concrete events, without assigning a probability to any of them. | A classification becomes a security result only after it survives adaptively chosen messages and hash queries. |
| **4 · Adaptive security** | Give the forger the most heavily opened address and bound what it can do there; account separately for every way around that bound. | The reduction says which assumptions carry weight. Next, remove them one at a time. |
| **5 · When things go wrong** | Repeated randomness, a faulty computation, and a weakened hash property are different failures; no single countermeasure covers all three. | Price the defenses actually required of the signer, including the check before release. |
| **6 · What the implementation pays** | Start with compression counts reproducible from the specification; only then show what SIMD and a small scalar core do with that work. | With the units settled, change the scheme, primitive, or signing budget without silently changing the question. |
| **7 · Head to head** | Compare deployable parameter sets first; then hold the signing budget fixed and ask which differences survive. | Close on a decision: when one-pass verification and the stated proof assumptions justify the bytes, and when another signature is the better fit. |
| **Appendix A · Reproducing the claims** | Give the byte layouts, theorem inventory, exact-rational calculations, vector receipts, and measurement boundaries behind the tables. | Link each headline number back to its formula, theorem, or measured region. |

## 3. The architecture in sixty seconds

The signer derives \(K_{\rm salt}\) from its 32-byte secret seed, the verifying key, and `opt_rand`. Hashing the raw message under this key gives the 24-byte salt \(R\). The signature begins with \(R\) and a 16-byte opening \(K_J\) for the selected address.

The verifier reads this header, derives \(K_1=\mathrm{KDF\_MSG}(vk;R)\), and streams the message once to obtain \(\mu=\mathrm{H\_MSG}(K_1;M)\). Set \(J=\operatorname{low}_{42}(\mu)\). Derive \(K_{\rm sub}=\mathrm{KDF\_SUB}(vk;J,K_J)\); **\(R\) is not an input to this derivation.** Hashing \(J,\mu\) under \(K_{\rm sub}\) selects one 12-bit index in each of fifteen FORS trees.

Read one secret and twelve siblings per tree. Recover the fifteen roots and fold them with \(K_J\) into one 16-leaf commitment. At each hypertree layer, encode the current value with the base-64 Winternitz checksum, advance the 24 chains, fold their endpoints, and climb the authentication path. The five climbs have heights \(7,7,7,7,14\). Accept only an exactly 5,752-byte signature whose final root matches the verifying key.

**Figure annotation:** Thirteen names denote hash *domains*, not thirteen evaluations: eleven tagged layouts and two raw-message calls, `H_SALT` and `H_MSG`. Every public 128-bit leaf, chain, or node hash is keyed by `pk_seed || 0^16` and takes at most 48 input bytes. The single-compression claim does not extend to the message hashes.

## 4. Section 4 opening — Adaptive security reduction

An accepted forgery is a fact about two computations before it is a probability. In Lean 4.36.0, 54 theorems classify every fresh verifying forgery: it witnesses a standalone 256-bit message target, a differing-input merge at a specific compression, exact recovery of a hidden honest value, or coverage of the required subset. The mechanized result is this structural classification. The adaptive classical ROM proof starts there: it couples signing to presampled honest arrays, preserves repeated inputs even when `opt_rand` repeats, and does not condition on all honest salts being distinct. Thus no \(2^{-113}\) salt-birthday loss enters the reduction.

**Keep the proof ledger in the main text.** Let \(q_h\) count adversarial hash queries and \(C_{\rm ver}\) bound the final verifier’s hash work.

- Charge the five public 128-bit merge cases by conditioning in dependency order through the computation graph: the targeted-merge bound is \((q_h+C_{\rm ver})/2^{128}\), not a generic birthday bound. Keep `msgTarget` separate.
- Charge `EarlierHonestState` at \((q_h+120)/2^{128}\), with no factor of 64 for chain length, and `unopenedSecret` at \((q_h+15)/2^{128}\). The salt-prequery term is \(2q_sq_h/2^{192}\leq 2q_h/2^{152}\).
- Rule out late coverage before charging fresh subset trials. Exact-rational Abel summation over maximum occupancy gives \((q_h+1)B_{1,2^{-42}}\leq(q_h+1)2^{-130.04}\), without an interleaved target subset resilience (ITSR) assumption.
- End with the model boundary. For **static** quantum search with \(Q\) queries, the proved bound is \(\min\{1,(2Q+1)^2B_{U,\alpha}\}\). It does not let a classical adaptive transcript be replaced by a quantum one. An adaptive QROM reduction and a justification for concrete keyed BLAKE3 are distinct remaining tasks.

## 5. Section 5 opening — When things go wrong

A repeated RNG output should not give the caller a routing knob. BLINCS therefore requires the salt to depend on the secret and the message even when `opt_rand` is frozen; it can also use a Signet-style stateful randomness source without relying on that source for uniqueness. A fault poses a different question. Verification before release catches a signature that fails to verify. It cannot, by definition, catch a signature that verifies but reveals something the signer should not have released. That distinction is the starting point for the Castelnovi–Martinelli–Prest layer-3 grafting analysis under the height-14 top tree, and for the stronger option of two independent signing computations with a redundant release gate.

**Close with a failure boundary, not an assurance slogan.** Losing *forger-side* routing does not change the 130.04-bit static floor: the bound already grants a choice of address. Bias in *honest* routing changes the occupancy distribution and must be priced separately. Likewise, a weakness specific to multi-block hashing does not directly affect a one-compression tree node, but it still warrants analysis in the message and salt paths. One-pass verification removes a mismatch between two verifier reads; it does not protect an authenticated image from modification after verification.

## 6. Section 7 opening — Head-to-head comparison

BLINCS does not have the smallest signature in this comparison: ML-DSA-44 signs in 2,420 bytes. Against SLH-DSA-128s, the ordering reverses: 5,752 bytes rather than 7,856, but under a different signing budget and with a different primitive. Neither subtraction tells us what the construction bought. We therefore compare twice. First we put the actual schemes side by side, with their assumptions, key sizes, usage limits, and release requirements intact. Then we align the hash-based signing budgets and vary the parameters. The second comparison is the revealing one: even at the same budget, the choice of Winternitz base and tree heights can move BLINCS from one side of the SLH-DSA signature size to the other.

**Land the comparison in three tables, in this order:**

1. **What travels; what work is required.** Put BLINCS beside ML-DSA-44 (FIPS 204), FAEST-128s/EM-128s/128f (v3.0), SLH-DSA-SHA2/SHAKE-128s (FIPS 205), and leanSPHINCS at \(q_s=2^{32}\). Separate signature, verifying key, secret *seed*, expanded storage, and optional cache. BLINCS uses a 32-byte verifying key and a 262,128-byte optional top-tree cache. Key generation costs exactly 25,362,431 compressions. For 64-byte messages, the uniform-root model means are 952,443.2 for signing **including self-verification** and 3,897.5 for verification. Do not express lattice or block-cipher work in fictitious BLAKE3 equivalents.
2. **What ran, and where.** Report Apple M6 one-thread prototype medians: 0.217 s key generation (\(n=5\)), 8.26 ms signing and 50.8 µs verification (\(n=200\), 64-byte messages). Separately report Cortex-M33 **QEMU retired instructions**, not cycles: 2.37–2.95 million across four vectors of 0–4,096 bytes in the assembly `-O3` build. Across the reported builds, code spans 6.1–11.2 KiB; assembly verifier stack is 1,064–1,120 bytes for a single chunk and 2,080 bytes on the multi-chunk vector, excluding caller buffers. The checksum needs no tables. Label the prototypes as unaudited; do not rank competitors by timings from unmatched hosts.
3. **What survives a matched signing budget.** Present the following as parameter sketches, not measured implementations. The work column counts **cached lower-tree and FORS construction**, not end-to-end signing.

| Sketch and budget | Signature | Difference from SLH-DSA-128s | Counted construction work | Static coverage floor |
|---|---:|---:|---:|---:|
| SHAKE128, \(2^{64}\), W16, \([9\times6,12]\) | 8,352 B | +496 B | 1,939,450 permutations | 130.93 bits |
| SHAKE128, \(2^{64}\), W64, \([7\times6,10,14]\) | 7,504 B | −352 B | 2,937,849 permutations | 130.93 bits |
| SHAKE128, \(2^{64}\), W64, \([9\times6,12]\) | 7,120 B | −736 B | — | 130.93 bits |
| Keccak-256, \(2^{32}\), W64, \([7,7,7,14]\); leanSPHINCS comparator | 5,208 B | — | 676,349 permutations | 130.58 bits |

The SHAKE rows match the **budget and primitive family**, not the exact XOF: FIPS 205’s SLH-DSA-SHAKE-128s uses SHAKE256. Similar permutation counts are not evidence of equal elapsed time. The Keccak-256 sketch uses sixteen \(2^{11}\)-leaf FORS trees and has a short-message verification mean of about 3,160 permutations, without grinding, pruning, or ITSR. End on the defensible result: at a fixed signing budget, the same explicit coverage argument supports several size–work choices. A reader can choose among them without mistaking an assumption for a theorem or a count for a benchmark.
