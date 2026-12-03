# Editorial blueprint for UFORS-42

## 1. The most compelling true story

**A stateless signer cannot promise never to return to a leaf. The useful question is what a return reveals.**

That is the opening I would use. It gives both audiences the same problem. The engineer sees why “just issue each one-time key once” is not a solution: the signer keeps no list. The cryptographer sees the distinction the paper must defend: *revisiting an address is not itself a forgery*. On an honest revisit, the FORS forest and its commitment are unchanged. The bottom Winternitz key signs the same commitment as before. What can change is which secrets in that forest become public.

Tell the story through three design decisions:

1. **Budget the disclosure.** FIPS 205’s small-signature parameter set pays for a broad operating envelope: up to \(2^{64}\) signatures per key, with many short hash computations to reconstruct authentication paths rather than transmit whole trees. UFORS asks a narrower question at \(2^{40}\). Size the forest for the most-loaded leaf in a stated honest-routing model, *even if the forger gets to choose that leaf*. Forced routing remains in the protocol; a routing penalty for the forger need not appear in this calculation.
2. **Spend bytes where they buy simplicity.** Earlier BLINCS produced a *smaller* signature and reported *faster* signing. Pruning and grinding did not fail at those objectives; they made signing and its analysis more intricate. The clearest example of a trade that did not pay was constant-sum unranking: it saved one 16-byte chain value per WOTS signature but took over half a million instructions in some emulated M33 measurements. The classic checksum takes 326. That comparison earns a place in the introduction. A chronology of drafts does not.
3. **Make the computation and the argument meet at the same operation.** A verifier folds two 16-byte children with an address in one BLAKE3 compression. If two different lists of children reach the same honest root, the structural proof can point to one addressed call with different inputs and the same output. This is the strongest connection between performance and security in the paper: the implementation has a small kernel, and the proof has a concrete witness. **The proof identifies the witness; it does not price the adversary’s chance of finding it.**

The ending is not “simplicity made the scheme secure.” It is better: *simplicity made more of the cost measurable, more of the security question precise, and the principal missing proof easier to see.*

**The pending single-pass variant.** Its narrative advantage is real: “hash the message once; use the digest to select both the forest and, under a separate leaf key, the openings.” A verifier could consume a non-rewindable message stream. The signer would still need a message pass to derive the hedged salt: three reads including self-verification, down from five, not one. The security narrative also changes. \(K_J\) would bind the subset key but no longer the message digest; at fixed \(J\), 42 bits of that digest would already be specified. The message-target event, routing coupling, counts, and vectors must be restated rather than inherited. Keep this in a **design alternative** box until a suite is selected. Do not make the reader learn two normative pipelines, or use similarity to Ed25519 or FIPS 205 as security evidence.

## 2. Structural redesign of `ufors.tex` and `UFORS_PAPER.md`

Give both files the same section numbers and claim language. Let `ufors.tex` be the reading edition and `UFORS_PAPER.md` the implementation-facing edition, with exact tags, ranges, algorithms, and links to artifacts. Generate shared parameter, wire-format, and claim-status tables from one source where practical. A discrepancy between two versions of a caption about security matters more than a difference in typography.

| Section | Hook → tension → payoff | Closing bridge |
|---|---|---|
| **Abstract** | A signer forgets its previous addresses → revisits disclose more secrets → give the design, one conditional bound, one measurement sentence, and the missing theorem. | “The unresolved step is relating adaptive signing to the static experiment.” |
| **1. What does a revisit cost?** | Start with the second visit to one leaf → a budget does not enforce one-time use → contrast FIPS 205, the smaller earlier BLINCS design, and this design’s choice to buy simplicity with bytes. | “To see what a second visit reveals, first follow a single signature.” |
| **2. One signature, from message to root** | Follow the verifier → it must recover an address that was never transmitted and authenticate a forest it has never seen → give the 60-second walkthrough, the hypertree figure, and the byte budget. Introduce WOTS as the mechanism that signs a *fixed child root*. | “Every arrow in this picture is either a message hash, an addressed short hash, or a copy from the signature.” |
| **3. The byte-level construction** | Ask whether two implementers will hash the same bytes → roles, addresses, PRF halves, and odd promotions are easy to confuse → specify the calls, then keygen/sign/verify, then derive their costs. Keep the hash table here, where the reader needs it. | “Agreement on these bytes tells us what verifies. It does not tell us how hard it is to produce something new that verifies.” |
| **4. What verification implies** | Start with one accepted fresh message → a deterministic implication and an attack probability are different objects → give the structural classification, then the *separately defined* static experiment and bound, then the missing adaptive transition. | “All of this reasoning presumes the signer performed the specified computation. A fault can leave the output valid while violating that premise.” |
| **5. When things go wrong** | Contrast a frozen randomness input with a valid signature on a faulted child root → repetition is not always harmful, and verification is not always protective → explain exact replay, novel inputs, the limits of self-checks, and the release boundary. Treat weakened primitives as changes to specific claims. | “Those protections also determine what should be counted when we time a signature.” |
| **6. Where the work goes** | Why can signing take milliseconds when verification takes microseconds? → the signer builds subtrees; the verifier walks paths → show the compression breakdown before the timing table. Separate host time, emulator instructions, and stack. | “The measurements identify what is worth optimizing; they cannot settle the outstanding security question.” |
| **7. What would change the verdict?** | Ask what evidence would justify moving beyond a research candidate → another fast benchmark would not supply the missing reduction → prioritize the adaptive coupling, primitive games, implementation fixes, and independent human audit. | End on the decision: “The format is a candidate for further analysis, not a recommendation for deployment.” |
| **Appendix A. Artifact and evidence guide** | Can the reader check a particular claim? → different artifacts check different things → map claim to declaration, command, vector, build, and limitation. Move draft history, theorem counts, full receipts, extra timing rows, and proposed kernel APIs here. | Exit by task: **check a bound · reproduce a vector · inspect a proof · reproduce a measurement**. |

### The essential edit inside Section 4

Organize the section around three questions, not around the order the work was done.

**4.1 What must have happened?** Give the six Lean cases, grouped for intuition but retaining their exact names: a same-leaf digest target; a hypertree, commitment, or FORS-tree discrepancy; recovery of an unopened secret; or coverage by earlier openings. Call a merge a **differing-input merge against an honest computation**, not a proved SPR advantage. The earlier-honest-state case is a disjunct, not a Lean declaration named `EarlierHonestState`. Beside the theorem, say what it does not model: serialization, salt derivation, probability, or an adversary. An inhabited example is not an attack.

**4.2 How likely is coverage in a specified experiment?** Put the experiment *immediately before* its lemmas. Define a novel draw by a distinct salt-function input, not by a new route or index. State the conditional routing ceiling in terms of the view before the answer and the randomness still deferred—not a fully fixed secret key, concrete functions, and frozen randomness. Then derive the maximum-load tail and Abel bound. \(B_{U,\alpha}\) is a probability **upper bound**; 130.04 is a rounded-down **exponent** for the single-user uniform-routing case. It is averaged over schedules, not guaranteed for each realized key or transcript.

Use the Round-5 repair rather than advertising a conjectural quantum constant. For the **strictly static labeled game**, state the classical bound \(\min(1,(Q+1)B_{U,\alpha})\) and give the direct proof of the quantum bound \(\min(1,(2Q+1)^2 B_{U,\alpha})\). Specify a full-answer XOR oracle, ineligible opened addresses, conditionally independent fresh answers, and fixed or independent side information. The proof idea fits in the main text: couple an unmarked baseline oracle to the real static oracle by independently flagging eligible addresses; query amplitude on those flags bounds the change in success. The final output may be unqueried. **Do not condition on an adaptive signing transcript and invoke this lemma.**

**4.3 Why don’t those answers compose yet?** Give one example before listing proof obligations: a candidate queried today can become covered by an opening tomorrow, without its digest ever appearing in a signature. That explains why a load bound alone is insufficient. Then state the outstanding work:

- Couple mixed replay/novel signing schedules to presampled routes and openings while retaining an independent residual oracle. A salt repetition, a hybrid abort, and a forgery are different events.
- Define the shared oracle by **mode, effective key, and input bytes**. Twelve tagged layouts do not make fifteen disjoint oracle domains: the three message calls take raw bytes. Separate honest key generation from chosen-root registration. A same-\(J\) cross-user subset-key alias estimate is not an all-role bound; a `pk_seed` birthday term is not a forgery probability.
- Give an event-to-game ledger: who chooses each address, how its honest input is generated, what is disclosed, and what extraction costs. Include PRF output halves, the top cache, shared siblings, released chain suffixes, and unused WOTS addresses. Distinct fixture addresses are not the same as public targets.
- Distinguish an ideal keyed-string oracle from public BLAKE3 compression with chunk counters, flags, and chaining values. Give message/block budgets as well as query counts. State classical, quantum, and concrete-instantiation claims separately.

## 3. Concrete rewrites: before → after

### Title and abstract

**Before:** “UFORS-42: Fixed-Length Stateless Hash-Based Signatures on BLAKE3.” The abstract then makes the reader learn the cache size, fold names, and pipeline before learning why a leaf matters.

**After:**

### UFORS-42: A Stateless BLAKE3 Signature Designed for Leaf Reuse

A stateless signer cannot promise never to return to a leaf. UFORS-42 is a fixed-length hash-based signature designed for at most \(2^{40}\) signatures per key. Each signature reveals selected secrets from one FORS forest. We size the forest by asking how much it can disclose at the most heavily used leaf, without charging the forger for reaching that leaf.

The signer derives a hedged salt from the message, secret seed, verifying key, and caller-supplied randomness. A first message hash selects the leaf; a second binds its authenticated key into the digest. The salt affects that digest but does not enter the subset-key derivation. Every public tree or chain hash with a 128-bit output fits in one BLAKE3 compression. The resulting signature is 5,752 bytes and the verifying key is 32 bytes.

A Lean theorem classifies accepted forgeries in an abstract model. Separately, under uniform novel routes and independent ideal subset answers, the single-key probability of coverage in one fresh static trial is at most \(2^{-130.04}\), averaged over honest schedules. These results do not establish adaptive classical or quantum unforgeability. A single-threaded Apple M6 prototype reports median times of 8.27 ms to sign a 64-byte message, including self-verification, and 51.0 µs to verify. An emulated Cortex-M33 verifier executes 2.38–3.01 million instructions on four test vectors; these are instruction counts, not hardware timings.

### Section 1: opening three paragraphs

**Before:** “NIST FIPS 205 … budgets for \(2^{64}\) signatures per key using 7,856-byte signatures and relies on interleaved target-subset resilience …”

**After:**

> Imagine signing twice at the same address. The first signature revealed one secret in each of fifteen trees. The second may reveal fifteen more. Neither signature is invalid, and the signer, which keeps no record of past addresses, has no reason to notice the return. The security question is what a third party can now assemble from the secrets already in view.
>
> Stateless hash-based signatures trade computation for evidence the signer need not transmit. In SLH-DSA-SHAKE-128s, standardized in FIPS 205, a signature occupies 7,856 bytes and the design accommodates up to \(2^{64}\) signatures per key. UFORS asks a narrower question. If an operator can enforce a lifetime budget of \(2^{40}\) across all copies of a key, how small and fast can the signature be while keeping the argument about repeated addresses intelligible?
>
> Our earlier BLINCS design reached 3,862 bytes by pruning proofs and grinding a counter. UFORS gives some of those bytes back. It sends fixed paths, encodes Winternitz signatures with a classic checksum, and builds every 128-bit public tree hash from a single addressed compression. The result is 5,752 bytes. The gain is not a new size record: one can now follow the verifier from an exposed secret to the public root, identify the exact operation where a false path would merge with an honest one, and state separately the case where no false path is needed at all.

### “How a signature works in 60 seconds”

**Before:** The architecture diagram starts at the top root; the algorithm starts at `KDF_SALT`. The reader has to discover where those accounts meet.

**After:**

> Read a signature from the verifier’s end. Its first 24 bytes are a salt. Hash the message under a key derived from the verifying key and that salt: the low 42 bits tell you **which forest** to use. Read the forest’s 16-byte key from the signature and hash the message again, this time binding that key. A separate hash selects **which leaf in each of fifteen trees** to check. The signature supplies a secret and twelve siblings for each selection, enough to recover all fifteen roots. Fold those roots together with the forest key; that gives one 16-byte commitment. Five Winternitz signatures and their Merkle paths carry that commitment up to the public root. Only the final comparison authenticates the result: the verifier uses the supplied forest key before it has established that the key is genuine.

### Section 4: security opening

**Before:** “We deliberately separate three distinct results …”

**After:**

> Suppose a fresh message verifies. Did the forger make a false path meet an honest one? Not necessarily. At a previously visited leaf, a fresh digest can select secrets that earlier signatures have already disclosed. All fifteen paths can then be genuine. Our first result distinguishes this case from a digest target, a tree or chain merge, and recovery of a hidden state. Our second result bounds the coverage case in a static ideal experiment. The gap between them is time: in a signing attack, the adversary can test a candidate *before* the disclosures that make it useful.

### Section 5: misuse and fault opening

**Before:** “Hedged signing … is mandatory” followed by a failure-mode table.

**After:**

> A signer can repeat itself without doing harm, and it can produce a valid signature after doing something dangerous. If the caller repeats its randomness and message, the hedged signer repeats its answer; it does not disclose another set of leaves. For a different message, the salt still depends on a secret-keyed hash. That preserves the rationale for hedging, not a proof of adaptive security. By contrast, if a fault changes a lower subtree root and the parent Winternitz key signs that changed root, the signature may verify exactly as written. A later honest visit can make the same one-time key sign a different value. Verify-after-sign checks the output against the public key; it does not certify the signer’s execution history.

## 4. Make each of the five figures teach one idea

| Existing figure | Change | Suggested caption lead |
|---|---|---|
| **`fig:hypertree`** | Keep the shape; number the verification path **upward**. Mark one forest, its fixed commitment, and the WOTS key signing it. Move the per-layer byte table out of the drawing. | **“A revisit can expose new FORS secrets without changing the commitment signed above them.”** |
| **`fig:wire`** | Replace the aggregate “5 W64 sigs / HT sibs” bar with `R` 24 · `K_J` 16 · FORS 3,120 · HT 2,592. Below HT, expand one 496-byte record and the 608-byte top record. Remove the “99.6% committed” brace: acceptance is a verification relation, not proof of uniqueness of those bytes. | **“There is no address field: the verifier derives it. After the FORS openings, each WOTS signature is immediately followed by its own path.”** |
| **`fig:folds`** | The honest binary fold is familiar; the odd promotion is not. Show one magnified 48-byte input—16 bytes of address and index, then two 16-byte children—and highlight the `3 → 2` transition. Draw the promoted node with an equals sign, not a second hash symbol. | **“Hash a pair; carry a singleton. Twenty-four chain tops require twenty-three addressed compressions.”** |
| **`fig:pipeline`** | Replace colored zones and the shared salt bus with three aligned rows: **derive salt**, **choose forest**, **choose openings**. Show the source of `K_J`: derived by signer / read by verifier. Label message reads. Draw the dependence \(R\to\mu_2\to X\); the present “quarantine boundary” can suggest a false independence. | **“At fixed \(J,K_J\), changing the salt cannot change the subset key. It can change the digest supplied to that key.”** |
| **`fig:perf`** | Split the panels. Keep the signing-work bar next to the algorithm and label it **share of compressions**, not time. Put M33 instruction counts beside their vector compression counts in §6. Do not imply that message length alone causes the bars to grow: the vectors also have different public WOTS step sums. | **“Four lower layers account for 81.3% of mean signing compressions in chain steps alone.”** / **“Each MCU count is one successful verification of the indicated vector.”** |

Use accent color for the object the reader should follow, not for a security judgment. A key can be public, supplied by the adversary, and ultimately authenticated; green versus red cannot express that sequence. Use labels and line styles that survive grayscale.

In Section 4, use the space saved from tables for one small two-column box: **“Static: disclose, then search” / “Adaptive: search, disclose, search again.”** It will do more explanatory work than a second table of security exponents.

## 5. Line-level rules and publication gates

| Eliminate | Replace with |
|---|---|
| “One single compression”; “zero free collision resistance” | “One compression.” Name the target or merge property actually needed instead of announcing what the scheme does not need. |
| “Fresh salt per signature”; “full analysis holds” | State the input and experiment. Identical inputs replay; distinct inputs remain subject to the PRF hybrid and unproved coupling. |
| “Requires simultaneously colliding Pass 1 and Pass 2” | “Matching the route is insufficient. At the honest leaf key, replay can follow a digest target **or** selection of previously opened indices by a fresh digest.” Even one recorded tuple can be selected again without digest equality. |
| “Degrades cleanly to \(2^{-130.04}\)” | “Removing the forger’s routing cost does not change the **static subset bound**, under its other hypotheses.” No whole-scheme exponent follows. |
| “Every chunk is domain-separated by `vk` and \(R\)” | “This message pass uses a key derived from `vk` and \(R\).” Do not imply independent labels on BLAKE3’s internal calls. |
| “Measured,” “exact,” and “verified” without objects | Say **measured host time**, **counted emulator instructions**, **exact arithmetic on declared widths**, **cross-checked on four vectors**, or **proved in the abstract Lean model**. |
| “Mature NIST FIPS 205 proof”; “independent expert reviews” | “Standardized in FIPS 205.” Cite the applicable security analysis separately. Identify simulated reviews as simulated; retain the title-page disclosure of AI assistance and lack of human security audit. |
| Draft numbers, `Change 2`, theorem counts, repeated parenthetical caveats | Name the operation once in ordinary language, then give its identifier. Put provenance in Appendix A. Put the hypothesis beside the claim it qualifies, not in a disclaimer several paragraphs later. |

**Before publication, reconcile the prose with the artifacts in four places:**

- **Normative bytes and I/O — `UFORS_PAPER.md` §3 and `ufors.tex` §3.** Define `low_42` on little-endian digest bytes, specify even/odd output halves for WOTS as well as FORS, use half-open byte ranges, and require unambiguous application-context framing. Immutability covers all **five** message reads during signing with self-verification. Label the sign-count formula “with top cache; both salt-KDF blocks charged.”
- **Faults and secret handling — §5.** Explain why the height-14 top layer makes parent-key revisits important. Do not turn an estimated fault scenario into “one fault compromises the key”: the fault must propagate coherently, and further conditions are needed. Independent runs must not trust the same mutable salt-prefix cache. The comparison and release path, withheld buffers, and error-path wiping are part of the protection. Distinguish secret chain prefixes from indices derivable **after release** from the public key, message, and signature.
- **Implementation evidence — §6 and Appendix A.** Keep the historical stack and instruction numbers attached to the build that produced them. Flag the reported long-message CV-stack defect in `impl/ufv5.h`; do not claim arbitrary-length safety. After a fix, rerun measurements rather than publishing a predicted stack saving as measured. Record Rust root-comparison and tile-validation issues, zero-step and aliasing tests, and kernel bounds, variable-time behavior, and scratch erasure as implementation work. Report physical M33 latency as **unmeasured**; neither 1.0 CPI nor a more plausible guessed CPI is a hardware result.
- **Claim receipts — `Ufors.lean`, `verify_ufors_math.py`, Appendix A.** Correct stale version and honest-false descriptions. Add regression comparisons for the published bias floors and serialization tests for boundary indices, PRF halves, and odd promotion. List checker outputs separately from independent reproductions. Replace “resolves every Round-4 finding” with what the evidence supports: **the structural defects were corrected and the claims narrowed; the reductions remain open.**

The best final read-through test is to ask two readers different questions. An engineer should be able to explain **why the same leaf can safely sign the same commitment again, yet disclose something new**. A cryptographer should be able to point to **the exact independence assumption that stops the static bound from becoming an adaptive theorem**. If both can do that without consulting an appendix, the paper has found its story.
