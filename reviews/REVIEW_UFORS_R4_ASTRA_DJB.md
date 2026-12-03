# Verdict: Major Revision

The 5,752-byte format and the fixed-address tree arithmetic look sound. The main Round-3 Lean defect is genuinely fixed: the exported theorem no longer calls a nonexistent chain element, or a collision somewhere in the universe, a break. I found no forgery against the specified hedged scheme in the supplied material.

**The main remaining error is the transition from “the signer samples a salt” to “the signer samples an independent uniform leaf.”** These are different experiments. The exact arithmetic is useful in the second experiment; it does not establish that the first experiment implements the second. There is also a material overstatement of what the Lean chain events prove, and an unsafe qualification on when hedging may be omitted.

I reviewed the four supplied artifacts and the Round-3 review by source inspection. I did not run Lean, Python, the implementations, or the benchmarks. References below use section numbers and exact declaration or statement names where those identify a source line more reliably than a draft line number. I distinguish arithmetic I can derive from measurements and checker results reported by the authors.

## Critical & Major Findings

### 1. The §4.2 opening oracle does not sample the §4.4 occupancy schedule

**References:** `UFORS_PAPER.md:17`, `:50–52`, §§4.1(2), 4.2 “Opening oracle,” 4.4; `verify_ufors_math.py`, `exact_binom_tail_ub`, `exact_abel_fors_bound`.

For a fixed public key, fixed public functions, and selected message \(m\), the actual routing distribution for an independent uniform salt is
\[
p_{vk,m}(j)=2^{-192}\#\{R:\operatorname{low}_{42}(H_{\rm MSG1}(KDF_{\rm MSG1}(vk;R),m))=j\}.
\]
The checker uses \(2^{-42r}\) for a specified leaf and \(r\) specified draw positions. It takes no routing distribution, balance error, adversary, or public-query budget as input. Enhanced target-collision resistance does not supply the missing condition on 42 selected bits. Uniformity averaged over keys or messages does not supply it either: the signer has one key, and the adversary selects the messages after seeing the key and transcript.

There is an immediate counterexample to the *literal signing-schedule claim*, requiring no weak BLAKE3: with constant `opt_rand`, ask for the same message repeatedly. All \(q_s\) visits go to the same leaf. This does **not** damage FORS coverage: it opens the same indices repeatedly. It does disprove modeling those \(q_s\) visits as independent draws. The unit to count is a new salt-function input that can add an opening, not every signing invocation.

Granting the **forger** its choice of leaf is conservative. Granting that choice does nothing to prove the **honest signer’s** load distribution. These two roles of routing must not be conflated.

**Fix:** State the exact result as a theorem about independent uniform honest draws and a fresh independent ideal subset output. Then give a separate routing lemma. For example, a conditional upper bound \(\alpha\) on the probability of any specified leaf on each novel opening, after any allowed history, gives the usable replacement
\[
\Pr[M_U\ge r]\ \le\ \min\{1,U\,2^{42}\tbinom{q_s}{r}\alpha^r\}
\]
in that experiment, with any coupling failure charged separately. Alternatively, give a lazy-sampling proof for explicit ideal KDF and message oracles, including prequeries, repeated inputs, and root registration. Do not call \(2^{-130.04}\) a consequence of “mild output balance” without stating and paying for the balance hypothesis.

### 2. Salt quarantine is a useful field-layout property, not an adaptive subset proof

**References:** `UFORS_PAPER.md` §§1.1, 3.1–3.2, 4.2, 4.5–4.6; `Ufors.lean`, `sigMu2`, `sigSubset`, `ForgeryEvent.subsetCover`.

At **fixed** \(vk,J\) and honest \(K_J\), changing \(R\) does not change \(K_{\rm sub}\). That is correct. It still changes the candidate input \(\mu_2\); it can also change \(J\), and hence the key being evaluated. \(K_J\) is public at an opened leaf. For an accepting signature the structural argument is, roughly, “honest \(K_J\) **or another classified event**,” not “the verifier knows \(K_J\) is honest before evaluating `H_SUBSET`.”

For a static transcript with \(r\) openings at the selected leaf, each coordinate has at most \(\min(r,D)\) marked values. A fresh uniform 180-bit index string consequently has coverage probability at most \((\min(r,D)/D)^{15}\). This argument is good. The word **fresh** is doing work. A digest fresh relative to the signing transcript need not be fresh relative to the adversary’s public oracle queries.

Moreover, an early candidate subset output can become **covered later** without its input ever becoming an honest input. Thus §4.6(1), read as saying that it suffices merely to bound input coincidences, is incomplete. One possible proof route is to couple to presampled independent honest routes and openings, prove that the adaptive simulation realizes those arrays except on specified bad events, and only then use coverage by the final arrays. There is no such coupling in the paper.

Two smaller but consequential errors in §4.5:

- If \(Q\) counts adversarial evaluations and the submitted answer can be unqueried, the classical factor is \(Q+1\), not \(Q\). With zero queries the success probability is not identically zero. Alternatively define \(Q\) to include testing the output. Round 3 already requested this qualification.
- A quantum theorem with a displayed constant, followed by a caveat that its leaf-dependent version has not been established, should be labeled **proposed bound**, or proved. Specify the oracle, address register, conditioning on honest data, and whether signing queries are classical.

**Fix:** Keep “the static coverage calculation does not need a routing advantage.” Remove “no ITSR in the proof” as a scheme-level comparison until there is an adaptive theorem saying precisely which subset property it uses. The Lean `subsetCover` event implies the §4.2 win condition in the honest-key case; it is not a bound on the probability of winning.

### 3. The Lean theorem gives chain witnesses, not four reductions to single-compression games

**References:** `Ufors.lean`, `WotsEvent`, `wots_same_value_event`, `wots_diff_value_event`, `HtEventSplit`, `htEvent_split_used_unused`, doc comment on `ForgeryEvent`; `UFORS_PAPER.md` §§4.1(3), 4.3(4), 7.

The fold and climb results genuinely retain two differing inputs at a particular honest node. The chain conclusions are different:

- **Same signed value:** a different element at the same position reaches the same honest top. A first-merge argument can localize a second preimage to one step. The exported conclusion is an equality of **walks**, not that localized step.
- **Different signed value:** an element at a strictly earlier position reaches the honest top. This can happen with **no compression collision at all**: the element can be the actual earlier honest chain state, even if every step is a permutation. The security question is how the adversary obtained it. It is incorrect to say, as the `ForgeryEvent` comment does, that these all reduce to “target-collisions.”

`HtEventSplit` does tag the correct **WOTS address**. At layer \(l\), the recursive index is \(i_l=\lfloor J/2^{\sum_{j<l}h_j}\rfloor\); the tested pair is \((\lfloor i_l/2^{h_l}\rfloor,i_l\bmod 2^{h_l})\), exactly the pair in `htAddrUsed`. For the concrete suite the top tree number is zero. I find **no tree/leaf indexing bug** here.

But the split is literally `(used ∧ evHere) ∨ (¬used ∧ evHere)`. At an unused address the comparison value exists in the honest fixture; there was no actual signature disclosing that chain position. Also, “unused” means no record used that WOTS signing address, **not** that no public path or cache exposed information about its tree. A Merkle node shared by several paths does not acquire the exposure history of the one WOTS leaf used to reach it.

**Fix:** Preserve the split and correct its description. For a primitive-level claim, extract either a first differing-input merge or an actual earlier honest state, identify the challenge target, and specify what the simulator gives away at used and unused addresses. Do the same for an alternate FORS secret versus disclosure of the exact unopened secret. A deterministic comparison to a fixture is not yet a PRE or SPR game with the right target distribution and auxiliary data.

### 4. “Honest-false regressions for every failure predicate” is false; the freshness statement can also be narrower

**References:** `UFORS_PAPER.md:21`, §4.3; `Ufors.lean`, `ForgeryEvent.msgTarget`, `unopenedSecret`, `subsetCover`, `classification_hypotheses_satisfiable`, `dummyOracles42`.

The local irreﬂexivity and honest-path regressions are real. They are not regressions for every constructor of `ForgeryEvent`.

For a concrete counterexample, use the supplied `dummyOracles42` and two distinct honest messages. Both Pass-2 digests are zero. A genuine recorded signature on one message satisfies `msgTarget` relative to the record on the other. In addition, relative to the **empty** transcript an honest signature reveals an `unopenedSecret`; the file deliberately uses an honest signature against the empty transcript to demonstrate non-vacuity. Neither observation invalidates the classification. Both matter to the claim about what was proved.

`msgTarget` permits a digest match **across leaves**, and its constructor does not require honest `sigStar.keyKJ`, although the proof has established honesty in the branch where it invokes the constructor. Conversely, `subsetCover` requires digest freshness across the *whole* transcript while the §4.2 game only requires freshness at \(J^*\). This direction of implication is safe, but charges an unnecessarily broad target event. Equal digests at different leaves are not sufficient to reuse a signature.

`ufors_forgery_classification` uses new **message/signature pair** freshness; `ufors_fresh_message_classification` specializes it to new-message freshness. These are legitimate SUF-shaped and EUF-shaped **implications**, not proofs of SUF-CMA or EUF-CMA.

**Fix:** Advertise honest-false regressions for the local fold, climb, WOTS, hypertree, and FORS-tree comparisons. Match digest targets at the relevant leaf and retain the honest-key hypothesis if that is what the intended target game uses. State that the six cases need not be mutually exclusive.

### 5. Public derived keys and multi-user domains need an explicit model

**References:** `UFORS_PAPER.md` §§1.2, 3.1, 4.1–4.2, 4.5, 5.3; `Ufors.lean`, `Oracles`, `VerifySpec`.

I find no fixed-tag input collision in the specified suite. That is not the same as independence of all the hash functions. `H_MSG1`, `H_MSG2`, and `H_SALT` hash arbitrary **untagged** strings. Their separation relies on their keys. The keys for the public message and subset hashes are *public outputs of the same keyed BLAKE3 construction*. Ordinary secret-key PRF security does not turn these known-key evaluations into independent random functions. The \(2^{216}\) figure is an ideal 256-bit target-search calculation, not a theorem about the composed two-pass M-eTCR game for variable-length messages.

In particular, the actual `H_SUBSET` input is named by the effective key, \(J\), and \(\mu_2\), not by a user label. Different \(J\)'s remain distinct even if \(K_{\rm sub}\) collides; the same \(J\) under two users is the case of concern. For perspective, under independent uniform KDF outputs for distinct derivations with distinct verifying keys, a union bound for a same-\(J\) key collision over **all** leaves is \(2^{42}\binom U2/2^{256}\). That is not a bound for maliciously registered keys or all cross-role aliases. Separately, at \(U=2^{40}\) the `pk_seed` birthday term is already about \(2^{-49}\). A seed collision is not a forgery, but neither is every pair of tree domains then disjoint.

The §4.2 simulator can register its genuine top root: constructing top WOTS public keys does not require the values that these keys will later sign. This Round-3 repair holds. A game in which an adversary instead chooses the root, possibly after public precomputation, is stronger in a way that a routing proof must specify. Also, \(K_J\) is fixed by `sk_seed` and \(J\); `vk.root` was **not built as a Merkle root over all \(K_J\)**. The signature path authenticates the commitment.

**Fix:** Define the keyed-oracle interfaces, key-registration order, admissible precomputation, message/block budgets, and independent-key versus chosen-key setting. Retain the joint master-PRF hybrid and independent reintroduction of `PRF_PAIR` as a sketch. Distinguish that computational hybrid from exact independence of disjoint tagged inputs *after* random-function replacement. I see no demonstrated related-key forgery; I also see no basis for dismissing the issue merely by inspecting tag bytes.

### 6. “Fresh RNG” is not the operational criterion; signing twice with the same faulty salt is not salt hardening

**References:** `UFORS_PAPER.md` §§3.2, 3.3, 5.1–5.2, 5.5.

The hedged construction is preferable. In its random-function hybrid, repeat the answer for identical `(vk,opt_rand,M)`; distinguish collisions of *distinct* `KDF_SALT` inputs’ outputs from repeats of the input. The added \(\binom{n_D}{2}/2^{256}\) term repairs the Round-3 output-collision omission. For independent salt draws, \(2^{-152}\) is a **one preselected salt** bound at budget; the any-pair birthday bound is about \(2^{-113}\). Neither number applies to deliberate deterministic replay, and a repeated salt is not by itself a forgery.

The unhedged exception “unless RNG freshness is guaranteed against rollback and stalls” is unsafe as written. A unique but **predictable** next salt can expose the routing function before the requester commits to its message. Non-repetition is not the required property. The supplied stuck-salt arithmetic is reasonable as orientation: \(1-(1-1/4096)^{4000}\approx0.623\) is the **expected** exposed fraction per tree, not a guarantee about every tree. The quoted work is in candidate routing trials, not necessarily single compressions. Disclosure and reuse of `K_salt` makes routing predictable too, but does not make \(R(M)\) constant or the per-trial costs identical.

Verify-after-sign tests validity, not that the signer authenticated the intended child value. The corrected off-path analysis is important. Even a corrupted sibling can be accepted if the corruption is consistently included in the child root that the parent signs; “corrupted sibling is caught” needs the qualification that it breaks consistency. Likewise, the proposed sign-twice check **starting from the same \(R\)** cannot detect a prior fault that produced that \(R\).

**Fix:** Require hedging in this suite; delete the pure-RNG exception. For transient-fault hardening start both computations from the same immutable message and `opt_rand`, **independently rederive** the salt and intermediate roots, and protect the comparison and release path. State the limitations for persistent and common-mode faults. Treat the precompressed `KDF_SALT` prefix chaining value as secret key material: unlike one expired `K_salt`, it can be used to derive keys for further `opt_rand` values. Specify a replayable immutable message source for the multiple passes.

### 7. The exact checker and measurement report are being credited with checks they do not perform

**References:** `UFORS_PAPER.md:27–33`, §§3.3, 6.1–6.3; `verify_ufors_math.py`, `check_layouts`, `verify_ufors5_suite`, `run_all`; `SIMD_M33_REPORT.md` §§2–5.

The checker has no parser for the wire format, no BLAKE3 implementation, no test-vector reader, and no Rust/C counter reader. `check_layouts` sums **declared widths**, checks disjoint tagged bytes, and checks a compression-count formula. It does not test a serialized address. The occupancy checks assert floors at five specified user counts and selected signing budgets, not a grid covering the intervals in the status table. The floors are for a **conservative rational upper bound**, including a tail remainder, not exact probabilities.

Here are independent checks on the main numerical claims:

| Quantity | Derivation |
|---|---|
| Wire layout | \(24+16+15(13)(16)+5(24)(16)+42(16)=5752\); boundaries \(0,24,40,3160,5752\). |
| Public key generation | \(12+24\cdot63+23=1547\) per WOTS key; \(2^{14}\cdot1547+(2^{14}-1)=25,362,431\). Internal-node cache: \(16(2^{14}-1)=262,128\) bytes. |
| Checksum work | For message-digit sum \(s\), \(C=1386-s\), total verifier steps \(v=1386-63\lfloor C/64\rfloor\). Range \(63\) to \(1386\). \(E[s]=663\); \(C\bmod64\) is uniform because one full digit suffices. Thus \(E[v]=705.3046875\) **exactly** for a uniform 128-bit value. |
| Verification | \(371+2c(M)+\sum_{l=0}^4v_l\), where \(c(M)=1,1,16,67\) for the four lengths. |
| Signing including self-test | \(949621+5c(M)+\sum_{l=0}^3v_l\). FORS build \(153585\), lower-tree build \(792572\), top work \(3071-v_4\). The top cancellation is exact. Counts charge both `KDF_SALT` blocks; prefix caching moves one out of the per-signature count. |

These formulas give the paper’s displayed cost table. The mean requires uniform marginal signed roots; it is not an exact measured mean over concrete BLAKE3 keys. The extrema are combinatorial bounds, not demonstrations that one real key attains all layer extrema simultaneously. A useful independent vector sanity check: after subtraction of \(371+2c(M)\), the four reported verification counts are respectively \(48,50,58,60\) times 63, as required.

The Abel code is sound by inspection in its stated model: it sums nonnegative successive increments against capped tail bounds, then charges at most \(1-p(r-1)\) times the cutoff tail. The integer test compares the hundredth-bit floor against both adjacent powers. I did not independently execute the reported floor certificates. The checker validates neither the hypothesized distribution nor the benchmark.

On measurements:

- `SIMD_M33_REPORT.md` §3 shows **host C** counts for four lengths. §4 shows M33 results for **two** lengths. This is not evidence of four M33 vector runs. Nor can a C verifier cross-check key generation and signing counts integer-for-integer.
- QEMU retired instructions are not Cortex-M33 cycles. “27 ms @ 100 MHz” needs an explicit **assumed 1 CPI**, or removal. The measured stack is not total verifier RAM; even the reported 4,096-byte case uses 2,496 bytes of stack before input buffers are counted.
- Identify the instruction-count window for one successful verification separately from the enclosing accept-and-tamper test. Supply vector hashes, source revisions, compiler and host build IDs, commands, raw counter output and timing samples. The prose is not independent reproduction of the M6 or M33 results.
- The four lower-layer full chain loops alone use \(4\cdot128\cdot1512=774144\) compressions, **81.3%** of mean signing work, before the top layer. Reconcile §5’s “~79%” or define a different denominator.

## Minor & Clarity Findings

- **Tree and checksum details pass inspection.** `UFORS_PAPER.md` §§2.3, 3.1 and `Ufors.lean`’s `foldStep`, `foldTree`, `forsRoot`, `encodeChecksum`: fixed \(l\) makes packed `kidx` injectively equivalent to `(tr,lf)` via \(2^{h_l}tr+lf\). FORS parent indexing retains the partition number through the global index. The WOTS lengths are \(24,12,6,3,2,1\); the unpaired node at length 3 is promoted, not duplicated. The commitment leaves are ordered `K_J,root_0,…,root_14`. There are 23 and 15 pair hashes respectively, separated by tag, height, index and enclosing address. Rebuilding the *same* node intentionally reuses its address. The 22nd message digit has range 0–3, \(60\le C\le1386\), and the signing direction \(63-v\) agrees with the antichain proof.
- **Structural model versus serialization.** `Hash32 := Nat`, messages as `Nat`, independent `pkKey`, `vk`, and `root` parameters, abstract subset range/length, and arbitrary secret assignments are reasonable for a structural lemma. No theorem ties the three public parameters to the same serialized key, proves a byte-string parser inverse, or implements BLAKE3 flags, addresses, KDFs or PRF halves. `foldTree_merge` is a theorem about an abstract addressed node function; the **specification**, not the Lean kernel, makes each such operation one BLAKE3 compression.
- **The hottest-leaf comparison is mislabeled.** `print_orientation` chooses the largest \(r\) with at least one *expected bin of exactly that load*. That is not the median maximum. In the paper’s own Poisson approximation at budget, the expected number of bins of load exactly 10 is about 0.90; including higher loads gives roughly a 60% chance the maximum is **at least 10**. Label 9 as an illustrative load. The routed `~2^-160.96` calculation averages the **ceiling** \((r/D)^k\) over a truncated Poisson sum. With independent ideal openings the expected conditional covered fraction is instead \([1-(1-1/D)^r]^k\). The difference at low load is small; calling the former an actual hit probability is still wrong.
- **Scope of hash claims.** `KDF_SALT` is a fixed-length **two-block** call. `H_SALT` returns a 192-bit truncation. Replace “multi-block BLAKE3 is used only at full 256 bits for variable-length message hashing” with the accurate invariant: **all public 128-bit node hashes use one compression**. `H_MSG2` is not keyed by a secret at an opened leaf. Failure of an assumed property need not imply the corresponding converse attack in §5.3.
- **Costs and units.** 5,752 B is 5.752 kB or **5.617 KiB**, not 5.75 KiB. The corrected 0.40 EB storage figure is consistent. The \(2^{42.01}\) WOTS addresses, \(2^{52.57}\) chain-step inputs and \(2^{57.91}\) FORS leaves count the virtual address space, not repeated simulator evaluations or necessarily public targets. “128-bit tree floor” should be “128-bit output width”; it is not a lower bound on classical work and certainly not on quantum work.
- **Timing and comparisons.** Public-data-dependent work in a *released* signature is a useful observation, not a signer side-channel audit. Withheld outputs, intermediate chain states, buffer erasure and physical leakage remain outside it. The old \(4\times66.6\,\mu s\) encoding cost is an isolated baseline, not a measured net latency improvement between otherwise identical five-layer verifiers. “Zero-abort” means no algorithmic rejection sampling in a fault-free run; the specified signer does abort on self-test failure.

## Round-3 Regression Checklist

| Round-3 issue | Round-4 assessment |
|---|---|
| Absent WOTS coordinate, hypothetical comparison message, existential collision anywhere | **Structurally fixed.** Actual `some` witnesses, fixture values and definite fold/climb traces survive in the conclusion. Single-step chain extraction and its game interpretation remain open. |
| Used versus unused address | **Correct index and logical split.** Not a reduction and not a primitive-node exposure classification. |
| Impossible or hypothetical encoding; fixture satisfiability | **Fixed.** Concrete checksum, actual tree/auth constructors, honest completeness and an inhabited concrete suite. The dummy suite witnesses logic, not cryptography. |
| Transcript and FORS provenance | **Substantially fixed.** `ValidRecord` pins selected secrets, paths, lengths, subset and hypertree data. `unopenedSecret` names a real selected coordinate and the actual honest secret. |
| Subset simulator root and two-stage salt collision | **Root cycle fixed; derived-key collision recognized.** Mixed replay schedules, public prequeries, honest routing and adaptive coverage still need a coupling. |
| Static versus adaptive claims; final output trial; multi-user oracle addresses | **Partial regression.** The status table disclaims full EUF-CMA, but the abstract and comparison table overstate the static result. The output-trial qualification was lost; effective-key aliasing is disclosed, not bounded. |
| Pointwise occupancy arithmetic, signature storage and distinct-address counts | **Fixed in substance**, subject to the distribution and “typical maximum” qualifications above. |
| Faults, disclosed `opt_rand`, and interoperable addressing | **Substantial improvement.** Public `opt_rand` is no longer confused with secret `K_salt`; roles, halves, parent heights, index slicing and suite tag are specified. The predictable-RNG exception and shared-\(R\) fault check still need repair. |

## What is genuinely strong

The design now has a compact, checkable core: one fixed wire format, a simple checksum with the right direction of security, fixed-shape folds, explicit secret addressing, and a cost model from which another reader can derive the headline integers. The Lean development preserves honest input provenance where the predecessor discarded it. The paper also correctly identifies coherent off-path faults as a limitation of self-verification and expressly disclaims a full QROM reduction.

I would **retain the protocol as a research candidate**. No packet-format change follows from this review. The priority is to publish three distinct results under three distinct names: **structural classification**, **ideal static occupancy/search bound**, and **reported prototype measurement**. The first two do not yet compose into a security bound for adaptive UFORS-42.
