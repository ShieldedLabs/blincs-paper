# Round-6 referee report — BLINCS

**Verdict: Major Revision. I would not accept the paper with Theorem 2 stated as proved.**

The strongest contribution is the separation between **structural forgery classification** and **the probability of covering a fresh FORS challenge at an adversarially chosen address**. The occupancy argument is useful, and the Lean development does substantially more than check parameter arithmetic. The blocking problem is the bridge between those results and the claimed adaptive bound for a **single** keyed random oracle. One stated bad-event bound is false, the displayed game-hop numerators do not add up, and several independence claims need a different proof.

These are defects in the **claimed reduction**, not evidence of a practical forgery. I see a credible route to a repaired classical theorem without changing the 5,760-byte format. I would prioritize that over a new parameter set or another benchmark.

**Review scope.** I inspected the three supplied sources. Citations below use section, theorem, constructor, function, and exact source expressions. I did not run Lean, the Python checker, or the benchmarks, and did not independently verify external cryptanalytic records.

## Fatal/blocking issues for the current theorem

### 1. High — \(G_1\)'s `Bad_sk` includes collisions that do not have its claimed probability

**Citation:** `BLINCS_PAPER.md` §4.2, \(G_1\), “any two keys among \(\{\text{sk_seed},\text{vk},\text{pk_key32},K_{\mathrm{salt},1},\ldots\}\) collide”; compare §2.2, “Even in the degenerate case `root = 0^16`.”

* `vk = pk_seed || root` and `pk_key32 = pk_seed || 0^16`. Their equality is exactly `root = 0^16`, a **128-bit** event in the ideal fixture, not a 256-bit key collision. Their tagged calls remain disjoint, so **remove this pair from the bad event** rather than pay for it.
* `K_salt` is indexed by **distinct `opt_rand` values** for a fixed key, not by signing calls. If two calls use the same `opt_rand`, their `K_salt` values are equal by definition. This is intended reuse, including when the messages differ. It must not be counted as a collision between independent samples.
* Conversely, `K_salt == K_1` is a potentially relevant alias: both roles hash **arbitrary raw messages with no tag**. An honest internal call can cause an overlap; an adversary need not first query under the secret key. The displayed `Bad_sk` list omits `K_1`. \(G_2\)(c), as written, is not a ledger covering this equality in **both creation orders**, or `K_1 == sk_seed`.
* State the key-generation distribution in the theorem. A bound for guessing `sk_seed` requires an independently uniform secret seed, not merely execution of the deterministic algorithm `KeyGen(sk_seed, pk_seed)`.

**Fix:** Write an alias table indexed by **role and distinct defining input**. For each role pair, specify whether disjoint encodings suffice, shared evaluation is intentional, or the later draw triggers a bad event. Include honest internal calls and the final verifier. A birthday bound over a list of role names is not a substitute.

### 2. High — The \(G_0\to G_2\) arithmetic is wrong even if all component bounds are granted

**Citation:** §4.2, displayed `Bad_sk` bound, `Bad_prog` clauses (a)–(d), and “Combining … yields.”

Set \(n=q_s,\ h=q_h\), and express numerators over \(2^{256}\). The manuscript's own ledger is:

| Source | Numerator |
|---|---:|
| \(G_1\) | \((n+1)h+\binom{n+1}{2}+2(n+1)\) |
| \(G_2\)(a),(b) | \(2nh\) |
| \(G_2\)(c) | \(n(h+n+2)\) |
| \(G_2\)(d) | \(nh+\binom n2\) |
| **Sum** | **\((5n+1)h+2n^2+4n+2\)** |
| **Claim** | **\((4n+1)h+3n^2+3n\)** |

The sum exceeds the claim by \(nh-n^2+n+2\), positive, for example, whenever \(h\ge n\). This discrepancy occurs in nontrivial parameter regimes; it is not rescued by capping advantage at one. A sharper proof could share charges among query classes, but no such argument is given. `verify_ufors_math.py` does **not** check this ledger.

**Fix:** Rebuild the ledger after correcting the event definitions. Give per-draw target counts and sum them symbolically. Add regression checks for \(q_s=0,1\), repeat-only schedules, and \(q_h\gg q_s\). Do not merely replace the printed numerator by the sum above: the summands themselves need repair.

### 3. High — Fresh-message and fresh-subset arguments switch silently from the single RO to typed oracles

**Citation:** §4.2, Event 1, “\((K_1^*,M^*)\) is never programmed in \(G_2\)”; Event 6, “every fresh adversarial query … draws an independent uniform … value.”

\(M^*\ne M_i\) proves that the final input is not an honest **message-programming** input. It does not prove that it is not an honest **subset-programming** input. In the stated oracle model, if \(K_1^*=\mathrm{vk}\), a fresh raw message can have exactly the byte encoding of a programmed `0x05` input. Similarly, \(K_1^*=\mathrm{pk\_key32}\) brings raw-message evaluation into the tree oracle's namespace. The forged salt may be adversarially selected, and the final `KDF_MSG` call may be its first evaluation. A bound only for keys drawn during signing does not settle this issue.

Also, the output at the adversary's *selected final input* is not necessarily uniform conditional on that selection: the adversary may already have seen it. The intended argument is a union bound over **first evaluations**, including any first evaluation by the verifier, not a uniform draw at the selected input.

**Fix:** Prove the main argument first for role-separated ideal functions. Then give an explicit coupling to the one-RO byte specification. In that coupling, account for adversarial and final `KDF_MSG` evaluations whose outputs enter incompatible namespaces. Do **not** abort on every collision between adversarially generated keys: most such collisions have no bearing on programming or on an honest target.

## Further numbered findings

### 4. High — The presampled table fixes an upper envelope, not the actual final opened sets

**Citation:** §4.2, Event 6, “This fixes the exact final opened FORS set”; \(G_2\), “without consuming slot \(i\).”

An adaptive adversary can stop, repeat a query, or receive a replay. Thus \(\mathcal T\) alone does not determine the actual final transcript. What it fixes is
\[
\bar C_t(j)=\{\tilde x_{i,t}:\tilde J_i=j,\ 1\le i\le q_s\},
\qquad C_t^{\rm actual}(j)\subseteq\bar C_t(j).
\]
**This inclusion is sufficient for Event 6.** It is not sufficient to identify which secrets remain unopened for Event 5.

In the separated game, an early query at an unopened \(J\), **even one guessing the correct \(K_J\)**, is an ordinary background subset trial against \(\bar C\). If a later honest slot must program that exact input, charge the programming conflict. If the eventual forgery uses an honest \(\mu_i\), it is not the fresh-\(\mu\) coverage case. No independent “guess any \(K_J\)” penalty is needed for this argument. Repeated visits to the same \(J\) intentionally reuse \(K_J\); equal \(K_J\)'s at **different** \(J\)'s do not alias subset inputs because \(J\) is encoded.

Use separate counters for **novel `(opt_rand,M)` pairs** and **consumed table slots**. Memoize a novel pair even if its sampled salt causes a same-message replay. Different messages with equal salt genuinely can share \(K_1\) without sharing the raw-message input; this part of the design is sound. To justify clause (b)'s \(q_h\) count, show why a prior raw query identifies at most one relevant prior distinct salt until the appropriate key-alias bad event.

**Fix:** Prove a first-bad coupling on an unconditioned probability space, padding with unused slots. Do not condition the background oracle on “no future programming conflict.” If simplicity matters more than the headline, abort on collisions between **fresh salt draws**: at full single-user budget this costs less than \(2^{-177}\). Exact pair replays need no fresh draw.

### 5. High — The chronological DAG proof is incomplete; an eager honest-fixture proof is cleaner

**Citation:** §4.2, Events 2a–2c, 3, 4, Case B, “if \(x_{\rm hon}(t)=x_j\), that input was not differing—it is already captured by Event 2d or Event 5!”

The last implication is false. Querying the honest input of a public Merkle node need not recover any secret. And if one prequery is the honest input, **another** prequery at the same tweak can still be a differing-input merge. The chronology also needs to distinguish “first evaluated by the signer” from “first evaluated by anyone.” Conditioning on an adaptively selected history of predecessor evaluations is not itself a deferred-decisions proof.

There is a short repair worth making central to the paper. In the role-separated game:

1. Generate the finite honest DAG in topological order. At each unique tweak \(t\), form its honest input \(x_t\) and independently sample its honest output \(y_t\), with the appropriate full output and truncation.
2. Define the public oracle at \(x_t\) by that label, and elsewhere by an independent background table.
3. For the **merge lemma only**, one may even give the fixture to the adversary. Conditional on it, the first evaluation at each differing input has probability \(2^{-128}\) of hitting its tweak's designated target. Repeats add no trials.

This explains why querying ancestors or descendants adaptively does not buy a birthday factor or a tree-size factor. It requires a unique honest input per serialized tweak and a proof that the rest of the simulation does not expose uncharged background evaluations in these domains. There are **six merge predicates across five public hash domains**, not five predicates. A sharper purely structural verifier count is
\[
C_{128}=367+\sum_{\ell=0}^4 v_\ell\le 7{,}297,
\]
independent of message length. The two preamble calls and raw message hash are not 128-bit tree calls.

### 6. High — The WOTS cut needs a joint simulation and an explicit verifier first-bad argument

**Citation:** §4.2, Event 2d; `Ufors.lean`, `EarlierHonestState`, `HtEventSplit`, `ValidRecord`, `htEvent_split_used_unused`.

The key favorable fact is stronger and simpler than the prose: **at each WOTS address there is one canonical value to sign**. At layer zero it is the address's honest commitment; above layer zero it is the designated child-tree root. Repeated honest uses do not release signatures on different values. At an **unused** address, however, Lean compares to this *canonical hypothetical value*, not to a root previously signed in the transcript. The paper's Theorem 1 wording “honest signed root” misses this branch.

A unique position tweak explains why a single oracle query guesses at most one designated prefix state. It does not by itself prove that the state is hidden from all other layers, or that the final verifier contributes only 120 guesses. The final verifier makes intermediate chain calls as well as reading 120 start elements.

**Fix:** Jointly sample the honest chain labels and construct the canonical cut positions from FORS commitments and lower-layer public tree fixtures. Show that the information determining all cuts and all released suffixes does not expose the selected strict-prefix labels in the cut game. Simulate honest prefix construction privately. For final verification, either charge all relevant verifier calls conservatively, or prove the sharper statement **outside the already-charged merge event**: a walk that first joins an honest prefix after a differing start must have made a differing-input merge. Use first-hit probabilities, not a claim of conditional uniformity after observing failed guesses. I see no inherent need for a factor \(64\), but the printed \((q_h+120)/2^{128}\) is not established by the paragraph as written.

### 7. High — Event 5 needs adaptive disclosure, not retrospective decoupling

**Citation:** §4.2, Event 5, “Decouple all unopened `FORS_LEAF` outputs”; `Ufors.lean`, `ForgeryEvent.unopenedSecret`, especially `hun`.

Whether a leaf remains unopened is a property of the actual stopped transcript. Conditioning on that retrospectively can bias the adversary's view. In particular, a leaf in an unused tail slot of \(\mathcal T\) may still be **unopened** in Lean's sense.

**Fix:** Presample a secret and a public leaf label at every address. While the address is hidden, answer public queries from the background table and record a bad event for an exact secret query. On disclosure, install the honest point consistently; until a prior exact hit there is nothing to overwrite that the adversary has observed. After disclosure the address is no longer eligible for Event 5. This gives a direct path to a per-address guess bound plus 15 final candidates, without conditioning on the adversary's future opening decisions.

### 8. High — The multi-user EUF-CMA extension is not a corollary by substitution

**Citation:** §4.2, “replace \(q_s\) by \(Uq_s\) in the 256-bit terms”; §4.1, \(B_{U,\alpha}\).

The multi-user **occupancy** union bound is fine. The multi-user **game hop** has \(U\) long-term secret keys and multiple public namespaces even before the first signing query. For example, substitution at \(q_s=0\) leaves the single \(q_h\) secret-key-guess term unchanged; it does not express a guess against \(U\) seeds. There are also cross-user raw-key aliases. The `pk_seed` birthday term is a legitimate sufficient abort for shared tree namespaces, approximately \(2^{-49}\) at \(U=2^{40}\); it is not a proof of the rest.

**Fix:** Retain the multi-user occupancy table. Mark the full multi-user theorem open until there is a game specifying the global query budget, adaptive choice of target user, number of final verification attempts, and per-role alias accounting.

### 9. Medium — The static quantum lemma is defensible with a tighter experiment definition

**Citation:** §4.3, Theorem 3, “oracle for the unprogrammed subset hash”; output \((u^*,j^*,\mu^*)\).

Specify that the domain excludes the honest programmed entries, or explicitly reject those entries at output. Otherwise an already opened challenge is marked by construction. Also say that the static transcript-generation experiment does not leak or select on the remaining background table. An arbitrary classical transcript sampled adaptively with access to that table is not interchangeable with this experiment.

With those definitions the hybrid works: conditional on the fixed labels and cover sets, sample independent mark bits with probabilities \(p_x\), and independent unmarked baseline outputs. The baseline algorithm's query magnitudes are independent of those bits; telescoping and the root-probability triangle inequality give \((2Q+1)^2p_*\). Handle \(p_*=1\) trivially rather than resampling outside an empty complement. This is a **static search lemma**, not a QROM signature theorem. The paper correctly draws that boundary in §4.3; preserve it in the abstract and decision guide as well.

### 10. Medium — The Lean result is meaningful, but the prose overstates its byte-level scope

**Citation:** `Ufors.lean`, `abbrev Hash32 := Nat`, `structure Oracles`, `VerifySpec`, `honestSig`, `ufors_fresh_message_classification`, `dummyOracles42`; `BLINCS_PAPER.md` §3, “abstract oracle injectivity.”

* `hMsg` is one abstract function, not a verified composition of `KDF_MSG` and raw `H_MSG`. `hSubset` returns a list; its length and range are hypotheses or verifier conditions, not a verified bit extractor.
* Keys, messages, and digests use abstract naturals in several interfaces. `pkKey`, `vk`, and `root` are separate arguments. There is no byte parser, no proof of the relation `vk = pk_seed || root`, and no proof of injectivity of the concrete tagged serializers.
* The classification does **not** require injective hash oracles. `dummyOracles42` is deliberately constant. Distinguish digit-encoding injectivity, logical address separation, and byte-serialization injectivity.
* `honestSig` takes a supplied salt; it does not verify hedging or memoization. `earlierHonestState_honest_false` discharges a same-value structural predicate, not a hidden-state probability. The `Signature` comment still says `R` is 24 B, though `Salt32` is correct; the header mentions nonexistent `KDF_SUB`.

**Fix:** Call this an abstract structural refinement target. Add a small byte-to-oracle instantiation, ideally proving fixed-field packing injective on valid parameter ranges. `check_address_encodings()` currently tests selected boundary indices; it is not that universal proof.

### 11. Medium — Core costs are internally consistent; the mean and the 66-bit sketches need corrections

**Citation:** §2.3; §6.1; §7.4 Table C; `verify_ufors_math.py`, `exact_checksum_step_stats`, `verify_ufors5_suite`, `verify_comparator_sketches`.

* The exact uniform-input WOTS mean is **705.3046875**, not `705.302…`. The message digit sum has mean 663; the checksum has mean 723 and uniform residue modulo 64. Thus \(E[v]=1386-63(723-31.5)/64\). The displayed one-decimal sign and verify means survive the correction. Label them **model means**, not expectations for every fixed key or message distribution.
* The 5,760-byte offsets, 23-node WOTS fold, 15-node commitment fold, 25,362,431 keygen count, and cached-sign cancellation of \(v_4\) agree across the formulas. Explicitly label the headline signing counts **cached** everywhere the cache is called optional.
* The \(b=66\) sketches **cannot use the stated `le64(J)` or `le64(mu[0..8])` routing rule**. Bottom-layer `kidx` also needs more than 64 bits. The checker verifies sizes and occupancy at \(b=66\), not a valid serializer. Define wider address fields and extraction, give the sketches separate suite identifiers, and recompute input lengths. A few extra address bytes can still fit within the Keccak rate; the literal “≤60 B” premise does not carry over unchanged.
* “One permutation” needs an explicit sponge input convention. Fixed-width key concatenation can fit; it is not automatically the cost of KMAC or another framed keyed API. SHAKE128 is also not the exact primitive of SLH-DSA-SHAKE-128s. “Matched budget and primitive **family**” is accurate.

### 12. Medium — The fault and leakage table contains operationally important errors

**Citation:** §5.1, rows “Transient hardware fault” and “Timing / cache / power side channels”; §2.5, `Sign` steps 4–7.

Changing **only the layer-3 root value passed to layer 4** does not ordinarily produce a verifying signature. A fault-free verifier reconstructs the original layer-3 root from the unchanged lower signature. The dangerous case is a **coherent faulty lower construction** whose transmitted lower material reconstructs the different root actually signed above. Distinguish these cases. One faulty release is not necessarily two distinct releases, nor does WOTS reuse automatically imply arbitrary forgery for all \(2^{28}\) descendant addresses. That number describes subtree scope, not demonstrated attack success.

The statement that all `FORS_LEAF` inputs become public is also false **for signing**: forest construction hashes 61,440 leaf secrets and releases 15. Only the verifier's selected leaf inputs become public. This distinction matters for power analysis and erasure.

**Fix:** State the fault model, the consistency condition for a verifying faulty release, and what independent double signing shares. It needs the **same** `opt_rand` and stable message for byte comparison, but genuinely independent recomputation of the material whose fault it is meant to detect. A common corrupted cache or bypassable release gate is outside that guarantee.

### 13. Medium — The BLAKE3 and competitor safety rankings do not follow from the evidence

**Citation:** §§1.1, 5.2 rows 1–9, 7.1–7.5.

* The subtractions \(64-39=25,\ 24-5=19,\ 7-2=5\) are arithmetic, not a comparative security metric. Even the paper's own fractions rank Keccak above BLAKE3. An **exploratory target** and a published collision result are not the same evidence. Cite dated primary results and identify collision model, variant, initialization freedom, complexity, and achieved rounds. The relevant BLINCS properties are not free unkeyed collisions anyway.
* §5.2 is best presented as **which idealized properties the proof uses**, not an exhaustive concrete reduction to BLAKE3. A public BLAKE3 key does not give a secret-key PRF guarantee. Marginally uniform outputs need not be independent on adaptive inputs. A conditional routing cap is stronger than a marginal bias statistic. Failure of a sufficient property does not automatically give a forgery; in particular, one inverted WOTS step need not suffice.
* Excluding `R` from `H_SUBSET` removes an **independent knob at fixed \(\mu\)**. It does not make the subset independent of salt: changing `R` changes `K_1` and hence \(\mu\). Also, `KDF_SALT` is a 96-byte multiblock call, contrary to §5.2 row 8's parenthesis.
* Drop “strictly safer” and “ZERO IMPACT” as concrete comparative conclusions. One-compression nodes are a precise implementation property. They do not dominate a multiblock construction in security; BLINCS itself spends **23** separate compressions on a WOTS fold versus the quoted **10** for a single SLH-DSA-B `T_35`.
* Compare against the actual ITSR games and bounds in the cited scheme versions. Using an ITSR formulation is not equivalent to assuming a forger targets an average leaf. Similarly, lack of a new explicit BLAKE3 tag does not imply lack of domain separation in a construction carrying typed `ADRS` fields. Distinguish standardized SLH-DSA from experimental SLH-DSA-B, and note that pure SLH-DSA verification already reads the message once.
* The ML-DSA and FAEST byte/timing tradeoffs are informative. “Unlimited” should mean **no analogous FORS occupancy cap**, not unconditional unlimited use. “AES-only” is inconsistent with the paper's own FAEST hash/Fiat–Shamir column. For leanSPHINCS, name a specific variant and source before attributing a proof assumption or failure mode to it.

### 14. Low — Benchmark provenance matters more than headline ratios

**Citation:** §6.2, Cortex-M33 footnote, “the final … build executes 1 fewer compression”; Appendix A.3 receipts; §7.2–7.3.

The fixed overhead dropped by one; the **actual vectors** did not uniformly drop by one. The old/new listed 64-byte verify counts are 3,521 and 4,087: the changed transcript changes chain lengths. Report the QEMU figures as measurements of the **earlier suite**, including in the abstract, or rerun the final suite. A shared host does not isolate construction speed from scalar versus fused SIMD implementation, cache policy, or signing budget. The same-primitive intrinsic table is the right complement, not a reason to project measured speedups onto an optimized competitor.

## What is solid

* **The occupancy calculation.** For a fixed address visited \(r\) times, each partition exposes at most \(\min(r,D)\) entries. Applying Abel summation to the maximum-load tail is a valid conservative way to grant worst-address choice. The `130.04` figure is correctly interpretable as a floor on the negative log of **one upper bound for one trial**, not whole-scheme security.
* **The structural decomposition.** `ufors_fresh_message_classification`, the concrete checksum antichain, the two binary folds, and the distinction between a differing-input merge and exact earlier-state recovery are valuable. They identify what the probabilistic proof actually has to bound.
* **The principal engineering invariants.** The specified verifier can consume the raw message once; the fixed public tree inputs fit a single BLAKE3 compression; the wire layout has no transmitted address or salt-dependent padding; and the cost formulas expose the cache and WOTS tradeoffs.
* **The model boundary.** The static quantum search result is not an adaptive QROM EUF-CMA proof, and the keyed-RO theorem is not a standard-model theorem about concrete BLAKE3. The manuscript explicitly recognizes both distinctions.

**Recommended revision:** Keep the design. Rewrite §4.2 as four independently reviewable lemmas: **typed-oracle fixture and merges; adaptive hidden-state disclosure; padded-table coverage; typed-to-single-RO coupling with an exact ledger**. Accept a slightly looser verifier or 256-bit term if it shortens the proof. A defensible bound with the same dominant scale is worth considerably more than the current exact constants.
