# Round-5 referee report — UFORS-42 Draft 5.1

**Verdict: Major Revision.** I would retain the wire format as a research candidate. I found no conflicting fixed-address encodings in the specified single-key suite, no error in the checksum direction or the Abel bound, and no forgery against the mandatory hedged construction. The Round-4 changes to the Lean theorem are substantive.

I would not accept a claim of adaptive or post-quantum unforgeability. The most important remaining issue is **which randomness is still independent after fixing an adaptive transcript**. The routing lemma correctly bounds loads under a conditional routing hypothesis. The static search argument correctly prices a fresh search against an independent background oracle. Neither result establishes that the real signing game has those two properties together. Several passages, particularly on replay, frozen randomness, and weakened Pass 1, still draw conclusions that would require that missing theorem.

There is also a positive result: **the quantum search inequality for the *strictly static* experiment need not remain conjectural**. A short direct proof is given in Finding 4. It isolates the genuinely hard QROM problem: constructing that experiment from adaptive signing and a shared keyed oracle.

**Scope.** I inspected the five supplied sources. I did not execute Lean or Python, inspect a built PDF, or independently reproduce the benchmarks. `SIMD_M33_REPORT.md`, the implementation sources, vector receipts, raw measurements, and `ufors.bib` were not among the supplied files. I distinguish source-level checks from the authors’ reported executions. References below use section, table label, or exact declaration name.

## Round-4 closure audit

| R4 finding | Round-5 assessment |
|---|---|
| **1. Salt sampling is not leaf sampling** | **Closed as a correction to the arithmetic claim.** `UFORS_PAPER.md` §4.4 now gives a valid conditional hypothesis and counts novel openings. **Not closed as a routing result for the scheme.** In particular, “conditioned on the key” needs a precise meaning in frozen-randomness mode. |
| **2. Salt quarantine is not adaptive subset security** | **Mostly closed.** The final unqueried trial, same-leaf freshness, late coverage, and static/quantum qualifications are now explicit. The replay claim in §§1.3 and 5.3 still overlooks `subsetCover` itself. |
| **3. WOTS walk equality is not a single-step SPR** | **Closed structurally.** `walkChain_merge` localizes a differing-input merge; `WotsEvent` separately covers equality to the actual earlier honest state. `HtEventSplit` tags the correct signing address. No PRE/SPR reduction follows merely from the tag. |
| **4. Honest-false and digest-freshness overclaims** | **Closed in the exported predicates and substantially in the paper.** `msgTarget` and `subsetCover` have the right leaf and honest-key conditions. The opening comment of `Ufors.lean` still says “honest-false regression theorems for every event predicate.” That remains false. |
| **5. Public derived keys and user labels** | **Acknowledged, not solved.** The same-\(J\) alias term has the right scope for distinct honest keys and independent ideal KDF outputs. There is still no common keyed-oracle game covering raw messages, cross-role aliases, and registration. |
| **6. Predictable randomness and shared-fault checks** | **Operational fix accepted.** Mandating hedging, independently rederiving \(R\), protecting the release path, and treating the prefix CV as secret are appropriate. Mixed replay schedules and shared cached faults need minor specification work. |
| **7. Crediting the checker and measurements** | **Mostly closed in the paper’s wording; measurement closure not independently verified.** Four M33 rows, a timing window, stack exclusions, and the CPI assumption are now reported. The checker is properly described as arithmetic on declared layouts. Some artifact headers and regression checks still lag the paper. |

Thus “resolves every Round-4 finding” in `UFORS_PAPER.md` §7 is too broad. “Corrects the structural defects and narrows the claims; the identified reductions remain open” is accurate.

## Critical and major findings

### 1. Major — The 15-call taxonomy is sound at the tagged-input level, not globally injective at the oracle level

**References:** `UFORS_PAPER.md` §3.1; `ufors.tex`, `tab:hashes` and `fig:folds`; `verify_ufors_math.py`, `CALLS`, `check_layouts`; `Ufors.lean`, `Oracles`, `foldStep`, `forsRoot`, `layerIdx`.

There are **12 tagged calls and three untagged calls**, not 15 disjoint domains by construction. My address audit is:

| Calls | Result |
|---|---|
| `01 PRF_PAIR`, `0B PRF_KEY` | Distinct tags. Within `PRF_PAIR`, FORS uses `(FF,00,J,g>>1)` and WOTS uses `(layer,01,kidx,c>>1)`. Adjacent secrets intentionally use the **same call**; the secret identifier includes the output-half bit. |
| `02 FORS_LEAF`, `05 NODE` | `FORS_LEAF` binds \(J,g\). For a FORS parent at child height \(h\), its index is \(t\,2^{11-h}+\lfloor x/2^{h+1}\rfloor\); at \(h=11\) this is still \(t\). No partition number is lost. FORS and hypertree `NODE` are separated by layer `FF` versus `0..4`. |
| `03 CHAIN_STEP`, `04 WOTS_OTK_NODE` | At fixed layer, \(kidx=2^{h_\ell}tr+lf\) is injective. Chain and position distinguish steps; height and pair index distinguish L-tree calls. At length 3, height 3 hashes pair 0 and **does not hash** the promoted third node. Height 4 hashes the remaining pair. No tweak is consumed by promotion or accidentally reused. |
| `0C H_COMMIT_NODE` | Separate tag, \(J\), height, and pair index; fixed ordered leaves \(K_J,r_0,\ldots,r_{14}\). No overlap with the WOTS fold or Merkle `NODE`. |
| `06 KDF_SALT`, `08 H_SUBSET`, `09 KDF_MSG1`, `0A KDF_SUB`, `0D KDF_MSG2` | Distinct tags and unambiguous fixed-width layouts. `KDF_SALT` is two blocks; the other four are one compression each. The actual `H_SUBSET` oracle address includes **effective key**, encoded \(J\), and \(\mu_2\), not an external user label. |
| `H_SALT`, `H_MSG1`, `H_MSG2` | Each takes precisely raw \(M\). There is **no input-string separation** between them, or from a tagged byte string chosen as \(M\). Separation requires different effective keys or an explicit alias analysis. |

The correct invariant is *unique encoding of distinct logical tweaks within the intended tagged domain*, not global uniqueness of every invocation. Rebuilding the same node intentionally repeats its tweak. Different inputs can have equal outputs. Across users, equal `pk_seed` repeats the public tree domain; reuse of `sk_seed` repeats `PRF_PAIR` secrets at equal addresses even if `pk_seed` differs.

This matters in the chosen-root game. For example, registration of `root = 0^16` makes `vk` **identically equal** to `pk_key32`. This is not a demonstrated collision of hash inputs—the relevant fixed tags still differ—but a proof that aborts on *any equal keys* and charges a \(2^{-256}\) accident is wrong in that game. Conversely, equal `K_sub` at **different** \(J\) does not alias `H_SUBSET`, because \(J\) is in its input.

**Minimal fix:** specify the oracle identity as `(mode, effective key, input bytes)`. State which deterministic aliases are harmless by input separation, which need a probability charge, and under which key-generation or registration policy. Add serialization tests for parent heights, PRF halves, maximum indices, and the odd promotion; `check_layouts` checks none of these encodings.

### 2. Major — The public KDFs and multi-chunk hashes require a model, not another secret-key PRF assumption

**References:** `UFORS_PAPER.md` §§1.2, 3.2, 4.1–4.2, 4.5–4.6; `ufors.tex`, `sec:assumptions`, `sec:subsetgame`.

I see no demonstrated BLAKE3 multi-chunk shortcut here. Neither do I see a reduction from ordinary BLAKE3 PRF security to the required public interfaces. Anyone can evaluate BLAKE3 under `vk`, the observed \(K_1,K_2,K_{\rm sub}\), or an arbitrary candidate key. Unlike an abstract tweak in a tweakable-hash game, a derived key is a **value in the same key space as the other roles**.

A random oracle on `(key, complete message)` is a coherent *idealized model*. It is not the same as a public BLAKE3 compression function with chunk counters, chaining values, parent compressions, and root flags. “Every chunk is domain-separated by `vk` and \(R\)” in the TeX pipeline discussion should read “each keyed hash uses the derived key for this message pass.” The former wording suggests independently labeled internal calls and unconditional key separation. Also bound total message blocks: counting only whole-message trials makes a concrete variable-length target-security statement incomplete.

The paper’s \(2^{42}\binom U2/2^{256}\) is a reasonable **same-\(J\), cross-user `K_sub`** union bound under its stated independent-output assumption. It is not a bound on all cross-role aliases, all chosen keys, or all internal CV coincidences. Likewise the `pk_seed` birthday probability is not a forgery probability.

**Minimal fix:** choose one primary theorem model: honest key registration and a shared ideal keyed-string oracle is a reasonable start. State a separate set of assumptions, or a separate theorem, for public BLAKE3 instantiation. Keep the two-pass construction if desired: it gives a precise forced route and an honest-leaf-key-dependent digest. The present proof does not establish that it is necessary, or quantify its gain over a simpler design.

### 3. Critical to a security theorem — The occupancy proof is correct; the requisite conditioning for the signer is not established

**References:** `UFORS_PAPER.md` §§4.2, 4.4–4.6, 5.1; `ufors.tex`, `lem:occupancy`; `verify_ufors_math.py`, `exact_binom_tail_ub`, `exact_abel_fors_bound`, `exact_floor_neg_log2_x100`.

For a fixed key label, leaf, and \(r\) specified novel-draw slots, sequential conditioning gives probability at most \(\alpha^r\). Union over slots, leaves and users gives the displayed tail; independence across users is not required. For \(p(r)=(\min(r,D)/D)^k\),
\[
\mathbb E p(M_U)=\sum_{r\ge1}[p(r)-p(r-1)]\Pr[M_U\ge r].
\]
At cutoff \(R\) the residual is at most \((1-p(R))\Pr[M_U\ge R+1]\). The Python implementation uses exactly that indexing, caps the earlier tails at one, and checks the hundredth-bit floor against both adjacent integer powers. I find no mathematical error here. The numbers are floors for **this upper bound**, not exact occupancy probabilities.

Three distinctions are necessary:

1. Under fixed concrete functions, **fixed full secret key**, and frozen `opt_rand`, the next route for a specified new message is deterministic. Its conditional probability is not bounded by \(1.1\,2^{-42}\). The intended conditioning is on a specified adversarial view in a hybrid with deferred secret randomness, not on the realized entire key and functions. This does **not** disprove the abstract lemma; it precludes that literal application.
2. Define novelty as the first call on a distinct salt-function input, accounting for the two-stage KDF and exact replays. Do not condition a draw on having produced a new route, digest, or index. Specify a memoized oracle for **mixed** schedules, not just “fresh randomness” and “constant randomness” as two examples.
3. Even a perfect load-tail result does not imply that the residual `H_SUBSET` oracle is independent of an adaptively selected final transcript. Previously queried candidates can become covered later. The needed domination is by independently presampled **final opening arrays**, not by the marked fractions seen when each query was made.

There is a concrete cost to loose bad-event accounting. Aborting on **any** honest salt repetition at budget introduces a term around \(2^{-113}\), larger than the advertised one-trial subset bound. That is not a \(2^{113}\)-work forgery. It is a reason to distinguish loss in a hybrid from success in an attack, and to analyze which repetitions actually disturb the simulation.

**Minimal fix:** state the filtration: public key, view before the next signing answer, chosen message/randomness policy, and deferred coins. Give a game transition or explicitly assume routing balance in that filtration. Replace “full analysis holds” for frozen randomness by “identical inputs replay; on distinct inputs the secret-PRF hybrid remains applicable, subject to the same unproved coupling.”

### 4. Major, with a repair — A direct quantum proof works for the strictly static game

**References:** `UFORS_PAPER.md` §4.5; `ufors.tex`, `sec:static`, discussion citing Hülsing–Rijneveld–Song.

The HRS search citation is not, by itself, an application to the scheme. One must specify the address register, the full oracle answer rather than only a marking bit, which honest inputs are ineligible, and the distribution left after conditioning. But varying marked sets across leaves are **not** a fundamental obstruction in the stated static idealization.

Here is a direct argument. Fix static data \(T\). Let \(x=(u,J,\mu)\) denote a labeled address, and let the adversary query the reversible XOR oracle for the **full** random-function value. Previously opened addresses cannot win and have fixed answers. At each eligible fresh address let \(p_x\) be the fraction of full answers whose 15 coordinates are covered at that address. Assume the fresh answers are independent conditional on \(T\). Set \(p_*=\max_x p_x\le p(M_U)\).

* Sample a baseline oracle \(G\) with a uniformly **unmarked** answer at every eligible address. Independently flag address \(x\) with probability \(p_x\); at flagged addresses replace its answer by a uniformly marked answer. The resulting oracle \(F\) has exactly the required distribution. The case \(p_*=1\) is trivial.
* In the computation with \(G\), every prequery state is independent of the flags. Its expected squared query amplitude on flagged addresses is at most \(p_*\). Telescoping the \(Q\) oracle replacements therefore bounds the root-mean-square final-state distance by \(2Q\sqrt{p_*}\).
* The baseline algorithm’s output address is also independent of the flags, so its success amplitude for the *flagged-address* test is at most \(\sqrt{p_*}\) in root mean square. Triangle inequality, squaring, and averaging over \(T\) give
\[
 \Pr[\mathrm{win}]\le \min\{1,(2Q+1)^2 B_{U,\alpha}\}.
\]

This includes an unqueried final answer. The game grants free choice of the output address; any side oracle used to derive it must be fixed or independent of the residual flags. One can state the proof for finite query domains under a message-length budget.

**Minimal fix:** publish this static lemma, or an equivalent precise HRS corollary, rather than a conjectural constant. **Do not apply it after conditioning on the final transcript of real adaptive signing.** Independence of the baseline oracle and flags is exactly the step that would then be unjustified.

### 5. Major — The Lean classification is meaningful; the target-game interface is still missing

**References:** `Ufors.lean`, `encodeChecksum_no_forward_forge`, `foldTreeAux_merge`, `walkChain_merge`, `WotsEvent`, `verifyHypertree_event`, `HtEventSplit`, `ValidRecord`, `ForgeryEvent`, `paramsUfors42_classification_inhabited`; `UFORS_PAPER.md` §§4.3, 4.6.

I checked the Round-4 changes against the declarations:

* The checksum argument has the correct direction: if all forged digits were no greater, strict decrease among the message digits would require an increase in the two-digit checksum. An actual coordinate therefore requires an earlier signing position.
* `ChainMerge` follows the two states at the **same** address and position, and requires unequal inputs at a step with equal outputs. The third disjunct of `WotsEvent` instead requires the actual honest earlier state. **`EarlierHonestState` is a descriptive name, not a named Lean declaration** in the supplied source.
* `FoldTreeMerge` and `ClimbMerge` compare actual traces to the corresponding honest fixture. The base and odd-promotion cases do not manufacture a collision. `HtEventSplit` computes the right address; its used/unused distinction is logically just excluded middle, not a disclosure lemma.
* `msgTarget` now requires the same \(J\), honest \(K_J\), equal \(\mu_2\), and a different \((M,R)\). `subsetCover` requires same-leaf digest freshness and coordinate-wise honest provenance. `unopenedSecret` requires the exact secret, not merely an alternative preimage. These changes close the stated structural defects.
* The dummy-oracle theorem with an honest signature against the empty transcript proves **inhabitation**, not rarity or attacker attainability. `honestSig` also takes \(R\) as a parameter: its completeness theorem does not verify hedging. Arbitrary `Nat` digests, parameterized keys/root, and abstract subset lengths/ranges are acceptable for this theorem, not a verified byte implementation.

For a primitive reduction, give a target ledger. For example, let \(V\) be the number of distinct opened bottom leaves and \(S_\ell\) the number of distinct built subtrees at layer \(\ell\). For lower layers,
\[
S_\ell\le\min\{q_s,2^{\,b-\sum_{i\le\ell}h_i}\},\qquad S_4=1
\]
including keygen. There are \(kDV\) honest FORS leaf evaluations, \(k(D-1)V\) internal nodes, and \(15V\) commitment-fold addresses across those distinct builds. Layer \(\ell\) has \(2^{h_\ell}S_\ell\) WOTS keys, each with 1,512 step tweaks and 23 fold tweaks, plus \((2^{h_\ell}-1)S_\ell\) subtree `NODE` tweaks. Add any previously unbuilt structures needed to extract the final witness. These are **distinct fixture addresses**, not the number of publicly disclosed targets or an automatic multiplicative security loss.

A usable SM-TCR/DM-SPR/SM-PRE-style game must specify who chooses each tweak, how its honest input is generated, when the target becomes available, and what correlated data are disclosed. In particular: the two halves of one PRF output; the top cache; authentication siblings shared across queries; a released WOTS suffix versus an unreleased prefix; and an entirely unused WOTS address. The honest input to a merge may itself depend on earlier calls to the same public primitive. A theorem for independently sampled target messages does not apply by renaming these inputs “targets.”

**Minimal fix:** supply an event-to-game table with those columns and reduction losses. Until then use “differing-input merge against an honest fixture” rather than implying an established SPR advantage bound.

### 6. Major — The stated replay requirement is false even in the ideal model

**References:** `UFORS_PAPER.md` §1.3 change 4, §5.3 row “Pass-1 `H_MSG1` target-collision broken alone”; `ufors.tex`, “Weakened BLAKE3 and timing”; `Ufors.lean`, `ForgeryEvent.subsetCover`.

Reusing a recorded FORS opening does **not** require colliding the 256-bit Pass-2 digest. At the same leaf and honest \(K_J\), two distinct digests can select the same 15 indices. Only 180 output bits select the indices. For one recorded opening tuple and one fresh independent ideal subset answer, equality of those tuples has probability \(2^{-180}\), not zero. With multiple openings, coordinate-wise coverage suffices, which is the reason the paper analyzes FORS occupancy at all.

**Minimal replacement:** “Matching the route alone does not suffice. With the honest leaf key, replay can follow a same-leaf digest target collision **or** selection of already opened indices by a fresh digest.” Likewise, loss of forger-side routing does **not** imply that scheme security “degrades cleanly to \(2^{-130.04}\).” It leaves the *static subset bound* unchanged under the other assumptions.

## Minor findings and publication changes

1. **Byte commitment is overstated.** `ufors.tex`, `fig:wire` and preceding paragraph: “99.6% committed” is not a proof of byte-string uniqueness or binding. The root authenticates a verification relation; \(R\) also affects acceptance. Say which fields are salt, key, and authentication data. Draw the last 2,592 bytes interleaved, or label the graphic **byte budget** rather than wire layout.
2. **Specify extraction and signing I/O normatively.** `UFORS_PAPER.md` §§2.2, 3.1–3.3; `ufors.tex`, “Addressing”: explicitly specify the WOTS even/odd PRF half, define `low_42` on the digest byte string, and use half-open byte ranges. Signing uses three message passes **before** the two in mandatory self-verification. Source immutability must cover all five. Application context prefixes (§1.3) need unambiguous framing; a fresh salt cannot distinguish two contexts encoded as the same bytes.
3. **Clarify cache and fault assumptions.** `UFORS_PAPER.md` §§3.2–3.3, 5.2: the sign formula assumes the top cache and charges both salt blocks. Independent sign-twice runs sharing an already corrupted cached salt-prefix CV do not independently check that prefix. Recompute it from trusted inputs or identify it as common-mode state. Verifier work depends on public **message and key as well as signature**, not solely on signature bytes (§5.5).
4. **Align artifact claims with source.** `Ufors.lean`, opening comment; `verify_ufors_math.py`, module docstring, `verify_ufors5_suite`, `run_all`: both still advertise Draft 5.0. Python computes the bias floors and verifies their integer floor certificates but does not compare the 1% and 10% results to the published constants as it does for `expected_u`. Add those regressions. The docstring’s claim that floats occur only in orientation sections is false for display conversions; the bound arithmetic itself is exact.
5. **Keep numerical evidence, with the right denominator.** `UFORS_PAPER.md` §§3.3, 6; `ufors.tex`, `tab:perf`: the wire total \(24+16+15(13)(16)+5(24)(16)+42(16)=5752\), keygen \(2^{14}(1547)+2^{14}-1=25{,}362{,}431\), and cancellation of \(v_4\) in signing check out. Subtracting \(371+2c(M)\) from the four reported verification counts gives respectively \(48,50,58,60\) times 63, consistent with the checksum identity. This is a useful independent sanity check, **not** reproduction of instruction counts or timings.
6. **Edit the TeX paper around its actual theorems.** `ufors.tex`, `tab:status`, `thm:classify`, `lem:occupancy`, `tab:compare`, `sec:history`: call \(B\) a probability **upper bound** and the rounded \(-\log_2 B\) a bit **floor**. Put the static experiment immediately before its theorem. Replace “Mature NIST FIPS 205 proof” with “standardized in FIPS 205” and cite the applicable SPHINCS+ security analyses separately, identifying the variant and assumptions. Cite the precise multi-target games and quantum reprogramming results when used. Move review rounds, theorem counts, and kernel recommendations to an artifact appendix. Simulated reviews are not independent human audits; the title-page disclosure is worth retaining.

## Five-step proof blueprint

1. **\(G_0\): define the real experiment.** Start with one honestly generated serialized `vk`, public cache, bounded classical signing queries, EUF fresh-message output, a specified `opt_rand` policy, maximum message/block budget, and quantum access to the specified public primitive. Define verification and count the final output test. Extend to \(U\) honest keys separately; do not silently substitute adversarial root registration.
2. **\(G_0\to G_1\): decouple secret derivations.** Use a joint master-key PRF hybrid on tagged inputs, preserving both halves of each `PRF_PAIR`. Lazily sample per-leaf keys and per-distinct-input salt keys; memoize `H_SALT` by effective secret key and message. Preserve exact replays, including mixed schedules. Account separately for hidden-key hits, derived-key aliases, and any independent reintroduction of `PRF_PAIR` for efficient tree simulation. Give computational/query costs for each transition.
3. **\(G_1\to G_2\): couple adaptive signing to independent arrays.** Presample a full budget of honest route slots and 15-coordinate opening slots per user. Consume one slot per novel input, none on replay. Implement honest public calls consistently with these slots while retaining an independent background oracle. In a classical ROM, prove an identical-until-bad lemma for previously defined points, digest/key aliases, and conflicts. In the QROM, replace “not previously queried” by a named adaptive reprogramming or compressed-oracle lemma with explicit query-magnitude losses. Cover **already opened** leaf keys as well as hidden ones. A per-leaf load ceiling alone is not this transition.
4. **\(G_2\): extract and price the six cases.** Instantiate the structural theorem with the actual address encoding and honest fixtures. Charge `msgTarget` to a same-leaf composed target game; charge merges and exact-state recoveries to separately defined tweaked SPR/PRE or prediction games with the disclosure ledger from Finding 5. Include final extraction work and the simulator’s ability to answer signing queries embedding the challenge. Keep virtual address count, distinct evaluated tweaks, public targets, and total evaluations separate.
5. **Bound residual `subsetCover` and compose.** Dominate coverage by the final presampled arrays even for an early candidate that becomes covered later. Apply the load-tail/Abel lemma and the static search proof to the independent residual oracle. State the resulting advantage as **hybrid losses + message-target advantage + structural-game advantages + static subset term**, with resource bounds for every summand. Give ROM and QROM statements separately, and distinguish both from a concrete known-key BLAKE3 instantiation claim.

**Priority:** prove Step 3 first. The layout is already precise enough to review, and the static arithmetic can already serve as a lemma. Whether adaptive signing can be coupled to those arrays at a useful concrete loss is the result most likely to change the security assessment of UFORS-42.
