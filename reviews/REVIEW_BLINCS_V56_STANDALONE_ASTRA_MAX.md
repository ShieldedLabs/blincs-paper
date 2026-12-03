**The reduction is not sound as a whole.** The standard-model EU-CMA argument is substantially better supported than the abstract suggests it needs to be: I find no fatal error in its WOTS cut hybrid. I also do **not** find a batch-size loss in the core QROM `PRF_PAIR` argument. The main failures are elsewhere: the classical message-target argument overlooks a replay at the *derived-key* level, the BUFF proofs make false deterministic inferences about verification traces, and the corruption extension changes the set of oracle answers without redoing the message-target proof.

I reviewed the supplied `BLINCS_SECURITY_REDUCTION.md`, `BLINCS_SPEC.md`, and `check_qrom_ledger.py`. The imported `verify_ufors_math.py`, the Lean development, and execution tools were not supplied here. Below I distinguish checking formulas and proof arguments from reproducing a machine certificate.

## BLOCKING / SOUNDNESS DEFECTS

### 1. Theorem 2: a fresh context–message pair need not make a fresh raw-message query

This is a concrete missing event in §4.3, Stage B.4. Write \(D=2^{256}\). Consider one signed pair \((c,M)\) and the digest computation for \((c',M)\), with \(c'\ne c\). Even with **no direct prequeries**, the new `KDF_MSG` input can produce the installed derived key \(d_1\). Then `H_MSG` reads the **installed** cell \((d_1,M)\) and returns \(\mu_1\). It does not make a background evaluation that happens to hit \(\mu_1\).

In the separated experiment, with a new derivation input, the elementary calculation is
\[
 \Pr[\mu^*=\mu_1]=D^{-1}+(1-D^{-1})D^{-1}.
\]
The first term is the omitted mechanism. It is not a conflict **when programming the signing slot**: the second derivation can take place after signing is finished. Nor is it an alias between the six roles: both raw-message evaluations are in the *same* role, as the paper expressly requires.

The Stage B.1 number is recognizable. For example, a separation ledger with \(n+1\) private names, two public keys, \(q_c\) external keys, and at most \(q_c+n+1\) derivations gives the numerator
\[
 \binom{n+1}{2}+2(n+1)+(n+1)q_c+(n+3)(q_c+n+1).
\]
This expands to the paper's number, but these tests do not test one public derived key against another signed derived key. Stage B.4's \((q_c+1)n/D\) argument explicitly counts **background message outputs**.

A repair needs a chronological ledger for both directions: a signed derivation matching an earlier relevant derivation, and a later derivation matching a signed one, including final verification. Alternatively, mask both the digest targets and the key producers and redo the count. The displayed Theorem 2 bound might have enough slack under a different proof; summing the events actually proved does not establish it. This affects the claimed classical SUF bound in B.1 and the invocation of Theorem 2 in D.2.

### 2. Proposition 1(3): the key sampler matters

Definition 6 samples `PK.seed` and **lets the adversary choose `PK.root` after seeing the seed**. The exhibited pair is indeed a collision. The immediate implication is from CR in a game with **that same parameter-selection power**.

It is not an implication from ordinary keyed CR under a uniform 256-bit key, nor from CR only under honestly generated verifying keys. A family can be degenerate on keys with second half zero and collision-resistant on the other keys; the exceptional keys are rare under a uniform key and selectable with certainty in Definition 6. If “honest-seed keyed collision resistance” is intended to allow adversarial root selection, define it that way and remove the claim that this is the ordinary single random-key implication. Theorem 1 itself uses Definition 6 and does not need the incorrect interpretation.

### 3. Theorem B.1: the last-query cycle proof fails

There are three independent problems.

* **Wrong history for freshness.** \(q_{\rm tot}=q_c+2C_{\rm ver}\) does not count the honest `KeyGen` and `Sign` evaluations. The adversary selects its queries and the reused signature using information from those evaluations. A query that appears for the first time in the two external verification logs need not receive a fresh random answer. Excluding a SUF forgery does not erase the oracle history that generated the honest signature. Also, \(v_2\ne v_1\) does not imply \(P_2\ne P_1\).
* **Not all dependency edges are literal fields.** A 128-bit layer target is consumed by *encoding it into WOTS digits*. The target determines starting positions and which calls occur. The next call need not contain that target as \(L,R',z,s'\), or a root field. Thus the last 128-bit answer on the proposed cycle need not equal any of the claimed \(3q_{\rm tot}\) earlier fields. A cycle in a computation involving parsing and control flow is not a cycle of equal full words.
* **A commitment is not a unique opening.** Even perfectly collision-free node outputs and a uniquely reconstructed ordered commitment tree do not specify one 15-tuple of selected leaves. A full forest has many paths. One can sometimes prove uniqueness **for a previously fixed signature record** using its fixed siblings and supplied secrets. The commitment query alone does not fix that record, and the game allows selection among honest signatures after queries have been made.

These are not constant-factor objections. The proposed exhaustive trichotomy is not established. The quantum note is also a search heuristic, not a proof that a fixed choice of the other fields has a second verifying root.

### 4. Theorem B.2: two different WOTS computations can rejoin without a collision of outputs

The assertion in case 1, “the first divergence exhibits a 128-bit collision,” is false for a fixed signature. For one chain, let its supplied word be \(s\), and let the two verification starting positions be \(p<p'\). In the first trace the segment from \(p\) to \(p'\) can take \(s\) **back to \(s\)**. The second trace starts at \(p'\) with the literal signature word \(s\). From there the suffix queries are identical.

The extra segment can have distinct intermediate outputs. Its final output equals a **wire input**, not necessarily the output of any other compression query. This is consistent with no collision anywhere among distinct tree-query outputs. The checksum ensures that different targets change digits; it does not forbid returns to supplied words on changed chains. Thus a lower-level difference can disappear at a WOTS layer without the collision claimed in case 1.

The equal-digest backward argument in case 2 is much more plausible: there one can descend through typed hash producers. The bucket argument in case 3 also has a useful core, but must count **first distinct primitive inputs**, not repeated calls or an ex-post-selected set of “root queries.” An adaptive collision ledger should stop or cap groups rather than assert fresh probabilities conditional on the final maximum load. Neither part repairs case 1.

This does **not** invalidate the separate \(2^{71.5}\) birthday observation; see below.

### 5. Theorem B.3: neither the min-entropy hop nor the final top-query hop is proved

* A direct BLAKE3 root-tuple query can specify **unresolved child references**. Absence of output–output collisions does not make every such query a completed message guess at the time it is made. A later output can fill a prior input reference without duplicating an output. This is exactly the distinction the document correctly emphasizes in §4.3, Stage A. A \(q_c2^{-\lambda}\) argument needs a hiding experiment and a rule for charging **completed** candidate messages, including partial and out-of-order queries. Min-entropy of an independently sampled message is not by itself that experiment.
* The proof omits the honest tree history, yet again reasons about fresh answers after giving out an honest signature.
* “\(X_2\) was not precommitted, therefore `q_top` is new” does not follow. A new lower computation can join an earlier upper computation by hitting an earlier **input** or through a WOTS starting-position dependency. Absence of a collision between distinct tree outputs does not exclude this.
* Even the stated addition does not follow: a prior-subset-input hit charged at \(q_{\rm tot}/D\) is not “already counted” by a \(+2/D\) allowance for key collisions. A shared ledger would have to be exhibited.

I would withdraw all three classical BUFF **upper bounds** pending new proofs. This is not a finding that the three numerical inequalities are necessarily false; it is a finding that the proposed proofs of them fail.

### 6. Theorem C.1: promotion invalidates the unchanged `msgTarget` mask

Promotion can be a zero-cost **operation in the norm hybrid**: record a corruption and route subsequent queries differently in the two simulations as specified. That does not make it a zero-cost change to every later **search lemma**.

In §5.3 the proof needs uniqueness of installed producers of a message-phase target. After corruption there are newly forwarded full `PRF_PAIR` and `PRF_KEY` answers. Those full answers are **not reserved names**, and the flag bound does not exclude their equalling an uncorrupted user's signed digest. Nor does the mask \(\mathcal S_{\rm msg}\cup\{P_j,v_j\}_j\) exclude a background derivation output equal to a corrupted \(S_j\). A one-block raw `H_MSG` root has flag 27 and can have the length and literal bytes of a promoted private entry under that chaining field. Hence the claimed “only installed patch” inference can fail **off the stated flags**, without a fallback answer in the stated marked set. Counting the access as one of \(Q\) queries is not a probability bound on the output of a **forwarded** query.

A revised mask might exploit the particular flags of the promoted entries; one need not necessarily pay for every `PRF_PAIR` output. But the unchanged §5.3 proof is not such an argument.

Also specify one persistent public tree oracle across corruption. In a proof using a preplanted full virtual fixture, an unvisited tree tuple may already have been queried in superposition. “Not visited by `Sign`” is not permission to discard its old oracle answer and replace it by a different fallback. One can distinguish *unused analytical secrets* from *unchanged public oracle cells*; the appendix needs to do so explicitly. I would not claim either EU or SUF with the exact Theorem 5 bounds under corruption on this proof.

### 7. Theorem E.1: `Reveal` is not a sufficient specified extraction interface

In E.3 the challenger builds the top tree but initially returns only \((P,\mathrm{PK.root})\). Consider \(q_s=0\). The reduction can receive an accepting trace whose differing-payload merge is **below** an unchanged top-root payload. It is supposed to output the *first differing* visited query, at factor one. It does not have the top fixture with which to compare the trace, and it has no `Reveal` call. The challenger knowing a witness exists does not tell the reduction which single witness to output.

There is a second interface ambiguity: `Reveal(J)` takes no selector and is not specified to return all FORS secrets or to provide selective openings. Returning leaf **hashes** and “revealed states” need not let the simulator sign at the indices determined using the returned \(K_J\). Finally, the canonical cut of an **unused** key can depend on an unvisited child subtree. There is no reason for a visited-only collision game to need to test such cuts.

This is fixable: specify the initial top comparison data, the exact `Reveal` data needed for signing and extraction, and suffix eligibility only for signed keys; or let the challenger score a submitted trace rather than requiring the reduction to identify a single differing query. Those are changes to the stated game. Corollary 1's structural stopping argument is not the problem.

## NON-BLOCKING CLARIFICATIONS / MINOR ISSUES

* **One MiB is 17,407 compressions**, not 17,408: \(16{,}384+1{,}024-1=17{,}407\). Using 17,408 as a cap in `check_qrom_ledger.py` is conservative.
* “Eliminates all cubic query terms” is too strong. There is no pure \(Q^3\) term or honest-public-tree-work cubed term in Theorem 5. There **are** \(R^2Q\) and \(q_0^2R\) terms, cubic if signing and adversarial budgets scale together. Nor are the 256-bit terms negligible uniformly for the **combination** of the largest user, signing, and message-length parameters. The table evaluates separate cases.
* In §4.1 the two-draw coincidence formula needs the **same `ctx32`**, not just the same raw \(M\) under different labels. If contexts differ, \(R_1=R_2\) does not force coincident `KDF_MSG` inputs.
* The §5.2 silent-reference installation rule must not literally install all `04` entries “at their ... verifying key.” Block 1 is **untagged**, at \(h_{\rm msg}\), length 32, flag 26. The earlier full-tuple description is the one that works.
* In §5.3, “no installed patch outputs any \(P_j\) or \(v_j\)” is false as written: the flag on \(X_i\) is \(X_i\notin\mathcal S_{\rm msg}\), not \(X_i\notin\{P_j,v_j\}\). For the **uncorrupted** theorem this is repairable by first reachability: the initial `04` block 0 is not `05`, and before reaching a `05` patch the message trace has no way to obtain the forbidden chaining field in the masked computation. A subset root output is not an intermediate step just because it exists in the directory.
* Presampling padded slots does **not** make a nonrepeating forgery digest different from *every padded digest*. It makes it different from every **consumed** target in the relevant branch. A.2 only needs that weaker statement: unused slots have envelopes but no installed `05` patches.
* The nominal \(9.46\times10^5\) figure should not be described as the exact compression cost of a normative cached `Sign` with self-check. Conversely, in Claim 3, if the starts are **sampled directly**, the top-tree public compression count is \(25{,}362{,}431-196{,}608\), not exactly the real `KeyGen` count. Using the latter as a time cap is safe. Any running-time claim for arbitrary messages, especially in E, must include message processing and I/O.
* The normative domain is byte strings with supported lengths/counters, not arbitrary non-byte-aligned bitstrings without an encoding. Fixed-output ideal compression here means the **256 bits used by the scheme**, not a theorem about every output word of BLAKE3's compression/XOF implementation.
* The shown `check_qrom_ledger.py` evaluates Theorem 5 and D.3. Despite its introductory description, it does not evaluate B.2 or D.2 in its shown main program. It certifies arithmetic upper enclosures, not oracle-game transitions. “Identical to Section 5.3 of the unsharpened proof” should likewise be replaced by a standalone argument.

## SECTION-BY-SECTION SUMMARY

### §§1–2: specification cross-check

The domain layouts in the functional abstraction agree with `BLINCS_SPEC.md`:

| Domain | Chaining key at start | Input bytes | Compression / extraction |
|---|---|---:|---|
| `01 PRF_PAIR` | \(S\) | 16 | flag 27, full 32 B, even/odd 16 B halves |
| `02 PRF_KEY` | \(S\) | 16 | flag 27, first 16 B |
| `03 KDF_SALT` | \(S\) | 128 | `56 03` + 30 zero bytes + \(v\); then `opt_rand` + `ctx32`; flags 17, 26, lengths 64, 64 |
| `H_SALT` | \(K_{\rm salt}\) | \(|M|\) | raw from byte zero, \(c(|M|)\), full 32 B |
| `04 KDF_MSG` | \(v\) | 96 | `56 04` + 30 zero bytes + \(R\); then `ctx32`; flags 17, 26, lengths 64, 32 |
| `H_MSG` | \(d=K_1\) | \(|M|\) | raw from byte zero, \(c(|M|)\), full 32 B |
| `05 H_SUBSET` | \(v\) | 60 | flag 27; includes \(J,K_J,\mu\), **not \(R\)**; first 180 bits parsed LSB-first |
| `06 FORS_LEAF` | \(P\) | 32 | flag 27, first 16 B |
| `07 CHAIN_STEP` | \(P\) | 32 | flag 27, first 16 B |
| `08 WOTS_OTK_NODE` | \(P\) | 48 | flag 27, first 16 B |
| `09 NODE` | \(P\) | 48 | flag 27, first 16 B; FORS layer `ff` disjoint from HT layers |
| `0A H_COMMIT_NODE` | \(P\) | 48 | flag 27, first 16 B |

The structured single-block calls use counter zero and zero padding outside the length. A KDF second block uses the **first block's CV**, not the original key. Raw keyed parents have flags 20/28; raw chunk flags also include ordinary nonroot cases such as 16, 17, 18, and 19. The 12-byte `D` prefix plus a 4-byte index gives the correct structured offsets. The shifts \(0,7,14,21,28\), global FORS index \(4096r+x_r\), 23-call WOTS fold with singleton promotion, and 15-call commitment with \(K_J\) at child zero all agree.

The wire boundaries check independently:
\[
 32+16+15(13)(16)+4(24+7)(16)+(24+14)(16)=5760.
\]
The boundaries are \(0,32,48,3168,5152,5760\). The 76 unused **internal subset-output** bits are not padding bits in the signature.

For verification the fixed public count is \(15+180+15+115+42=367\), so \(C=367+5(1386)=7297\). Including `04`, `05`, and the raw message gives \(370+c_M+\sum V_\ell\). The checksum gives \(V=1386-63\lfloor s_{\rm chk}/64\rfloor\), with range \(63,\ldots,1386\) in multiples of 63 and the specified uniform-target mean. `KeyGen` costs \(16384(1547)+16383=25{,}362{,}431\). Cached `Sign` costs \(949619+3c_M+\sum_{\ell<4}V_\ell\); at \(c_M=1\) its maximum is 955,166. The larger \(955166+3c_{\max}\) used as a cap is safe.

Definitions 2–5 correctly distinguish finding **a** preimage from recovering the planted input and from producing a differing payload. Definitions 6–8 correctly distinguish fresh randomizers at novel slots from consistency on exact signing replays, subject to the key-sampler qualification above.

### §3: standard-model EU-CMA

* **Lemma 1 and Corollary 1:** The backwards \(H\)-walk is sound. Changed targets force an increased digit somewhere by the checksum antichain; equality of endpoints then gives a suffix merge or a preimage at the cut-predecessor edge. A matching commitment binds \(K_J\) because it is an ordered child. At an unused visited WOTS key, \(V\ge63\) suffices to extract an endpoint preimage without knowing the canonical target of the unvisited subtree.
* **Claims 1–4:** Replacing the joint PRF preserves pair-half independence and label reuse. The second replacement is a collection of functions, not independent randomizers on every invocation. Caching exact triples and querying the fresh-randomizer challenger only on novel triples fixes this distinction. The top tree needs no bottom address keys; this makes the honest-seed/lazy-map setup possible.
* **Claim 5:** The hidden-\(P\) stage can construct honest payloads *adaptively through its challenge oracle*. It need not know \(P\) to determine the next payload. The WOTS-key count is \(2^{42}+2^{35}+2^{28}+2^{21}+2^{14}\). There are 23 endpoint-fold calls per WOTS key, and the aggregate number of HT internal nodes is \(2^{42}-1\). These give the stated strict \(q_2\) bound. The FORS, per-step WOTS, all-step WOTS, and virtual PRF counts are consistent.
* **Claim 6:** Batching all five layers at a step is legitimate **conditional on \(P,b\) and the lower-layer construction**. The current layer's cuts do not select its challenges using those challenges' own values. The predicate needs only suffixes and the FORS fixture. The transition count is 62, not \(5\cdot62\).
* **Claim 7:** Submitting all positions before learning \(P\), then using one challenge image at the cut dictated by lower layers, works. The WOTS simulator need never open that image. FORS requires selective openings, at most \(15q_s\). No decisional second-preimage term is apparent.
* **Proposition 1:** The salt hybrid correctly retains accidental real-key coincidences. The Bernoulli-mark reduction for selective openings has the stated \(e(q_{\rm open}+1)\) loss. Item 3 needs the root-selection restriction above. Item 4 is a statement about the limits of known implications, not an impossibility theorem.

I would retain Theorem 1 as a conditional structural reduction. The named Lean result, even if independently reproduced, would check a deterministic classification, not these probabilistic game hops.

### §4: occupancy, generic search, and classical compression

The occupancy derivation works for the stated **conditional** per-slot routing ceiling. For a fixed bin and fixed slot subset the bound is \(\alpha^r\); no independence of different bin loads is needed. Discrete summation by parts gives the displayed truncated sum and tail. The check can be made with \(a_{r+1}/a_r=(n-r)\alpha/(r+1)\); at the baseline the first cutoff below \(2^{-220}\) is \(r=44\). The hundredths certificate has the correct inequality direction. \(130.04\) describes an upper bound on the **average envelope density per granted-address trial**, not an unconditional number of bits of adaptive signature security. I have not independently executed the imported rational calculations for all table entries.

The planted-row comparison in §4.2 gives \(\rho=N^{-1}+(1-N^{-1})N^{-1}\). Suppressing marks only in still-unopened rows works for **classical** openings: in the altered computation the fresh eligible row's marks are independent of the query weights. The extra final-guess term in \((2Q+1)^2\rho\) is appropriate. The \(a(1-a)\) salt example correctly distinguishes independent per-label functions from independent keys into one function.

For **Theorem 2 Stage A**, I find no special two-block-KDF break. At fixed output length the KDFs are keyed mode inputs; they are not two new independent random compressions by fiat. The root bit separates proper nonfinal nodes; flags determine whether the chaining field is a literal key or a child pointer and which parent-block halves are pointers. A complete canonical tree determines its key and ordered byte string, including the empty case; a missing attached child gives a radical. Length, counter, common key, and zero-padding checks are necessary for that interpretation. This is a reasonable application of the cited **classical** arbitrary-function mode theorem with its simulator and total-work collision charge, not a standalone argument that equal outputs are the only bad event. It gives no quantum transfer.

For **Stage B**, the addressed off-payload bound and the separate hidden-input comparisons have the right form. In particular, if a verifier first hits a hidden WOTS state after its supplied start, the preceding off-payload call has already merged into an honest value. This explains 120 starts plus 15 FORS secrets rather than charging every verifier call as a supplied guess. The padded-slot programming and envelope idea is useful. The missing derived-key replay prevents acceptance of the final ledger.

**Proposition 3** is sound as a *static* masking argument with its explicit independence hypothesis. **Corollary 4** is the ordinary \(1/U\) target guess and correctly simulates the other users with the *same* oracle, charging their actual work. It is not a tight multi-user theorem by itself.

### §5: adaptive QROM without corruptions

My assessment is **substantially sound core argument, with local corrections to its presentation**, not “the quantum batch is invalid.”

* **Partition and support.** Fix the distinct public seeds before partitioning. `01`, `02`, both KDFs, and `05` are outside the tree slice by flag, tag, or length. Raw calls need the reserved-name qualification; they are not syntactically disjoint on all possible keys. In the *silent reference*, honest non-tree answers come from scratch/installation registers. Honest ordinary tree queries cannot create Fourier support in the complementary tensor factor. Thus the before-verification bound \(|S(\beta_{\rm other})|\le Q\) is justified there. It would be false to assert it for the original unsimulated signer.
* **Relocation.** A simultaneous swap with fresh \(|+\rangle\) cells is the identity on the subspace where none of the selected ordinary coordinates has nonzero Fourier label. The squared difference is at most four times the complementary weight. For the batch, intersection requires the **one hidden chaining field \(S_u\)** to occur among at most \(Q\) supported fields. One must not multiply this bound by 36,888. Conversely, this argument would not work for a batch selected using its own outputs. Here \(J\) is known first and the needed pairs can be enumerated without their answers.
* **Norm ledger.** With block 0 of `03` prefetched once per user after its verifying key exists, the signing subslot count is \(1+c_{\max}+2+c_{\max}+1+1+1=6+2c_{\max}\). This prefetch is a simulation choice, not a normative `KeyGen` compression. Public installations must forward at their full tuples. Using the *unconditioned silent* reference to upper-bound unstopped weights avoids assuming hidden-name uniformity conditioned on no collision. Type-2 differences need only \(Q+3+c_{\max}\) slots. Summing RMS distances, **not** the squared errors, yields the displayed \(e_0\).
* **Message targets.** Unlike Theorem 2 Stage B.4, this proof masks producers of \(d_i\) and \(h_{{\rm msg},i}\) as well as \(\mu_i\). Off flags, with the reachability correction above, descent through the typed raw tree works: matching parent tuples identify ordered CV references; matching start/continuation flags distinguish a literal key from a pointer. Equal complete raw traces force equal message bytes and an equal derived key. Different contexts then give different `04` block-1 producers. For the strong variant, a different \(R\) can require descending one block further to block 0. Fix the **independent tapes**, not the adaptively realized patch addresses; both computations must use the same controlled installation procedure on matching histories.
* **Other three searches.** A full honest tree can be sampled topologically with independent full outputs on honest payloads because each honest row has a distinct tweak. Conditional on this fixture, off-payload low-half equality in the fallback has density \(1/N\). For hidden inputs, keep honest signing on the fixture while suppressing external prefix and out-of-envelope overrides. The omitted inputs are uniform in the altered view; the final verifier log gives the \(C/N\) union bound. For coverage the event must mean **all selected leaves lie in the padded envelope**. An unopened leaf in an unused padded slot need not be hidden in this comparison; it is covered by this enlarged coverage event if all selected leaves are in the envelope. With that definition the four events suffice. The global \(s\)-slot tape for message targets and the per-user padded tapes for coverage can be used in separate estimates on the same consumed-slot law.
* **Arithmetic.** The factors \(7/6,14,14\), the use of \(\sqrt C<q/16\), and the relaxations to \(10,5,2,64,144\) check. For example \(56(8/5)^2=143.36<144\). The expressions in `upper` and `upper_short` transcribe those formulas; `sqrt_up` rounds in the safe direction. This does not validate Appendix C by substitution.

**§5.4 is an architecture-dependent cost discussion, not another security bound.** Under the assumed \(\sqrt M\) coherent routing latency the algebra cancelling a \(\sqrt M\) query gain is fine. It is not a universal physical lower bound for every layout, parallel algorithm, or transcript search. Distinct-tweak inversion does not even have the ordinary same-row \(M\)-target Grover gain. The occupancy upper bound is not a measurement of the actual busiest-address search cost. Multiplying by a specified fault-tolerance overhead, or suggesting \(C_Q>2^{40}\), requires hardware and depth units not provided here.

### Appendices A–E

**A — SUF.** The deterministic extension works if the walk explicitly stops at a **differing WOTS target** before asserting that all cuts agree. Equality of endpoints alone does not imply equality of targets. In the remaining exact-\((R,\widetilde M)\) replay case, the wire layout forces a changed state, secret, or sibling; suffix and `FORS_LEAF` differing-payload merges suffice. Claim 5 already registered the leaf rows. An opening reduction need not decide whether an *unopened* supplied preimage equals the hidden original secret; it can output the preimage whenever it has the needed image equality. I find A.1 and the uncorrupted QROM extension in A.2 supportable. They do not supply the missing **sharper classical** SUF proof invoked in B.1.

**B — BUFF.** The three upper proofs fail as above. The birthday scales, considered separately, are sensible: a common top index and top target live in a space of at most \(2^{14+128}\), or \(2^{9+128}\) for the stated SLH-DSA comparison. The one-expected-pair scales are \(2^{71.5}\) and \(2^{69}\) **prefix evaluations**, not that many individual compression calls or a matching security lower bound. For independent random messages from a sufficiently large domain, uniform bucket probabilities are the *least* favorable for getting a birthday collision; one need not assume that BLAKE3 literally induces a perfectly uniform map to justify this order-of-growth upper estimate. Distinguish this from an exact expected stopping time.

**C — corruptions.** Releasing a seed and forwarding already registered cells can preserve consistency. Independence estimates for *still hidden* users can be made against a silently extended experiment. Neither fact resolves the additional reachable message-root producers. C.1 is not established.

**D — preprocessing.**

* **D.1:** The without-replacement product lower bound is valid since removing \(j\) weights removes at most \(j\) from their sum. The positive part, Jensen step, and union over fixed classical advice strings are appropriate. The maximum over \(z\) is equality for an optimal preprocessor, an upper bound for an arbitrary one.
* **D.2:** Condition on a *particular full transcript* refining earlier wins; conditioning on wins alone does not fix one. Simulate external reads of that fixed old table by an overlay in the fresh run. Cleanliness of the new seed slice protects \(P_j,v_j\), **not** `04` block 1. A useful justification of the smaller remaining ledger is that the numerous flag-27 `PRF_PAIR` and public tree outputs are not nonroot raw-CV or KDF chaining-field producers. One must count fresh eligible outputs and externally probed ones up to the first honest access to the overlay, and use a fresh-run bound valid for the fixed remaining salt. This is a plausible route, but the invocation of the currently unproved Theorem 2 does not give D.2 as stated.
* **D.3:** I do not see a fundamental reason that postselection on earlier wins defeats the Fourier-support bound: a win test on a recorded verification result does not add queries. The clean-slice projection gives actual Fourier-zero cells, not just unknown classical values. Two qualifications are important for a rigorous compressed-oracle proof. First, the projected state **depends on \(k_j\)**; it is not independent of the salt in the initial-HIT estimate. Work with the *subnormalized* state: in database coordinates slice emptiness is a diagonal projector commuting with database HIT, so it can be dropped for an upper bound before averaging over the remaining salts. Second, \(M_{r-1}\) counts **chaining fields**, not tuples. It suffices for swaps indexed by a fresh chaining field. For `04` block 0 and `05`, freshness is in the **payload**: use the initially clean \(v_j\) slice and at most \(Q\) new non-tree coordinates there, not a fictitious \(M_{r-1}\) bound on the number of old tuples.
  
  For the CFHL step, fix the padded target set, use a patch projector controlled by the recorded history, and count only non-tree fallback queries as able to create a new database HIT. To use the one-pair readout cost \(1/\sqrt D\), select and output a specific **\((x,y)\)** from the classical verification log, with \(x\) a fallback input and \(y\) its logged marked answer. An unspecified existential hit would not justify that readout step. The §5.3 descent permits this selection in the uncorrupted game. With these details the compressed-oracle approach is materially different from, and better justified than, attempting to condition an ordinary classical lazy table on quantum wins. `ai_qrom_single` tracks the displayed D.3 arithmetic; the numbers are not independent evidence for the compressed-oracle lemmas.

**E — visited-only reduction.** The simulation-size idea and the count \(16384+4\cdot128q_s\) WOTS keys are good. Memoizing the 196,608 top pair queries makes the claimed PRF cap conservative: the newly needed lower/FORS pairs per novel address are at most \(6144+30720\), before the address-key and salt-derivation calls. E.1's and E.2's one-wayness interfaces allow the relevant endpoint and unopened-leaf extractions. It is the collision-game interface E.3, and consequently the factor-one seven-term theorem as formally stated, that needs revision.

The priority is to repair the derived-key replay ledger, replace the BUFF upper proofs, and redo the corruption message-target lemma. None of those changes can be certified by rerunning the numerical ledger.

**MAJOR REVISION**
