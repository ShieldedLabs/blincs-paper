**I would not accept `BLINCS_SECURITY_REDUCTION_NEW.md` as a complete security reduction.** The honest-seed reductions are an improvement, and the main sharpening of Theorem 5 is defensible **without corruptions**. The largest problems are in Appendix B: several purported deterministic implications about accepting verification traces are false. The extensions to corruptions and classical preprocessing also invoke bounds for experiments different from the ones they need.

I used `changes.diff` to delimit the changes and `BLINCS_SPEC.md` for the byte layouts and operation counts. My ledger review is of the supplied `check_qrom_ledger.py` source and formulas, not an execution of its imported `verify_ufors_math.py`. A defect below in a proof of an upper bound does not, by itself, show that the numerical bound is false.

## BLOCKING / SOUNDNESS DEFECTS

### 1. Theorem 2 does not finish the new context-fresh `msgTarget` case

In §4.3 Stage B.4, a fresh \((\mathrm{ctx}^*,M^*)\) **does not imply a fresh raw-message cell** \((d^*,M^*)\). It did imply one with the old message-only freshness rule. In particular, \(M^*=M_i\), \(\mathrm{ctx}^*\ne\mathrm{ctx}_i\), and \(d^*=d_i\) make the verifier read the *installed* digest. Counting first background message evaluations that output a padded digest does not count this event. The same issue occurs in Appendix B.1's invocation of an “identically bounded” classical SUF version of Theorem 2.

This looks repairable, including at the printed constants:

- Presample the signing derivation keys as well as the digests. Off the signing-programming conflicts, distinct installed `04` inputs have distinct keys. If the raw cell is the installed cell for slot \(i\), either the verifier used slot \(i\)'s `04` input, or a background `04` evaluation hit a padded key. The first alternative, together with \(M^*=M_i\), gives the same context and randomizer and is ineligible for both relevant freshness tests.
- The second alternative costs at most \((q_c+1)n/2^{256}\) in the separated VIL game. For \(q_c\ge1\), the explicitly unused \((2n+1)q_c/2^{256}\) covers it. For \(q_c=0\), one can, for example, tighten the 120 WOTS starting-state guesses to 115: on each layer not all 24 digits can strictly exceed the canonical digits, by the checksum antichain. Only strictly larger digits give a strict-prefix starting guess. The saved \(5/2^{128}\) more than covers \(n/2^{256}\).

That is an additional argument, not what Stage B.4 currently says. The classical SUF claim also needs its own statement of the changed winning predicate.

### 2. Proposition 1(3) changes the key sampler; Proposition 1(4) overstates what is proved

Definition 6 gives the adversary an honest **seed** and then lets it **choose the root**. Ordinary keyed CR under a uniformly sampled full key, or under an honestly generated BLINCS verifying key, does not directly imply this notion. For example, a family can have a bad root for every seed while bad roots have negligible probability under the full-key sampler. The collision extracted in (3) is genuine; it is a win in **CR with the same honest-seed/chosen-root setup**. State that game. Calling this an implication from standard single-key CR without the qualification is wrong.

Similarly, Theorems 2 and 5 bound subset coverage in an **honest signature experiment**. They do not, just by doing that, bound the maximum advantage in Definition 7, whose setup adversary can select a root using its setup computation. “We bound the subset branch directly, without assuming `u-tsr`” is justified; “we discharge Definition 7 unconditionally” requires a separate reduction or game analysis.

### 3. Appendix B.1: the DEO last-query proof is invalid

There are two independent failures.

1. **A verification dependency is not necessarily an input-word equality.** A FORS commitment or child subtree root supplied as a WOTS target controls 24 chain positions. The 128-bit target need not appear in any later compression input field. Consequently, if a tree call producing such a target is last in first-query order, its output need not match one of the claimed \(3q_{\rm tot}\) earlier 128-bit fields. The existence of a directed dependency cycle does not prove the stated last-query alternatives.
2. **The transcript already contains oracle-dependent information not paid for by \(q_{\rm tot}\).** Honest key generation and up to \(s\) signing calls precede or interleave the counted queries. A final trace can revisit their cells; the adversary can select which returned signature to use after seeing the transcripts. Those lookups do not have fresh uniform answers conditional on that view. This matters particularly because \(v_2\ne v_1\) does **not** imply \(P_2\ne P_1\). Subtracting the SUF event neither makes those cells fresh nor accounts for their selection.

The `05` argument also needs more than uniqueness of a producer for each queried node value. A Merkle root with unique producers supports many leaf openings. A uniqueness claim *relative to fixed signature bytes* would have to use those bytes and account for when and how that signature is selected. No such ledger is given. I would withdraw the B.1 bound pending a new argument. The quantum note is a search-scale observation, not a proof that a second root exists for every fixed choice of the other inputs.

### 4. Appendix B.2: different \((J,X)\) need not give an output–output collision

The key error is B.2, proof item 1. Two verifications use the **same wire state** \(z\) for a chain, but possibly at **different positions** because their WOTS targets differ. Equality of their endpoints does not require two different compression tuples to have equal outputs. For example, the extra chain segment in the longer traversal can return to the supplied word \(z\); from there the suffixes are identical. Even the one-edge equation \(F_T(z)=z\) is consistent with no output–output collision at all. This is why the core EU proof has a cut-predecessor branch, not just a collision branch.

Thus two distinct lower commitments need not stay distinct through a WOTS verification in the absence of the birthday event counted by B.2. The term \(\binom{q_{\rm tot}}2/2^{128}\) has not been justified for this case.

The other portions have useful ingredients:

- Equal full digests on distinct context–message pairs admit a producer descent through the raw mode **and both `04` blocks**.
- The bucket union bound works on **first evaluations of distinct primitive tuples**, not on all invocations called “root queries” after the fact. Repeats do not give new uniform draws. For the `05` pair count, group eligibility must be known before the fresh answer; use a stopped count at the bucket cap rather than conditioning independent answers on an adaptive final maximum. Raw one-block calls and structured calls can also be the very same primitive tuple.

None of these repairs item 1. The separate birthday **upper work estimate** in B.2 does not rely on item 1 and should not be withdrawn with the theorem.

### 5. Appendix B.3: the NR freshness step and ledger both fail

The proof excludes querying the true message **under \(K_1^{(1)}\)**, then asserts that the final raw root **under \(K_1^{(2)}\)** is unqueried. This implication is false even for a one-block message: a candidate can have been evaluated under the second key without ever having been evaluated under the first. No key or output collision is necessary. A message-guess argument would have to cover evaluations across keys.

For multiblock messages, a direct compression root query can contain **unresolved child references**. Absence of collisions among recorded outputs does not establish an independent-message view until a complete true-message query, nor does it rule out a later evaluation filling a previously queried reference. The classical mode comparison in §4.3 takes care about exactly this distinction. B.3 does not. Min-entropy must also be relative to any public context or other side information, unless those are fixed independently of the message.

Finally:

- “Covered pre-queried commitment tree or fresh `q_top`” omits the possibility that a fresh lower computation enters a previously computed suffix. The WOTS dependency issue from B.1 matters here too.
- The proof spends \(2q_{\rm tot}/2^{256}\) on two secret guesses and then incurs another \(q_{\rm tot}/2^{256}\) on hitting a previously supplied `05` digest field. The latter is not paid for by \(+2/2^{256}\); a previously supplied field need not be a previous output. A tighter shared accounting would have to be demonstrated.
- As in B.1, a birthday argument after receiving an honest oracle-dependent signature needs a transcript simulation or a bound that includes the relevant honest work.

B.3 is not established for the experiment stated.

### 6. Appendix C: promotion breaks the `msgTarget` proof inherited from Theorem 5

Promotion can be a **common directory update** at the corruption instant. That explains zero *incremental norm distance for that update*. It does not imply the same search bound in the resulting reference experiment.

In §5.3 the critical assertion is that, off flags, the only installed patch producing a particular consumed message-phase word is its designated producer. After corruption, full `PRF_PAIR` and `PRF_KEY` outputs are also forwarded. They are **not reserved words** and are not subject to the \(X_i\)-versus-\(\mathcal S_{\rm msg}\) flag. The mask on fallback outputs excludes \(\mathcal S_{\rm msg}\cup\{P_j,v_j\}\); it does **not** exclude reaching a corrupted seed as a chaining value. Raw hashing is untagged. Thus the proof neither excludes reading a promoted tuple in a message trace nor establishes uniqueness of the producer of a target word. Charging queries to *unpromoted fallback* does not address this case.

There is a separate oracle-consistency obligation. “Never touched before corruption” is true only of the **signer**. The adversary may already have queried those tree rows in superposition. If a proof uses a full planted virtual tree before corruption, it cannot discard unvisited overrides and switch those cells to an independent fallback merely because `Sign` never used them. One needs a joint sampling that preserves the **same numerical public tree** across corruption, or a comparison paying for the change. Unvisited post-corruption private computations need not agree with a fictitious uncorrupted fixture, but past public queries must remain consistent.

Adaptive suppression/restoration for still-hidden inputs is a plausible technique. It requires an invariant on prefixes with the *currently* uncorrupted set, not conditioning on the eventual winner remaining uncorrupted. It does not fix the promoted-output problem. I would not claim C.1 at unchanged constants.

### 7. Appendix D.2: a clean public-seed slice is insufficient for the black-box invocation of Theorem 2

Fix the **whole** previous classical transcript \(H\), including the preceding salts and coins as needed. Conditioning just on winning does not fix a transcript. The remaining oracle cells are fresh under this fuller conditioning, and the next salt is uniform among the remaining salts. The prefix-count idea is useful. But `04` block 1 is **not** under \(v_j\); the bound on foreign prefixes must count its intermediate chaining field among the reserved names.

The more important missing step is the coupling to a fresh single-user experiment. External queries can deliberately read \(H\). One can simulate these with a fixed local overlay, but then one must bound the first **honest** lookup for which using the overlay matters. A full word first *used as a handle* is not necessarily a fresh uniform draw at that time: its producer may be a previously evaluated tuple, including one evaluated in another role. D.2 counts \(R_{\mathrm{res},1}+q_c+c_{\max}+2\) “fresh outputs” without proving a first-exposure bound of that size. Nor can Theorem 2 simply be applied **conditional on no hits** and a restricted salt: one needs an unconditional coupling for each fixed history and an estimate valid for the relevant seed sampler.

A conservative starting point is to count **all** current-run first fresh primitive answers, plus the initial secret seed, against the chaining fields of \(H\). That gives a larger history-intersection term of order \((j-1)\sigma(\sigma+1)/2^{256}\). Getting the advertised smaller term requires showing which first exposures may be omitted. Lemma D.1 does not supply that step.

### 8. Appendix E: the TCR challenge interface does not support the stated extractor

At \(q_s=0\), Definition E.3 gives the reduction only \((P,\mathrm{PK.root})\). A verification trace can contain a differing-payload merge **below** the root of the honest top tree. The reduction has not been given the honest top-tree payloads or endpoints, and does not know the challenger's starts. It cannot implement “extract the first visited second preimage” with factor one. This is an interface problem even before considering lower subtrees.

Also, `Reveal(J)` must specify how the simulator gets \(K_J\) and the actual FORS secrets needed for the 15 indices selected using \(K_J\). “Visited honest nodes and revealed states” does not specify such an interface. For unused WOTS keys, a suffix test relative to a canonical target in an unvisited child subtree must not be required: only the endpoint test is needed there.

A straightforward repair is to expose the full top fixture initially, specify the visited payloads and openings returned online, and restrict cut-relative TCR tests to **used** keys. That is a stronger, explicitly scheme-shaped game. Alternatively, allow a trace/list output or account for witness guessing. The corollary locating a witness does not by itself give an extractor that knows which witness it is.

## NON-BLOCKING CLARIFICATIONS / TIGHTENINGS

### Theorem 5: three proof details worth fixing before publication

1. **The off-flag assertion about \(P_j,v_j\) is literally false.** An installed `05` answer \(X_i\) may equal \(P_j\) or \(v_j\); it is tested against message-phase words, not against those keys. In the **uncorrupted** theorem the fix costs nothing: argue by the *first reachable* such key in the verifier's message computation. The first `04` block cannot be `05`; to reach a `05` patch subsequently already requires a chaining field \(v_j\). All reachable non-`05` patch answers are reserved, and the masked fallback avoids the keys. This proves the needed invariant without the false global assertion.
2. **Distinguish padded words from consumed words.** The adaptively consumed \(\mathcal S_{\rm msg}\) is not generally independent of the fallback. Mask against the superset from **all \(s\) padded global tapes**, including unused CV positions; use consumed words for actual installations and flags. The per-user \(U\times n\) padding for coverage is a different sampling of the same reference law, used in a separate comparison. Also, “identical patches” means identical given the same history and tapes, not that two diverging executions make identical requests.
3. **Be precise about routing and timing.** Sanitize `04` **block 0** at its tag and verifying key; block 1 has no tag and is at \(h_{\rm msg}\), flag 26, length 32. For the RMS sum under adaptive interleaving, retain the classical schedule and group errors by signing ordinal/sub-slot or ordinary-query ordinal. Distinct times of the same ordinal have orthogonal retained histories. This justifies summing the stated ordinal RMS bounds without assuming a fixed sign/query interleaving or conditioning on no earlier flag.

Also, \(C=7297\) counts the verifier's **designated tree calls**. A raw verifier call could numerically be a tree tuple. Count it in the total hybrid budget \(q\); use only the designated calls in the final hidden-witness guess test.

### Appendix D.3: make the quantum conditioning argument explicit

I do not find the same black-box conditional-freshness inference as in D.2 necessary for D.3. The proposed quantum argument has a viable operator-level justification, with the following important qualifications:

- Keep previous salts and classical schedules as records. Postselecting a win on workspace registers does not enlarge the set of supported Fourier configurations. \(K_{r-1}\) bounds **coordinates**; \(M_{r-1}\) bounds **distinct chaining fields**, not coordinates. Secret-field swaps can use the latter. The public `04` block-0 and `05` swaps, whose entropy is in the **payload**, cannot use a field count that way: their new seed slice was projected empty, so only the current run's \(Q\) later adversarial touches matter there.
- Use the **subnormalized** clean projection. The clean-projected state depends on \(k_j\); it is not independent of \(k_j\). In compressed coordinates the clean test is emptiness of the slice. It commutes with the diagonal initial database-hit test for fixed targets. Thus its joint hit weight is bounded by the corresponding weight *before* the clean projection. One can then average over the independently sampled remaining salt, slot tape and a uniform reference root from the fresh tree. This justifies the three contributions in \(\eta_0\); asserting independence *after normalization* would not.
- For fixed classical patches, patch lookup leaves the compressed database alone, so only the fallback part creates a new `HIT`. The single-query \(\sqrt{10m_j/D}\) transition estimate is appropriate here. For the final \(1/\sqrt D\) term, extract **one full pair** \((x,y)\) from the logged verifier answers and patch records, with \(y\) a particular predicted 256-bit answer. Predicting only membership in a set of \(m_j\) words is not the one-output lemma. Use a valid physical compressed-oracle state, or its subnormalized projection, not an arbitrary vector in the enlarged database space.

These distinctions matter vastly more than the reported hundredths in the AI-QROM table.

### Hardware and numerical interpretation

- In §5.4 the cancellation \(\sqrt M\sqrt{2^n/(MP)}=\sqrt{2^n/P}\) and the inequality \(A/\sqrt P\ge\sqrt A\ge\sqrt M\) are correct **for the described global-lookup mesh implementation**. They are not lower bounds on all physical collision or transcript-search algorithms. A distinct-tweak target game also does not automatically have marked density \(M/N\) in one common row.
- \(P\asymp N/T^2\) and \(AT\asymp N/T\) are parallel Grover scalings in normalized iteration units and the appropriate depth range. Multiplying communication latency and circuit costs by one universal \(C_Q\), or suggesting \(C_Q>2^{40}\) as a BLINCS conclusion, has no quantitative hardware model here. The occupancy result is an upper bound on an **expectation**, not a fixed busiest-address search space. Label §5.4 as implementation comparisons, not additional security guarantees.
- “All cubic query terms” is false if signing and primitive-query budgets vary together: \(q_0^2R\) and \(R^2Q\) are mixed degree-three terms. The real achievement is removal of the **pure total-work cubic ceiling** and of a pure \(Q^3\) term for fixed other budgets.
- The table tests the large population and long messages **separately**. At \(s=2^{80},c_{\max}=17408,Q=2^{40}\), the square of the first relocation term alone is about \(2^{-23.8}\), larger than the roughly \(2^{-37}\) coverage term for \(U=2^{40}\). Do not describe the 256-bit terms as negligible in the combined regime. Also \(c(1\,\mathrm{MiB})=16384+1024-1=17407\); 17408 is a safe cap, not the exact count.
- The §4.1 two-label routing example needs the **same context** as well as the same raw message for equality of \(R\) to force equality of the VIL derivation input. This does not affect the padded occupancy bound.
- Time estimates in Appendix E must restore Theorem 1's qualifications for arbitrary message length, I/O, storage and extraction. A fixed per-signature tree-work bound is not an additive runtime bound for hashing arbitrarily many message bytes.

## VERIFIED IMPROVEMENTS

### Suite change and standard-model reduction

- Against `BLINCS_SPEC.md`, the structured lengths, tags and compression flags check out. There are eight single-block domains. `03` uses `56 03 || Z(30) || v`, then `opt_rand || ctx32`; `04` uses `56 04 || Z(30) || R`, then `ctx32`. Their counters are zero, their flags are 17 then 26, and their second-block lengths are 64 and 32 respectively. The raw domains still start at byte zero. Structured tags give disjoint **structured encodings**, not unconditional disjointness from raw hashes.
- Verification uses \(15(1+12)+15+5(23)+42=367\) fixed tree calls, at most \(5(1386)\) chain calls, and \(3+c_M\) non-tree algorithm calls. Thus \(C=7297,\ q_0=Q+3+c_{\max},\ q=Q+7300+c_{\max}\) are correct. The exact cached signing maximum from the spec is \(955163+3c_M\); \(955166+3c_{\max}\) in the lifting and preprocessing budgets is conservative. Prefetching the common `03` intermediate **after the root exists** is a permissible proof scheduling choice, not part of the specified exact `KeyGen` count.
- The new Claims 3–4 work. In `GAME.2` the top root depends on \(P\) and top-layer starts, **not** on what any top key will later sign. A lower sibling WOTS public key likewise requires endpoints, not the FORS commitment or child-root message that key might eventually sign. Thus \(M_4\) never needs \(K(J')\) for an unqueried sibling. Independent memoized starts, secrets and the challenger's returned \(K(J_i)\) have the right joint law. Cache exact `(opt_rand, ctx32, M)` replays; a new label on the same signed pair may consume a new slot. The structural classification downstream of \(\mu,J,X\) is unchanged.
- Proposition 1(1) is a valid chronological-distinct-label hybrid, including accidental equality of the embedded real key and a local key. Proposition 1(2) also works for classical openings: in the unaborted coupling the transcript is independent of the marks, and the output row of a winning transcript is not opened. The retention probability is at least
  \[
  \frac{1}{q_{\rm open}+1}
  \left(1+\frac1{q_{\rm open}}\right)^{-q_{\rm open}}
  >\frac{1}{e(q_{\rm open}+1)} .
  \]
  Neither result requires pretending there are no accidental equal values.

### The core uncorrupted QROM sharpening

- The partition is fixed by the public seeds **before** oracle use. Every honest public tree tuple is in the stated tree slice. The tagged private entries, both structured KDFs and `05` are outside it; raw signer entries are outside it **off the name flags**. In the silent reference, honest non-tree registrations read scratch, not the ordinary non-tree table. Consequently each supported Fourier branch has at most \(Q\) occupied ordinary non-tree coordinates **before final verification**. This is a branchwise bound, not a bound on the union of all occupied locations.
- The `PRF_PAIR` batch is valid. After \(u,J\) and the cache history are fixed, its addresses do not depend on any output of the batch. They are distinct, have the same secret chaining field, and use distinct fresh scratch cells. The swap is the identity on Fourier configurations missing the entire batch. The probability of intersecting it is at most \(Q/D\) from the **one hidden field**, not the batch cardinality times \(Q/D\). Top keys already registered at key generation do not need new swaps.
- The total reserved-word count \(2U+s(2c_{\max}+3)\) checks out; \(R_{\rm priv}\) is conservative. In the silent, uncorrupted reference the private encodings do not drive the visible lookup rule. The public slot encodings used for swap estimates are fresh against the pre-transaction non-tree configuration. This supports RMS costs \(2\sqrt{Q/D}\) per signing sub-slot and \(2\sqrt{R_{\rm priv}/D}\) per potentially private-forwarded lookup, hence the stated \(e_0\). It is a **root-probability** error, not an additive \(e_0^2\) error.
- With the reachability and padding qualifications above, the §5.3 `msgTarget` mask works in the **base** theorem. In the masked trace an honest message-phase target can only be obtained from its unique consumed producer. Equal raw root tuples force descent through continuation CVs and ordered parent halves to the byte fragments and the derived key. Equal raw bytes but different contexts give differing `04` block-1 inputs; for strong freshness, equal contexts but different \(R\) give differing block-0 inputs. A differing producer of the required word cannot be another installed message patch off flags. This gives the \(4q_0^2(s(c_{\max}+2)+2U)/D\) search charge without the old generic CFHL collision ceiling.
- The other three separate searches retain their rationale: one addressed low-half equality per off-payload tuple; one indexed hidden input in the altered computation; and a coverage density bounded using per-user padded slots, not the adversarially selected live transcript. There is no need to assert independence of the live transcript from earlier quantum queries.

### Algebra, ledger, and surviving appendix results

- The three-term relaxation checks: the \(1/N\) coefficient is bounded by \(\tfrac76(4+(2+1/16)^2)<10\); the occupancy coefficient is \(14/3<5\). For \(c_{\max}\ge1\), the two ratios used in the \(R\)-estimates are at most \(3/25\) and \(8/5\). The resulting \(1/D\) coefficients are bounded by \(1.89<2\), \(14/3+56<64\), and \(3584/25<144\). `upper`, `upper_short` and `ai_qrom_single` transcribe the respective displayed formulas. `sqrt_up` rounds in the safe direction. These are rational **enclosures** of expressions involving roots. The supplied script does **not** test B.2 or evaluate D.2 despite its docstring, and cannot certify a game transition.
- Appendix A's wire argument is sound: the five intervals exhaust 5,760 bytes, and the unused subset-hash output bits are not signature bits. In Lemma A.1, first stop at any **changed WOTS target** using Lemma 1's cut-or-merge argument; endpoint equality alone does not force target equality. If no target changed and the signed triple repeats, different wire bytes force a suffix merge, an \(H\)-merge or an opened-leaf merge. Theorem A.1 already registered the FORS leaf tweaks for TCR. Its opening-game extractor need not test whether an unopened candidate differs from the hidden secret; it can output any valid unopened preimage. With these points, the standard-model SUF extension and the uncorrupted QROM extension work.
- The B.2 layer-4 birthday comparison is valid as a **constant-success candidate-message scale**, not an exact expected cost in compressions. Equality of the 14-bit index and 128-bit target suffices for a common top record. For independent sampled messages, uniformity over the \(2^{142}\) possible pairs is the *least* favorable distribution for obtaining a birthday collision. The quoted \(2^{71.5}\) corresponds to about one expected colliding pair in the uniform approximation. The analogous height-9 calculation gives \(2^{69}\). Each candidate costs a partial verification, not one compression.
- Lemma D.1's without-replacement product inequality, positive-part truncation, Jensen step and advice union bound are sound. The pointwise maximum over advice is an **upper bound** for a particular offline algorithm, an equality for an optimal advice selector. The sequential shared-oracle product in D.3 is also legitimate: conditional on a computational-basis \(f\) and the salts, the runs use independent work registers and coins.
- The combinatorics behind E.1 are reasonable with memoization: \(16384\) top keys, at most \(512\) new lower keys per call, \(30720+6144\) new FORS/lower WOTS pair entries, and at most one new address-key and one joint salt-PRF query per call. The stated aggregate PRF cap is conservative on that basis. A used WOTS key always signs its one canonical target, so its release can be cached; an unused key can be tested at its endpoint without constructing its child subtree. These facts validate the visited-only strategy, **not** the under-specified E.3 interface.

**Verdict: MAJOR REVISION**
