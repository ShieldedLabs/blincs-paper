The `PID = 0x56` wire change and the removal of the pure \(Q^3\) term from the **uncorrupted** Theorem 5 survive my audit. The two results I would not accept as proved are the Appendix B BUFF bounds with their stated constants and the adaptive-corruption extension in Appendix C. The latter is not a defect in Theorem 5: corruption changes which secret-derived oracle values must remain consistent with earlier quantum queries.

I compared `BLINCS_SECURITY_REDUCTION_NEW.md` with `changes.diff`, the old reduction, `BLINCS_SPEC.md`, and the supplied source of `check_qrom_ledger.py`. I checked the ledger formulas algebraically; I did not execute the Python or Lean checks.

## BLOCKING / SOUNDNESS DEFECTS

### 1. Appendix C.1, step 3: the “persistent fixture” is not justified

For a `PRF_PAIR` coordinate \(x=(S_u,\ldots)\), the proposed full fixture uses
\[
Z_x =
\begin{cases}
A_x & \text{if registered, where \(A_x\) is its scratch answer},\\
G(x) & \text{otherwise}.
\end{cases}
\]
In the reference, registration **does not swap** \(G(x)\) into the scratch. A new registration can therefore change which secret the formula designates, from \(G(x)\) to an independent \(A_x\). The numerical tree oracle can remain unchanged throughout this process; that does **not** mean a single assignment of honest payloads and labels for the §5.3 search proof has been fixed throughout.

Defining the fixture retrospectively using the *final* registered set does not prove the claim either. That set depends on the adaptive signing, oracle, and corruption history. Independence of \(G_{\rm other}\) and \(G_{\rm tree}\) does not imply independence after selecting between scratch and background using that history. In particular, the external oracle permits queries at \(S_u\)-coordinates before corruption. Their weight may be small, but it is not identically zero. One cannot invoke exact independence to prove the very estimate meant to bound that weight.

This leaves two unsupported steps:

- `Addressed equality` conditions on the proposed full fixture and treats the off-payload background as independently sampled.
- `Hidden inputs` asserts that its adaptive suppression/restoration leaves both omitted inputs and the still-uncorrupted seeds uniform given the altered view. Replacing a row *at* \(S_u\), then restoring a mixture of scratch and background on corruption, needs a joint sampling argument. A per-query \(U/D\) estimate does not supply one.

**What does work:** promoting an already registered directory can be a common operation of zero *incremental* norm cost. Also, off flags, the expanded message mask can prevent the verifier from reaching a **consumed** private chaining name. Neither fact resolves the unregistered-coordinate issue.

I would require a history-independent fixture construction or a new coupling before accepting C.1, including its SUF version. One possible query-model repair to investigate is to relocate the entire finite eligible `01`/`02` domain under each seed before the first adversarial query, without reading the cells, and forward that same domain on corruption. That would be a different experiment to prove equivalent; `check_qrom_ledger.py` does not establish it.

### 2. Appendix B: the shared bad-event ledger does not prove the probabilities stated

The DMV transfer gives **one keyed VIL oracle** on \((K,I)\). It does not stamp a query as “raw `H_MSG`,” “adversarial,” or “later used by `Verify`.” A byte string with a structured layout can also be a raw message. First-evaluation times and forbidden-field counts must be determined from the actual key and bytes, not a semantic role assigned after the answer is known.

There are also two concrete counting defects:

- A `03 KDF_SALT` VIL query has **four**, not at most three, listed 256-bit key/input fields: \(S,v,\mathrm{opt\_rand},\mathrm{ctx32}\). Thus the stated derivation of \(2\sigma(\sigma+1)/2^{256}\) is invalid. There may be a smaller sufficient forbidden-field set, or an amortization against compression counts, but neither is the stated per-VIL-step proof.
- \(E_{\rm bad,128}\) compares a fresh `01` half to outputs of **strictly earlier** calls. It does not exclude equality of the two halves of the same fresh `01` answer. The claimed blanket output uniqueness does not follow. This particular issue is cheap to fix: add the within-call test; the slack in the \(8t/2^{128}\) step bound suffices.

A repair should specify, for **every first VIL evaluation**, which fields are parsed, which parts of its full output are recorded, and which later interpretations of those bytes the ledger covers. In particular, all full answers that can later serve as raw digests must be accounted for. The DMV charge itself is not a substitute for these events.

### 3. Theorem B.1, Order 2: first evaluation is not first signature release

Order 1 is sound with a syntactic ledger: if `q_top` is first evaluated after `q_msg0`, its output hits the already specified suffix of \(v_2\). And the honest top `KeyGen` tuple cannot itself establish a distinct \(v_2\).

The decisive error is the \(t_*<t_{\rm sign}\) branch of Order 2. It says that, except for the named layer-4 key, `Sign` generates **fresh** `01`/`07` wire states at \(t_{\rm sign}\). `BLINCS_SPEC.md` §4.1 says otherwise: an earlier signature builds all 128 WOTS keys in each visited lower subtree, including sibling keys not then used to sign. Later release of a cut state from such a key need not produce *any* fresh oracle output. The same applies to a layer-3 root already computed in a previous visit. Re-evaluating its identical tuple does not trigger \(E_{\rm bad,128}\).

There are two related chronological issues:

- Off \(E_{\rm bad,256}\), the **first production** of \(R_i\) must precede a later input that uses it. This does not by itself prove that the **completed signature** \(\sigma_i\) already existed at that time. For example, the bad event as defined does not flag a correct prior query under the secret seed merely because the seed was guessed.
- An evaluated `08` root determines **at most one previously witnessed compatible backward chain** per endpoint, not necessarily 24 complete chains. A root query can be made with children whose producers have not yet been queried. A target-count argument must use only suffixes already witnessed at the time the target probability is charged.

There is a plausible repair for part of the proof: cut the chronology at the fresh `05` evaluation \(t_4\). If all tree calls were known before \(t_4\), use the FORS target count; otherwise choose the top-most call first evaluated **after \(t_4\)**. This avoids the published split at \(t_1\), but still requires a proof that the relevant wire vectors are fixed when counted, or a separate charge if they are not. I would not accept the \(\binom{\sigma}{2}/2^{128}\) term on the present argument.

### 4. Theorems B.2 and B.3: two further gaps in the BUFF bounds

**B.2, stopped bucket.** Fewer than \(r\) digest outputs in bucket \(J\) does **not** imply that there were at most \(r-2\) prior `05` queries in group \((v,J,K)\). There can be arbitrarily many such queries with arbitrary \(\mu\) fields. What is bounded is the number of **eligible** prior distinct selectors: canonical \(J=\operatorname{low}_{42}(\mu)\), with \(\mu\) already produced as a full VIL answer. Count the bucket load over all first full VIL answers, and use the corrected chronology event to show that an ineligible prequery cannot become relevant through a later fresh output. This can plausibly retain the stopped-bucket term, but the implication in print is false.

**B.3, hiding and fixed-signature analysis.** The all-keys message-guess idea is good, but excluding \(K_1^{(2)}=K_1^{(1)}\) and \(K_1^{(2)}=K_{\rm salt}\) only rules out the two honest **raw** signing cells. To claim that \(\mathcal O(K_1^{(2)},M)\) is fresh, the proof must also exclude coincidence with a previous **structured** honest cell, and count any adversarial VIL query on bytes \(M\) regardless of what syntax those bytes parse as. The hiding signer's self-check must reuse the hidden logical digest. A stand-alone \(q_c/D\) charge for directly guessing a salt key is not a proof of these facts.

Finally, the “top-most fresh” \(q_*\) is selected using the completed verification trace. Its answer cannot simply be treated as one fresh draw conditional on having been selected. For the fixed \(\sigma_2\) case, an appropriate repair is to assign the pre-evaluated `08` roots to their layers **before** testing the corresponding fresh \(\mathrm{val}_\ell\), then sum the layer-specific target counts. There is one such target-producing verification call per layer, and a pre-evaluated `08` root belongs to one layer. That is the kind of argument needed to justify \(\sigma/2^{128}\) without an extra trial factor.

These are defects in the proofs of the numerical BUFF statements, not evidence of a practical forgery.

## NON-BLOCKING CLARIFICATIONS / MINOR ISSUES

- **Theorem 2, Stage B.4:** explicitly flag repeats of the installed \(d_i\)'s and \(\mu_i\)'s, even where a repeat would not cause an inconsistent write. In particular \(d_i=d_j\), \(M_i\ne M_j\) is not a raw-cell programming conflict. The existing \(3\binom n2\) allowance suffices for the stronger flags. Also replace “the verifier's lookup is a first background evaluation” by “that cell's **first** background evaluation was one of the counted trials”; it may have been queried earlier.
- **§5.3 and A.2, producer descent:** handle `04` block 0 separately. Its chaining field **is** \(v_u\); it stays in \(\mathcal X_{\rm other}\) by its flag and encoding, not because its chaining field is outside the public keys. For equal raw messages and different contexts or salts, descend **until the first differing producer**. For example, a change in \(R\) need not cause the matching-target hit specifically at block 0: a different intermediate can instead merge at block 1 or inside the raw hash. All these targets are already in the mask. Likewise in C.1, consumed names, not *unused padded words*, are guaranteed distinct off flags.
- **Definitions 6–7 and Proposition 1:** the public seed and lazy map match the honest sampler; the **root remains adversarially chosen** in the primitive games. Prop. 1(3) should explicitly charge simulation of the \(q_s\) target digests to the CR adversary. “Strictly weaker” is a generic separation claim, not established by the one-way implication alone. Prop. 1(4) is a scope statement, not an impossibility theorem.
- **Appendix D:** define \(\mathcal X_{\rm seed}^{(j)}=\{x:\operatorname{ch}(x)[0:16)=k_j\}\) and \(C_{\rm ver}=7300+c_{\max}\) before use. In D.3 it is **not** true that only \(Q\) calls can occupy the clean *slice*: honest tree work occupies it too. The needed claim is about \(\mathcal X_{\rm seed}^{(j)}\cap\mathcal X_{\rm other}\), which contains both payload-indexed swap types and excludes that tree work. Independence of the next salt is conditional on the previous salt list. The CFHL readout argument needs a subnormalized **physical** compressed state, not an arbitrary projection; the clean-slice projection used here has the required property.
- **Appendix E:** `Visit(J)` as written returns every `FORS_LEAF` **payload**, hence every leaf secret at \(J\). `OpenFors` then imposes no disclosure restriction in E.3. This does not invalidate the upper bound against that stronger collision adversary, but if selective disclosure is intended, return leaf **images** and expose secrets only via `OpenFors`. Specify idempotent registration or rejection of duplicate `NewKey`/`NewForest` queries. The initial top tree has \(2^{14}\) **vectors of 24 endpoints**, not \(2^{14}\) individual endpoints.
- **Resource reporting:** \(9.46\times10^5\) is not a literal worst-case cap on *all* cached signing compressions including self-check. The spec gives \(949619+3c_M+\sum_{\ell<4}V_\ell\); \(955166+3c_{\max}\) in Corollary 4 and D.3 is conservative. Distinguish public tweaks, distinct private calls, and total compressions.
- **Ledger reporting:** the statement that C.1 agrees with Theorem 5 to two decimal places should specify the **sharp** evaluations. The short forms have different leading coefficients, 11 versus 10; they do not generally agree to two decimals. The script prints the sharp corruption result, not both corruption results. Its rational enclosures certify arithmetic, not oracle-game equivalence.
- **§5.4:** the SHARCS comparison is defensible as a latency model for the stated global-table implementation. Keep it explicitly conditional on layout, coherent lookup, and parallel-search assumptions. It is neither a lower bound for all collision algorithms nor an EU-CMA work factor. Likewise the B.1 Grover note is conditional on the existence of a verifying root.

## VERIFIED IMPROVEMENTS

**1. Suite, freshness, and classical SUF.** The new layouts match `BLINCS_SPEC.md` §2: `03` is \(64+64\) bytes, `04` is \(64+32\), flags are 17 then 26, eight structured domains remain single-block, and the raw hashes start at byte zero. Salt identity is `(opt_rand, ctx32)`; the replay cache key includes \(M\); EU freshness is per \((\mathrm{ctx32},M)\). Context is not an extra signature field. The 5,760-byte layout has no ignored signature bits; the unused 76 subset-output bits are not wire bits.

The new Stage B.4 **needs and has** both target charges. Off the padded repeat flags, matching a signed digest on a new \((R,\mathrm{ctx32},M)\) either hits a padded \(\mu_i\) in the background raw table or reuses exactly \((d_i,M_i)\). In the latter case the derivation input differs and must hit a padded \(d_i\) in the background `04` table. Each charge is \((q_c+1)n/D\). This works for a previously signed context–message pair as well as for a fresh one.

I also recover the otherwise terse Stage B.1 numerator. Pad \(S\) and the salt keys to \(n+1\) independent hidden words. Count direct key guesses, hidden-word collisions/public-key coincidences, and fresh `04` outputs hitting hidden or public keys, respectively:
\[
(n+1)q_c
+\binom{n+1}{2}+2(n+1)
+(q_c+n+1)(n+3).
\]
This is exactly \(2nq_c+4q_c+\tfrac32n^2+\tfrac{13}{2}n+5\). Adding the three programming charges, the two target charges, and the DMV charge gives the new Theorem 2 numerator as printed. The second KDF block does not entail a second ideal **VIL** lookup. The result is a **common upper bound** for EU and SUF, not equivalence of the notions.

**2. Honest-seed reductions and primitive implications.** Claims 3 and 4 legitimately build only the top tree in setup: in `GAME.2` its root depends on \(P\) and layer-4 starts, not on any FORS address key or lower target. The public-only setup cost is \(25{,}165{,}823\) calls. Sibling layer-0 WOTS public keys require starts, not the siblings' \(K(J')\). Returning \(K(J_i)\) from Definition 7 is essential and sufficient; a winning covered address was necessarily visited. Caching exact replays while allowing repeated context–message oracle queries gives the right law.

Prop. 1(1)'s chronological-label hybrid respects accidental equal concrete keys. Prop. 1(2)'s independent marks give the stated survival probability \(\theta(1-\theta)^{|S_{\rm open}|}\) on the unaborted winning transcript, including adaptive classical openings. Prop. 1(3) uses the right **honest-seed/chosen-root** sampler; ordinary uniform-full-key CR would not justify it. Theorems 2 and 5 bypass `u-tsr` in the **honest signature experiment**, not for arbitrary root choices in Definition 7.

**3. Theorem 5, without corruptions.** I find the sharper proof defensible for the stated fixed-256-bit-output QROM, classical atomic signing, and no prior oracle-correlated advice:

- The tree partition contains every designated honest tree tuple. Including some noncanonical tuples in the partition is harmless. `01`–`05` are outside by syntax; raw signing tuples are outside **off flags**, not unconditionally. Sanitizing post-flag public installations and using the logical self-check are important here.
- On each supported Fourier configuration in the silent reference, \(|S(\beta_{\rm other})|\le Q\) before final verification. This is a **per-configuration** bound, not a bound on the union of occupied coordinates. Given \(J\), the new `PRF_PAIR` locations are fixed without reading any pair answer. For their simultaneous swap to matter, at least one occupied coordinate must have chaining field \(S_u\). There are at most \(Q\) candidate fields, giving \(Q/D\), not \(36{,}888Q/D\). The pre-adversary `03` block-0 prefetch costs zero comparison error.
- The ordinal RMS accounting works **with permanent classical schedule records**. Errors for the same ordinal reached at different chronological times have incompatible recorded schedules and remain orthogonal under the real suffix. One sums squared weights within an ordinal and uses the norm triangle inequality across ordinals. With silent-reference weights, not weights conditioned on prior success or absence of flags, this gives
  \[
  e_0=2s(6+2c_{\max})\sqrt{Q/D}
       +2q_0\sqrt{R_{\rm priv}/D}.
  \]
  This is an amplitude error; it is correctly added to a square root of a probability.
- The global padded message-target tape is independent of \(G|_{\mathcal X_{\rm other}}\). Masking its targets **and** the \(P_j,v_j\) closes the route through a tree tuple or `05` patch. Off flags, an installed message word has a unique reachable producer. The block/parent descent therefore suffices; a generic full-output collision finder is unnecessary. The separate per-user padded tapes used for FORS coverage are legitimate alternative samplings of the reference, not an assumption about the live routing transcript.
- Addressed equality masks **all** canonical off-payload tree rows. The hidden-input comparison separately removes both a strict-prefix input override and, as necessary, the override producing that input; signing needs only the anchor and suffix. The final witness uses one of the \(C\) **designated** tree calls, while all \(q\) calls are charged in the norm comparison. Coverage masks the `05` **fallback**, including before future slot consumption; installed patches cannot explain a fresh digest for the winning user. These distinctions justify the three search terms in addition to `msgTarget`.

The spec gives \(C=7297\), \(q_0=Q+3+c_{\max}\), \(q=Q+7300+c_{\max}\), and \(c(1\,\mathrm{MiB})=17407\). The Young-inequality calculations yield the stated \(10,5,2,64,144\) coefficients. `upper` and `upper_short` in `check_qrom_ledger.py` implement the displayed expressions, with upward square-root rounding. The separation between the large-population example and the long-message example matters: the mixed \(R^2Q/D\) cost is real when both are large.

**4. Appendix A.** Lemma A.1 adds the right case. With identical \((R,\mathrm{ctx32},M)\), no changed WOTS target, and no internal merge, the commitment fixes \(K_J\), hence the selected paths. A different accepted wire string then needs a suffix merge or a different FORS secret with the same leaf image. Theorem A.1's `sm-tcr` table already includes those rows. The unopened-leaf extractor need only identify an eligible supplied preimage; it need not decide whether it equals an unavailable original secret. A.2 likewise uses already-masked tree rows and the same message-producer descent. No further 128-bit search term is needed.

**5. Sound pieces of Appendices B and C.** In B.2, the closed-`07`-cycle argument for identical wire states at unequal cuts is valid on a correctly defined collision-free ledger. In the FORS path-count argument, equal left and right child *values* do not create two fully witnessed paths: the two computed children would need equal outputs at distinct child tweaks. The \(2^{71.5}\) versus \(2^{69}\) comparison is a **candidate-message birthday scale**, not a compression count or a lower bound. For a precise probabilistic reading, sample messages independently from a sufficiently large space conditional on the fixed partial verifier, and subtract the probability of repeated input messages. The pair spaces have sizes \(2^{142}\) and \(2^{137}\), respectively.

For B.3, hiding against guesses of \(M\) under **any** key is the right entropy argument. Apply \(q_c2^{-\lambda}\) to silent guesses in the unconditioned hiding experiment, with entropy conditional on all public message side information; do not claim independence after conditioning on previous misses. For C.1, the final algebra is correct **if** \(L_{\rm corr}\) is established: the \(q_0^2R\) coefficient is bounded by \(245/3<82\), and the \(q^2/N\) coefficient is below 11. The missing part is probabilistic, not arithmetic.

**6. Appendix D.** Lemma D.1's without-replacement argument is valid: removing \(j\) salts removes at most \(j\) from the sum of win probabilities. The positive part, Jensen step, and union over fixed **classical** advice strings are in the right order.

In D.2, fixing the full classical history, rather than only the earlier win bits, leaves the oracle fresh off its recorded domain. The overlay belongs inside the *adversary*; honest algorithms use the independent oracle. Outside the new seed slice, a first honest overlap needs the fresh secret seed or a fresh full output to hit a previous chaining field. This gives the claimed \((r-1)\sigma(\sigma+1)/D\) charge. The classical single-user argument works for a fixed public seed independent of the fresh oracle.

For D.3, the distinction between \(M_{r-1}\) **chaining fields** and \(K_{r-1}\) **coordinates** is correct. Workspace win postselection does not create unsupported Fourier configurations. On a fixed previous-salt record, clean projection for the next salt gives a subnormalized state with an unentangled fresh slice. In compressed coordinates, slice emptiness and fixed-target `HIT` are diagonal and commute. The independent-root averaging is justified using the **clean reference** root, or equivalently an independent dummy root in the upper estimate on the prestate; one must not assume the unprojected real root is independent.

Finally, the one-pair CFHL readout is appropriate: log the first fallback escape to a public name, or, if none, the first differing message producer returning a reserved target. This supplies an actual \((x,y)\) with \(y=G(x)\), not merely a claim that the database “must know” a collision. History-controlled constant patches do not grow fallback `HIT`. With the slice clarification above, I find no independent blocker in D.3. `ai_qrom_single` matches its formula; it is not a quantum-advice result.

**7. Appendix E.** The visited-only reduction is a genuine time improvement **at the advertised cost of new scheme-specific assumptions**. `NewKey` supplies endpoints before a target is known; `SignKey` later supplies the one actual cut vector, which can be cached. This solves the release problem that online tweak registration alone did not solve. At an unused key, \(V\ge63\) ensures an endpoint-preimage witness without descending; at a used key, the known canonical target and suffix suffice. A FORS opening witness is needed only in a visited forest. The initial top payloads handle \(q_s=0\), and used-key-only suffix checks suffice for EU-CMA. The \(16384+512q_s\) key cap and the stated distinct joint-PRF cap are conservative with memoization. None of this lowers the simulator cost of **Theorem 1 under its original assumptions**.

**MAJOR REVISION**
