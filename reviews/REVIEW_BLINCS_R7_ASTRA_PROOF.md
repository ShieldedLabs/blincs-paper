**Verdict: Major Revision.** `BLINCS_PAPER.md` and `blincs.tex` do not state the same construction or prove the same theorem. I would not accept the TeX manuscript as submitted. For the **Markdown** construction, I find the deterministic classification sound, the occupancy inequality sound, and the single-user classical ROM bound supportable with the stated constants. I do **not** find a missing \(q_h^2/2^{256}\) term in that proof. The principal outstanding mathematical issue in the Markdown is the distinction between **naming one hidden-fixture witness** and **submitting a trace containing a witness** in Theorem 3.

This is a source audit of the four supplied files. I did not run Lean, Python, or implementation test vectors. In particular, agreement with a Python formula is not evidence that the oracle game producing that formula is correct.

## 0. Blocking specification mismatch

Both papers assign PID `0x55` to incompatible hash inputs. This is not a notation difference: the same seeds need not give the same public root, and the same signing inputs need not give the same signature.

| Domain | `BLINCS_PAPER.md` §1.2–1.3 | `blincs.tex`, domain table and “Address packing details” |
|---|---|---|
| `PRF_PAIR` | FORS role 0, WOTS role 1; WOTS uses global key index \(i\) | Roles reversed; WOTS uses tree and packed local leaf |
| `PRF_KEY` | `55 02 || 0^2 || le64(J) || 0^4` | `55 02 || 0^6 || le64(J)` |
| `KDF_SALT` | `55 03 || 0^30 || vk || opt_rand(32)`, 96 B, **two** compressions | 60 B, `opt_rand(24)`, one compression |
| `FORS_LEAF` | Layer byte `00` | Layer byte `FF` |
| `CHAIN_STEP`, `WOTS_OTK_NODE` | Chain or child height in header; global \(i\); position or parent index in final word | Tree identifier and packed local fields |
| `NODE` | Child height starting at 0; FORS parent index \(g\mathbin{\gg}(h+1)\) | Heights starting at 1; different FORS tree-offset packing |
| `H_COMMIT_NODE` | Layer 0, child height in header, parent index in final word | Layer `FF`, height packed with index |

`verify_ufors_math.py:CALLS`, `check_address_encodings`, and the signing-work ledger support the Markdown version on the fields they check. In particular, the TeX signing count uses the cost of the **96-byte** salt KDF despite specifying the **60-byte** one. The checker does not compare every concrete domain preimage to an implementation. `Ufors.lean` does not provide that missing refinement.

**Fix:** designate one normative serialization, replace the other, and publish known-answer vectors that include the *input bytes* to each domain, not just signatures. Include a nonzero \(J\), a nonzero WOTS chain, a FORS parent above child height 0, and the promoted WOTS node. If both encodings have been distributed for use, distinguish them by suite identifier.

## 1. Theorem 1 and Lean

**Markdown: six exhaustive events, not five, and not mutually exclusive.** `Ufors.lean:ForgeryEvent` has constructors `msgTarget`, `hypertree`, `commit`, `forsTree`, `unopenedSecret`, and `subsetCover`. `ufors_fresh_message_classification` is the relevant corollary. The TeX five-event list is not the Lean statement.

The critical backward argument works:

* At an accepted root, equality of the output at an honest tweak implies equality of the ordered payload **or** a differing-payload merge. This applies to the Merkle paths and both folds. Singleton promotion is equality, not a hash step.
* At an equal WOTS public leaf without a fold merge, all endpoints are honest. If the verified target differs from the canonical target, checksum incomparability gives a chain starting strictly before its **canonical cut**. Either the supplied start is the exact honest state at that position or a differing state merges into the honest walk. This does not require a previous release. “Precedes every previous release” is not a useful definition at an unused address.
* At an equal commitment root without a commitment merge, equality descends to **all sixteen ordered leaves**, including leaf 0, \(K_J\). Thus \(K^*\ne K^{\rm hon}_{J^*}\) requires a commitment merge or a prior hypertree event, whether \(J^*\) was signed or unsigned. No separate key-guess event is needed.
* Without a forest merge, each selected secret is honest. Either at least one was never opened, or all were opened. In the latter case, an old digest is a message target and a fresh digest gives coverage. Since \(k=15>0\), full coverage implies a visit; an unsigned address cannot be covered.

There are minor differences in predicate strength: Lean’s `unopenedSecret` also records honest \(K_J\), and `subsetCover` records a visit. Both follow on the proof branch in question. The TeX grouping obscures the distinction between a differing-input leaf hash merge and exact recovery of a secret. Use the six constructors throughout, including event references in later sections.

**Mechanization boundary:** the formal result concerns `VerifySpec`, abstract `Oracles`, and valid honest fixtures. `Hash32` is `Nat`; `hMsg` abstracts the composition; `hSubset` produces a list whose length and range are hypotheses of the appropriate results. `packHdr16_injective` proves injectivity of a field serializer. It does not prove that a Rust/C verifier or either document passes the correct fields to it. `fors_parent_idx_injective` recovers the tree and **local parent**, not the descendant leaf. The Markdown largely gets this right. The `Signature` comment saying “24 B” is stale; its actual field is `Salt32`.

## 2. Coverage

**Markdown §3 defines \(\alpha\) and gives the requisite inequality. The TeX section does neither adequately.**

Write \(n=q_s\), \(D=4096\), \(p(r)=(\min(r,D)/D)^{15}\). The premise is a bound on the probability of hitting each fixed address **conditional on the preceding history of novel draws**. For any specified \(r\) slots at one key and one address, iterated conditioning gives an all-hit probability at most \(\alpha^r\). Therefore
\[
 \Pr[M_U\ge r]\le t_r:=\min\{1,U2^{42}\tbinom nr\alpha^r\}.
\]
No independence among address loads is needed. For a fresh uniform subset at a chosen address, the marked fraction is the product of the fifteen covered-set sizes divided by \(D^{15}\); this is at most \(p(M_U)\). Consequently, for \(c\le D\),
\[
 \mathbb E p(M_U)
 \le \sum_{r=1}^{c}(p(r)-p(r-1))t_r+
        (1-p(c))t_{c+1}.
\]
Markdown uses the unclipped union bound in the last term, which is valid. `exact_abel_fors_bound` chooses a small tail cutoff; it does not enumerate all loads to 4096. Its adjacent-hundredth test is the correct integer certificate for the **bound it computes**. The reported 130.04 is not the exact coverage exponent, a bound on every realized transcript, or a whole-scheme security level.

The TeX \(B_U\) binomial mixture describes a **uniformly routed trial**, under independent uniform openings. It does not describe a forger choosing the heaviest address. Its quoted numerical evaluations of even that mixture are wrong. A short check suffices: for \(N\sim{\rm Bin}(n,2^{-42})\) with mean at most one,
\[
 B_{\rm routed}\le \frac{\mathbb E N^{15}}{4096^{15}}
 \le \frac{\operatorname{Bell}(15)}{2^{180}}<2^{-149}.
\]
The middle inequality follows by expanding the ordinary moment into factorial moments, each at most one. This rules out both quoted exponents 130.40 and 122.07 for the displayed routed mixture at the stated budgets.

**Fix:** replace the TeX section with the maximum-load derivation. If retaining the routed mixture, label it as a different experiment. Deleting \(R\) from `H_SUBSET` prevents a reroll **at fixed digest and honest key**; it does not force an adversary making direct subset queries to choose addresses uniformly. The strongest feature of the Markdown proof is that it does not need that claim.

## 3. Theorem 2: adaptive classical ROM

The five lemmas have different meanings and numbering in the two documents. The defensible result is the **Markdown** one:
\[
 (q_h+1)B_{1,2^{-42}}
 +\frac{3q_h+C_{128}+135}{2^{128}}
 +\frac{6q_sq_h+4q_h+3q_s^2+6q_s+5}{2^{256}}.
\]

### 3a. Every 256-bit term

Let \(n=q_s,\ h=q_h,\ b_2=\binom n2\). These are conservative charges, not disjoint events or exact failure probabilities.

| Hop and test | Numerator over \(2^{256}\) |
|---|---:|
| Secret seed equals either public key | \(2\) |
| Direct query key guesses the seed or one of at most \(n\) hidden salt keys | \((n+1)h\) |
| New salt-key identity hits seed, either public key, or an earlier distinct salt identity | \(3n+b_2\) |
| Evaluated message key hits seed, either public key, or a salt key | \((h+n+1)(n+3)\) |
| Novel salt output repeats an earlier novel salt output | \(b_2\) |
| Novel salt output is an earlier adversarial derivation input | \(nh\) |
| Fresh honest message key hits an earlier adversarial message-role key or earlier honest message key | \(nh+b_2\) |
| Fresh slot digest hits an earlier adversarial subset-query digest or earlier used slot digest | \(nh+b_2\) |
| First background message evaluations hit a slot digest, final evaluation included | \((h+1)n\) |

The first four rows sum to
\[
 2nh+4h+\tfrac32 n^2+\tfrac{13}{2}n+5;
\]
the next four sum to \(3nh+\tfrac32n(n-1)\). Adding the last row gives **exactly** \(6nh+4h+3n^2+6n+5\). I find no missing cross term. `check_theorem2_ledger` checks evaluations of these identities on a grid; the algebra proves the identities, and neither substitutes for the game argument.

The qualifications that make the charges valid are important:

* The \(h+n+1\) count includes direct **derivation** queries, honest derivations, and final verification. Test a salt-key/message-key pair when the **later** key is created. Direct hidden-key guesses made before creation of a salt identity are covered as well.
* \(R^*=R_i\) is allowed. It reuses \(D(R_i)\), but \(M^*\ne M_i\) means the raw message input is not the signed one. Even *distinct* derivation inputs can yield equal keys. Use one message table indexed by actual `(key, message)`, not separate tables by salt. TeX’s “shared iff” is false.
* `vk = pk_key32` when the root is zero costs **no** \(2^{-128}\) abort. Their structured inputs have disjoint tags. Conversely, tag separation alone does not protect a hidden seed equal to a public key, which is why the first row is present.
* Repeated `opt_rand` deliberately reuses a salt-key identity. Different messages then use different raw inputs. Equal `(opt_rand, message)` replays everything and opens nothing. There is **no** \(b_2/2^{192}\) payment in the corrected proof, nor a \(b_2/2^{256}\) payment for repeating that input. The Markdown field is 256 bits in any case.
* The direct-query simulator must dispatch a single raw query once: recognize correctly keyed public structured inputs, otherwise use consistent raw/background entries, with memoized high halves for truncated outputs. Hidden-key hits and derived raw-key aliases are charged in the comparison. One must not hand the adversary access to the internal secret table.

The TeX matrix and Lemma 1 are not an alternative derivation of this ledger. In particular they do not track all adversarially evaluated derivation outputs, and the bad-event wording includes intended replays. Also, \(6\cdot2^{-88}\) is **larger**, not smaller, than \(2^{-128}\). At \(h=2^{128}\) the linear 128-bit part already makes the full probability bound trivial.

### 3b. Lazy sampling, pre-instantiation queries, and strict-prefix recovery

**Markdown Lemmas 2–3 supply the argument the TeX proof is missing.** Do not justify this by saying that a real secret remains uniform *conditioned on no successful adaptive guess*. That conditioning can rule out previously tested values.

1. **Merges:** generate the finite honest DAG in topological order, assigning one independent honest output per tweak. At that tweak all *different* payloads use an independent background table. This has the random-function law because the honest payload depends on predecessors, not on the table at its own tweak. For this argument only, even revealing the fixture is safe: the first evaluation of a different payload still hits its specified target with probability \(2^{-128}\). This covers queries *before* first signing use just as it covers later ones. Cost: \((h+C_{128})/2^{128}\).
2. **Forest secrets:** do **not** reveal that fixture for the preimage argument. Generate a leaf secret and its public label independently. While unopened, answer external queries from background and silently flag exact guesses. On opening, install the honest mapping. The comparison transcript has not used the still-hidden secret to produce earlier answers. The other half of a PRF pair is independent. Cost: \((h+15)/2^{128}\), including final supplied secrets.
3. **WOTS:** cut at the canonical position, not the lowest observed release. Generate strict-prefix strings independently of the cut anchor; derive suffixes and ancestors from the anchor. Each omitted prefix mapping is at a distinct position tweak. Higher-layer cuts can depend on lower roots because those roots in the comparison do not depend on the omitted prefix strings. A direct prefix query guesses **one addressed position**, not any of 63 states. In the final verifier’s first contact with a strict prefix, contact at the start is a candidate guess; later first contact from a different state is already a chain merge. Cost excluding merges: \((h+120)/2^{128}\). This works at never-used signing addresses.

For publication, explicitly say that honest internal signing and self-verification read the honest fixture in these comparisons; the altered query interface is the **external** one. Flags are silent, and costs are first-bad bounds, not postselected independence claims.

The verifier cap is correct:
\[
 15+180+15+115+42+5(1386)=7297.
\]
It counts public 128-bit evaluations, not adversarial trials per verifier position. **The TeX \(C_{128}h/2^{128}\) argument is not valid as stated.** At \(h=0\) it gives zero for those events, even though final verification makes fresh evaluations. At \(n=h=0\), TeX Equation (1), with zero coverage, gives only \(5/2^{256}\). In the typed game the final root evaluation on an untested differing payload alone has a \(2^{-128}\) match probability; an honest payload matches with certainty. This is a substantive edge-case failure, not merely a loose constant.

### 3c. Late programming, future signatures, and “Case B”

**The sequence of all returned \(J_i\) is not iid.** With frozen `opt_rand` and a repeated message, two returned addresses are equal with certainty. Even for random `opt_rand`, the TeX statement cannot ignore identical-pair replays. Its Lemma 4 also states \(nh/2^{256}\) and derives \(2nh/2^{256}\).

The right object is the Markdown **padded table of independent slots for novel pairs**, not the vector of observed signing addresses. Actual openings are contained in the full table’s envelopes. The programming conflict charge is the four middle rows of the ledger above. This handles both replay and adaptive stopping without asserting independence of the observed transcript.

For coverage, fix that table, **not the final interactive transcript**. At the first background subset evaluation at any chosen \(j\), the first 180 output bits are uniform, so the chance of hitting its envelope is at most \(p(\widetilde M)\). The envelope already includes slots that could be consumed by *future* signing queries. Repeated background evaluations count at their first evaluation. A successful fresh digest cannot use an honest programmed subset input. There are at most \(h+1\) trials; average over the table.

This answers both ordering questions. Even if the subset query comes **first**, success requires a covered background subset output. Charge that necessary event and grant the adversary the subsequent digest match for free. **No \(q_1q_2p_{\rm cov}(r_{\max})/2^{256}\) term is needed in the corrected equation.** The TeX argument does not prove its asserted product bound or correctly incorporate it into Equation (1). Delete the case split rather than adding a birthday term. Likewise, in the other ordering, conditioning on the actual future signed transcript is not justified by saying the next digest was fresh when drawn.

## 4. Theorem 3: sufficient properties, but specify who extracts the witness

The Markdown has the right **hybrid structure**:

* First replace the secret tagged function, preserving repetitions, truncation and paired outputs.
* Then replace raw salt hashing by a real-or-random **collection** indexed by distinct salt-key identities. In the real branch actual equal keys implement the same concrete function; in the ideal branch the game must specify independence across identities and consistency within an identity. A one-key PRF advantage cannot be inserted without a reduction or loss.
* Keep `KDF_MSG`, the raw message function, `H_SUBSET`, the public tree functions and the public-key distribution concrete. The message game uses a proposed \(R^*\), not an independently chosen challenge key. The subset game includes actual transcript routing. No *additional* related-key theorem for `KDF_MSG` is needed **because these games already include the composition and its dependencies**. This is not a derivation from ordinary independent-key eTCR. Nor is \(K_J\) hiding required to conclude equality at a commitment opening.

**Blocking for the literal tight inequality:** the text defines single-witness games (“name a chain, a position …”, “output a public tweak and differing payload”), says the adversary lacks the fixture, then treats extraction by comparison to the hidden fixture as equivalent to challenger scoring the whole verification trace. Those are different games. The reduction can compute the verifier’s list of candidate starts. It generally cannot tell **which** is the exact hidden prefix at an unused address. More running time for ordinary verification does not grant access to the challenger’s secrets.

Choose one exact fix:

1. **Keep coefficient one:** define list/trace properties. The challenger scores at most \(C_{128}\) differing-payload candidates, 120 addressed WOTS starts, or 15 addressed forest secrets, respectively. Specify the list format and limits. The reduction computes those lists publicly; only scoring needs the fixture. The tests need not require an accepting signature, so they are not disguised EUF-CMA wins.
2. **Keep single-witness properties:** select a uniformly random padded candidate. Allow losses up to \(C_{128}\), 120 and 15 on the respective single-witness advantage terms, unless a better public extractor is proved.

Message-target and subset witnesses can be read directly and do not have this selection problem. A challenger can recompute the relevant canonical material on demand; there is no need to instantiate every forest on the planet to score a local witness.

Thus the seven terms are **sufficient as explicitly specified trace games**, not established with the same coefficients for the stated named-witness games. They are scheme-specific sufficient properties, not seven independently necessary properties. The TeX labels `CR-256` and ordinary-sounding OW/eTCR names obscure this. Its failure table also overclaims: a PRF distinguisher need not give key recovery, and one earlier chain state need not permit signing an arbitrary target.

## 5. Proposition 4: static quantum search

**Markdown proof: valid for the stated independent-background experiment. TeX application: invalid for an arbitrary fixed transcript.**

Condition on a classical transcript \(T\) generated independently of the fresh background. The marked **output sets** are now fixed; the marked **input locations** are not. At each fresh \(x\), let \(p_x\) be the density of its marked outputs and \(p_* = p(M_U(T))\). For \(p_*<1\), draw independent \(b_x\sim{\rm Bernoulli}(p_x)\), draw \(G(x)\) uniformly unmarked independently of the bits, and on \(b_x=1\) replace that value by an independent uniform marked output to get \(H(x)\). Then \(H\) has the random-function law, and \(G\) is independent of the marked locations **conditional on \(T\)**.

That last independence is exactly what justifies the BBBV step. For baseline query weights \(w_x\) obtained using \(G\),
\[
 \mathbb E\!\left[\sum_x w_x b_x\mid T,G\right]
 =\sum_x w_xp_x\le p_*.
\]
One query contributes squared norm change at most \(4\sum_x w_x b_x\). Telescoping and Cauchy–Schwarz give \(4Q^2p_*\) for the expected squared final-state distance. Baseline success scored with the same hidden bits is at most \(p_*\); projecting and taking the RMS triangle inequality gives conditional success at most \((2Q+1)^2p_*\). The \(p_*=1\) case is trivial. **Only now** average over transcripts and use \(\mathbb E p_*\le B_{U,\alpha}\).

TeX effectively uses \(p\le B_{U,\alpha}\) after fixing *any* transcript. An expectation bound says no such thing; rare highly loaded transcripts exist. Exclude honest programmed inputs or make them ineligible for scoring, and do not give prior quantum side information correlated with the fresh background. The result is a static **subset-search** bound, not full quantum forgery security, not an adaptive QROM reduction, and not a NIST category determination.

## 6. Tightening and disposition

I would **repair the proofs before changing the primitive**. The largest zero-cost improvement is already present in the Markdown: use one addressed target per direct query and count the verifier separately. Two design variants are worth considering under a **new PID**, not as silent edits:

* **One hidden salt key per signing key.** Derive \(a=\operatorname{KDF}_S(\mathrm{PID},\mathrm{tag},vk)\) once and use \(R=H_a(M\parallel\mathrm{opt\_rand})\), with a fixed 32-byte final field. The encoding of the pair is injective, exact replays remain exact, and the verifier is unchanged. This removes the collection of salt keys from both the PRF assumption and the alias ledger. It trades per-signature key diversification for a long-lived secret and changes the salt-stream work; reassess side channels and compression counts. It is a simpler reduction, not automatically a safer implementation.
* **Reconsider transmitting \(K_J\).** The ROM coverage argument already grants arbitrary address choice and does not rely on secrecy of \(K_J\) before first use. A variant could hash the public digest/address into the subset directly, commit to the fifteen ordered roots, remove `PRF_KEY`, and save 16 signature bytes and one fold call. This removes the key-binding proof obligation. It also changes the **concrete** subset game by making unopened-address inputs publicly evaluable; reprove and reassess that game rather than transferring a BLAKE3 claim. A less invasive assumption improvement is to require the concrete subset witness to include a reachable fresh \((R,M)\), instead of requiring hardness for arbitrary proposed digests.

The linear ROM coefficient \(3q_h\) is conservative, not an optimality result. Forest-secret guesses and WOTS-prefix guesses use disjoint direct-query tags. A **joint** comparison game could exploit that shared budget; do not simply subtract a \(q_h\) from bounds proved in different comparison games.

| Severity | Required action |
|---|---|
| **Blocking** | Resolve the incompatible PID `0x55` specifications. Replace the TeX occupancy, ROM equation/proof, and fixed-transcript quantum application. Define Theorem 3 as trace/list games or pay single-witness selection losses. |
| **High** | Align classification with the six Lean constructors and canonical cuts at unused addresses. State novel-slot rather than all-record independence. Specify the direct-query dispatch, shared raw message table, replay behavior, and final-verifier queries in the normative proof. |
| **Medium** | Distinguish conditional honest routing from marginal uniformity, expected maximum-load bounds from per-transcript bounds, and concrete transcript-aware assumptions from standard eTCR/OW. Remove claims of arbitrary-target signing from one inversion, guaranteed distinct pseudorandom salts, or Category 1 from static search. Keep multi-user occupancy separate from multi-user EUF-CMA. |
| **Low** | Correct the stale Lean salt comment, “every fixed-input hash” wording, numerator comparison to \(2^{-128}\), and checker descriptions implying a mechanized game proof. Label the certified hundredths as floors for the specified rational upper bound. |

**Bottom line:** I find no signed-versus-unsigned \(K_J\) hole, no replay birthday penalty, and no missing reverse-order subset term in `BLINCS_PAPER.md`’s classical ROM result. The release blockers are that `blincs.tex` still publishes materially different mathematics and bytes, and that Theorem 3 claims a tight witness reduction without fixing who is allowed to identify the witness.
