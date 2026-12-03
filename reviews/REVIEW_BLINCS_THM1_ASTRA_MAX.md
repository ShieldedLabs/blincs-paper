**Verdict: Theorem 1 is not proved as stated.** The two blocking problems are the verifying-key interface in Claim 3 and the running-time bound throughout the theorem. Claim 1 also uses a stronger PRF assumption than the one typed in §1.2. I do **not** find a counterexample to Lemma 1, the bottom-up `sm-ud` hybrid, or the factor \(3\) in Claim 7. Those arguments survive with the simulator details below.

### 1. Blocking — Claim 3 does not implement the Definition 6 experiment

Under Definition 6, the challenger supplies \(v\), and its oracle returns digests under **that** \(v\). Claim 3 instead generates a hybrid BLINCS fixture, obtaining a signing witness and its own \(v'\). It has no reason for \(v'=v\).

Equality of the *marginal distributions* of \(v\) and \(v'\) would not suffice. If the reduction gives \(v'\) to the forger, the challenge digests are under the wrong key. If it gives \(v\) to the forger, it does not have a fixture authenticating to the supplied root. In particular, taking `PK.seed` from the challenge and generating fresh WOTS secrets does not reproduce the challenge `PK.root`. Also, the distribution needed in Claim 3 is the **`GAME.2` joint distribution**, not necessarily the real key-generation distribution.

**Minimal fix:** let the `m-etcr` adversary register \(v\) before its first message-oracle query, retaining its setup state. Then Claim 3 registers the \(v\) it actually generated. Alternatively, define an honest-setup `m-etcr` assumption in which the challenger jointly generates the `GAME.2` key and supplies the reduction with the correlated signing fixture or generation tape. These are changes to the assumption; neither follows from the given challenger-supplied-\(v\)-only definition. The problem is missing correlated state, not a cycle in the computation of `PK.root`.

### 2. Blocking — the right-hand side of Theorem 1 uses the wrong time bounds

The definition of \(\mathrm{InSec}(\cdot;\xi,\ldots)\) explicitly bounds the adversary's **running time**. None of the reductions is entitled to run a time-\(\xi\) forger and then do additional work for free. In particular:

| Claim | Work additional to running the forger |
|---|---|
| 5 | Before receiving \(P\), construct and record the virtual \(F/H\) fixture; afterwards simulate signing and inspect verification. |
| 6 | Submit one layer/position's tweaks before receiving \(P\); **after** receiving \(P\), construct the hybrid fixture and evaluate its winning predicate. |
| 7 | Before receiving \(P\), sample and query the \(q_3\) inputs; afterwards reconstruct commitments, cuts, suffixes and trees, simulate signing, and extract. |

Claim 6 does **not** need to build the fixture in stage 1, but that does not save its time bound. For scale, \(2^{42}kt=2^{42}\cdot 61{,}440\) is already about \(2^{57.9}\) FORS leaf evaluations. Claim 5's full fixture is on the order of \(2^{59}\) public primitive evaluations. The target-count argument \(q_2\) is not a credit against this time. Claims 1–4 also have simulation costs; in particular, sending an explicit map in Claim 4 alone takes \(\Omega(2^h n)\) bits.

**Minimal fix:** use \(\xi_i=\xi+\tau_i\) in each corresponding RHS term, where \(\tau_i\) bounds that reduction's setup, oracle-input preparation, storage/processing, signing simulation, and verification/extraction work. For the `sm-ud` term one may take the maximum \(\tau_{\ell,r}\) over adjacent hybrids. A common upper bound on all the \(\xi_i\) also suffices.

This still permits a **concrete standard-model reduction** at the larger resources. It does not give a same-time bound. Nor does it give an asymptotic PPT implication from merely PPT primitive security if the parameter scaling makes the virtual fixture superpolynomial. Fixed \(h=42\) is a concrete cost, not by itself an asymptotic complexity statement.

### 3. High — Claim 1's PRF has the wrong output space

An oracle
\[
\mathrm{PRF}:\{0,1\}^{\kappa}\times\mathcal T_{\rm prf}\longrightarrow\{0,1\}^{n}
\]
cannot supply two independent \(n\)-bit halves on one `PRF_PAIR` query or a \(\kappa=2n\)-bit `KDF_SALT` key on one query. Security of one \(n\)-bit projection says nothing about the other half: the first half could be pseudorandom and the second a copy of the first.

**Minimal fix:** assume one **joint, tagged, \(\kappa\)-output PRF** under `SK.seed`. Split its output for `PRF_PAIR`, truncate it for `PRF_KEY`, and use it in full for `KDF_SALT`. Under this fix, the pair-counting factors \(kt/2\) and \(\mathrm{len}/2\) in \(q_1\) are justified. Separate marginal assumptions on the tags under a shared key are not the same fix.

### 4. Definition 7 and Claim 4 — the chosen-setup branch works; the two setup branches are not interchangeable

Choosing \(v,\{K_J\}\) **before** the signing draws does not make `u-tsr` logically trivial. It does make it a malicious-parameter assumption. For example, a subset family could have a designated weak key at which its output is constant in \(\mu\); a chosen map can install that key at every address. Security for independently sampled address keys would not justify security for that map.

On the **chosen-setup** reading, Claim 4 can generate the `GAME.2` fixture, register its actual \(v,\{K_J\}\), and retain the other secrets. This is a valid finite simulation at the corrected time bound. The fact that \(v\) was computed from a fixture is not a circularity. On the **“receive them”** reading, receiving \(v,\{K_J\}\) does not give a WOTS signing witness for that \(v\); the Claim 3 problem returns.

**High if the received-setup version is claimed to suffice. Minimal fix:** specify the chosen-setup experiment as the assumption used by Claim 4, freeze the map before signing, and charge for its representation and evaluation. If an efficient honest-random-map interface is desired instead, specify a shared, consistent lazy \(J\mapsto K_J\) oracle and a setup that lets the simulator retain the matching signing state. A free explicit exponential table is not a PPT implementation.

### 5. Definitions 1–2 and Claim 5 — a joint typed game is needed

**Medium — formal domain mismatch.** Definitions 1–2 use a single fixed input length \(\alpha\). Claim 5 needs a *single stage-1 oracle under the same hidden \(P\)* for both \(n\)-bit and \(2n\)-bit inputs. Two separate fixed-length `sm-tcr` assumptions do not directly implement this simulation: the reduction needs outputs of one type to construct targets of the other before \(P\) is disclosed.

**Minimal fix:** define the joint experiment on legal pairs \((T,m)\) with \(|m|=\alpha(T)\in\{n,2n\}\). Sample \(P\) uniformly from **\(\{s\parallel0^n:s\in\{0,1\}^n\}\)**, not from all 256-bit strings. Require injectivity of the tweak assignment on distinct virtual nodes/steps, including the FORS and hypertree uses of `NODE`. Disjoint tags alone prove separation *between* tags, not injectivity *within* one tag. Under these conditions the \(q_2,q_3\) counts raise no separate objection.

Claim 5 is allowed to **query more targets than its abort rule tests**. `GAME.5` excludes all indicated \(H\) second preimages and WOTS \(F\) second preimages at \(p\ge p_{\rm cut}\). It does **not** exclude a FORS-leaf \(F\) second preimage or a strict-prefix WOTS \(F\) second preimage. Its proof does not need either exclusion.

### 6. Lemma 1 and Claims 2–4: the proposed edge cases do not break them

- **Checksum and zero cut.** If the distinct verified message encoding has no larger message digit, it has a smaller one, hence a larger integer checksum, hence a larger checksum digit somewhere. Thus some digit strictly increases. Its canonical digit cannot already be \(63\), so its \(p_{\rm cut}\) cannot be zero.
- **Early prefix collision.** Once backward comparison from the endpoint establishes equality at \(p_{\rm cut}\), the verifier evaluated \(F_{T_{p_{\rm cut}-1}}(x')=z_{p_{\rm cut}}\), regardless of how it obtained \(x'\). A collision still earlier in the prefix does not invalidate that equation. It need not be the collision extracted by the reduction.
- **Wrong key at an unsigned address.** If there is no hypertree witness, the recovered commitment is canonical. If also there is no commitment second preimage, ordered-child equality reaches child zero and forces \(K^*=K_{J^*}\). This does not use a prior signature at \(J^*\).
- **Salt collection and replays.** Definition 8 works for Claim 2 with identity equal to the `opt_rand` **label** after Claim 1: iid keys per distinct label in the real branch, accidental equal keys using the same concrete hash, and independent random functions per label in the ideal branch. In Claims 3–4 an exact `(opt_rand, M)` replay must use the cache; the same \(M\) with a different `opt_rand` must make **another** challenge query on \(M\). Definitions 6–7 permit that repetition. The set of previously signed messages is preserved. There is no additional replay loss.

### 7. Claim 6 — the `sm-ud` hybrid survives

The key fact is conditional independence **given \(P\)**. The current layer's cuts are determined by lower layers, not by the hidden `sm-ud` inputs for this layer. The reduction can therefore submit *all* tweaks at the given layer/position and later use precisely the challenges for which \(p_{\rm cut}\ge r+1\).

- At \(r=1\), the hidden input is the original uniform \(z_0\).
- At \(r>1\), on an eligible chain, \(z_{r-1}\) was already made uniform by the preceding hybrid.
- At \(p_{\rm cut}=r\), the challenge is ignored. The simulator must use the **previous hybrid's** chain law: \(z_{r-1}\) was already randomized if \(r>1\), and is the uniform start if \(r=1\).
- At \(r=62,\ p_{\rm cut}=63\), the hybrid does replace \(z_{62}\); the anchor \(z_{63}=F_{T_{62}}(z_{62})\) remains a real image.

**The reduction can decide the win bit.** Starting at \(z_r=y\) on an eligible chain, it knows the cut anchor and every suffix state tested by `GAME.5`. It also knows every tested \(H\)-payload, the signing history and the address keys. No exclusion asks whether an input equaled the unknown \(z_{r-1}\). Changing the root is correct: the public key and all exclusion tests belong to the *current* hybrid.

**Low — complete the game indexing/predicate:** set \(G_{\ell,0}=G_{\ell-1,62}\) for \(\ell>0\), with \(G_{0,0}=\texttt{GAME.5}\). Step 4 must mean “evaluate the `GAME.5` winning predicate on the simulated fixture,” **not** “compare against a separately generated unmodified fixture.” With that interpretation and corrected time, I find no hybrid loss beyond the stated \(5\cdot62\).

### 8. Claim 7 — two simulator omissions; adaptive index selection is not fatal

**Low — missing \(p_{\rm cut}=0\) case.** Step 2 only initializes a chain when \(p_{\rm cut}\ge1\). For zero cut, sample an independent uniform \(z_0\) and compute its entire real suffix. There is no predecessor challenge on this chain, but its endpoints and suffix-collision tests are needed.

**Low — undefined \(j\) on failure.** Set \(j=1\) on failure, return \((1,1)\) for `sm-dspr`, and return \((1,x_1)\) for `sm-tcr` if the displayed TCR *equality* is desired. The latter is guaranteed not to be a second preimage. The failure index need not be random: guessing \(1\) contributes exactly zero to `succ − triv` on every failure.

**Witness-selection condition:** on a win, choose the first eligible witness in a fixed trace order using only the trace, opened-address set, canonical targets, anchors and images. Do **not** select among witnesses by testing \(x'=x_j\); make that test only *after* selecting \(j\).

With that rule the \(1/i\) argument is sound. Fix \(P\), the other input samples and simulation coins, and \(y_j\). On a transcript selecting \(j\):

- for an unopened FORS leaf, replacing \(x_j\) by any other member of its fiber leaves the transcript unchanged, including the fact that the leaf was never opened;
- for an active WOTS predecessor, its cut is fixed by lower layers, and replacing the predecessor within its fiber changes neither the anchor nor anything above it.

Thus the same transcript selects the same \(j,x'\) for every one of the \(i\) equally likely preimages. This proves \(\Pr[x'=x_j\mid S_i]=1/i\) **despite** adaptive index selection. The deterministic trace argument also extends to `GAME.6`: it needs the real cut-predecessor edge and real suffix, not real edges throughout the discarded strict prefix.

Consequently `succ − triv` is \(s_1-\sum_{i>1}s_i/i\), and TCR success is at least \(\sum_{i>1}(1-1/i)s_i\). The stated factor \(3\) follows. Definitions 3–5 do not require a change to obtain this conclusion.

### 9. §4: two overclaims, but no corresponding break of Theorem 2 or Proposition 3

**Medium — \(\alpha=2^{-42}\) is not automatic for live ROM signing histories.** Even with an ideal monolithic digest oracle, query the same \(M\) with two distinct salt identities. Given the first address \(j\), a repeat of the first randomizer reproduces \(j\). With otherwise fresh inputs the conditional probability is
\[
2^{-\kappa}+(1-2^{-\kappa})2^{-42}>2^{-42}.
\]
Public prequeries are another reason not to assert exact conditional uniformity. Also, a setup chosen using background-oracle information is not the independent static setup of Proposition 3.

**Minimal fix:** apply the exact-rational \(B\) calculation to draws satisfying its stated conditional premise, in particular the iid **padded slots** in Theorem 2. Do not identify the standalone \(B\) estimate with an adaptive Definition 7 bound without paying for the coupling/programming conflicts and specifying setup access. The maximum-load tail sum itself is valid.

**Medium — the classical \(\Theta\) claims in §4.2 are not all true.** Two concrete discrepancies:

1. In the single keyed whole-hash ROM, the corrected secret PRF has a **256-bit hidden key**. Its tagged random outputs can be coupled perfectly to the ideal family until a direct query guesses that key, at cost at most \(q/2^{256}\), not a tight \(\Theta((q+1)/2^{128})\).
2. For Definition 5 in the ideal classical model, let \(N=2^n\). Conditional on the query transcript, if a second preimage for target \(j\) has been observed, its singleton probability is zero. Otherwise, after observing \(r_j\) distinct inputs at that tweak, it is \((1-1/N)^{N-r_j}\). Distinct target tweaks give \(r_j\le q+1\) with \(q\) direct queries. For small \(q\) this probability is **below \(1/2\) on every transcript**, even for adaptively selected \(j\). Always guessing \(1\) is then optimal and the Definition 5 advantage is exactly zero. A conjectured *upper* bound is not a matching \(\Theta\) bound.

**Minimal fix:** give one-sided, model-specific upper bounds, distinguish the secret PRF from the salt collection, and do not assert matching lower bounds without proofs.

**Theorem 2 / Proposition 3 sanity check.** Under the stated whole-hash model and injective encodings, I find no separate counterexample to the displayed Theorem 2 bound. In particular, if a verifier first reaches an honest strict-prefix state *after* its supplied start, the preceding differing input produced the honest output at that tweak: that is already an addressed merge. The \(7{,}297\) verification count and the final numerator addition check out. Proposition 3's squared-norm hybrid also works under its explicit independent-background premise; it does not prove adaptive QROM `u-tsr` or EU-CMA.

**Bottom line:** the main repairs are to **who supplies \(v\) and its witness**, **whose running time is bounded**, and **which joint PRF is assumed**. The suspected pre-cut, zero-cut, and adaptive-multiplicity issues do not require a new cryptographic loss.
