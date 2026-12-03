**Verdict on `dpors-pure/BLINCS_SECURITY_REDUCTION.md`:**

| Result | Referee verdict |
|---|---|
| Theorem 1, including the two coefficient‑1 terms | **Survives** under the stated joint primitive assumptions and charged simulation times. Neither Claim 7 simulator needs a forbidden preimage or opening. |
| Corollary 1 | **Survives as a deterministic trace lemma**, conditional on not already finding an \(H\)-second preimage. It does **not** by itself give the claimed visited-only online `sm-ow` reduction. |
| §4.2 `sm-ow-open` bounds | **Correct for classical openings**, including openings interleaved with quantum hash queries. The independence sentence is not a proof; a changing-reference-oracle proof works. |
| §4.2 generic bounds as a whole | **False as stated.** In particular, Definition 8 has a birthday distinguisher making **zero direct hash queries**. |
| Theorem 2, Stage A | **Blocking gap in the written proof, not a counterexample to the displayed EU-CMA inequality.** A previously queried parent can become decodable without any of the listed bad events. The displayed coefficient can nevertheless be retained with a different bad-event argument, given below. |

## 1. Theorem 1: Definitions 1–8 and Claims 1–7

| Definitions / claim | Check |
|---|---|
| Defs. 1–2; Claim 5 | The joint typed oracle under one hidden \(P\) repairs the old defect. The reduction can use an \(F\)-output to form an \(H\)-input in stage 1 without knowing \(P\). It may register all honest inputs and extract only at the \(H\)-nodes and WOTS suffixes tested by `GAME.5`. This relies on the stated **within-tag** as well as between-tag injectivity; it is not established merely by counting tags. |
| Joint PRF; Claim 1 | A random **256-bit** output per distinct label gives independent halves, a valid truncation, and a full salt key. Oracle responses must be memoized by full label. The pair counts in \(q_1\) are then valid. |
| Def. 8; Claim 2 | After Claim 1, distinct salt labels for the fixed \(v\) really do get iid keys, **not** keys sampled without replacement. Definition 8 reproduces accidental equality in the real branch. No other part of this simulation needs the salt key. |
| Def. 6; Claim 3 | The reduction now registers its own \(v\) and retains the matching `GAME.2` signing state. An exact pair replay uses the cache; the same message under a new label gets a fresh oracle draw. This gives the right joint distribution, not just the right marginal on \(v\). |
| Def. 7; Claim 4 | Registering the actual \(v,K\) before the signing draws works. The assumption is the **chosen-setup** one, and the table is charged. The remaining random signing state can be generated lazily where it is not needed to form \(v,K\). |
| Def. 3; Claim 6 | The cut at layer \(\ell\) is determined by lower layers and is independent of the current layer's hidden challenge inputs **conditional on \(P\)**. At \(p_{\rm cut}=r\) the simulator correctly ignores the challenge and uses the previous hybrid law. At \(r=62,\ p_{\rm cut}=63\) it randomizes \(z_{62}\) and computes the real edge to \(z_{63}\). The predicate is evaluated on the current fixture. The loss is \(5\cdot62\). |
| Defs. 4–5; Claim 7 | Both games ask for **any** preimage of the indexed image. Neither asks whether it is the planted preimage. This removes the multiplicity argument and its loss. Details below. |

The \(q_2\) count also checks: there are 23 fold nodes per WOTS key and strictly fewer hypertree authentication-tree internal nodes than WOTS keys in total. The \(q_{3,\mathrm{wots}}\) and \(q_{3,\mathrm{fors}}\) counts are counts of distinct indexed tweaks, not time credits.

**Low — concrete time qualification.** The symbolic repair \(\xi_i=\xi+\tau_i\) works. The displayed primitive-evaluation estimates are not complete bit-time or compression-time bounds for arbitrary-length messages. Charge the total message processing, oracle I/O, table operations, and verification/extraction in \(\tau_i\); interpret the numeric counts as fixed-structure work or specify a message-length bound. Claim 3 need not initialize an entire random virtual forest eagerly.

### Claim 7a: the `sm-ow` simulator has exactly the information it needs

Fix \(P\). For a layer-\(\ell\) chain, the index \(p_{\rm cut}-1\), when used, is chosen from lower-layer data, not from the hidden inputs for that chain. Consequently, selecting the corresponding challenge image gives exactly the marginal law \(F_{P,T_{p_{\rm cut}-1}}(U)\) required by `GAME.6`. The selection need not be independent of \(P\). Unused challenge images can simply be ignored.

| Canonical cut | What the simulator stores | What `GAME.5` can test on that chain |
|---|---|---|
| \(0\) | Locally sampled \(z_0\) and the whole real chain | All steps \(0,\ldots,62\) |
| \(1\) | \(z_1=y_{T_0}\), then \(z_2,\ldots,z_{63}\) | Steps \(1,\ldots,62\); **not** the input to step 0 |
| \(2,\ldots,62\) | Challenge cut anchor and its entire real suffix | Exactly the steps starting at or above the cut |
| \(63\) | \(z_{63}=y_{T_{62}}\) | **No** suffix step; \(62\) is the challenge edge, not a tested suffix edge |

For every tested suffix step \(p\), the simulator knows **both** the honest input \(z_p\) and output \(z_{p+1}\). It also knows every tested \(H\)-payload: all FORS secrets are local in 7a, and every WOTS endpoint, fold, and Merkle node is computable. It knows the signing history, cuts, address keys, and signed digests. This suffices to decide the entire `GAME.6` win bit. Signing releases the stored anchor, never the missing predecessor. An unused key requires no release at all; in this **full-fixture** reduction its canonical target is still available.

On a WOTS witness the verifier itself supplies or computes \(x'\) at \(p_{\rm cut}-1\). Testing \(F_{P,T}(x')=y_T\) needs no hidden input. Thus
\[
\Pr[M_{7a}\text{ wins}]\ \ge\ \Pr[\texttt{GAME.6 win}\land E_{\rm wots}].
\]
**Low — probability wording only.** Use this intersection and inequality, or define the event to include winning and allow an explicit failure output. An arbitrary legal fallback can accidentally win OW, so literal equality of the two success probabilities is unnecessary.

### Claim 7b: no opening of the extracted target is needed

The leaf **image** is enough to construct each FORS tree and every tested honest \(H\)-payload. `GAME.5` does **not** ask whether a supplied FORS secret differs from its honest preimage. For extraction the simulator checks the opening history and \(F_{P,T_j}(s')=y_j\); it must not, and need not, ask whether \(s'=x_j\). All WOTS data needed for the other exclusion tests are local in 7b. Caching by full leaf index uses at most \(15q_s\) openings, even before exploiting exact signature replays.

The exhaustion argument works: absent the excluded hypertree collisions, a differing verified target gives an increasing digit and a cut-edge preimage. Otherwise the reconstructed commitment is canonical. Absent a commitment collision this forces equality of **child zero** as well as the fifteen roots. Absent a FORS tree collision the selected leaf images are canonical. If none is unopened, `msgTarget` or `subsetCover` has already excluded the win. Disjointness of the two extraction events is not required. **Both coefficients are 1.**

## 2. §4.2: adaptive classical openings with quantum hash queries

**Medium — proof gap; the claimed order of the bound is repairable.** Independence of the original samples \(x_i\) does not imply independence conditional on a real adversary's quantum state and adaptively chosen opening transcript. The useful independence is in a **reference experiment**, not that real conditional distribution.

Here is a direct proof. Put \(N=2^n\) and first take fixed distinct target rows. Sample \(x_i,y_i\) independently uniformly. In row \(i\), sample a background \(G_i(z)\) uniformly from outputs other than \(y_i\), independently at each entry. Mark \(z=x_i\), and independently mark each other entry with probability \(1/N\). The real row equals \(y_i\) on marks and \(G_i\) elsewhere. This is exactly a random function with challenge \(y_i=F_i(x_i)\). A fixed location has mark probability
\[
\rho=\frac1N+\left(1-\frac1N\right)\frac1N.
\]

Use the following reference oracle: **unopened** rows use \(G_i\); **opened** rows use their real functions. Both experiments return \(x_i\) on a classical opening. In a reference branch with a given classical opening history, the computation has never depended on the hidden marks of any still-unopened row. In particular, choosing which row to open next does not invalidate that invariant. Opened rows can have arbitrarily large query amplitude: the real and reference query operators **agree** there.

Thus the expected squared norm change for one quantum hash query on the reference computation is at most \(4\rho\). The reference final answer is marked in an eligible row with probability at most \(\rho\). Telescoping the queries and applying the RMS triangle inequality after projecting onto success gives
\[
\Pr[\mathrm{win}]\le (2Q+1)^2\rho.
\]
Classically, the analogous first-hit bound is \((q+1)\rho\). Neither bound pays for the number of classical openings. The fact that the reference oracle changes a row at opening time is intentional; it is a comparison computation, not a proposed implementation of a fixed random function.

If direct ideal-primitive preprocessing is allowed **before** tweak commitment, charge it too. One can use an independent primitive table in the subsequently selected public-parameter slice during preprocessing, switching to the fresh challenge slice after commitment. Before disclosure, the mean query weight on that slice is at most \(1/|\mathcal P|=1/N\) in the independent reference computation. This adds at most \(2Q_{\rm pre}/\sqrt N\) in RMS norm to the **search-success** argument and preserves the stated order. The proof is not a result for coherent superposition access to `Open`.

### Separate, genuine errors in the generic table

**High — the `PRF_salt` column omits a no-direct-query birthday term.** Query \(m\) distinct labels on the same one-block message. Write \(D=2^{256}\) and \(a=(D)_m/D^m\). In Definition 8's ideal branch, all answers are distinct with probability \(a\). In the real ideal-compression branch they are all distinct with probability **\(a^2\)**: first all keys must be distinct, then their single-block outputs must be distinct. The advantage is \(a(1-a)\), of order \(\binom m2/D\) for \(m\ll\sqrt D\). This uses \(q=Q=0\) direct queries. It contradicts the classical entry and, as a parameterized bound, the quantum entry as well.

**Fix:** with separate direct-query and challenge budgets, include at least the key-collision term. In the classical whole-keyed-hash RO, \((\binom m2+mq)/D\) is the elementary collision-or-key-guess upper bound. Do not transfer that ledger to arbitrary-length compression-mode hashing for free.

**High — model identification.** The secret tagged PRF bound \(q/D\) by hidden-key guessing is a **whole-keyed-hash RO** argument. For example, if two legal `KDF_SALT` inputs have different first blocks and the same last block, their full outputs coincide with probability \(2/D-1/D^2\) in the compression model, not \(1/D\): the first-block CVs can coincide. A joint PRF game over multiple \(v\)'s cannot assume a restriction to one fixed prefix without saying so. More generally, the classical Stage A argument is not a quantum indifferentiability theorem for the raw-message functions. **Fix:** identify the oracle and budgets per column, prove or charge the mode lift where needed, and restrict the `u-tsr` column to the independent static experiment. Proposition 3 is not an upper bound on adaptive chosen-setup Definition 7.

These errors do **not** invalidate Theorem 1: its RHS uses the actual insecurities, not the table entries.

## 3. Corollary 1

Let \(s\) be the checksum. The sum of all verifier digits is exactly
\[
V=(1386-s)+(s\bmod64)+\lfloor s/64\rfloor
  =1386-63\lfloor s/64\rfloor .
\]
Since \(s\le1386\), \(V\ge63\), attained by the all-zero message digits. Hence there is a chain on which the verifier executes step 62.

**Low — state the necessary antecedent.** Equality of the recovered WOTS *fold root* alone does not imply equality of that chain's endpoint. First descend the authentication path and endpoint fold: either extract an \(H\)-second preimage there, **or** the endpoints agree. In the latter case the verifier's last step on the chosen chain gives
\[
F_{P,T_{62}}(x')=z_{63}.
\]
An earlier `CHAIN_STEP` second preimage, even on that very chain, cannot invalidate this equation. “Never revealed” means not released at that indexed position by signing, not a deterministic guarantee of numerical inequality with every revealed string.

The locality induction then works: at a used key its signed canonical target and previously visited child are available; at an unused key there is no need to compute the child target. At the bottom, a used key's FORS forest was visited.

**High — locality is not an online challenge embedding.** The remark claiming the \(2^{42}\) dependence is removed “whenever tweak submission is online” does not follow. When a top-tree endpoint is fixed at key generation, the simulator does not yet know whether that key will later sign. Embedding an OW image at step 62 lets it handle an unused key, but does not let it release an earlier state if that key is subsequently used. Conversely, knowing a locally generated endpoint does not let it retroactively turn the endpoint into an OW challenge. **Minimal fix:** claim visited-only **witness location**. A visited-only primitive reduction needs a specified game and a simulator handling later use; online submission alone is not such a simulator.

## 4. Theorem 2, Stage A

### Flags and keys

The specified flags for the first 32 output bytes check out:

| Operation | Flags |
|---|---|
| Single-block keyed root | \(27\) |
| Multi-block single chunk | first \(17\), middle \(16\), root last \(26\) |
| Chunk in a multi-chunk hash | first \(17\), middle \(16\), end \(18\); single-block chunk \(19\) |
| Parent | non-root \(20\), root \(28\) |

A parent uses **\(h=K\)**, ordered block \(L\|R\), counter zero, and length 64. Its two child references are **in the block**, not in \(h\). In a continuation compression, by contrast, \(h\) is a reference. An adversary can deliberately choose a key equal to a previously seen CV. This is not a rare collision and need not be a bad event: the parser must distinguish a **literal key** from a **reference** by the node type.

`KDF_SALT` can share a flag-17 prefix computation with another hash under the same key. Sharing an identical tuple is correct. Its flag-26 final call is not a non-root chunk end. If the whole keyed byte string is identical, the whole-hash oracle must also be shared; separating raw and structured *roles* where necessary is a Stage B obligation.

### Blocking — the written list of Stage A deviations is incomplete

Consider a valid first 1024-byte chunk under a public \(K\), with known CV \(L\). Query the root parent on \(L\|u\) with a not-yet-resolved word \(u\). Later evaluate a one-block final chunk at chunk counter 1, flag 19. If its CV is \(u\), the old root now has a complete valid decoding. Its previously sampled independent answer need not equal \(\mathcal O(K,M)\).

This can happen with **all compression outputs distinct**, with no output hitting the parent chaining-value argument \(K\), and without any secret key or `KDF_SALT` guess. It is a late resolution of a reference **in a parent payload**. This refutes the stated *only-if* justification, not the numerical inequality by itself.

**High if implemented literally — malformed root queries.** Flag 27 and \(t=0\) are not sufficient for the parenthetical immediate decoding rule. One must in particular require \(m[b:64]=0\). Otherwise distinct raw compression tuples differing only in the padding get the same simulated answer with certainty. Apply full canonical validation, including lengths, counters, tree shape, common key, and legal message domain; cache answers by **full tuple**, including initially undecodable roots. Restrict the concrete statement to byte strings with supported BLAKE3 lengths/counters.

A fixed-IV or single-mode indifferentiability statement alone does not deliver the claimed chosen-key interface and exact coefficient. The input to be decoded here is **\((K,M)\)**. There is no intrinsic parent-key obstruction to proving that stronger statement.

### A repair that retains the displayed coefficient

The following is a way to supply the missing mode lemma without relying on an unspecified constant in a BDPA citation. Let \(s_0\) be a fixed cap on total compression evaluations and \(D=2^{256}\).

1. **Split non-root from root.** Fix the non-root random function \(g\). The honest full digest is \(r(\Phi_g(K,M))\), where \(r\) is an independent root random function and \(\Phi_g\) is the canonical final compression tuple. In the ideal system, simulate non-root queries by lazy \(g\). On a new direct root query, use \(\mathcal O(K,M)\) only for a unique, already resolved, canonically valid decoding; otherwise assign a private random answer. This uses at most one whole-oracle query per direct query.

2. **Expose in the right order.** In the ideal experiment process direct queries in their actual order. Left-interface calls are answered by \(\mathcal O\); they need not tell the simulator anything. **Afterwards**, for the proof only, append the bottom-up non-root computations of all actual left-interface calls using the same \(g\). These shadow computations count towards \(s_0\). A previously unqueried non-root tuple has a fresh uniform output when exposed this way.

3. **Count resolved nodes and pending references together.** A structurally legal tuple has a fixed list of reference fields: zero at a start, one at a continuation, two at a parent. Call a tuple resolved when all its references have well-founded resolved producers. Only resolved **non-root** tuples supply CVs. Flag either a collision of two resolved producers or the first occasion on which a previously unresolved tuple becomes resolved after its initial submission.

   For a new resolved non-root output, **each earlier tuple forbids at most one word**. An earlier resolved producer forbids its output. An earlier pending tuple forbids its last missing reference value **only if just one distinct value remains missing**. If two distinct values are missing, no single new output can complete it at this step. A resolved root forbids nothing. An unresolved producer cannot itself provide a well-founded resolution. Any cascade of late resolutions already triggers the first one. Thus the bad probability is at most
   \[
   \sum_{i=1}^{s_0}\frac{i-1}{D}=\frac{\binom{s_0}{2}}{D}.
   \]
   Counting *all* output collisions and *all* hits on either parent field as separate events would **not** justify that coefficient.

4. **Check oracle consistency.** With neither event, every direct root supported by an honest shadow computation was already structurally resolved at its first direct submission. Its unique resolved tree recovers the same \((K,M)\), with the key literal at starts/parents and canonical re-encoding checked. Two honest inputs sharing a root tuple must decode to the same pair. Conversely one pair cannot canonically encode to two different root tuples for fixed \(g\). Thus, on good transcripts, real root-table lookups and ideal lookups have exactly the same equality pattern, including repeats and undecodable direct roots. Their fresh uniform answers can be coupled. This last check is needed in addition to the birthday calculation.

This argument gives the required classical two-interface comparison with \(\binom{s_0}{2}/2^{256}\); the extra \((2n+1)q_c/2^{256}\) can be retained as slack. It is **not** a substitute for accounting for pending references.

**Composition:** one distinguisher samples \(S\), runs key generation, the stateful signing oracle, the forger, and verification, and routes all construction evaluations to the left interface. Secret keys held inside that distinguisher do not invalidate single-stage indifferentiability. In the ideal experiment the right simulator has only its direct-query transcript and its \(\mathcal O\) access, exactly as required. Apply
\[
\Pr[\mathrm{real\ win}]
\le \Pr[\mathrm{unconditional\ ideal\ win}]+\epsilon_{\rm indiff}.
\]
Do **not** assert that conditioning on “no Stage A deviation” preserves an unconditioned RO or iid padded-slot distribution. Use a worst-case cap \(s_0\) in both experiments, or truncate at a cap and charge the overflow probability; a realized random \(\sigma\) is not a deterministic RHS. With this hop, the stated Stage B numerators add as displayed, and \(367+5\cdot1386=7297\).

**Disposition of the previous nine findings:** findings 1–8 are repaired or superseded for **Theorem 1**, subject to the time qualification above. Finding 9's occupancy objection is repaired for the iid padded slots and the explicitly independent static experiment. Its broader generic-security objection is **not** fully repaired: switching from \(\Theta\) to one-sided bounds does not fix a missing birthday term or a change of oracle model. The prior whole-hash audit also cannot validate the new compression-function hop without the additional argument above.
