## Verdict: Major Revision

**No, Draft 3 does not yet claim only what it supports.** It has withdrawn the unsupported scheme-wide security bound, repaired the impossible unranking hypothesis, and corrected the FORS occupancy calculation. The 5,142-byte flagship and its quoted compression counts are supported by the stated cost model. These are substantial improvements.

The main remaining error is specific: **`BackwardWotsBreak` is true for every well-formed flagship signature, including an honest one, without a backward chain computation.** The proof of `backwardWotsBreak_strict` does not prevent this. There are also errors in the claimed distinct-target counts, salt-hybrid distribution, and misuse discussion. None of these findings is a forgery against D-PORS-PURE.

I reviewed the supplied text, definitions, and proof statements. I did not run Lean or Python.

## Round 2 item status

| Round 2 item | Status | Draft 3 evidence |
|---|---|---|
| P0.1: impossible `UnrankSpec` | **Resolved** | `Hash16 := Fin (2^128)`. `csUnrank_props` proves length, sum, digit bound, and `csRank w (csUnrank … r) V = r` on the valid rank domain. `unrankSpec_of_csUnrank` uses this left inverse for injectivity. There are slice-size certificates for all five bases and an explicit flagship `UnrankSpec`. |
| P0.2: predicates that are not primitive breaks | **Partly resolved** | The unopened-index branch of `porsBreak` now requires an actual forged secret at an actual subset index; `HonestPors.open_ok` supplies the comparison opening. `ChainBreak` now uses the layer base. But `BackwardWotsBreak` still has a universal witness, and several final predicates still discard target provenance. |
| P0.3: subset simulator | **Partly resolved** | §4.2 now registers the simulator's root, draws \(J\) on the challenger side, retains the raw 128-bit \(K_J\), and uses the actual `KDF_SUB`. There is no root-programming cycle. The remaining problem is the claimed distributional equality for the two-stage salt derivation, not the root or subset key. |
| P0.4: static bound advertised as full-scheme bound | **Resolved by withdrawal** | §§4.5–4.6 expressly separate static search from adaptive signing and give no combined advantage. The abstract should attach the same ideal-experiment qualification to its single-trial number. |
| P0.5: FORS average used for a selected leaf | **Resolved** | §6.1 and `exact_fors_pr_pointwise` now use \((\min(D,r)/D)^k\), valid for every observed opening history. |
| P0.6: Verify-After-Sign fault claim | **Resolved** | §5.2 correctly distinguishes an invalid signature from a valid signature authenticating an unintended commitment. It explicitly covers both the coherently faulted \(K_J\) and the coherently faulted PORS subtree. |
| P1.1: target games, reductions, counts | **Partly resolved** | §§4.1 and 4.6 distinguish hidden-input PRE from known-input SPR and acknowledge the missing fresh-address reductions. The target games and complete simulations are still absent, as disclosed. Some numbers called *distinct targets* are impossible. |
| P1.2: occupancy, static search, prequeries | **Partly resolved** | The occupancy and pointwise arguments are sound; §4.5 counts the output trial and narrows the raw-key guessing claim. Multi-user oracle addresses and the quantum lemma still need a precise statement. |
| P1.3: Lean audit | **Partly resolved** | The finite type, constructive unranker, `[0]` theorem, range checks, honest comparison opening, and theorem names are improvements. The final chain predicates, collision predicates, and `ValidTranscript` documentation still say less or more than intended; details below. |
| P1.4: sampler arithmetic and cost | **Resolved in substance** | §§2.3 and 3.2 specify rank endianness, distinguish WOTS and PORS arithmetic, report the 193/206-bit intermediates, and exclude reduction and unranking from the compression timings. |
| P1.5: exact-checker claims | **Resolved in substance** | The script checks the 143-bit cap, cross-checks IE against the recurrence, tests cutoff completion in both Abel sums, and checks the displayed hundredths using integer inequalities. §7 correctly calls the sampled round trips tests, not proofs. |

## P0 — Wrong or unsafe statements

### 1. `BackwardWotsBreak` accepts a nonexistent chain element

In `DporsPure.lean`, take a well-formed flagship signature, `layer = 0`, `c = 23`, `dStar = 0`, any `rHon`, and an in-range tree and leaf. There are 23 coordinates, numbered **0 through 22**. At coordinate 23:

- the digit of `unrankV … rHon` is absent, so `getD 0` returns 0;
- the forged signature element is absent, so its nested `getD 0` returns 0;
- the honest secret element is absent, so its `getD 0` also returns 0.

The two requirements of `BackwardWotsBreak` reduce to
\[
0<63,\qquad \mathrm{walkChain}(0,63,0)=\mathrm{walkChain}(0,63,0)
\]
at the same address. Both hold for **every** `chainStep` oracle. `backwardWotsBreak_strict` merely confirms \(0<63\). Thus the paper's claim that the witness in this predicate is a chain element **of the forged signature** is false.

Adding `c < P.LL layer` is necessary, not sufficient. Even at a real coordinate, `rHon` is existentially chosen rather than identified with the value actually signed at that address. An honest signature can be compared to the digits of a *different* hypothetical message and appear to start below the supposed disclosure position. The local theorem `wots_diff_root_break` has better information than the final predicate: it has the two relevant roots, a bounded coordinate, and the digit inequality for those roots. Preserve that information through the layer induction. Use a separate conclusion for an address that never signed anything.

There is a second, independent reason not to describe the headline `Prop` as a primitive-level security event. `NodeCollision O pkSeed` is true for **every** `O`: even at one fixed address, \(2^{256}\) child pairs map to \(2^{128}\) outputs. `OtkCollision` has the same issue. The useful fact in the proof is *where the two inputs come from*, not that two such inputs exist somewhere. §4.3 acknowledges the loss of the honest side but understates its consequence: the entire `HtPrimBreak` disjunction is unconditionally true on this ground alone. This does not invalidate the local divergence arguments. It means their useful conclusion must survive in the final theorem's **type**.

### 2. `opt_rand` disclosure is not `K_salt` disclosure

The row “`K_salt` or `opt_rand` disclosed” in §5.1 conflates different threat models. `opt_rand` is an input to a call keyed by `sk_seed`. It may be public, adversarially supplied, or the specified all-zero value. Knowing it does not give the adversary `K_salt` under the stated PRF assumption.

Conversely, disclosure of a derived `K_salt` reveals the salt and leaf function for **that derivation**. The chosen-leaf signing scenario in the row requires the signer subsequently to sign selected messages using that same derived key. Disclosure of an expired one-use key does not by itself give that capability on fresh derivations. Split the row. Also fix the first row: repeating `opt_rand` repeats `K_salt` only when the other KDF inputs, including `ctx32`, repeat.

### 3. The §4.2 salt simulation is not exactly distributed as claimed

A random-function `KDF_SALT` can output the **same 256-bit key on two distinct inputs**. `H_SALT` under that key on the same message then repeats the same \((R,J)\). The opening oracle that samples independently on the two queries does not enforce this. Replaying identical `(ctx32,opt_rand,M)` triples does not fix it. The displayed birthday term for repeated fresh `opt_rand` is about *inputs*, not collisions of KDF *outputs*. The latter issue also exists with constant `opt_rand` and varying contexts.

A sufficient repair in the ideal salt hybrid is to charge a derived-key collision among \(n_D\) distinct KDF inputs, at most \(\binom{n_D}{2}/2^{256}\), or to model the keyed-function tables explicitly and state a coupling. Separately explain the PRF hybrids: with one master seed, replacing some tagged calls while retaining real `PRF_PAIR` under a local seed is an **indistinguishability argument**, not a consequence of tag bytes giving literal independence. Jointly replacing the tagged master function and then reintroducing the pair-only function under an independent seed is a plausible route. No change to the packet format is indicated.

### 4. The §4.6 distinct-target counts exceed the address space

For one flagship key, the entire hypertree has only
\[
2^{42}+2^{34}+2^{26}+2^{18}
\]
WOTS addresses. Each address has one honest `WOTS_OTK` input and \(23\cdot63=1449\) honest chain-step inputs. Thus even building **every tree** gives fewer than about \(2^{42.01}\) distinct OTK targets and \(2^{52.51}\) distinct chain-step targets. The quoted \(2^{49.6}\) and \(2^{60.1}\) cannot be counts of distinct honest targets.

`verify_dpors_math.py` shows exactly what happened: `t_otk` and `t_chain` charge another complete lower-tree build on every signing query, even when it is the same tree. Those are useful **evaluation counts with repetition** for a particular simulator. Keep them under that name. Likewise, “with distinct tweaks a generic attacker gains nothing from the number of targets” should be limited to an explicitly defined ideal experiment in which a trial names one address with one eligible target. It is not a theorem about BLAKE3 compressions.

## P1 — Significant gaps

### Lean: what actually improved, and what remains

- **The unranking repair is real.** `csWays_mul_eq` decomposes each base-\(w_1w_2\) digit as \(w_2q+r\) and sums \(\mathrm{csWays}(L,w_1,Q)\mathrm{csWays}(L,w_2,V-w_2Q)\). `csWays_ge_window` keeps a nonnegative sub-sum; the five `by decide` goals lower-bound those windows, not some unrelated count. A lower bound suffices. `csUnrank_props` proves the inverse direction required for injectivity. I see no analogue of Round 2's impossible `UnrankSpec`. The dummy `csOracles` witnesses **only** this interface: its `hSubset := … => []` cannot give a verifying flagship signature. The paper is right not to call it a scheme instantiation.
- **The PORS repair is also real.** In the fresh-header, uncovered-index branch, `HP.open_ok` supplies an honest opening for the *forged subset*. The first disjunct of `porsBreak` now uses `some idx` and `some (honPorsSk … idx)`, not defaulted lookups. Otherwise the proof compares two openings of the same root. `concrete_pors_root_index` really states equality to `[0]`; the ceiling theorem alone states length one and a consumption bound.
- **`ChainBreak` is better than `BackwardWotsBreak`, but not a registered-target event.** Different values at the same position reaching the same top imply a genuine merge; this is not the reflexive equality above. The final predicate nevertheless omits bounds and the link from `(layer,tree,leaf,c,sStart)` to the actual verification trace. `commitCollision` likewise takes an existential `rootStar` rather than requiring it to be the forged reconstruction. The proof supplies better witnesses than the exported statements require.
- **`ValidTranscript` still does not require each record to satisfy `VerifySpec`, contrary to its comment.** Recorded \(J\) is now range-checked, and the subset is ascending and in range. But there is no `rec.subset.length = P.k`, no explicit consumption bound, and no requirement that the recorded PORS secrets equal the canonical secrets at the recorded indices. `allZeros (auth.drop m)` alone does not prove \(m\le|\mathrm{auth}|\). By contrast, `VerifySpec` checks subset length, ordering, range, consumption, padding, and per-layer lengths for the forgery. Delete the comment or strengthen the invariant.
- **The fixtures are hypotheses, not apparent contradictions.** `HonestHt.climb_ok` now restricts the leaf index to the layer range. `HonestPors.open_ok` quantifies over valid sorted subsets. Neither constructs the corresponding tree from `PRF_PAIR`. `honest_hypertree_complete` is conditional hypertree correctness, not end-to-end signing completeness. Remove the remaining source comments claiming “Full EUF/SUF-CMA Soundness,” “end-to-end honest completeness,” and eTCR “loss = 1.” In particular, an existential match to *one of a transcript of digests* is not a loss-one reduction to a single-target challenge.

### Occupancy and search

The §4.4 arithmetic is sound **in the stated uniform-draw model**. Union-bound over a key, leaf, and \(r\)-tuple of draw positions to obtain \(\tau_U(r)\). Sum the nonnegative increments of \(p\) against these tail bounds; the omitted increments total at most \(1-p(R)\) and all require \(M_U\ge R+1\). This justifies the single remainder. Extending a schedule to full budget handles early stopping for this quantity. The FORS pointwise correction is valid because every observed partition contains at most \(\min(D,r)\) disclosed values. Neither result requires assuming that the adversary selects an average leaf.

Three qualifications matter:

1. Put **“for a fresh independent ideal subset output and uniform leaf schedule”** alongside \(2^{-130.49}\) in the abstract. The actual leaf schedule comes from the secret calls; the actual subset output comes from BLAKE3.
2. The classical static \(QB_U\) bound works when a fresh trial names one address with one eligible coverage set, \(Q\) includes the output test, and the fresh oracle entries are independent conditional on the honest data. For many users, specify whether the ideal input is `(user,J,μ)` or the actual `(K_sub, encoded input)`. A user label is not in `H_SUBSET`. If two effective addresses alias, one evaluation is not two independent trials and may be compared to more than one union. Define a disjoint-domain experiment or account for aliases. The conditional quantum search argument is plausible in the former experiment; state the address-dependent lemma before presenting its constant as established. The \(2^{63.7}\) crossover is correctly described as loss of informativeness, not an attack cost.
3. The \(Q_{\rm pre}/2^{128}\) statement is sound for guesses naming **one still-hidden raw key at one address**, using a first-hit argument. It is not a bound on effective-key queries. Also replace §4.2's “cannot evaluate … on an honest input before the honest subset exists” by “does not know the future honest input.” Prequery coincidence is possible; indeed §4.6 identifies it as a proof obligation.

### Hash calls, key generation, and interoperability

The salt layout itself is coherent. `KDF_SALT` takes 96 bytes, `H_SALT` takes the message alone, and `H_MSG` has a 64-byte prefix. For a 64-byte message the salt derivation costs \(2+1\) compressions, of which only the last needs the message. The held-back-final-block explanation is a reasonable rationale for the two calls with the standard incremental interface, not a lower bound for specialized BLAKE3 implementations. Alignment here is **offset in the hash input**, not a guarantee about the caller's pointer. The fixed `ctx32` is verifier-bound by `H_MSG`; including it only in the secret salt derivation would not have sufficed.

I find no tag-length collision in the specified fixed fields. An untagged `H_SALT` under a dedicated derived key is intelligible. The main interoperability omission is `PRF_PAIR`: §3.1 specifies field widths but not the normative `role` values or the exact `(layer,role,tree,leaf,pair)` map for PORS and WOTS secret generation. Give the map, output-half order, and parent-height convention explicitly. UFORS also needs its own `pid`, partition addressing, bit extraction order, and ordered root encoding before two implementations can agree.

Correct §3.5's statement that \(K_J\) and the PORS secrets “were fixed by `vk.root` at key generation.” They are fixed by **`sk_seed` and their addresses**. The top root is computed from top-layer WOTS public keys, independently of the child values those keys later sign. The paper relies on exactly this fact for root registration in §4.2. A valid signature authenticates the child commitment; the top root is not itself a Merkle commitment constructed over every \(K_J\) and PORS secret.

### Section 5: failures and over-budget estimates

- Failure of the §4.1 randomized target-collision assumption does not automatically give “forgery by reusing a signature on a second message.” A winning collision might change the root or \(J\), which signature reuse cannot generally do. Specify who fixes the target root and \(J\), and separate a *sufficient signature-reuse collision* from failure of the broader assumption. Similarly, a win in `MT-r-TSR` is at **some** opened leaf in its game, not necessarily “at any used leaf” of a real key. The adversary even registers the game root. These implications run reliably from the appropriate forgery case to the game, not automatically in reverse.
- The §5.3 chosen-collision discussion is appropriately cautious where it says **“we know of no forgery.”** Keep that wording. Failure of one assumed property need not be an attack, and removing an assumption from a proposed argument is not a proof that other BLAKE3 weaknesses are harmless.
- The §5.4 storage figure is wrong by three orders of magnitude: \(2^{47}\cdot5142 \simeq 7.24\cdot10^{17}\) bytes, about **724 PB or 0.724 EB**, not 700 EB.
- The high-load estimate also confuses a coverage ceiling with typical coverage. At \(r=17{,}000\), \(k=13\), \(N=131072\), the expected exposed fraction under independent uniform openings is \(1-(1-k/N)^r\approx0.815\). A typical trial probability is consequently around \(0.815^{13}\approx0.07\), not “about 1.” The pointwise \(rk\) **upper bound** has saturated; the actual leaf has not. One trial still suffices for the table's very low \(2^{-32}\) goal. Label the optimization as illustrative and keep subset evaluations distinct from local compressions.

## P2 — Improvements and checks worth retaining

- **Arithmetic widths:** the modular sampler has maximum residue mass \(\lceil2^{512}/C\rceil/2^{512}\). The lexicographic skipped-prefix formula is correct. The multiply-before-divide binomial intermediate is \(t\binom nt\), consistent with the separate 193/206-bit PORS checks. “A 256-bit container suffices; 192 bits do not suffice for this recurrence” is more exact than “256-bit arithmetic is required.” For WOTS, separate positive and negative IE accumulators are appropriate; the endpoint width argument works because each active positive term and each tracked multiplication intermediate is nondecreasing with the endpoint sum. The script now enforces 143 bits. The integer log-floor test is correct; remove the impossible strict inequality between identical expressions in its docstring.
- **Compression counts:** for the flagship, PORS construction costs \(N/2+N+(N-1)=327679\). One W64 public key costs \(12+23\cdot63+6=1467\); W64 verification costs \(569+6=575\). With \(m\) siblings the PORS verifier performs \(k+m-1\) internal hashes. These give the stated 2,545 worst-case verifications **in compressions**, 1,460,014 signing compressions including self-verification, and 384,827,391 key-generation compressions. The signing formula assumes cached top internal nodes and recomputation of the bottom sibling WOTS public key in that tree; say so in §3.3. The UFORS delta of +160 bytes and −174,088 signing compressions is consistent. None of these figures measures latency.
- **Timing and memory:** §3.3 correctly labels 272 bytes as pending hashes, not signer RAM. In §5.5 say “fixed **count** before self-verification for fixed message length,” not “fixed sequence”: addresses, selected outputs, and non-hash operations depend on derived data. Distinguishing released signatures from withheld runs is useful.
- **Comparison language:** §6.2 can say “fewer mechanisms” and name them. “Fewer assumptions” suggests an ordering the paper has not established; §4.1 explicitly says no reduction between the subset assumptions is known.

## Recommendations

1. **Repair the exported Lean statements before adding proofs.** Use bounded indices or `some` witnesses, carry the verification address and actual signed value, and return the honest target and differing verification input. Regression criterion: an absent coordinate must never witness a break, and a valid honest disclosure must not become a backward break by changing the comparison message.
2. **Keep the exact occupancy tables; correct their scope.** Separate ideal trials, primitive queries, distinct honest addresses, repeated simulator evaluations, and compressions throughout. Add the derived-salt-key collision accounting.
3. **Fix the operational and byte-level specification before test vectors.** Priorities are the `opt_rand` disclosure row, what the public root authenticates, and normative secret-address maps. Then prototype one PORS and one FORS profile against the same test and measurement plan.

An adaptive security proof need not be a condition of publishing a **design document**. Accurately stating what the formal theorem concludes, what the model counts, and what a caller must keep secret should be.
