The wire specification is not the problem. I find the structural EU-CMA reduction in §3 substantially sound, and I do not find a counterexample to the **uncorrupted** QROM argument in §5. I would not accept the claim of a complete security analysis, however. Appendix C changes the source of virtual secret values depending on adaptive registrations, without proving that the resulting tree-oracle simulation has the claimed law. Appendix B also uses false counting and chronological assertions.

These are defects in proofs, not demonstrated forgeries against BLINCS. I reviewed the supplied `BLINCS_SECURITY_REDUCTION.md`, `BLINCS_SPEC.md`, and `check_qrom_ledger.py`. I did not execute the ledger, its imported `verify_ufors_math.py`, or the cited Lean development.

## BLOCKING / SOUNDNESS DEFECTS

### 1. Appendix C.1: there is no demonstrated persistent fixture with the stated distribution

Consider one `PRF_PAIR` tuple \(x\) for an initially unvisited lower key of an uncorrupted user. There are two different words in the proposed simulation:

- \(G_{\rm other}(x)\), the ordinary oracle word;
- the independent scratch word read if a later honest `Sign` registers \(x\) in the no-swap reference.

Appendix C defines the full fixture using the first word on unregistered entries and the second on registered entries. **At a prefix**, this prescription can change the start of a virtual chain when `Sign` registers it. Programming the honest tree payload using the first start and later using the second start does not constitute one fixed honest override. **At the end of the run**, the prescription defines a mathematical object, but the choice of which word to use is then a function of the adversary's adaptive history. Independence of \(G_{\rm other}\) and \(G_{\rm tree}\) does *not* imply that this adaptively assembled fixture consists of independent secrets independent of the tree background.

This matters in two places:

1. `Addressed equality` fixes the fixture and uses an independent off-payload background.
2. `Hidden inputs` suppresses overrides before corruption and claims to restore the right ones upon corruption, including those derived from ordinary, unregistered PRF entries.

Keeping the *numerical ordinary tree oracle* fixed is not enough. The proof also needs the claimed joint law of its honest payloads, their images, and the background used in the comparison. Promoting already registered entries at zero incremental forwarding cost does not prove that law for unregistered entries.

One possible repair is to preassign the whole finite `01`/`02` slice for each user before adversarial queries, relocate it consistently in the real representation, and specify exactly what slice is forwarded on corruption. That needs a new comparison, including the silent extension on collision histories. Alternatively, a target-user guessing reduction that aborts on corruption of its target is a weaker but straightforward fallback. **The lossless-in-user-count C.1 bound is not established as written.** Its arithmetic expansion is not the issue.

### 2. Appendix B: the shared bad-event ledger is incorrect as defined

- **128 bits:** two halves of the *same* fresh `01 PRF_PAIR` answer can be equal. The event compares outputs with outputs of **strictly earlier steps**, so this equality need not trigger it. The claimed absence of all `01`/tree output collisions off the event is false. This is easy to repair: include the within-pair comparison. The stated \(8t\) per-step allowance has slack for it.
- **256 bits:** a `03 KDF_SALT` VIL evaluation has **four**, not three, listed 256-bit key/input fields: \(S,v,\mathrm{opt\_rand},\mathrm{ctx32}\). Thus the stated field count does not prove \(2\sigma(\sigma+1)/2^{256}\) for the event defined in the text. Track a smaller, explicitly justified set of fields, or redo the count.
- **First evaluation must mean first evaluation of the physical VIL input \((K,I)\).** A query does not become fresh because it is later used as `H_MSG`, `H_SALT`, or a structured call. Raw messages can be byte-for-byte structured inputs. The event parser and its list of fields must work on arbitrary adversarial queries, not only calls labelled by an honest algorithm.

All three BUFF bounds import this ledger. There is considerable slack in some of their other terms, but unused slack is not a proof of the printed inequalities.

### 3. B.1: the DEO proof confuses first evaluation, key use, and signature issuance

In Order 2, a query containing \(R_i\) can constrain the **first production** of that word. It does not by itself show that signature \(\sigma_i\) had already been **issued**. An already evaluated salt cell is not a fresh hit on an earlier `04` input when the signer reads it. Replays can sometimes be handled by choosing the earliest issuing query; this does not dispense with accounting for prior evaluations of private inputs.

The more serious inference is in Subcase 2a, \(t_*<t_{\rm sign}\): unless `pk` is the designated layer-4 key, the text says `Sign` generates **fresh** `01`/`07` wire states. That is not a property of BLINCS. An earlier signature can have built the entire lower subtree, including sibling WOTS keys not then used to sign. Previously used upper keys can also recur. Likewise, computing the honest layer-3 root at a later signing timestamp need not be a *first* evaluation of its VIL input. Re-reading an old answer is not a 128-bit bad event.

A better split would be at the fresh subset evaluation \(t_4\): either all relevant tree calls already exist then, or choose a top-most call first evaluated **after \(t_4\)**. For the latter argument, prove that the eligible wire vectors and targets are determined by the prefix before the fresh draw. Separately handle how the honest wire vector became available. The current subcases do not prove B.1.

### 4. B.2–B.3: the remaining first-query arguments need repair

**B.2.** Fewer than \(r\) message digests in bucket \(J\) does **not** imply at most \(r-2\) previous `05` queries in group \((v,J,K^*)\). There may be arbitrarily many such queries whose digest fields have never been produced by a message evaluation. Only **eligible** earlier queries matter. A repair is to bound occupancy over *all first physical VIL outputs*, then count only earlier canonical `05` inputs whose full digest had already appeared and whose address agrees with it. This also avoids retrospectively selecting “`H_MSG` evaluations” and treating their outputs as fresh uniform draws conditional on that selection.

**B.3.** The guessing argument should use an unconditional silent hiding experiment: count guesses there, rather than asserting independence conditional on no previous successful guess. Specify the coupling for honest raw cells, including the signing self-check and possible structured/raw aliases. In the final-verification argument, “the top-most fresh call” is selected retrospectively. One cannot simply give its output the distribution of a fresh draw at a predetermined step. For a fixed signature a short repair looks possible: there is one candidate target-producing call per WOTS layer; count the previously eligible `08` roots **at that layer** before its draw, and sum the disjoint layer counts. B.3 should give that argument and its own freshness ledger, not rely on B.1's timestamp analysis.

## NON-BLOCKING CLARIFICATIONS / MINOR ISSUES

- Define messages throughout as supported **byte strings** with valid BLAKE3 lengths/counters, not arbitrary bit strings. The modeled primitive returns the fixed first 256 bits; it is not a model of the entire BLAKE3 XOF interface.
- In §4.3, “rejecting noncanonical encodings” must mean *not dispatching them as structured calls*. The public arbitrary-input oracle still answers them. In particular, there is no syntactic separation of arbitrary raw messages from structured inputs.
- Distinguish **private chaining names** from all reserved words. \(R_i\) becomes public and is not a secret chaining field. The actual private fields \(S,h_{\rm kdf},K_{\rm salt}\), and nonroot salt CVs fit under the stated \(R_{\rm priv}\) cap with slack. In C.1, off-flags uniqueness is only needed against **consumed** private names; collisions with unused padding words are not tested by the stated flags.
- Define \(\mathcal X_{\rm seed}^{(j)}\) explicitly in Appendix D as the chaining-prefix slice. In D.3, it is the slice **intersected with \(\mathcal X_{\rm other}\)** that gets at most \(Q\) adversarial touches and no honest tree touches. The entire clean slice gets millions of honest tree touches after initialization.
- In E.3, returning all `FORS_LEAF` **payloads** returns all 61,440 FORS secrets for that forest. `OpenFors` then imposes no disclosure restriction. This does not invalidate an upper bound using the stronger TCR game, but if only public leaf **images** are intended, say so. Also, layer 4 has \(2^{14}\) **vectors of 24 endpoints**, not \(2^{14}\) individual endpoints. Make repeated `NewKey`/`NewForest` registrations idempotent or reject them.
- “Strictly weaker” is stronger than “there is a reduction in this direction.” In particular the visited TCR game gives an implication from free collision resistance, with simulation cost; it does not itself prove strictness.
- The \(9.46\times10^5\) figure is not a worst-case cap on an entire short-message normative signature with self-verification. Use the spec's \(955{,}166\) for that purpose. Memoization, in particular of top-layer PRF values, should be explicit when counting *new* PRF calls. Uncached implementation work and the work of a simulator allowed to retain the cache are not the same.

## SECTION-BY-SECTION SUMMARY

### §§1–2: specification and games

The domain cross-check against `BLINCS_SPEC.md` is good:

| Domain | Key | Input bytes | Output used | Compression check |
|---|---|---:|---:|---|
| `01 PRF_PAIR`, `02 PRF_KEY` | \(S\) | 16 each | 32, 16 | one each, flags 27 |
| `03 KDF_SALT` | \(S\) | 128 | 32 | `56 03`, 30 zeros, \(v\); then `opt_rand || ctx32`; flags 17, 26 |
| raw `H_SALT` | \(K_{\rm salt}\) | \(|M|\) | 32 | \(c(|M|)\), no prefix |
| `04 KDF_MSG` | \(v\) | 96 | 32 | `56 04`, 30 zeros, \(R\); then `ctx32`, **length 32**; flags 17, 26 |
| `05 H_SUBSET` | \(v\) | 60 | 32; 180 bits used | one, flags 27 |
| raw `H_MSG` | \(K_1\) | \(|M|\) | 32 | \(c(|M|)\), no prefix |
| `06 FORS_LEAF`, `07 CHAIN_STEP` | \(P\) | 32 each | 16 | one each, flags 27 |
| `08 WOTS_OTK_NODE`, `09 NODE`, `0A H_COMMIT_NODE` | \(P\) | 48 each | 16 | one each, flags 27 |

The common PID is `56`; single-block structured counters are zero. The raw parent flags 20/28 are correct. `09` with layer `FF` does not alias hypertree `09`. The LE address, even/odd pair halves, 12-bit LSB-first indices, 24-endpoint singleton promotion, and inclusion of \(K_J\) as commitment child 0 agree with the spec. The unused 76 subset bits are **not** unused signature bits.

The wire boundaries are \(0,32,48,3168,5152,5760\): \(15\cdot208\) FORS bytes, \(4\cdot496\) lower-layer bytes and 608 top-layer bytes. The count checks include:

- `KeyGen`: \(16384\cdot1547+16383=25{,}362{,}431\), of which \(25{,}165{,}823\) are public calls.
- `Verify`: \(15(1+12)+15+5\cdot23+42=367\) fixed public tree calls. Adding chains gives at most 7,297; adding two `04` blocks, `05`, and the raw hash gives \(370+c_M+\sum V_\ell\).
- Cached `Sign` with self-check: \(949619+3c_M+\sum_{\ell<4}V_\ell\). The \(V_4\) cancellation is real. \(c(1\text{ MiB})=17407\).

Definitions 1–5 have the needed input typing, distinct tweaks, stage order and classical opening rule. Definitions 6–7 are **honest-seed/chosen-root**, not honest-root games; using the actual honest root is a legal reduction strategy. Definition 8 correctly retains accidental equal-key behavior in the real collection.

### §3: standard-model reduction

I find no blocking defect here.

- **Lemma 1 and Corollary 1:** backwards equality is at the *same tweak* and of the *ordered* payload. The checksum forces a strictly earlier start on some chain when the target differs. The last edge into the cut is real, including for cut 63. At an unused key, \(V\ge63\) ensures there is a verifier last step to an honest endpoint; no canonical child target is needed for visited-only descent.
- **Claims 1–4:** full-output PRF replacement, label-based salt replacement, caching exact triples, and forwarding novel triples match the games. Building only the top root before choosing \(v\) is valid; sibling WOTS keys do not require sibling FORS address keys.
- **Claims 5–7:** hidden-\(P\) stage 1 in TCR has the oracle it needs. For UD the important independence is that a layer's cuts depend on *lower* challenge blocks, not its own block, conditional on \(P,b\). The cut-predecessor challenge needs no opening; FORS does, at most \(15q_s\) times. The \(q_2\) count allows 23 endpoint-fold calls per WOTS key and strictly fewer than one hypertree internal-node call per key in aggregate, in addition to the separately counted steps and forest. The virtual-structure cost is real.
- **Proposition 1:** the label hybrid, independent Bernoulli marking for selective opening, and extraction of a full keyed collision are valid implications. None eliminates the selector assumption.

### §4: occupancy, classical ideal compression, static quantum search

The occupancy calculation bounds the **maximum** over addresses, not an average bucket. The tail term follows by bounding every remaining tail probability by \(\Pr[M_U\ge c+1]\); independence of buckets is unnecessary. The recurrence \(a_{r+1}/a_r=\alpha(n-r)/(r+1)\) gives, at baseline, \(a_{10}\approx1.156\), \(a_{11}\approx0.0263\), consistent with the 130.04-bit floor. Applying exact \(2^{-42}\) routing to the padded table rather than the live transcript is essential and is done correctly.

The §4.2 planted-row density \(2/N-1/N^2\) is correct. Suppression applies to still-unopened rows; classical opening changes the comparison for that row thereafter. Proposition 3 is a static, independent-background search bound. Its \(2Q+1\) threshold is not an adaptive forgery work factor. Corollary 4 uses the same public primitive for simulated users and charges the extra calls; the \(1/U\) success reduction is valid.

For **Theorem 2**, the DMV application is classical and fixed-output. The relevant decoding facts are present: `ROOT` separates final nodes, flags determine pointer positions, the key is literal at starts/parents, and length, counter, order and padding are checked. The collision charge is on **all** compression work, not just direct queries or equal returned digests.

Stage B's first coupling cost is asserted too tersely, but I can reconstruct its numerator. Pad \(n\) independent salt keys. Charge, in units of \(1/2^{256}\):

\[
\underbrace{2}_{S\text{ vs. }P,v}
+\underbrace{\binom n2+3n}_{\text{salt keys vs. each other and }S,P,v}
+\underbrace{(n+1)q_c}_{\text{direct key guesses}}
+\underbrace{(n+q_c+1)(n+3)}_{\text{fresh public derivations vs. private keys and }P,v}.
\]

This is exactly the printed polynomial. Put this ledger and the shared arbitrary-input fallback into the proof. Slot programming then charges prior inputs and slot conflicts separately. A new \((R,\mathrm{ctx32},M)\) can reuse an installed raw message cell; the additional **derived-key target** case is necessary and is included. Addressed merges cover `FORS_LEAF` as well as WOTS suffixes, so the classical SUF extension does not need another 128-bit search term.

### §5: uncorrupted adaptive QROM and the Python ledger

The partition, not a claim that arbitrary raw calls are syntactically non-tree, justifies the non-tree work saving. In the silent reference all honest ordinary tree work is in \(\mathcal X_{\rm tree}\); private and installed reads use scratch. Thus \(|S(\beta_{\rm other})|\le Q\) before verification. The final raw verifier can numerically touch a tree row; the total \(q\) includes it.

I find the batched `PRF_PAIR` estimate defensible. The newly needed indices are fixed by the address and prior registrations, not by the new pair outputs. Intersection of the batch with Fourier support requires **its common secret chaining field** to occur in support. This explains \(Q/D\), not \(36{,}888Q/D\). Summing RMS errors by recorded signing sub-slot and non-tree query ordinal gives the stated \(e_0\); it is not a sum of independent failure probabilities.

The four reference estimates have distinct justifications:

- `msgTarget` needs the initial `04` block-0 exception in the reachability induction: it **does** start under \(v_u\), but its tag/flags cannot select `05`. Thereafter a chaining field is a previously produced word. Masking the global padded message targets **and \(P_j,v_j\)** blocks entry into tree rows or subset patches. Backwards descent either finds a differing producer earlier or reaches the derived key and its KDF producer.
- `Addressed equality` is one low-half target per off-payload input, not a free collision search.
- `Hidden inputs` works in the **uncorrupted** reference with independent logical PRF secrets. Suppress strict prefixes and out-of-envelope leaf overrides for *external* lookups; honest signing must continue to use the fixture. The terminal classified guesses are at designated verifier calls.
- `Coverage` can use per-user padded envelopes in its separate comparison. Only consumed slots install patches, and distinct \(v_u\)'s separate users' canonical `05` calls.

`check_qrom_ledger.py` transcribes the sharp and summary expressions, including \(q=Q+7300+c_{\max}\) versus \(q_0=Q+3+c_{\max}\). The \(7/6,14,14\) square bound and the coefficients \(10,5,2,64,144\) check algebraically. The corresponding \(11,82\) checks for C are **conditional on its unproved probabilistic bound**. `sqrt_up` gives rational upper enclosures, not exact values of irrational sharp bounds. The script prints the sample exponents; it does not test the oracle comparisons or independently establish its imported occupancy routine.

§5.4 is acceptable as an implementation comparison **under the imposed global-lookup latency**. The \(\sqrt M\) cancellation is model-specific. Neither that calculation nor BHT free-collision complexity is a BLINCS forgery lower bound.

### Appendices A–E

- **A — SUF:** The same-triple case is substantive and correctly uses the absence of ignored wire bits. If paths and targets agree, a different wire signature requires a suffix merge or a leaf merge. In the OW-open reduction one need not decide whether an unopened supplied preimage is the *original* preimage to submit it. A.2's additional backwards case for changed \(R\) ends at `04` block 0. No new search term appears necessary.
- **B — BUFF:** Not certified, for the reasons above. The \(2^{71.5}\) bucket-birthday calculation is a **candidate-message upper scale**, assuming random sampling from a sufficiently large message domain. Expected collision count near one is not certainty, the unit is a partial verification, and B.2 does not prove matching security at that scale.
- **C — corruptions:** Not certified. The reachability idea of masking actual private chaining fields is useful; it does not resolve the adaptive fixture problem.
- **D — advice:** D.1's without-replacement product inequality has the correct direction. D.2's classical overlay argument works by fixing the *entire* earlier table and charging honest overlaps, not by declaring the next oracle independent. For D.3, condition on the earlier **classical salts** before sampling the next unused salt. The clean projection must remain subnormalized; the proof correctly distinguishes bounds on coordinate count, distinct chaining fields, and foreign prefixes. Slice emptiness becomes a diagonal empty-cell test in compressed coordinates, and patch-only replies do not create database hits. The verifier must extract an actual fallback pair for the one-pair readout penalty; it cannot infer a database hit merely from an accepting bit. I find no separate arithmetic defect in D.3 or its ledger translation. This is a **classical-advice** result only.
- **E — visited-only:** The extraction works with the stated scheme-shaped online games, subject to the disclosure correction above. Registration of \(2^{14}\) top keys and at most \(4\cdot128\) lower keys per signature suffices. This saves simulator work by changing the assumptions; it is not a faster reduction to the four original non-adaptive games.

The core EU/SUF analysis and the corruption and BUFF appendices should not be given one undifferentiated soundness claim. The latter need revised experiments or proofs, not merely rerun numerical tables.

**MAJOR REVISION**
