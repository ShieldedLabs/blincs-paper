I would not certify `BLINCS_SECURITY_REDUCTION.md` as a complete reduction. The decisive defect is in Appendix B.3: **even when the honest keys are distinct and the adversary never queries the message, final verification can read a cell that the hiding experiment omitted.** The real and hiding experiments do not agree off the stated bad events.

This is a defect in the `NR` proof, not a forgery or a counterexample to the numerical bound. I did not find a comparable defect in the core EU-CMA reductions of Theorems 1, 2, and 5.

## BLOCKING / SOUNDNESS DEFECTS

### 1. B.3: final verification can read the omitted honest `H_MSG` cell

Write \(d_1=K_1^{(1)}\). The real signer uses the physical VIL cell
\[
(d_1,M)\longmapsto\mu_1.
\]
Experiment \(\mathcal H\) samples \(\mu_1\) independently and leaves that cell untouched.

Now consider the permitted case
\[
 v_2=d_1,\qquad
 M=\mathtt{56\,04}\parallel 0^{30}\parallel R_2\parallel\mathrm{ctx32},
 \qquad R_2\ne R_1.
\]
This does not require an oracle-dependent message distribution: a fixed 96-byte string of this form can have positive mass under \(\mathcal D\). Also, \(d_1\) is **publicly computable** from \(v_1,R_1,\mathrm{ctx32}\). The corresponding public query uses different input bytes from \(M\) when \(R_1\ne R_2\).

The verifier's `q_msg0` is now **exactly \((d_1,M)\)**. In the real experiment its answer is the signer's \(\mu_1\); in \(\mathcal H\) it can return a fresh word. None of the following is necessary for this discrepancy:

- `HitM`: it is the **verifier**, not the adversary, making this lookup.
- `GuessPriv`: \(d_1\) is neither of the two private keys being tested.
- An output collision: this is **one physical input used twice**, not two inputs with colliding outputs.
- \(v_2=v_1\), or any equality between distinct honest keys.

Consequently, proving freshness of the subsequent verifier lookups **in \(\mathcal H\)** does not transfer their law to the real experiment. The repair needs an explicit interface for the omitted cells through final verification, or a bound on the discrepancies that matter to acceptance. Merely extending `HitM` to verifier lookups is not a repair: verification intentionally hashes \(M\).

### 2. B.3: the ledger does not imply the asserted honest-key separation

The proof says that \(S_1,K_{\rm salt},K_1^{(1)},P_1,v_1\) are pairwise distinct off `E_bad,256 ∪ SeedEq`. This is false. `E_bad,256` tests a **new physical output** against fields and prior outputs. It does not test two input words against each other.

For example, \(K_{\rm salt}\) is pre-sampled in \(\mathcal H\), and \(P_1\) is a public parameter. \(K_{\rm salt}=P_1\) has probability \(2^{-256}\) before the tests and need not trigger either test. Putting \(K_{\rm salt}\) in \(\mathcal F_{256}(0)\) prevents a later physical **output** from equaling it; it does not prevent this equality. Likewise, `SeedEq` tests \(S_1=K_{\rm salt}\), not \(S_1=P_1\).

This matters because raw \(M\) may have the exact bytes of a structured input. The proof must enumerate which key equalities really cause a physical overlap, use tag/length separation where it suffices, and account for the remaining coincidences. Fixing these honest-key cases alone would **not** fix defect 1.

### 3. B.1 and B.3: the private-key guess argument uses independence the hybrids do not provide

B.1 moves `03` and `H_SALT` to hidden tables; B.3 omits specified salt and message calls. **Both still use the public oracle under \(S_1\) for `01`/`02`.** Thus \(S_1\) is not unconditionally independent of the adversary's whole oracle transcript. In particular, a query to a candidate key can read a cell that contributed to the public key or signature if the candidate is correct.

A **first-hit bound** is plausible; unconditional independence in the experiments as defined is not its proof. Use a shadow experiment with the relevant secret entries separated, define the first direct guess or unintended honest alias, and bound the weight of those events in the appropriate experiment. Specify where the comparison ends. In B.1, a comparison used only to bound guesses before output need not assert that verification under a subsequently chosen malicious key uses the shadow interface correctly.

I would not accept the proofs of the exact \((s+1)q_c/D\) and \(2q_c/D\) charges on the present justification. This does not show that those coefficients must increase.

### 4. Two local proof errors with short repairs

- **B.2, eligible `05` queries.** The displayed syntactic eligibility test fixes the length, tag, \(J,K,\mu\), but not `I[2:4)`. Under that test there can be multiple distinct physical queries with the **same** \((v,J,K,\mu)\). The deduction “at most \(r-1\) earlier digests, hence at most \(r-1\) earlier eligible queries” does not follow. Score **canonical** queries only, explicitly requiring `I[2:4) = 00 00`. Both final verifier queries are canonical, so this repair needs no factor \(2^{16}\). The broader parser is fine for the bad-event ledger.
- **C.1, stopping convention.** Section 5 upper-bounds real success by scoring a stop as a **win**. C.1 twice describes scoring `seedColl` as **zero**, including the phrase “stopped win-without-flag.” A bound on win-without-flag is not by itself an upper bound on win. Score the common initial flag as one on both sides, with zero comparison error there; alternatively split off its identical initial probability and account for it once. The existing \(b\) already budgets seed collisions. I see no need to change the constants for this repair.

## NON-BLOCKING CLARIFICATIONS / MINOR ISSUES

- In C.1, \(v_u=(P_u\parallel\mathrm{PK.root}_u)\) is a **48-byte** expression. The intended 32-byte key is \(\mathrm{PK.seed}_u\parallel\mathrm{PK.root}_u\). This distinction matters in a proof about physical tuples.
- Restrict \(\mathcal M\) consistently to supported **byte strings** with valid BLAKE3 lengths and counters. Several definitions literally quantify over arbitrary bit strings. Also, `sm-tcr` stage 1 is *before parameter disclosure*, not nonadaptive in its oracle answers: the bottom-up construction needs adaptive payloads.
- In §5, claim private-name independence only for the **external/silent-reference marginal**, not the entire state containing the names and flag records. The public \(R_i\) is not a hidden chaining field. In C.1 the corresponding statement is only about still-unexposed users.
- State the trivial branches of the masking arguments: if a row has coverage density one, there is no distribution uniform on its complement; charge conditional success one instead. Likewise, do not condition on distinct public seeds for \(U>2^{128}\); the displayed bound is already vacuous.
- The B ledger excludes cycles in the **evaluated** `07` graph, not cycles everywhere in the oracle. The witnessed-graph argument is what the proofs need.
- `check_qrom_ledger.py` computes **upper enclosures**, not exact values of the irrational sharp bounds. Its sample loop checks sharp versus summary and prints exponents; it does not assert equality to the numbers printed in the Markdown. I inspected the supplied code, not an execution of it. The imported `verify_ufors_math.py`, integer certificates, and Lean source were not supplied here, so I do not attest to those artifacts.

## SECTION-BY-SECTION SUMMARY

### §§1–2 — specification and games

The physical layout in the core analysis agrees with `BLINCS_SPEC.md`:

| Domain | Key | Input bytes | Compression check |
|---|---|---:|---|
| `01`, `02` | \(S\) | 16 each | One call, flag 27; full pair for `01`, first half for `02` |
| `03` | \(S\) | 128 | 64 bytes at flag 17, then 64 at flag 26 |
| `04` | \(v\) | 96 | 64 bytes at flag 17, then 32 at flag 26 |
| `05` | \(v\) | 60 | One call, flag 27; \(J,K_J,\mu\) at `[4:12)`, `[12:28)`, `[28:60)` |
| `06`, `07` | \(P\) | 32 each | One call, flag 27; payload at `[16:32)` |
| `08`, `09`, `0A` | \(P\) | 48 each | One call, flag 27; ordered children at `[16:32)`, `[32:48)` |
| `H_SALT`, `H_MSG` | \(K_{\rm salt},K_1\), respectively | raw \(M\) | No prefix; \(c(|M|)\) calls each |

`03` puts \(v\) in the first block and `opt_rand || ctx32` in the second; `04` puts \(R\) in the first and `ctx32` in the second. `05` does **not** contain \(R\). The fixed-output compression model needs only the first 256 bits, not a model of the full XOF. Raw parent flags 20/28 are consistent with this account.

The wire boundaries \(0,32,48,3168,5152,5760\) agree. There are 15 records of \(13\cdot16\) bytes, four of \(31\cdot16\), and one of \(38\cdot16\). The 76 unused subset-output bits are **not signature padding**. FORS `NODE` uses layer `FF`, unlike hypertree `NODE`; the promoted WOTS singleton contributes no `08` call. The serialization vectors are input-layout vectors, not end-to-end signatures or digest KATs.

The count checks give:
\[
\begin{aligned}
\mathrm{KeyGen}&=16384(12+1512+23)+16383=25{,}362{,}431,\\
C_{128}&=15(1+12)+15+5(23)+42+5(1386)=7{,}297,\\
\mathrm{Verify}&=370+c_M+\sum_{\ell=0}^4 V_\ell,\\
\mathrm{Sign}_{\rm cached+selfcheck}&=949{,}619+3c_M+\sum_{\ell=0}^3 V_\ell.
\end{aligned}
\]
In particular, \(955{,}166\) is the one-block signing maximum; \(955{,}166+3c_{\max}\) is a **loose cap**, not the exact general maximum. The checksum formula gives \(V=1386-63\lfloor s/64\rfloor\), including the claimed positive minimum.

Definitions 1–8 make the important distinctions correctly: typed input widths, distinct rows, classical selective openings, an honest **seed but chosen root** for the two message games, and independent salt keys only **after** the joint-PRF replacement.

### §3 — structural reduction

I find the central cut-predecessor argument sound. Equality of an ordered `H` payload propagates both children. At a changed target, either a message digit increases or a decrease forces the checksum to increase and hence some checksum digit to increase. Walking the resulting longer verifier chain backward gives either a suffix merge or an actual evaluation into the cut anchor. At an unused key, \(V\ge63\) gives a last-edge preimage without constructing the child target.

- **Claims 1–4:** replay caching bridges per-triple consistency and fresh randomizers per novel query. The top root can be generated without the lazy \(K(J)\) map. A sibling WOTS key needs its endpoints, not its own FORS commitment.
- **Claim 5:** the virtual target count has the right strict inequality: the hypertree `NODE` count is the number of WOTS leaves minus the number of subtrees. The simulator must pay the virtual construction cost.
- **Claim 6:** batching gives **62**, not \(5\cdot62\), hybrids. The cut at a layer depends on lower-layer challenge blocks, not the current block conditional on \(P,b\). The hybrid predicate does not require the discarded strict prefix.
- **Claim 7:** the WOTS reduction can sign from challenge images and local suffixes; the FORS reduction needs at most \(15q_s\) openings. It need not decide whether a supplied valid preimage at an unopened row is the original secret.
- **Proposition 1:** the salt hybrid allows accidental equal keys; the marking argument gives the stated \(e(q_{\rm open}+1)\) loss; the CR implication preserves the chosen-root sampler. None of these proves `u-tsr` from ordinary CR.

The visited public-tweak cap also checks: \(25{,}165{,}823\) at setup, and at most \(122{,}880+4(196{,}607)=909{,}308\) more per signature.

### §4 — occupancy, classical ideal compression, static quantum search

The occupancy union bound and summation by parts have the correct direction. An independent way to check the rational calculation is the recurrence \(a_{r+1}/a_r=(n-r)\alpha/(r+1)\), clipping only in the Abel sum. The \(130.04\)-bit figure is a bound for a fresh uniform subset against the padded envelope, **not** a conditional routing theorem for a live signer or a signature-security exponent.

The distinct-row search argument uses the right density \(1/N+(1-1/N)/N\): a guess may be the plant or an additional preimage. Restoring a row after a classical opening does not require charging all other rows. Proposition 3 appropriately excludes correlated preprocessing and interleaved signing.

For Theorem 2, the DMV application is to the **classical fixed-output** interface. `ROOT` separates final and nonfinal nodes; the flags distinguish a literal start/parent key from a continuation pointer; message extraction must check counters, lengths, padding, and common key. I see no template ambiguity for the stated mode. Importantly, the DMV charge is not justified by an equal-output birthday argument alone.

In Stage B the addressed-merge, two hidden-input, and final-guess charges sum to \((3q_c+C_{128}+135)/2^{128}\). Adding the key-separation, three slot-conflict, and two target-hit charges reproduces \(7nq_c+4q_c+3n^2+7n+5\) before the DMV term. The second target test, on the **derived key** when the raw message cell is identical, is necessary. Corollary 4 correctly uses the same primitive for the other users and charges their local oracle work.

### §5 — adaptive compression QROM

I find the following distinctions essential, and supported by the core proof:

1. The structured `01`–`05` tuples are outside \(\mathcal X_{\rm tree}\) by syntax. **Raw** tuples are not outside it by syntax; the off-flag argument and the sanitized installation rule are needed. The Fourier support bound \(|S(\beta_{\rm other})|\le Q\) is for the **silent reference before verification**, not for the real table.
2. The `PRF_PAIR` batch is legitimate because its addresses are determined once the user and \(J\) are fixed, without reading another pair output. All share one hidden chaining field. Intersecting the batch with the support requires that **one field** to occur in the support; it does not cost 36,888 independent swap errors. The two sequential `04` blocks do not enjoy that batching argument.
3. The resulting two norm charges are \(2s(6+2c_{\max})\sqrt{Q/D}\) and \(2q_0\sqrt{R_{\rm priv}/D}\). Retaining classical schedule records matters when grouping operations by ordinal. An argument based on independence *conditioned on no earlier flag* would not suffice.
4. For `msgTarget`, masking just signed digests would be insufficient. The proof also masks the internal/derived target words and \(P_j,v_j\), rules out first entry into a tree or `05` patch, and descends through an equal root tuple to a differing producer. Addressed equality and hidden-input guessing are **separate** comparisons. The hidden and coverage events must use the **same enlarged envelope**; otherwise a leaf belonging only to an unused padded slot could fall between them.

The ledger uses \(q_0=Q+3+c_{\max}\), \(q=q_0+7297\), and \(c_{\max}=17407\) for 1 MiB, all correctly. The summary coefficients \(10,5,2,64,144\) follow from the displayed inequalities; in particular the last calculation is \(56(8/5)^2<144\). I find no missing pure \(Q^3\) term in that algebra. The arithmetic script checks formulas and enclosures, not the cell-relocation or masking lemmas.

The §5.4 cancellation \(\sqrt M\sqrt{2^n/(MP)}=2^{n/2}/\sqrt P\) is correct **for the stipulated global-lookup design**. It is not a lower bound for every architecture or collision algorithm, nor does it strengthen Theorem 5 against concrete BLAKE3.

### Appendices A–E

| Appendix | Assessment |
|---|---|
| **A — SUF** | The distinction between a fresh \((R,\mathrm{ctx32},M)\) and a changed wire signature on the same triple is correct. In the latter case a differing opened FORS secret can be a leaf merge, already covered by the `sm-tcr` target set and the QROM addressed-equality search. |
| **B — BUFF** | The basic chronological ledgers have the stated per-draw caps: at most \(10t/N\) and \(6t/D\). They are **one-directional output tests**, not universal separation predicates. The witnessed backward-chain reasoning in B.1 is useful, but the guess hybrid needs repair. B.2 needs canonical eligibility. Its \(2^{71.5}\) figure is a candidate-message birthday scale for \(2^{142}\) buckets and a sufficiently large message domain, not a compression count or a lower bound. **B.3 is unproved as written.** |
| **C — corruptions** | Pre-relocating disjoint finite `01`/`02` slices before any external query avoids a post-corruption programming cost. Restoring an exposed user's entries and masking promoted private chaining names in `msgTarget` address the main extra obligations. Fix the stop predicate and verifying-key typo. The revised coefficient \(196/3<66\) checks. |
| **D — advice** | D.1's without-replacement moment inequality uses the positive part correctly. D.2 needs both the foreign-prefix test and the off-slice chaining-field test; its overlay is on adversarial, not honest, queries. D.3 does **not** assume that postselection leaves a fresh oracle: the subnormalized clean projection, distinct-field cap \(M_{r-1}\), and full-coordinate cap \(K_{r-1}\) do different jobs. The compressed-oracle readout is for one logged fallback pair; if the trace enters a special domain, the pair to extract is the **first reachability hit**, not necessarily the final digest. I found no formula discrepancy with `ai_qrom_single`. These conclusions concern classical advice only. |
| **E — visited-only** | The endpoint oracle suffices on an unused key, and cached `SignKey` answers suffice on reused active keys. The count \(16384+512q_s\) is consistent with four lower height-7 subtrees per query. With setup PRF answers memoized, the stated PRF cap is conservative. The saving in simulation time is obtained by **changing the assumptions** to online, scheme-shaped games, not by a tighter implementation of Theorem 1. |

The changes most needed before acceptance are a replacement B.3 coupling through **malicious-key final verification** and a first-hit proof for the private-key guess charges. Neither a successful ledger run nor mechanization of the deterministic trace classification would resolve them.

**MAJOR REVISION**
