**Referee verdict — `dpors-pure/QROM_COMPRESSION_WORKING.md`**

- **Section II: repairable; no fatal swap or adaptive-timing obstruction found.** The required sparsity is per Fourier basis configuration, not a bound on the union of occupied coordinates. The required independence is in a *silent reference marginal*, not in the stopped state.
- **Section III: passes with a specific occupancy requirement.** The supplied files do not define \(p\) or \(B_{U,2^{-42}}(n)\) precisely enough to certify the substitution of that particular \(B\). A self-contained replacement is given below.
- **Literal specification error:** `27` is not the flag word for every raw root.
- **Unconditional narrower results:** the \(p_U/U\) reduction and the real repeated-digest collision charge do not depend on Sections II–III.

### I. Real experiment

| Check | Finding |
|---|---|
| Freshness | **Pass.** Test \((u,M)\), not \((u,\mathrm{opt\_rand},M)\). Only the latter triple is the replay-cache key. Log the signing-time \(\mu\); do not recompute it under a later overlay. |
| Repeated digest | **Pass.** On fresh acceptance with a repeated winning-user \(\mu\), compare the two actual raw `H_MSG` traces. Equal output and unequal tuple gives the collision. At equal tuples, `PARENT` distinguishes ordered child references from literal data; `CHUNK_START` distinguishes a literal chunk key from a continuation reference. Descent terminates in the actual traces. Equal literal blocks with equal valid lengths recover equal message bytes. This does not require the two raw keys to have been derived identically. |
| Compression framing | **Correct the flag claim.** Keyed one-block chunk root: `27`; multi-block single-chunk root: `26`; parent root: `28`. Length is a separate tuple field. Use the `ROOT` **bit** for root/nonroot separation. |
| Collision budget | **Pass.** Store full 256-bit answers of honest raw calls, including final verification. Extraction needs no queries to reconstruct adversarial superposition accesses and no virtual tree generation. \(\mathrm{Coll}_D(T)\) suffices; the quoted big-\(O\) is not an explicit numerical constant. |
| Public seeds | **Pass.** Charge \(a\) before analysis with distinct public seeds. Distinct seeds imply distinct \(P_i\)'s and distinct \(v_i\)'s; \(P_i=v_i\) remains possible and harmless for the distinct canonical tags. |

### II. Adaptive relocation

1. **Adaptive swaps — pass with classical controls.**
   - For immutable classical history \(h\), let \(V_h\) be the cell permutation accumulated so far. Require \(O^{\rm relocated}_h V_h=V_h O_F\) on **every** input tuple. At a new registration set \(V_{h'}=\mathrm{SWAP}_{x,j}V_h\); at a reuse do not swap.
   - Compute and **uncompute** the routing index for a coherent lookup. No retained hit bit, directory index, or copy of the external query. Private forwarding is required in the relocated **real** instrument.
   - Stop each instrument on **its own** first conflict. Test a newly returned name after recording its answer and before its next use; check a newly materialized \(v_i\) against earlier names. No coupling of the two first-conflict times is required.
   - **Material restriction:** at the skipped-swap comparison the new scratch must actually be untouched \(\lvert+\rangle\). Presampling and recording its computational value before this comparison invalidates the Fourier-zero argument. Classical slot presampling is a distributional implementation **after** the norm comparison.

2. **Alias test — pass.**
   - Under \(S_i\), the two PRF domains and first salt-KDF block are distinguished by framing. The last salt-KDF block is under its own intermediate handle and distinguishes labels by literal bytes.
   - In raw scopes, ordinary calls intern by input handle and literal fields; parent calls intern by key handle and **ordered** child handles. On distinct reserved encodings this agrees with numeric reuse. Within one salt scope, equality of logical roots forces equality of messages by the trace descent in I. A novel triple therefore gets a new salt root, including for a repeated \(M\) under a different label.
   - `04` contains \(R\) injectively; `05` contains \(\mu\) injectively. PRF halves and 128-bit tree labels need not be numerically unique: they are not distinct raw chaining handles, and equality of payloads does not identify distinct tweaks.

3. **Hidden-name independence — material implementation condition.**
   - In the silent extension, use symbolic private interning **also after a flag**. No numeric private-directory test may control an ordinary reference lookup, public patch activation, or selection of a logical identity. Private numeric ledger writes and silent flag records may be retained but must not feed back.
   - Checkable invariant: given the nonencoding logical controls, the allocated private \(h\)-encodings are iid uniform, and the reduced state of the query registers, ordinary background, and active public interface is independent of those encodings. Exclude the numeric private ledger and flag bits from this conditioning.
   - Induction test: private answers come from the logical scratch, not from the row indexed by the encoding; the returned \(R\) and opened PRF halves are not the generating row's \(h\). Public routing uses only public patch addresses and cells. A coherent public-overlay access can entangle the query with the background but acts by the **same map for every assignment of private encodings**. This proves the marginal invariant, not independence of the entire purification.
   - The reference keygen uses public seeds, independent logical PRF answers and the tree background, not the numerical reserved-name tape. With at most \(T\) allocated reserved names, the first-flag bound is
     \[
     b=\bigl(\tbinom T2+2UT\bigr)/D .
     \]
     Do not compare all virtual unused slots for this bound. Do not assert \(\Pr_{\rm real}[\mathrm{flag}]\le b\).

4. **Fourier support — literal global-support claim false; same estimate survives.**
   - Write \(\beta\) for a basis configuration of the ordinary table in the Fourier basis. The invariant is \(|\{x:\beta_x\ne0\}|\le T\) on each supported configuration. One superposition query can make the **union** of such sets much larger than \(T\).
   - Equivalently, \(\sum_x\Pi_{\beta_x\ne0}\preceq TI\) on the reachable subspace. A controlled background XOR affects at most one coordinate per basis branch; a forwarded lookup need not touch the background.
   - Skipped swap: squared error \(\le4\Pr[\beta_x\ne0]\). At a private registration the selected hidden \(h\) has probability \(\le T/D\) of occurring among the \(h\)-fields of that configuration. For a lookup differing by private forwarding, the expected query weight at any of the at most \(T\) hidden \(h\)'s is \(\le T/D\). These are silent-reference estimates. Orthogonal classical histories allow restriction to pre-stop weights without conditioning the invariant on survival.

5. **Public registrations — pass only with the message-first schedule.**
   - Fix the entered transaction and its classical request. For a single weight estimate one may resolve \(\beta\) immediately before the transaction: its projectors commute with the reference operations through the `05` registration, since those operations do not touch the background. This is not a measurement inserted into the running experiment.
   - `04`: fresh \(R\). `05`: fresh \(\mu\), regardless of dependence of \(J,K_J\) on \(\mu\). Raw registration: \(d\) or the local continuation determined by the message geometry and symbolic reuse. Each has hit weight \(\le T/D\) against the pretransaction configuration. Existing public scratch and the background need **not** be independent. No such estimate holds for a completed slot's public handle in a later query.
   - Obtain \(K_J\) from the private logical PRF; no intervening background tree lookup, external query, or honest self-check.

6. **Adaptive time and RMS — pass.** Group common computation into isometries and pad the chronological comparison to at most \(T\) elementary opportunities. For \(\delta_t=(G_t-H_t)\lvert\phi_{t-1}^{\rm ref}\rangle\),
   \[
   \|\psi_{\rm real}-\phi_{\rm ref}\|^2\le T\sum_t\|\delta_t\|^2 .
   \]
   Sum private-registration and lookup weights by chronological step. Sum public-registration weights by **signing ordinal and intra-call offset**: at most \(s(2+c_{\max})\le T\) candidate offsets, inactive ones contributing zero. This reindexes squared weights on classical records, not amplitudes or postselected transcripts. With at most \(T\) opportunities of each of the three types, the RHS is at most \(12T^3/D\le e^2\). For a common recorded-event projector use
   \[
   \|\Pi\psi_{\rm real}\|\le\|\Pi\phi_{\rm ref}\|+e .
   \]
   An additive \(e^2\) probability penalty inferred from trace distance would **not** follow.

### III. Fixture and searches

- **Fixture — pass in the sanitized, unrestricted reference.** Index by user and distinct canonical tweak, counting shared hypertree subtrees only once. The one honest payload at each tweak is determined before sampling that row's honest full output. Independent full labels, an independent fallback table, and an override at that payload give the exact joint tree law. Protect canonical tree rows and canonical `05` rows from raw overlays; activate `04`/`05` only at consumed slots of their declared user. On numeric conflicts outside the good prefix the signer may still use logical slot values. Do not condition this game on no flag.
- **Classification — pass.** Backtrack equality from the accepted root. Absent an off-payload merge, ordered hash inputs agree, including through the endpoint fold's unchanged singleton. Each WOTS key has one honest target: at an upper layer the lower subtree root depends only on the global key index. A changed target must increase at least one digit: componentwise nonincrease with a strict decrease in the message digits would require a larger checksum, impossible with both checksum digits nonincreasing. Verification then traverses a strict-prefix edge. With all targets honest, commitment backtracking forces the true \(K_J\) and true selected leaf images. A leaf outside the envelope gives a hidden-input guess or a merge.
- **Use three separate comparisons against this same fixture game.** No search estimate conditioned on loss of a previous search.

| Search | Referee check |
|---|---|
| **Merge** | At every canonical off-payload tree coordinate, independently mark equality to that tweak's honest low half, density \(1/N\). Couple full 256-bit outputs with their conditional marked/unmarked laws. Signing reads only the fixture and slots. In the unmarked run no **recorded verifier pair** is a merge. RMS cost \(2q/\sqrt N\), probability \(\le4q^2/N\). Testing markedness of the other run's inputs in place of computed output equality is not the zero-event argument. |
| **Hidden input** | Fix cuts for **all** WOTS keys from honest lower targets; fix FORS envelopes from all padded slots. Remove the whole honest override at every strict-prefix tweak and out-of-envelope leaf tweak. Do **not** condition on hidden predecessor encodings or their programmed placements. For \(p>0\) with \(p<p_{\rm cut}\), the override producing \(z_p\) is removed too; starts and FORS secrets come from independent private halves. Suffix overrides, authentication labels, and fixture-based signing do not require the omitted values. In the altered run each canonical tuple can guess at most one indexed uniform 128-bit secret. Expected differing weight \(\le1/N\); recorded verifier guesses succeed with probability \(\le C/N\). Projection on the recorded guesses gives \((2q+\sqrt C)^2/N\). |
| **Coverage** | Fix iid padded slots and fixture labels, **not** the adaptive transcript or `05` fallback answers. Mask the fallback at **all** eligible canonical `05` inputs, including future-slot coordinates before consumption; apply consumed patches in both games. On winning-user nonrepeat, the computed final `05` tuple is not a consumed patch: same-user equality would repeat \(\mu\), other-user equality would require equal \(v\). In the unmarked run the recorded fresh-coverage event is impossible. |

**Occupancy dependency — check required.** For envelope \(E_{u,J,r}\) in FORS tree \(r\), the conditional density and the maximum needed by the comparison are
\[
d_{u,J}=\prod_{r=0}^{14}\frac{|E_{u,J,r}|}{4096},\qquad d_*=\max_{u,J}d_{u,J}.
\]
The conditional squared bound is \(4q^2d_*\); use the trivial probability bound when \(d_*=1\). Average the **squared** bound. Sufficient condition for the stated substitution: \(B\ge\mathbb E d_*\). A checkable replacement is
\[
B_0=\mathbb E\!\left[\left(\frac{\min(4096,L_*)}{4096}\right)^{15}\right],
\qquad L_*=\max_{u,J}\#\{j\le n:J_{u,j}=J\},
\]
with \(\Pr[L_*\ge l]\le\min(1,U\,2^{42}\Pr[\mathrm{Bin}(n,2^{-42})\ge l])\). Neither the mean coverage at a fixed load nor a single fixed-bin tail alone bounds the adaptively addressed maximum.

### Counts and disposition

- `dpors-pure/BLINCS_SPEC.md` §4.3: keygen \(25{,}362{,}431\); cached signer with self-check \(\le955{,}161+3c_{\max}\). The draft's \(955{,}164+3c_{\max}\) is conservative by three. Verifier tree calls \(\le367+5(1386)=7{,}297\); add `04`, `05`, and raw message calls to get \(7{,}299+c_{\max}\). Thus \(C,q\) pass. The displayed \(T\) covers splitting registration from answer/forwarding; common ledger arithmetic is not primitive work.
- Stopped success predicate: **first flag OR fresh nonrepeat acceptance**. Reference probability \(\le\min(1,b+L)\); real fresh nonrepeat success is dominated by stopped real success. Adding the unconditional seed and real collision charges gives the candidate expression with \(B_0\), or with the paper's \(B\) upon the occupancy check above.
- Single-user guessing: **exactly \(p_U/U\)** with wrong-index abort, shared primitive, and per-target freshness. The stated extra other-user query budget passes. No conditioning on key collisions; no direct-bound or indifferentiability assumption.
