I found no defect that requires changing a displayed security bound. I did find one ambiguity in the QROM simulator that has a concrete wrong implementation: **a BLAKE3 parent cannot be interned by key and child identifiers alone.** The text says that `ROOT` separates root from nonroot, and the proof works with that convention. It should be part of the directory key explicitly.

This was a static audit of `BLINCS_SECURITY_REDUCTION.md`, `BLINCS_SPEC.md`, and `check_qrom_ledger.py` as supplied. I checked the formulas against the code; I did not execute the ledger, inspect its imported `verify_ufors_math.py`, or check the cited Lean artifact. In particular, the Python file is evidence about arithmetic, not about the validity of a quantum game hop.

## BLOCKING / SOUNDNESS DEFECTS

**No bound-level blocker found, with the following qualification about §5.2.** The instruction “for a parent use the literal key identifier and the two ordered child identifiers” is insufficient if read as the complete interning rule. Consider two messages in the same `H_SALT` scope: one consisting of two full chunks, the other of the same two chunks followed by a third. The parent over the first two chunks has the same key and ordered children both times. It has flags **28** in the first computation and **20** in the second. These are distinct compression cells, even with no random collisions whatsoever.

The needed rule is, for example,
\[
  (\text{key-id},\text{left-id},\text{right-id},0,64,\text{flags}).
\]
Without this distinction, the claim that logical and numerical reuse agree off flags is false. With it, the example uses two logical entries, both already covered by the stated caps. I regard this as a local definition repair because the very next sentences expressly require `ROOT` separation. It matters to Theorem 5 and the appendices that reuse its simulator.

## NON-BLOCKING CLARIFICATIONS / MINOR ISSUES

- **Distinguish private chaining names from private-phase outputs.** The actual private chaining fields listed in §5.2 number at most \(2U+s+s(c_{\max}-1)=2U+sc_{\max}\). \(R_{\mathrm{priv}}=2U+s(1+c_{\max})\) is a safe cap. If padding to that cap, use independent dummies. In particular, the salt root \(R_i\) is a *reserved output*, but it is public after signing. It must not be included in an assertion of hidden-name independence.
- **Make the adaptive norm argument a named lemma.** The reason ordinal accounting works is not merely that a run has at most \(s\) signing calls. For a fixed ordinal, contributions at different clock times have disjoint *retained schedule records*, and remain orthogonal after the real suffix of the telescoping expansion. Their **squared** norms can therefore be summed before taking a square root. Also, \(q_0\) counts all \(Q\) adversarial oracle gates, not a measurement of which of those gates queried `X_other`. These distinctions are important for reusing the argument.
- **Qualify two uniqueness statements.** In §5.3, chunk counters distinguish chunks, not successive blocks within a chunk or internal parents. Use flags and predecessor/ordered-child identifiers for the structural induction. In Appendix B, a parent payload \((s,s)\) does not by itself determine a direction for wire sibling \(s\). The valid claim is *at most one direction with a fully witnessed indexed child trace*: two such traces would require distinct child tweaks producing \(s\). That is enough for the candidate counts.
- **State the Appendix E memoization convention.** Without reusing layer-4 PRF answers, a cold signing pass can request \(30{,}720+6{,}144+24\) pair outputs **plus two** logical PRF calls (`PRF_KEY`, `KDF_SALT`), not plus one. The published reduction budget is nevertheless safe: memoizing the \(196{,}608\) layer-4 pair outputs from key generation gives at most \(36{,}866\) new logical PRF calls per signing request. A new salt label can cost a call even at a previously visited address.
- **Tighten the scope language.** Use supported *byte strings* consistently rather than unrestricted bit strings. `sm-tcr` stage 1 is pre-disclosure of \(P\), not nonadaptive in its oracle answers. “Never revealed” should mean never returned **in the predecessor role**, not impossibility of an accidental equality with a disclosed string. The generic costs in Proposition 1 are search-model comparisons, not concrete seven-round BLAKE3 guarantees.
- **Make the numerical claims reproducible.** Ship the imported occupancy checker and the Lean source/version manifest with a standalone audit package. `check_qrom_ledger.py` prints sample exponents but does not assert that they match the Markdown table. Its upward square-root enclosures and downward exponent floors certify conservative displayed bounds; they do not establish equality of the printed numbers with the irrational sharp expressions.

## SECTION-BY-SECTION SUMMARY

### §§1–2 — construction and definitions

The domain inventory agrees with `BLINCS_SPEC.md`:

| Domain | Key | Input bytes | Compression behavior |
|---|---|---:|---|
| `01 PRF_PAIR`, `02 PRF_KEY` | \(S\) | 16 | one, flag 27; split both halves for `01`, take first half for `02` |
| `03 KDF_SALT` | \(S\) | 128 | 64/64 bytes, flags 17/26; \(v\) in block 0, `opt_rand || ctx32` in block 1 |
| `H_SALT` | \(K_{\rm salt}\) | raw \(M\) | \(c(|M|)\), from byte 0 |
| `04 KDF_MSG` | \(v\) | 96 | 64/32 bytes, flags 17/26; \(R\) in block 0, `ctx32` in block 1 |
| `H_MSG` | \(K_1\) | raw \(M\) | \(c(|M|)\), first 256 digest bits only |
| `05 H_SUBSET` | \(v\) | 60 | one, flag 27; \(J,K_J,\mu\) at `[4:12)`, `[12:28)`, `[28:60)` |
| `06 FORS_LEAF`, `07 CHAIN_STEP` | \(P\) | 32 | one, flag 27; 16-byte payload at offset 16 |
| `08 WOTS_OTK_NODE`, `09 NODE`, `0A H_COMMIT_NODE` | \(P\) | 48 | one, flag 27; ordered children at offsets 16 and 32 |

The `FF` FORS `09` layer byte distinguishes those nodes from hypertree `09` nodes; `06` uses layer byte `00`. The 42 routing bits come from \(\mu\); the 15 little-endian 12-bit indices come from the parsed subset output, **not** from \(\mu\). The unused 76 subset-output bits are not wire padding.

The record lengths give \(32+16+15(208)+4(496)+608=5{,}760\), with boundaries 32, 48, 3168, 5152, 5760. Verification uses \(210\) FORS/commitment calls, \(115\) endpoint-fold calls, and \(42\) hypertree-path calls before chain steps: \(367+5(1386)=7297\) designated public calls at maximum. Adding `04`, `05`, and raw `H_MSG` gives \(7300+c_M\). Key generation gives \(16{,}384(1547)+16{,}383=25{,}362{,}431\). The signing expression \(949{,}619+3c_M+\sum_{\ell<4}V_\ell\) correctly cancels \(V_4\) against self-verification.

Definitions 1–8 match the uses in the reductions. In particular, the chosen root follows an honestly sampled public seed; the subset-key map is independent of that setup; and Definition 8 does **not** pretend that accidentally equal concrete salt keys implement independent functions.

### §3 — standard-model reduction

Lemma 1’s backwards walk is sound. Identical ordered fold payloads force all 24 endpoints, including the promoted singleton. Distinct targets force a strictly increased digit on at least one chain by the checksum antichain. That leaves either a suffix merge or an actual preimage of the cut anchor. Equality of the FORS commitment forces equality of **child 0**, which is the essential reason a transmitted replacement \(K^*\) does not evade the classification. Corollary 1 correctly stops at an unused key because \(V\ge63\); it does not need that key’s unknown child target.

Claims 1–4 handle exact signing-triple replays correctly. Claim 5 can construct the graph before disclosure of \(P\) using the typed oracle. As a count check, the total number of hypertree Merkle `NODE` tweaks telescopes to \(2^{42}-1\); the WOTS folds add \(23N_{\rm wots}\). These fit the stated \(q_2\) inequality.

The critical point in Claim 6 is that the cut for a layer may depend on **lower** challenge blocks but not on the current layer’s block, conditional on \(P,b\) and the lower construction. Thus batching layers costs 62 hybrids, not \(5\cdot62\). Claim 7 needs images for all candidate cut edges, but no WOTS challenge opening. FORS does need openings, bounded by \(15q_s\). Proposition 1’s label hybrid, independent marking reduction, and chosen-root collision implication have the stated directions. None proves `u-tsr` from ordinary collision resistance.

### §4 — classical ideal compression and static quantum search

The occupancy argument bounds a maximum, not the load of a uniformly chosen address. The recurrence
\[
a_0=U2^{42},\qquad a_{r+1}=a_r\,\alpha(n-r)/(r+1)
\]
and the Abel tail term agree with the claimed calculation. The distinction between the iid padded slots and live repeated-label routing is necessary and is made correctly. The planted-row search calculation gives \(\rho=2/N-1/N^2\), not \(1/N\); its opening argument requires classical openings.

For Theorem 2 Stage A, the relevant DMV application is the **classical fixed-output** one. Flags determine pointer positions, lengths and padding delimit message bytes, and literal keys are not continuation pointers. Reconstruction must check the complete canonical template. The cited simulation charge is not justified by an ordinary birthday argument about equal CV outputs alone; pending child references matter. I found no BLINCS layout conflict with the stated application.

In Stage B, counting only supplied WOTS starts among final hidden guesses is legitimate **because** a first internal prefix hit reached from a wrong predecessor is already an addressed merge. The raw-digest target and derived-key target are distinct cases and both are charged. Summing gives \((3q_c+7297+135)/2^{128}\) and \(((7n+4)q_c+3n^2+7n+5+\binom{\sigma}{2})/2^{256}\), besides coverage. Proposition 3 is static only. Corollary 4 correctly simulates the other users on the **same** oracle and charges that simulation.

### §5 — adaptive compression QROM and ledger

`X_tree` is a syntactic **superset** of canonical tree tuples, which is sufficient. The structured non-tree calls are unconditionally outside it; raw calls are not. The flag checks and silent-reference installation rules are doing real work here. In that reference, before verification only adversarial queries change ordinary non-tree Fourier coordinates, giving the per-configuration bound \(|S(\beta_{\rm other})|\le Q\).

The `PRF_PAIR` batch is legitimate: once \(u,J\) are fixed, its tuple set does not depend on the pair answers. Batch intersection implies that **one chaining field**, \(S_u\), occurs in the support. Multiplying the swap error by 36,888 would be unnecessary. Conversely, the proof cannot treat raw sequential CV-dependent calls as such a batch; it correctly charges them separately. The \(6+2c_{\max}\) swap slots and \(q_0\) lookup slots give the stated \(e_0\).

The four searches must be read as **separate comparisons**. In particular:

- The message mask first prevents an **output** from reaching \(P_j\) or \(v_j\); the initial `04` chaining field \(v_u\) is not such a hit. Equal root tuples alone do not imply equal messages: descent to the first differing producer is necessary.
- Revealing the fixture is safe for addressed equality, **not** for hidden-input guessing. The latter comparison must omit every strict-prefix override and keep the omitted inputs hidden.
- Coverage uses all padded openings but only **consumed** `05` patches. Programming unused slots would invalidate the stated impossibility argument.

With those distinctions, I find the four events exhaustive off flags. The constants \(10,5,2,64,144\) follow from the sharp expression, and `upper` and `upper_short` transcribe the formulas consistently. There is no pure \(Q^3\) term; there are still mixed cubic terms. The 1 MiB count is \(16{,}384+1024-1=17{,}407\). The separate large-message and large-population examples should not be combined into a claim that relocation is negligible for both simultaneously.

Section 5.4 is defensible as a **global-lookup 2D-mesh comparison**. Its latency assumption is not an oracle lower bound or a lower bound for every physical implementation.

### Appendices

| Appendix | Finding |
|---|---|
| **A — SUF** | On a repeated \((R,\mathrm{ctx32},M)\), a distinct accepted wire string still needs a cryptographically different field. The added FORS leaf merge and existing WOTS suffix merges cover this case. No additional challenge rows or QROM term are needed. |
| **B — BUFF** | The ledger must order **first physical VIL evaluations**, not semantic calls or later rereads. With that reading, the chronological bounds check. DEO’s one-target-per-WOTS-root count uses the fact that two issued cuts on one witnessed linear chain would have to be cuts on the same honest one-target key. NR correctly ends its hiding comparison **before** malicious-key verification. MBS’s \(2^{71.5}\) is an expected-pair candidate-message scale for a \(2^{142}\)-element range, not a lower bound or a compression count. |
| **C — corruptions** | Full-slice relocation before any adversary query, stopping on equal secret seeds, and forwarding only **currently corrupted** users in the silent reference are essential. Restoring overrides does not erase prior state distance, but requires no new discrepancy at the corruption operation. The enlarged message mask gives \(R+2U\), and the summary coefficient is \(196/3<66\), as in `upper_corr_short`. |
| **D — advice** | D.1’s without-replacement product bound does not assume independent success under a shared random function. D.2 needs the entire prior classical table and a fixed overlay independent of the *fresh* comparison oracle. In D.3 the clean projection must remain **subnormalized**: a conditional-on-clean database-hit estimate at the same numerical cost would not follow. The proof instead uses commuting compressed-basis projections and pays the dirty **amplitude**. Extracting one logged fallback pair, rather than claiming the database contains the whole verifier trace, supports the one-pair extraction term. `ai_qrom_single` matches these expressions. This is classical advice, not quantum advice. |
| **E — visited-only** | The reduction obtains the top endpoints even at \(q_s=0\), signs at most one target per registered WOTS key, and needs at most \(2^{14}+512q_s\) keys. It avoids virtual-tree time by changing the primitive games. This is a tradeoff, not a proof that the online assumptions follow with the same concrete advantages from Definitions 2–5. |

The main distinction to preserve in publication is between a **conditional standard-model reduction**, an **ideal-compression query bound**, and evidence about the **concrete seven-round primitive**. The first two are supplied here; the third does not follow from either the ledger or the reductions.

**MINOR REVISION**
