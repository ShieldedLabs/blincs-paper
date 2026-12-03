### 1. KEEP — `BLINCS_SECURITY_REDUCTION.md`, Claim 6

The shared challenge bit does not invalidate batching. Fix \(r\), and let \(\mathcal H_\ell\) contain the FORS and address-key coins, the local coins for lower WOTS layers, and \(Y_{<\ell}\). The layer-\(\ell\) cuts are determined by \((P,\mathcal H_\ell)\). Under Definition 3,
\[
\mathcal L(Y_\ell\mid P,b,\mathcal H_\ell)
=\mathcal L(Y_\ell\mid P,b)
=\bigotimes_{i,c}\mathcal L(y_{\ell,i,c}\mid P,b).
\]
For \(b=0\), each coordinate is a deterministic function of its own independent uniform input once \(P\) is fixed; for \(b=1\), the coordinates are independent uniform strings. Independence **without** conditioning on \(b\) need not hold. Nor should one condition on the final public root, which depends on the challenge blocks. The reduction does neither.

Writing \(k=p_{\mathrm{cut}}\) and \(I_r=p_{\mathrm{init}}(r,k)\), the exhaustive transition check is
\[
(I_{r-1},I_r)=
\begin{cases}
(\max(k-1,0),\max(k-1,0)),&0\le k\le r,\\
(r-1,r),&r+1\le k\le63.
\end{cases}
\]
Thus cuts \(0,1\) always start at zero; \(k=r\) is unchanged; and at \(k=r+1\) the challenged \(z_r\) is exactly the cut predecessor. The first transition changes only \(k\ge2\); the last changes only \(k=63\), retaining the real \(62\to63\) edge. In the changing case the real challenge supplies precisely the image of the old uniform start, and the random challenge supplies the new uniform start.

At \(r=0\) this is `GAME.5`. At \(r=62\) the conditional law at each layer is that of the old terminal `GAME.6`: uniform cut predecessor and real suffix for \(k>0\), full chain from uniform \(z_0\) for \(k=0\). Equality is needed on the observable fixture and winning predicate, not on discarded random tapes. Signing and its self-check have the canonical anchor, endpoints and paths. A forged verification **can evaluate** a strict-prefix position, but uses its own running value there; it never reads the missing *honest* state. The exclusion test compares honest WOTS inputs only at \(p\ge k\).

The `CHAIN_STEP` prefix in `BLINCS_SPEC.md` encodes \((\ell,c,i,p)\) injectively. At fixed \(p=r-1\) this gives exactly \(24(2^{42}+2^{35}+2^{28}+2^{21}+2^{14})=q_{3,\mathrm{step}}\) precommittable tweaks. Each adjacent advantage is therefore bounded by one Definition 3 advantage; telescoping costs 62, not 310. Taking the **maximum** simulator overhead over \(r\) is valid for these separate distinguishers, provided it includes target I/O, virtual-tree construction, signing, message processing and scoring. The virtual hash count alone is not a total runtime bound for arbitrary messages.

Claim 7 survives unchanged: `sm-ow` still registers **all** step positions and selects \(k-1\) from the current layer using cuts fixed below it. The `sm-ow-open` simulation still needs at most \(15q_s\) openings. Neither extraction needs equality with the challenger’s hidden input; a preimage suffices.

### 2. MODIFY — Theorem 5 and §5.3: one strict inequality only

The summary bound and the universal factor \(1.25\) are correct. Indeed \(q\ge7300\), \(U\le T\), and \(T\ge6\), even at \(Q=s=0\). Young’s inequality gives the asserted \(\tfrac76(L+b)+7e_0^2\) upper bound. Since \(\sqrt C<q/16\),
\[
\tfrac76 L\le \tfrac{14791}{1536}\,q^2/N+\tfrac{14}{3}q^2B
\le 10q^2/N+5q^2B.
\]
Also,
\[
D(\tfrac76 b+7e_0^2)\le\tfrac{35}{12}T^2+112T^3<112(T+1)^3.
\]
Adding the collision charge gives the coefficient \(512\). Thus sharp \(\le\) short, also after capping.

**Literal counterexample and smallest fix:** \(n=s=0\) is not excluded. Then every occupancy tail \(a_r\) for \(r\ge1\) vanishes, so \(B=0\). The manuscript’s \(\tfrac{14}{3}q^2B<5q^2B\) reads \(0<0\). Replace that **\(<\)** by **\(\le\)**. No theorem statement or constant changes.

For the reverse comparison, \(10q^2/N+5q^2B\le5L/4\), since \((2q+\sqrt C)^2\ge4q^2\). Moreover,
\[
512(T+1)^3\le\tfrac54\bigl(400(T+1)^3+16T^3\bigr)
\]
is equivalent to \(12(1+1/T)^3\le20\), true already at \(T=6\) and decreasing thereafter. When \(L+b\le1\), the sharp squared term is at least \(L+b+16T^3/D\); these inequalities and \(a\le5a/4\) prove the factor before capping, and capping preserves it. When \(L+b>1\), sharp is one and hence short is one. This covers \(B=1\) and vacuous large-population cases without any small-probability assumption.

**Numerical check.** At \(n=Q=2^{40}\), \(c_{\max}=1\), the budget is \(T=8(Q+955167s+25362432U+7301)\). Using the occupancy recurrence \(a_0=U2^{42}\), \(a_{r+1}=a_r(n-r)/((r+1)2^{42})\) in the Abel sum gives \(0.2420<NB_1<0.2421\) and \(2.414<NB_{1024}<2.417\). Substitution brackets the short bound independently of the square-root ledger:

| \(U\) | \(s\) | Short bound enclosure | Hundredths floor of \(-\log_2\) |
|---:|---:|---:|---:|
| 1 | \(2^{40}\) | \((11.20,11.22)\,2^{-48}\) | 44.51 |
| 1024 | \(2^{40}\) | \((22.05,22.15)\,2^{-48}\) | 43.53 |
| 1024 | \(2^{50}\) | \((0.755,0.757)\,2^{-28}\) | 28.40 |

Leading with the summary makes the three contributions easier to identify without changing the hypotheses: \(B\) still uses padded per-user slots, \(T\) still includes honest work, and the oracle is **one shared ideal compression function**, with classical signing. The simplification makes no claim about concrete seven-round BLAKE3.

### 3. MODIFY — §3.2, cumulative exclusions

Let \(W_j\) denote winning in `GAME.j`, and let \(C_{\rm merge}\) denote the specified honest \(H\)-node or WOTS **suffix** \(F\)-merge. On the common `GAME.2` signing transcript the intended predicates are exactly
\[
W_3=W_2\land\neg\texttt{msgTarget},\qquad
W_4=W_3\land\neg\texttt{subsetCover},\qquad
W_5=W_4\land\neg C_{\rm merge}.
\]
These match Claims 3–5. The introduction’s word “cumulative” supports this reading, but the individual bullets name only `GAME.2` and the newest exclusion. Read relative to `GAME.2` alone, `GAME.4` would readmit a digest-repeat forgery, since `subsetCover` requires a fresh digest.

**Smallest fixes:** make `GAME.4` inherit `GAME.3` and `GAME.5` inherit `GAME.4` **as games, not just as signing experiments**. Also restrict the introduction’s “any differing-payload merge into an honest addressed evaluation” to \(C_{\rm merge}\). A different preimage at an unopened `FORS_LEAF` or at a WOTS cut-predecessor edge is an addressed merge but is **not** excluded; Claim 7 deliberately permits it as a one-wayness witness.

**Overall: MODIFY.** Keep the batched reduction and both Theorem 5 bounds; correct the zero-coverage inequality and make the scope and inheritance of the exclusions explicit.
