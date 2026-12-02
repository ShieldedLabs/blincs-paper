# BLINCS: stateless hash-based signatures with one honest target per public compression

BLINCS takes a more conservative approach to unknown hash weaknesses than designs that ask a short hash to protect several targets at once: every public 128-bit evaluation has one address, one honest input at that address, and one BLAKE3 compression. The same discipline serves the implementer. An address identifies exactly which computation to check; a signing fault that passes verification can be described in terms of exactly which computation verification did *not* check. Smaller signatures are a secondary benefit. The design does not claim that seven rounds of BLAKE3 are safer than a standardized hash function, or that an unaudited BLINCS implementation is safer to deploy than SLH-DSA.

## Abstract

A BLINCS verifier reads a 5,760-byte signature, hashes the message once starting at byte zero, and checks a 32-byte verifying key. The design budget is at most $2^{40}$ signatures per key.

Our main result separates four questions that would otherwise be easy to confuse. **Classification:** an accepted fresh-message forgery implies one of six explicit events; the abstract classification is machine-checked. **Classical probability:** in the single-user adaptive random-oracle model we bound all six events, including recovery of a Winternitz state at an address never used for signing. For subset coverage we grant the adversary the most heavily used address. The integer-certified hundredths floor of the negative logarithm of our rational *per-trial upper bound* is 130.04. No interleaved target subset resilience assumption is used in this calculation. **Concrete properties:** for keyed BLAKE3 we give sufficient transcript-aware property games, not numerical advantages. Bounded candidate lists let a reduction report what it can see without pretending it knows the challenger's secrets. **Quantum search:** for a classical transcript generated independently of the fresh background oracle, we bound quantum subset search conditional on that transcript and only then average. This is not adaptive quantum unforgeability.

The operational distinction is equally important: verifying before release detects an invalid signature, not every faulty computation. We identify the secret working set, the lower subtrees in which a coherent fault matters, and the independence required of a second signing computation. We report intrinsic work separately from implementation timings.

## 1. Design criterion and primitive

Consider an ordered binary node with honest children $L,R$ and honest output $y$. What would a proof need from this node? Not that it is hard to find *any* two colliding child pairs. It suffices that, at this node's address, it is hard to supply a *different* pair that hashes to $y$. BLINCS applies this criterion also to individual chain steps, to pairs of Winternitz endpoints, and to the binding of a subset key into a forest commitment. It pays for 23 separate hashes to fold 24 endpoints rather than hiding that fold inside a larger hash assumption.

**Why BLAKE3?** The first consideration is cryptanalytic margin; the second is that native keying leaves room in one block for both the address and the children. It is worth being precise about the evidence for the first consideration.

- For SHA-256, Li, Liu and Wang (EUROCRYPT 2024) gave a 38-step collision attack and a 39-step differential characteristic. Porechna et al. ([November 2026](https://arxiv.org/abs/2611.38903)) report a two-block collision attack on 39 of 64 steps at about $2^{98.7}$ compression-equivalents with 1 MiB of memory, under stated heuristic premises and without a full-scale execution. That leaves 25 of 64 steps untouched by the reported attack.
- For SHA3-256, the cited classical collision result of Song, Liao and Guo (CRYPTO 2017) reaches 5 of 24 rounds, leaving 19 untouched. Six-round quantum results are not six-round classical attacks.
- For BLAKE3, [HashSmash](https://hashsma.sh) lists exploratory collision targets at 1–2 of 7 rounds. Relative to the higher *target*, 5 rounds remain. An exploratory target is not a demonstrated attack. Reduced-round compression-function distinguishers and preimage studies in the BLAKE2/BLAKE3 family also reach roughly 3–4 rounds; full-hash collision results are not the whole cryptanalytic record.

The corresponding untouched fractions, 39%, 79%, and 71%, are **not security scores**. A SHA-256 step, a BLAKE3 round of eight quarter-rounds, and a Keccak round on 1,600 bits are different units. None of these results measures the advantage of finding a second payload for an addressed seven-round BLINCS target. The conservative decision we can substantiate is to specify and minimize what the proof asks of that target, not to infer a numerical advantage from a round count.

BLINCS needs no free 128-bit collision resistance, no multiblock hashing for a public 128-bit call, and no counter grinding or forced pruning. Its classical coverage proof needs no ITSR assumption. It still needs a subset property of *concrete* BLAKE3. Removing an assumption from a random-oracle calculation does not establish the corresponding property of a fixed function.

## 2. Normative construction

### 2.1 Parameters and byte conventions

The suite is `BLINCS-BLAKE3-q40-7-7-7-7-14`, protocol byte `0x55`. The serialization below is normative. An incompatible serialization must not be identified as this suite.

| Parameter | Value |
|---|---:|
| Public node and chain-state width | 16 B |
| Maximum signing budget $q_s$ | $2^{40}$ |
| Bottom address width | 42 bits |
| FORS | 15 trees of height 12 |
| Hypertree heights, bottom to top | 7, 7, 7, 7, 14 |
| Winternitz base; number of chains | 64; 24 |
| Salt $R$; optional randomness `opt_rand` | 32 B each |
| Secret seed $S$; independent public seed `pk_seed` | 32 B; 16 B |
| Verifying key $v$ | `pk_seed` $\|\,\mathrm{root}$, 32 B |
| Public compression key $P$ | `pk_seed` $\|\,0^{16}$, 32 B |
| Optional top cache | 16,383 internal nodes, 262,128 B |

Write $H_K(I)$ for keyed BLAKE3 on the byte string $I$ with the 32-byte key $K$. A 16-byte result consists of the **first** 16 output bytes. Both $v$ and $P$ are public; “keyed” specifies the mode, not secrecy. Concatenation is $\|$, $0^m$ is $m$ zero **bytes**, and $\operatorname{le}k$ below denotes serialization in a fixed width of $k$ **bits**, little-endian. Hexadecimal tags are single bytes.

### 2.2 All twelve domains

Define the header
\[
D(t,a,b,i)=\mathtt{55}\|t\|a\|b\|\operatorname{le64}(i).
\]
The first four fields are one byte each. $L',R'$ below are ordered 16-byte children.

| Key | Function | Input | Input B | Output B |
|---|---|---|---:|---:|
| $S$ | `01 PRF_PAIR` | $D(\mathtt{01},\ell,\mathrm{role},i)\|\operatorname{le32}(\mathrm{pair})$ | 16 | 32 |
| $S$ | `02 PRF_KEY` | $D(\mathtt{02},0,0,J)\|0^4$ | 16 | 16 |
| $S$ | `03 KDF_SALT` | $\mathtt{55\,03}\|0^{30}\|v\|\mathrm{opt\_rand}$ | **96** | 32 |
| $K_{\rm salt}$ | `H_SALT` | raw $M$ | $\lvert M\rvert$ | 32 |
| $v$ | `04 KDF_MSG` | $\mathtt{55\,04}\|0^6\|R$ | 40 | 32 |
| $v$ | `05 H_SUBSET` | $\mathtt{55\,05}\|0^2\|\operatorname{le64}(J)\|K_J\|\mu$ | 60 | 32 |
| $K_1$ | `H_MSG` | raw $M$ | $\lvert M\rvert$ | 32 |
| $P$ | `06 FORS_LEAF` | $D(\mathtt{06},0,0,J)\|\operatorname{le32}(g)\|s$ | 32 | 16 |
| $P$ | `07 CHAIN_STEP` | $D(\mathtt{07},\ell,c,i)\|\operatorname{le32}(p)\|z$ | 32 | 16 |
| $P$ | `08 WOTS_OTK_NODE` | $D(\mathtt{08},\ell,h,i)\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |
| $P$ | `09 NODE` | $D(\mathtt{09},\ell,h,\mathrm{tree})\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |
| $P$ | `0A H_COMMIT_NODE` | $D(\mathtt{0A},0,h,J)\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |

`PRF_KEY` thus begins `55 02 00 00`, immediately followed by the eight bytes of $J$, then four zero bytes. `PRF_PAIR` returns the even secret in bytes $[0,16)$ and the odd secret in $[16,32)$. For FORS its fields $(\ell,\mathrm{role},i,\mathrm{pair})$ are $(\mathtt{FF},0,J,\lfloor g/2\rfloor)$; for Winternitz they are $(\ell,1,i,\lfloor c/2\rfloor)$. The latter $i$ is the **global key index at the layer**. The two raw-message calls have no serialized tag; their separation by derived key is accounted for in §5.

The intrinsic compression count for $m$ input bytes is
\[
c(m)=
\begin{cases}
1,&m=0,\\
\lceil m/64\rceil+\lceil m/1024\rceil-1,&m>0 .
\end{cases}
\]
All five public 128-bit domains use one compression, counter zero, flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH` (27). `KDF_MSG` and `H_SUBSET` also use one. **`KDF_SALT` uses two**, and each raw-message call uses $c(\lvert M\rvert)$.

### 2.3 Forest, commitment, and hypertree

**Forest.** Set $J=\operatorname{le64decode}(\mu[0:8])\bmod 2^{42}$, where the decoder reads the first eight bytes as an unsigned little-endian integer. Number the subset output bits from zero, least significant bit first in each byte. Bits $12t,\ldots,12t+11$, in increasing significance, give $x_t$ for $0\le t<15$. The global leaf number is $g=4096t+x_t$. Hash its secret with `FORS_LEAF`, layer byte `00`. At child height $h=0,\ldots,11$ use `NODE` with layer `FF`, tree $J$, and parent index $g\mathbin{\gg}(h+1)$. The path bit $(g\mathbin{\gg}h)\bmod 2$ is zero for a left child.

Build a complete ordered binary commitment tree on
\[
(K_J,\mathrm{root}_0,\ldots,\mathrm{root}_{14}).
\]
Use 15 `H_COMMIT_NODE` calls with layer `00`, child height starting at zero, and parent index within its level. Including $K_J$ as the first child, rather than merely transmitting it alongside the roots, is what lets equality of an honest opening force equality of the subset key.

**Hypertree.** Write $h_\ell$ for layer $\ell$'s height and $i=J\mathbin{\gg}\sum_{d<\ell}h_d$. Use $i$ unchanged for Winternitz secret generation, chain steps, and endpoint folds. Its low $h_\ell$ bits select the local leaf; $i\mathbin{\gg}h_\ell$ identifies the tree. For `NODE` use the layer, child height starting at zero, tree identifier, and parent index within the level of that tree. At every path, siblings are supplied bottom to top and ordered by the path bit.

**Winternitz encoding.** For a target of 16 bytes $y$, let
\[
Y=\sum_{j=0}^{15}y[j]2^{8j},\qquad
v_c=\lfloor Y/2^{6c}\rfloor\bmod64\quad(0\le c<22).
\]
In particular $v_{21}\in\{0,1,2,3\}$. Set
\[
s=\sum_{c=0}^{21}(63-v_c),\qquad
v_{22}=s\bmod64,\qquad v_{23}=\lfloor s/64\rfloor .
\]
Here $60\le s\le1386$. Chain $c$ has states $z_0,\ldots,z_{63}$; `PRF_PAIR` supplies $z_0$ and `CHAIN_STEP` at position $p$ maps $z_p$ to $z_{p+1}$. Release $z_{63-v_c}$, not $z_{v_c}$. Verification takes $v_c$ steps.

Fold the endpoints by ordered adjacent pairs using `WOTS_OTK_NODE`, with child height and parent index within the level:
\[
24\longrightarrow12\longrightarrow6\longrightarrow3
\longrightarrow2\longrightarrow1 .
\]
At child height 3 promote the singleton unchanged. There are 23 calls. There is no hash of a singleton with itself or with a zero child.

We use two facts about the encoding. Increasing some message digits and decreasing none strictly decreases the checksum integer, so at least one checksum digit must decrease. Distinct valid encodings are incomparable in componentwise order. Also, the sum $V$ of all 24 digits satisfies
\[
V=1386-63\lfloor s/64\rfloor .
\]
For a uniform target the first 21 digits are independent uniform six-bit digits and the last message digit is uniform on $\{0,1,2,3\}$. The checksum residue modulo 64 is uniform. Substitution in $\mathbb E\lfloor s/64\rfloor=(\mathbb E s-\mathbb E(s\bmod64))/64$ gives
\[
\min V=63,\qquad \mathbb E V=90{,}279/128=705.3046875,\qquad \max V=1386.
\]

### 2.4 Key generation, signing, and verification

**KeyGen.** Sample $S$ and `pk_seed` independently and uniformly. Compute all Winternitz public leaves of the layer-4 tree and its Merkle root. Publish $v=\mathrm{pk\_seed}\|\mathrm{root}$. The signer retains $S$ and the public parameters. Top internal nodes may be cached; integrity, not secrecy, is required of the cache.

**Sign.**

1. Derive $K_{\rm salt}$ by `KDF_SALT`, compute $R=H_{K_{\rm salt}}(M)$, and erase $K_{\rm salt}$. Derive $K_1$ by `KDF_MSG` on $R$, then $\mu=H_{K_1}(M)$. Extract $J$, derive $K_J$ by `PRF_KEY`, and obtain the indices by `H_SUBSET`.
2. Build the forest at $J$. Emit each selected secret followed by its twelve siblings. Compute the commitment to the subset key and forest roots.
3. Sign the commitment with the addressed layer-0 Winternitz key and emit its authentication path. The honest subtree root is the target for the next layer. Continue through layer 4.
4. Serialize as below. **Verify the complete candidate before release; release nothing on failure.** Salt hashing, message hashing, and verification after signing must read the same stable bytes.

**Verify.** Reject lengths other than 5,760 bytes. Read $R$ and $K_J$, derive $K_1$, and stream raw $M$ from byte zero into `H_MSG`. Compute $J$ and the subset indices. Reconstruct the ordered forest roots and commitment. At each hypertree layer decode the running target, advance the supplied chain states to their endpoints, fold the endpoints, and follow the path. Accept exactly when the top root equals the last 16 bytes of $v$. Neither $J$ nor a target digit string is transmitted. Verification requires no message copy, rewind, or unkeyed prehash.

| Signature interval, half-open | Contents |
|---|---|
| $[0,32)$ | $R$ |
| $[32,48)$ | $K_J$ |
| $[48,3168)$ | Fifteen records, each a 16-byte forest secret followed by twelve 16-byte siblings |
| $[3168,5152)$ | Layers 0–3, each a 384-byte Winternitz signature immediately followed by a 112-byte path |
| $[5152,5760)$ | Layer 4, a 384-byte Winternitz signature followed by a 224-byte path |

There are no padding bits or optional fields.

### 2.5 Known answers for serialization

These vectors test the **bytes passed to the hash**, independently of the compression implementation. In the table juxtapose hexadecimal groups in order, ignoring spaces. Let `A` denote bytes `00 01 ... 0f`, `B` denote `10 11 ... 1f`, `V = A B`, `O` denote `20 21 ... 3f`, and `Z(n)` denote exactly $n$ zero bytes. Use test arguments $v=\mathtt V$, `opt_rand` $=\mathtt O$, $R=\mathtt O$, $K_J=\mathtt A$, $\mu=\mathtt V$, and $M=\mathtt{00\,80\,ff}$ for the respective encoders. These are individual field-serialization tests, not a claim that these arguments are successive outputs of signing.

Take $J=\mathtt{0x12345}$, with eight-byte encoding `j = 45 23 01 00 00 00 00 00`. For tree 2 and local index 5, $g=\mathtt{0x2005}$. At hypertree layer 1 the global key index is $\mathtt{0x246}$, encoded `i = 46 02 00 00 00 00 00 00`.

| Encoder and test case | Expected input bytes |
|---|---|
| `PRF_PAIR`, FORS, $g=\mathtt{0x2005}$ | `55 01 ff 00 j 02 10 00 00` |
| `PRF_PAIR`, Winternitz, chain 5 | `55 01 01 01 i 02 00 00 00` |
| `PRF_KEY` | `55 02 00 00 j 00 00 00 00` |
| `KDF_SALT` | `55 03 Z(30) V O` |
| `H_SALT` | `00 80 ff` |
| `KDF_MSG` | `55 04 Z(6) O` |
| `H_SUBSET` | `55 05 00 00 j A V` |
| `H_MSG` | `00 80 ff` |
| `FORS_LEAF`, secret `A` | `55 06 00 00 j 05 20 00 00 A` |
| `CHAIN_STEP`, chain 5, position 9 | `55 07 01 05 i 09 00 00 00 A` |
| `WOTS_OTK_NODE`, final pair | `55 08 01 04 i 00 00 00 00 A B` |
| `NODE`, FORS child height 2 | `55 09 ff 02 j 00 04 00 00 A B` |
| `H_COMMIT_NODE`, child height 1, parent 2 | `55 0a 00 01 j 02 00 00 00 A B` |

In the final-pair test, if the third child at height 3 is `B`, its promoted value at height 4 is exactly `B`; it supplies the last 16 bytes shown, with **no intervening call**. Two digit-boundary tests are $y=0^{16}$, giving 22 zero message digits and checksum digits $(42,21)$, and $y=\mathtt{ff}^{16}$, giving 21 digits of 63, then 3, then checksum digits $(60,0)$.

## 3. What an accepted forgery implies

Fix all seeds and function values. They determine a finite honest directed acyclic graph, including honest computations never requested by a signer. A **tweak** comprises a domain and its address, excluding the payload. Each public tweak in the graph has one honest payload and one honest output. A **merge** is an evaluation at that tweak on a different payload returning the honest output. Equal labels at different tweaks do not constitute a merge.

Every Winternitz address has a **canonical target** $x_{\rm can}$: the honest forest commitment at layer zero, the honest child subtree root otherwise. Its chain-$c$ canonical cut is $63-v_c(x_{\rm can})$, including at an unused signing address.

**Theorem 1 (classification).** If verification accepts on a message $M^*$ distinct from every signed message, at least one of the following six events holds. The names are those of the six formal constructors. The events need not be disjoint.

1. **`msgTarget`.** The forged digest $\mu^*$ equals a signed digest.
2. **`hypertree`.** There is a hypertree `NODE`, `WOTS_OTK_NODE`, or `CHAIN_STEP` merge; or at a forged target $x_S\ne x_{\rm can}$ a supplied chain start equals the exact honest state at $p_S=63-v_c(x_S)<63-v_c(x_{\rm can})$.
3. **`commit`.** There is an `H_COMMIT_NODE` merge.
4. **`forsTree`.** There is a forest `NODE` or `FORS_LEAF` merge.
5. **`unopenedSecret`.** The subset key is honest and at least one supplied forest secret is the exact honest secret at a selected leaf never opened by signing.
6. **`subsetCover`.** The digest is fresh, the subset key is honest, and every selected leaf has been opened at $J^*$. In particular this address has been visited.

**Proof.** Start at the accepted root. At an honest output either the ordered payload is honest or the call witnesses a merge. Descend the Merkle path by this rule. Without a hypertree-node merge the Winternitz public leaf is honest. Descend the endpoint fold: without a fold merge every endpoint is honest. Singleton promotion requires equality only.

If the verified target differs from the canonical target, incomparability gives a chain with $v_c(x_S)>v_c(x_{\rm can})$. Its verified walk ends at the honest endpoint. Walking back to $p_S$, either a differing state steps to an honest next state or the supplied start itself is honest. Both alternatives give `hypertree`. This reasoning did not use a previous signature at the address.

Otherwise the verified target *is* the canonical target. Descend from it at the next lower layer. Iteration forces an honest commitment root unless `hypertree` has occurred. Descent through the commitment either gives `commit` or forces all sixteen ordered children, **including $K_{J^*}$**, to be honest. Descent through the forest paths and leaf hashes either gives `forsTree` or forces all fifteen supplied secrets to be honest. A previously unopened one gives `unopenedSecret`. If all were opened, an old digest gives `msgTarget`; a fresh one gives `subsetCover`. No separate subset-key guess event is needed, at a signed or an unsigned address. ∎

**Mechanization boundary.** The reported Lean 4.36.0 development uses core `Init`, with 58 theorems, no `sorry`, and the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Its results include abstract classification, honest completeness, checksum incomparability, fixed-width header injectivity, address separation, and non-vacuity checks. The verifier specification uses abstract oracles and valid honest fixtures; digest and subset representations are abstract. Parent-address separation distinguishes *nodes*, not all their descendant leaves: descendants of the same parent must give the same parent index. The mechanization is not a refinement proof for a byte parser or implementation, a verification of BLAKE3, or a mechanization of the probabilistic or quantum proofs below.

## 4. Coverage at an adversarially chosen address

Consider $U$ independent keys and at most $n=q_s$ novel signing draws per key. Assume that, **conditional on the preceding history**, the probability that a novel draw hits any fixed address is at most $\alpha$. Marginal uniformity is insufficient. Exact replays open nothing new.

Let $M_U$ be the maximum novel load over **all** addresses of **all** keys. At a load of $r$ each tree has at most $\min(r,4096)$ opened indices. A fresh uniform subset selects independently across its fifteen trees, giving the upper bound
\[
p(r)=\left(\frac{\min(r,4096)}{4096}\right)^{15}.
\]
For a specified key, address, and $r$ signing slots, iterated conditioning bounds the probability of hits in all those slots by $\alpha^r$. Union bounding gives
\[
\Pr[M_U\ge r]\le \min\left(1,U2^{42}\binom nr\alpha^r\right).
\]
Independence of different address loads was not used.

Write $p(M_U)$ as a sum of increments $p(r)-p(r-1)$ times the indicators of $M_U\ge r$. For cutoff $c\le4096$ bound the remaining indicators by that of $M_U\ge c+1$. This gives the rational Abel-summation upper bound
\[
\begin{aligned}
\mathbb E p(M_U)\le B_{U,\alpha}:={}&
\sum_{r=1}^{c}(p(r)-p(r-1))
 \min\left(1,U2^{42}\binom nr\alpha^r\right)\\
&+(1-p(c))U2^{42}\binom n{c+1}\alpha^{c+1}.
\end{aligned}
\]
The last union bound need not be clipped for the inequality to hold. One may take $c=4096$, with zero remainder, or certify with a shorter cutoff and its stated remainder; our checker stops at the first $r$ whose unclipped union bound falls below $2^{-220}$ and sets $c=r-1$ (giving $c=43$ for the flagship row $U=1, n=2^{40}, \alpha=2^{-42}$). Generate successive binomial-weight terms by multiplying by $(n-r+1)\alpha/r$. To certify a hundredths floor $m/100$ for $-\log_2 B$, test $B^{100}2^m\le1<B^{100}2^{m+1}$ by integer arithmetic.

| Change from $U=1,\ n=2^{40},\ \alpha=2^{-42}$ | Certified hundredths floor, per trial |
|---|---:|
| None | 130.04 |
| $U=2^{10},2^{20},2^{30},2^{40}$, same per-key budget | 126.72, 123.98, 121.27, 118.85 |
| $\alpha=(1+\varepsilon)2^{-42}$, $\varepsilon=1\%,10\%$ | 130.03, 129.83 |
| $n=2^{41},2^{42},2^{44}$ | 125.93, 120.91, 107.71 |

**Interpretation.** 130.04 is the integer-certified hundredths floor for the negative logarithm of the specified rational **upper bound**. It is not the exact coverage exponent, a bound valid for each realized transcript, or a whole-scheme security level. Averaging the load of a *randomly routed* forgery would answer a different question. Here the adversary can choose the heaviest address. The $U$-key calculation concerns occupancy only, not multi-user EUF-CMA.

## 5. Single-user adaptive classical random-oracle security

Replace keyed BLAKE3 by one random function
\[
\mathcal O:\{0,1\}^{256}\times\{0,1\}^*\longrightarrow\{0,1\}^{256}
\]
with short results truncated. Generate the keys and give the adversary $v$, at most $n=q_s\le2^{40}$ adaptive signing queries, and at most $h=q_h$ direct classical oracle queries. It wins by producing an accepting signature on a message not queried for signing. The `opt_rand` schedule may be adversarial, frozen, or repeating; the adversary cannot read secret signer memory.

The final verifier's public 128-bit evaluations number at most
\[
15(1+12)+15+5\cdot23+42+\sum_{\ell=0}^4 V_\ell
=367+\sum_{\ell=0}^4 V_\ell\le C_{128}=7297,
\]
where $V_\ell$ is its chain-step sum at layer $\ell$. Hashing a long forgery message does not increase this count.

**Theorem 2.** In this experiment,
\[
\operatorname{Adv}^{\rm EUF\text{-}CMA}
\le (h+1)B_{1,2^{-42}}
+\frac{3h+C_{128}+135}{2^{128}}
+\frac{6nh+4h+3n^2+6n+5}{2^{256}} .
\]
As usual the bound can be capped at one.

### Lemma 1. Typed experiment

Use six independent roles:

| Role | Interface |
|---|---|
| Secret tags | Internal random function on `01`–`03` |
| Raw salt | Raw message at a salt-key identity |
| Derivation | Public function $D_1(R)$ returning a message key |
| Raw message | One table indexed by the **actual pair** $(K_1,M)$ |
| Subset | Public function $T(J,K_J,\mu)$ |
| Public tree | Public function $F(t,a)$ on tweak $t$ and payload $a$ for `06`–`0A` |

**Construction.** At fresh inputs sample uniform outputs and at repeats return the same values. Split the secret pair output into its two independent halves. Index a salt identity by `opt_rand` for the fixed signing key. A repeated `(opt_rand, message)` repeats the entire signature; a novel pair has a fresh raw-salt input even when the identity is old. Do not hand the internal secret role to the adversary. Complete truncated public outputs with independent memoized upper halves when a full result is requested. These rules define the typed game; their agreement with a *single* keyed random oracle, including the two untagged raw roles, is proved in Lemma 5. ∎

### Lemma 2. Addressed merges

All six merge predicates together cost at most $(h+C_{128})/2^{128}$ in the typed game.

**Proof.** Construct the finite honest public graph in topological order. At tweak $t$ form the honest payload $a_t$ from secrets or predecessor labels. Assign an independent uniform 128-bit label $y_t$. Use the function
\[
F(t,a)=
\begin{cases}
y_t,&a=a_t,\\
F_{\rm bg}(t,a),&a\ne a_t,
\end{cases}
\]
with independent random background. The honest payload does not depend on the table at its own tweak. Every chain position, endpoint pair, Merkle node, forest leaf, and commitment node has the prescribed separate tweak. Computing the same honest node twice is one entry. Induction therefore gives precisely the random-function law.

For this lemma only, reveal the whole honest fixture. At a first evaluation on a different payload the background value remains uniform independently of the specified honest target. Repeats add no trials. Honest internal signing and self-verification read the honest fixture. Direct queries and final verification make at most $h+C_{128}$ trials, including trials before any signing use of their address. This accounts simultaneously for hypertree nodes, endpoint folds, chain steps, commitment nodes, forest nodes, and leaf hashes. No collision search among unrelated fixture labels is charged. ∎

### Lemma 3. Exact recovery below the disclosure boundary

The unopened-secret event costs at most $(h+15)/2^{128}$. The earlier-Winternitz-state event **without a merge** costs at most $(h+120)/2^{128}$.

**Proof for FORS.** Do not reveal the fixture. Sample each honest leaf secret $s$ and public label $y$ as independent uniform strings, and construct the ancestors from labels. In a comparison game answer **external** queries at an unopened leaf from background and silently flag an exact guess of $s$. On opening, release $s$ and install the entry mapping $s$ to $y$. Before the first flagged guess this changes no previous external answer. Honest internal signing and its self-check still use the honest fixture. The comparison transcript used to select a test has not used the addressed still-hidden secret to answer earlier tests. Even the other half of its secret pair is independent. There are at most $h$ direct tests and fifteen final supplied secrets. Union bound the silent flags in the comparison game; there is no conditioning on a leaf remaining unopened later.

**Proof for Winternitz.** Construct the fixture from lower roots upwards. When an address's canonical target is available, define its cut $p_{\rm cut}=63-v_c(x_{\rm can})$ separately for each chain. Sample independent uniform strict-prefix strings $z_0,\ldots,z_{p_{\rm cut}-1}$ and an independent cut anchor $z_{p_{\rm cut}}$. Build the suffix, endpoints, folds, and ancestors from the anchor upwards. In the real fixture each prefix position maps its designated $z_p$ to $z_{p+1}$. These assignments have the correct law because the steps have distinct position tweaks.

In the comparison interface answer **external** prefix-position queries from background, silently flagging a query on the designated $z_p$. Honest signing and self-verification read the honest fixture: signatures release canonical anchors and public authentication material, not strict prefixes. A higher canonical cut depends on lower roots, but the lower roots depend on anchors and suffixes, not on prefix strings omitted from the external interface. This construction thus works simultaneously across all layers, including addresses never used to sign. A direct query specifies one address, chain, **and position**. It tests one hidden string, not 63.

In a final verifier walk consider first contact with an honest strict prefix. Contact at the start is a candidate guess. Later first contact means that a preceding different state stepped to the honest next state, already a chain merge. Hence, until a merge or a correct start guess, there is no internal verifier contact causing divergence. Bound the direct flags and the $5\cdot24=120$ possible start guesses in the comparison game. This proves the second claim excluding merges. Both arguments are first-bad bounds with silent flags; neither asserts uniformity *conditioned on previous guesses being wrong*. ∎

### Lemma 4. Padded novel slots, coverage, and message targets

In addition to programming cost $(3nh+3\binom n2)/2^{256}$, coverage costs at most $(h+1)B_{1,2^{-42}}$ and message targets at most $(h+1)n/2^{256}$.

**Proof.** Before interaction sample a full hidden table of $n$ independent pairs of independent uniform 256-bit strings $(\widetilde\mu_i,\widetilde X_i)$. Read $\widetilde J_i$ from the digest and the fifteen indices $\widetilde x_{i,t}$ from the subset string. Form the envelopes
\[
\overline C_t(j)=\{\widetilde x_{i,t}:\widetilde J_i=j,\ 1\le i\le n\}.
\]
A replay consumes no slot and draws no salt. On a novel pair draw the fresh raw-salt output $R_i$. Abort on a repeat of a previous novel salt or if $R_i$ was previously queried directly to derivation. Otherwise derive the fresh message key $d_i=D_1(R_i)$ and program
\[
(d_i,M_i)\longmapsto\widetilde\mu_i,\qquad
T(\widetilde J_i,K_{\widetilde J_i},\widetilde\mu_i)
   :=\widetilde X_i .
\]
Abort conservatively if $d_i$ hits an earlier external message-role key or an earlier honest message key, or if the slot digest hits a previous external subset-query digest or previous used slot digest. Up to these conflicts both assignments are at fresh inputs with fresh uniform values. Lazy sampling gives respective numerators $\binom n2$, $nh$, $nh+\binom n2$, and $nh+\binom n2$ over $2^{256}$. Unused slots remain hidden. It is the **padded table**, not the sequence of returned signing records, that is independent across slots.

For bounding background trials **now fix the full table**. Actual openings are contained in its envelopes even under adaptive stopping. At first evaluation of an unprogrammed subset input at any adaptively chosen $j$, the background output has independent uniform subset bits. Its probability of hitting $\prod_t\overline C_t(j)$ is at most $p(\widetilde M)$ for the maximum padded load $\widetilde M$. On a conflict-free execution `subsetCover` requires an input never programmed by signing. Count its first background evaluation, whether by the adversary or by the verifier. There are at most $h+1$. Average over the padded table and apply §4 with $\alpha=2^{-42}$.

This includes a subset query made **before** the message query or even before the pertinent signing openings: the envelope already contains future slots. A covered background output is necessary in either query order. We may grant the subsequent digest match for free in this estimate; **no reverse-order birthday term is needed**.

Finally, a fresh $M^*$ makes $(K_1^*,M^*)$ a nonprogrammed message input even if $R^*$ repeats a signed salt. Each first background message evaluation hits a padded digest with probability at most $n/2^{256}$ with the table fixed. Count at most $h+1$. These arguments bound background trials, not probabilities postselected on successful programming. ∎

### Lemma 5. Coupling the roles to one oracle

The coupling cost is at most
\[
\frac{2nh+4h+\tfrac32 n^2+\tfrac{13}{2}n+5}{2^{256}} .
\]

**Proof.** Dispatch **one direct raw query once**. At a correctly keyed, correctly serialized public tagged input, dispatch to its public role; otherwise use a consistent raw background entry, with the shared raw $(\mathrm{key},\mathrm{message})$ table for message queries. Return memoized high halves for short public entries. Direct access under a hidden key is charged as bad, not implemented by granting a secret oracle. Distinct derivations returning the same raw message key intentionally use the same message table.

To see that the dispatch covers all cases, distinguish tagged roles (secret, derivation, subset, public tree) from raw roles (salt, message). Distinct tagged roles have disjoint serialized inputs, even at equal keys. Within a role repeats are memoized. For a raw role to alias another role the key as well as the input must coincide. Let $a$ be a salt key, $d$ an evaluated derived message key, and recall the keys $S,v,P$. For salt exclude $a\in\{S,v,P\}$ and equality across distinct salt identities; for message exclude $d\in\{S,v,P\}$; between raw roles exclude $a=d$. Repetition within a salt identity is intended. Within the message role identical actual inputs already agree. In particular, $v=P$ for an all-zero root requires **no abort**: their public tagged inputs are disjoint.

In the typed comparison $S$ is uniform independently of the fixture. Charge its equality to a public key and direct guesses at $S$ or any hidden salt key. Include guesses made before the relevant identity is first used. For a salt-key/message-key pair test at the creation of the **later** key; either creation order is covered. Include derived keys from honest signing, direct derivation queries, **and final verification**, at most $h+n+1$ in all. Fresh-key comparisons against earlier values, and direct guesses against hidden keys, give the first four rows of the ledger below. Until a charged event, the observed entries can all be filled from the same lazy keyed oracle. ∎

### Complete 256-bit ledger and conclusion

Let $b=\binom n2$. All entries are conservative numerators over $2^{256}$, not disjoint event probabilities.

| Charge | Numerator |
|---|---:|
| Secret seed equals $v$ or $P$ | $2$ |
| Direct query key guesses the seed or a hidden salt key | $(n+1)h$ |
| New salt identity's key equals seed, a public key, or an earlier distinct salt key | $3n+b$ |
| Evaluated derived message key equals seed, a public key, or a salt key | $(h+n+1)(n+3)$ |
| Novel salt output repeats an earlier novel salt output | $b$ |
| Novel salt output was a previous external derivation input | $nh$ |
| Fresh honest message key hits earlier external message-role key or honest message key | $nh+b$ |
| Fresh slot digest hits earlier external subset-query digest or used honest slot digest | $nh+b$ |
| First background message evaluations hit a slot digest, final evaluation included | $(h+1)n$ |

The first four rows sum to $2nh+4h+\tfrac32n^2+\tfrac{13}{2}n+5$. The next four sum to $3nh+\tfrac32n(n-1)$. With the ninth row the sum is exactly $6nh+4h+3n^2+6n+5$.

Apply Theorem 1. Lemmas 2 and 3 give $3h+C_{128}+15+120$ over $2^{128}$; Lemma 4 gives the coverage term. The ledger supplies the remaining terms of Theorem 2. ∎

The $3h$ coefficient is conservative; these are separately proved comparison bounds. Conversely, final-verifier evaluations cannot be dropped, even at $h=0$. At $n=2^{40},h=2^{128}$ the leading 256-bit cross term alone is $6\cdot2^{-88}$, **larger** than $2^{-128}$. At that query count the linear 128-bit contribution already makes the full probability bound trivial.

## 6. Concrete keyed BLAKE3: sufficient property games

An independently sampled preimage challenge does not model a forger who sees some chain anchors, chooses a message, proposes a salt, and may have arranged earlier signing queries to learn openings. We retain this information in the games. The consequence is a conditional decomposition, not a claim of ordinary independent-key one-wayness or a concrete numerical bound.

**Two hybrids.** First replace the secret tagged function `01`–`03` by a random function, preserving repeats, paired outputs, and truncation. Then replace raw salt hashing by a real-or-random **collection**. For each distinct salt identity the real branch uses concrete keyed hashing at its uniform derived key; accidentally equal actual keys implement the same concrete function. The ideal branch uses independent random functions across distinct identities and is consistent within each identity. Reusing `opt_rand` deliberately reuses the identity. The advantage is for this collection, not a one-key PRF advantage silently applied many times.

In the resulting hybrid generate the verifying key and answer adaptive signing queries. Keep derivation, message hashing, subset hashing, and all public tree computations concrete. The challenger retains the hidden canonical fixture, or recomputes its relevant parts on demand, and records signed digests and openings. The adversary sees the verifying key, public algorithms, and signing transcript, **not** the fixture.

**Five success tests.** A list entry consists of the public fields specified below; malformed entries cannot win. Scores use the fixture of the same experiment as the signing transcript. None of these games requires an accepting signature.

1. **Message target (`M-eTCR`).** Output $(R,M)$ with $M$ fresh for signing. The challenger derives $K_1$ from $R$, hashes $M$, and tests whether the digest equals a signed digest.
2. **Addressed merge list (`SM-TCR-list`).** Output at most $C_{128}=7297$ candidate pairs *(public tweak, payload)* for tags `06`–`0A`. Win if at least one is at a valid honest tweak, has a payload different from the honest one, and produces the honest short output. The list covers all six merge predicates. The adversary need not know which payload differs.
3. **Winternitz prefix list (`WOTS-PRE-list`).** Output at most 120 tuples $(\ell,i,c,p,z)$. Win if some tuple addresses a valid chain, $p$ is strictly below that chain's canonical cut, and $z$ equals the honest state there. The address need not have been used to sign.
4. **Unopened forest list (`FORS-PRE-list`).** Output at most 15 tuples $(J,g,s)$. Win if at some valid addressed leaf never opened by signing, $s$ equals the honest secret.
5. **Reachable subset coverage (`U-TSR`).** Output $(R,M,K)$ with $M$ fresh for signing. The challenger derives the actual $\mu=H_{K_1(R)}(M)$ and $J$ from $\mu$. Win if $\mu$ differs from every signed digest, $K=K_J^{\rm hon}$, and `H_SUBSET` at $(J,K,\mu)$ selects only opened leaves there. Thus the digest must be **reachable by the submitted fresh message and salt**. We need not assume hardness for arbitrary proposed digest strings.

The lists in tests 2–4 can be read from a public verification trace: record all public short calls, the supplied addressed chain starts, and the supplied addressed forest secrets, respectively. Any list satisfying the format and size bound may be submitted; only the challenger needs secret information to score it.

**Theorem 3 (property decomposition).** With advantages for the corresponding simulations,
\[
\begin{aligned}
\operatorname{Adv}^{\rm EUF\text{-}CMA}\le {}&
\operatorname{Adv}^{\rm PRF}_{S}
+\operatorname{Adv}^{\rm PRF}_{\rm salt\ collection}
+\operatorname{Adv}^{\rm M\text{-}eTCR}\\
&+\operatorname{Adv}^{\rm SM\text{-}TCR\text{-}list}
+\operatorname{Adv}^{\rm WOTS\text{-}PRE\text{-}list}
+\operatorname{Adv}^{\rm FORS\text{-}PRE\text{-}list}
+\operatorname{Adv}^{\rm U\text{-}TSR}_{\rm reachable}.
\end{aligned}
\]

**Proof.** The first distinguisher simulates key generation and signing by routing secret tagged calls through its challenge interface; its bit is final fresh-message forgery success. This bounds the first hybrid difference. The second distinguisher uses the real-or-random salt collection for raw-salt calls. No other operation needs the salt key value, and repeat consistency is exactly that of the relevant branch. This bounds the second difference.

Run the forger in the last hybrid. A message-target reducer reports the forged salt and message. The three list reducers publicly replay verification and output their respective candidate lists. By Theorem 1 a merge puts a winning pair in the first list, an earlier honest start puts a winning entry in the second, and an exact unopened secret puts a winning entry in the third. The reducers do **not** compare to the hidden fixture or select the winning entry. In the coverage case submit the actual forged salt, message, and transmitted subset key; reachability holds by verification itself. A union bound and the two hybrid differences give the inequality. ∎

There are seven advantage terms, or six families if the two PRF uses are grouped. The list coefficients are **one**. For games requiring the adversary to *name one* witness instead, uniform selection from a padded list can cost factors up to **7297, 120, and 15**, respectively. More time spent running the public verifier does not reveal which entry is the challenger's hidden state. These are scheme-specific, transcript-aware **sufficient** games; they are neither independently necessary assumptions nor numerical results for BLAKE3. Concrete resource accounting must include simulation, trace generation, and the challenger's scoring work.

### What fails, and what does not follow

| Surface or degradation | Consequence and residual boundary |
|---|---|
| Secret tagged PRF | Recovery of the seed permits universal signing. An arbitrary PRF distinguisher invalidates a hybrid estimate; it need not recover the seed or produce any forgery. |
| Raw-salt PRF or hedging | Predictable routing can defeat honest load control. A stuck RNG alone does not remove the secret from the specified hedge. Repeated identical pairs replay; novel pairs are not guaranteed distinct salts. A reported unhedged overload scenario with a work estimate of about $2^{54}$ in 4,000 queries is not an attack on the specified hedged signer. |
| Message derivation and raw `H_MSG` | A reachable signed-digest match defeats digest freshness. The game includes the adversarial salt and its derived key; no independent-challenge eTCR premise or protective unkeyed prehash is being assumed. |
| Public tags `06`–`0A` | A differing payload attaining an addressed honest output defeats a backward equality inference. A freely chosen collision between two nonhonest payloads does not. A local merge is not by itself a universal forgery. |
| `CHAIN_STEP` hidden prefix | An exact earlier state crosses the disclosure boundary for that addressed chain. One inversion need not sign an arbitrary new target; the other digits and chains still constrain it. |
| `FORS_LEAF` hidden secret | Exact recovery opens that leaf, not the other fourteen selections. A *different* secret giving the honest label is instead an addressed merge. |
| `H_SUBSET` and honest routing | Reachable coverage defeats the new-opening argument. Removing $R$ from the subset input removes a reroll at **fixed digest and key**; changing $R$ can change $\mu$. The concrete game includes the actual signing distribution. If conditional routing exceeds $\alpha$, the occupancy certificate for that $\alpha$ no longer applies. |
| Commitment binding | An honest opening forces the subset key because $K_J$ is one of the ordered children. Omitting it would remove that inference. Secrecy of $K_J$ at a previously visited address is neither present nor needed. |

The table describes which implication survives a failure, not an independent backup theorem. In particular, a proof that no longer applies is not evidence that an attack exists; nor is absence of a known attack evidence that the required advantage is small.

## 7. Static quantum subset search

**Proposition 4.** Generate the honest records classically under the routing premise of §4, independently of the **unprogrammed background** subset oracle. Fix their covered sets $C_t(u,j)$. Restrict scoring to fresh inputs, excluding honest programmed inputs. Give the adversary $Q$ superposition queries to the XOR oracle for the independent 180-bit background output, with no prior quantum side information correlated with it conditional on the transcript. Then
\[
\Pr[\mathrm{static\ subset\ win}]
\le \min\{1,(2Q+1)^2 B_{U,\alpha}\}.
\]

**Proof.** Condition on the classical transcript. Put $p_*=p(M_U)$ for **this transcript**, not $B_{U,\alpha}$. At a fresh input $x$ for key and address $(u,j)$, mark the outputs in $\prod_t C_t(u,j)$; their density $p_x$ is at most $p_*$. If $p_*=1$ the conditional bound is trivial.

Otherwise draw independently for each $x$ a bit $b_x$ with $\Pr[b_x=1]=p_x$. Draw $G(x)$ uniformly from the unmarked outputs independently of the bits. For $b_x=0$ set $H(x)=G(x)$; for $b_x=1$ draw $H(x)$ uniformly from the marked outputs. A zero-density set never needs a marked draw. Thus $H$ has exactly the random-function law, and $G$ is independent of the marked locations conditional on the transcript.

Purify the computation. Telescope the final-state difference one query at a time with the preceding queries in the baseline computation made to $G$. If $w_x$ is the squared query amplitude at $x$ just before such a call, the squared norm change for that call is at most $4\sum_x w_x b_x$: the two XOR unitaries agree elsewhere. Conditional on the transcript and $G$, the weights are independent of the bits, so the expectation of this bound is at most $4p_*$. Unitary invariance and Cauchy–Schwarz on the sum of $Q$ changes give
\[
\mathbb E\bigl\|\,|\psi_Q^H\rangle-|\psi_Q^G\rangle\,\bigr\|^2
\le 4Q^2p_* .
\]
Baseline output scored against the same hidden bits succeeds with probability at most $p_*$. Project both states onto successful outputs for those bits and apply the triangle inequality in root-mean-square norm. The square root of conditional success is at most $\sqrt{p_*}+2Q\sqrt{p_*}$. Square and **only now** average over transcripts, using $\mathbb E p_*\le B_{U,\alpha}$. ∎

Honest programmed inputs helped define coverage and cannot be scored as fresh. Nor may a transcript influenced by earlier quantum background queries be fixed by this proof. The result is **static subset search**, not adaptive QROM EUF-CMA, full quantum forgery security, or a NIST Category 1 determination. Multi-user adaptive EUF-CMA also remains open: occupancy does not account for cross-user raw keys, adaptive target-user selection, or public-seed collisions of order $\binom U2/2^{128}$.

## 8. Implementation and operational security

**What the signer processes.** On release, $R$, the opened $K_J$, the selected secrets and paths, and the Winternitz verification counts are public. This observation does **not** justify processing the signer's whole working set as public. At the chosen address the signer hashes **61,440 forest secrets; 61,425 do not appear in that signature**. Strict Winternitz prefixes, unopened subset keys, $S$, and the ephemeral salt key require protection.

The forest and four lower subtrees admit uniform construction work: compute every forest leaf and every lower-tree Winternitz public leaf, retaining the required openings and chain anchors. This avoids making the number of generated lower leaves depend on which leaves will be released. It is not a constant-time certificate for an implementation: secret-dependent loads, intermediate copies, and skipped chain work must be assessed separately. Use constant-time secret processing. Erase $K_{\rm salt}$ immediately after computing $R$; stack, register, and SIMD temporaries require explicit attention. A SIMD library need not zeroize them.

**RNG and lifetime.** Hedging is mandatory. Even with fixed `opt_rand`, the salt depends on a hidden key and the message; the adversary is not handed a public function for predicting honest routing. Identical message and randomness repeat exactly and make no new openings. Neither observation licenses exceeding the signing budget. Rotate well below $2^{40}$ signatures. The over-budget numbers in §4 quantify only the coverage term.

**Streaming integrity.** Verification hashes a raw message once, but signing needs three consistent reads. Pin, copy, or otherwise protect the signing input as appropriate. Successful verification authenticates the bytes read; it cannot protect an image modified afterwards in untrusted memory.

**Faults: validity is not canonicality.** Changing a passed root without matching lower material creates an inconsistency detected by mandatory verification after signing. The more serious case, identified for the SPHINCS framework by Castelnovi, Martinelli and Prest, is a *coherent* noncanonical subtree. Its lower material verifies to its noncanonical root. If the signer authenticates that root at the next Winternitz address, the signature can verify correctly. An honest use of the same address then authenticates a second target. This violates the honest signer's canonical-target invariant; it does not contradict Theorem 1.

The relevant surface is the forest commitment **and all four lower hypertree layers**, together 99.34% of model-mean cached signing compressions on 64 B ($(153{,}600+792{,}572)/952{,}441.2$). A noncanonical forest commitment changes the layer-0 target. Noncanonical subtree roots from layers 0, 1, 2, and 3 have scopes of $2^7,2^{14},2^{21},2^{28}$ bottom addresses respectively. The largest is $1/16{,}384$ of the bottom address space. Scope says what lies below an authenticated root, not that one fault enables forgery on every descendant.

Mandatory verification costs about 0.4% of signing work and catches nonverifying candidates. **Against active physical faults, additionally sign twice independently.** Sample `opt_rand` once; sign the same stable message twice with that same value; verify before release and compare **all** signature bytes with a glitch-hardened comparison. Release nothing on mismatch. Sharing `opt_rand` makes honest outputs comparable. Sharing a corrupted intermediate or an unverified mutable cache defeats the independence of the check. The cost is approximately twice normal signing; this is a defense under an independence condition, not a guarantee against correlated faults.

## 9. Efficiency, separately from security

### 9.1 Intrinsic size and work

The signature is 5,760 B (5.625 KiB). Key generation costs
\[
16{,}384(12+1512+23)+16{,}383=25{,}362{,}431
\]
compressions: twelve pair derivations, 24 complete 63-step chains, and 23 endpoint folds per leaf, then the internal Merkle nodes.

Let $c_M=c(\lvert M\rvert)$ and retain $V_\ell$ for the verifier's chain-step sum. Means below use uniform target inputs; they are not measured running times.

| Operation | Exact compressions | Min / model mean / max on 0 or 64 B | Model mean on 1 KiB / 4 KiB |
|---|---|---|---|
| Cached Sign, including verification | $949{,}617+3c_M+\sum_{\ell=0}^3V_\ell$ | 949,872 / 952,441.2 / 955,164 | 952,486.2 / 952,639.2 |
| Verify | $369+c_M+\sum_{\ell=0}^4V_\ell$ | 685 / 3,896.5 / 7,300 | 3,911.5 / 3,962.5 |

For the signing ledger, the forest including its commitment costs 153,600 compressions. Each complete lower subtree costs $128(12+1512+23)+127$. In the top tree the internal-node cache omits the sibling *leaf*, which must be computed. The top signing prefixes and the self-verifier's suffixes add to complete chains, canceling $V_4$. Uncached signing requires additional top-tree recomputation. Standalone verification uses no top cache.

### 9.2 Platform-independent comparisons

A BLAKE3 compression, SHA-256 compression, Keccak permutation, lattice operation, and VOLE proof operation are not equivalent units.

| Scheme | Basis; budget | Verifying key / signature | Intrinsic work or distinguishing cost |
|---|---|---|---|
| BLINCS | Keyed BLAKE3; $2^{40}$ | 32 / 5,760 B | KG 25.36M; cached Sign 952.4k with self-check; Verify 3,896.5 model mean on 64 B |
| SLH-DSA-B-128s | Experimental BLAKE3 substitution; $2^{64}$ | 32 / 7,856 B | KG 293k; Sign ~2.28M uncached, ~1.99M top-cached; Verify ~2,423 compressions |
| SLH-DSA-B-128f | Same family; $2^{64}$ | 32 / 17,088 B | KG 4.6k; Sign ~103k; Verify ~6,669 compressions |
| SLH-DSA-SHA2-128s | FIPS 205; $2^{64}$ | 32 / 7,856 B | KG ~382k; Sign ~3.8–4.6M; Verify ~2.5–3.5k compressions |
| SLH-DSA-SHAKE-128s | FIPS 205; $2^{64}$ | 32 / 7,856 B | KG ~255k; Sign ~2.5–3.1M, ~1.91M cached lower+FORS; Verify ~2.4k permutations |
| ML-DSA-44 | FIPS 204, module lattices; no forest occupancy cap | 1,312 / 2,420 B | NTTs and rejection sampling; different reduction and secret-polynomial leakage considerations |
| FAEST-EM-128s / 128s / 128f | AES or EM, VOLE-in-the-Head; no forest occupancy cap | 32 / 3,466, 4,066, 5,170 B | No Winternitz grafting surface; substantial verifier proof work |
| leanSPHINCS literature line | Keccak-256, compressed/hypercube Winternitz and forced-pruning techniques; $2^{32}$ | 32 B / ~3.2–4.5 KiB by variant | Subset assumptions and grinding/pruning; no local timing reported |

The closest primitive comparator, [SLH-DSA-B](https://www.conor.computer/blog/creating-a-blake3-variant-to-slh-dsa), uses unkeyed BLAKE3 with FIPS 205 `ADRS.type` separation. **Unkeyed is not unaddressed.** In its 128s variant an 80-byte binary hash costs two compressions, a 608-byte endpoint hash ten, and a 272-byte forest hash five. BLINCS uses more individually addressed calls and fits each public short result into one compression. Base-64 chains shrink signatures but account for much of BLINCS's roughly $1.6\times$ verification-compression premium over SLH-DSA-B-128s. Both support one-pass pure verification. The cited SLH variants hash a 48-byte prefix before the message and use a 16-byte salt; BLINCS hashes raw bytes under a derived key.

### 9.3 Reported same-host Apple M6 timings

Single-thread measurements, 64-byte message unless indicated. The BLINCS implementation is unaudited.

| Implementation | KeyGen | Sign | Verify |
|---|---:|---:|---:|
| BLINCS, SIMD Rust, top cached | 166.6 ms | 6.71 ms | 48.0 µs |
| BLINCS, portable scalar C verifier | — | — | 174.8 µs |
| SLH-DSA-B-128s, scalar Rust | 15.50 ms | 118.6 ms | 123.9 µs |
| SLH-DSA-B-128f, scalar Rust | 0.237 ms | 5.65 ms | 349.3 µs |
| SLH-DSA-SHA2-128s, OpenSSL 4.1.0 ARMv8-SHA2 | 7.11 ms | 54.91 ms | 57.98 µs |
| SLH-DSA-SHA2-128s, scalar Rust reference | 9.84 ms | 75.5 ms | 74.1 µs |
| SLH-DSA-SHAKE-128s, OpenSSL 4.1.0 | 37.92 ms | 285.0 ms | 291.5 µs |
| SLH-DSA-SHAKE-128s, scalar Rust reference | 71.0 ms | 539.1 ms | 523.6 µs |
| ML-DSA-44, OpenSSL 4.1.0 | 31.98 µs | 0.159 ms | 32.46 µs |
| FAEST-EM-128s, architecture-optimized 3.0.0 | 0.38 µs | 1.94 ms | 1,364 µs |
| FAEST-128s, same implementation family | 0.38 µs | 2.66 ms | 1,854 µs |
| FAEST-128f, same implementation family | 0.38 µs | 0.41 ms | 273.1 µs |

SIMD BLINCS reported P99 of 6.74 ms for signing and 52.8 µs for verification, with minimum verification time 41.2 µs. Single-thread key generation amortized to 6.57 ns per compression. Separately, 12-thread key generation took 34.9 ms.

The measured $17.7\times$ signing and $2.6\times$ verification ratios versus scalar SLH-DSA-B-128s do **not** isolate the hash design. They change SIMD batching, cache use for signing, design budget, and construction. The cache does not accelerate standalone verification. The scalar BLINCS vector required 4,087 compressions; proportional scaling to the uniform-target mean gives **about 167 µs, an estimate**, about $1.35\times$ slower than scalar SLH-DSA-B-128s. SIMD reverses the measured ordering. Neither ordering is a security argument.

**Embedded evidence.** A related **5,752-byte** verifier, not the specified 5,760-byte verifier, executed 2.37–2.95M retired Thumb-2 instructions in Cortex-M33 emulation for messages of 0–4,096 B. Reported stack use was 1,064–1,120 B for one chunk and 2,080 B for multiple chunks; code size was 10.5–11.2 KiB with no lookup tables. These are not silicon cycles or measurements of the final wire format.

### 9.4 Matched-budget sponge sketches, not implementations

At $q_s=2^{64}$ the sketches use a 66-bit address and widen the serialized index from `le64` to `le96`. The subset input then occupies 64 bytes and an ordered-node input 52 bytes. Count direct fixed-width `key32 || input`, **not KMAC**. Fixed public calls occupy at most 96 bytes before sponge padding and fit the 168-byte SHAKE128 rate or the 136-byte SHAKE256/Keccak-256 rate. FIPS 205 SHAKE-128s uses SHAKE256; this comparison matches budget and primitive family, not the exact primitive or API.

| Sketch | Heights bottom to top; forest | Signature | Cached lower+FORS permutations | Static per-trial floor |
|---|---|---:|---:|---:|
| SHAKE128, $q_s=2^{64}$, base 16 | $[9^6,12]$; $16\times2^{12}$ | 8,352 B | 1,939,450 | 130.93 |
| SHAKE128, $q_s=2^{64}$, base 64 | $[7^6,10,14]$; $16\times2^{12}$ | 7,504 B | 2,937,849 | 130.93 |
| SHAKE128, $q_s=2^{64}$, base 64 | $[9^6,12]$; $16\times2^{12}$ | 7,120 B | 4,919,290 | 130.93 |
| Keccak-256, $q_s=2^{32}$, 35 address bits, base 64 | $[7^3,14]$; $16\times2^{11}$ | 5,216 B | 676,349 | 130.58 |

An exponent inside a height list denotes repetition: $[9^6,12]$ has six height-9 layers followed by height 12. All sketches retain 32-byte salts. Relative to 7,856 B, the three $2^{64}$ signatures are 496 B larger, 352 B smaller, and 736 B smaller, respectively. The base-16 sketch is close to the cited ~1.91M cached lower+FORS permutations for SLH-DSA-SHAKE-128s; the $2^{32}$ sketch has model-mean verification of ~3,159 permutations. These counts are not timings, and the sketches are not alternative encodings of suite `0x55`.

## 10. Conclusion

The case for BLINCS rests on a checkable distinction: at an honest address the verifier either follows the honest computation or supplies evidence of a particular deviation. That distinction explains why a free collision is insufficient, why the subset key must be authenticated, why unused Winternitz addresses still need canonical cuts, and why a concrete reduction can report a short list but cannot name a secret witness it has never seen.

It also locates the limits of conservatism. One addressed compression narrows a hash assumption; it does not prove BLAKE3. A maximum-load certificate bounds an average per-trial opportunity; it does not certify every transcript. Verification before release checks validity; independent recomputation addresses faults that preserve validity. Within those limits BLINCS obtains a smaller signature and competitive batched performance by accepting a lower signing budget, expensive key generation, and more verifier chain work. Those are explicit tradeoffs, not hidden premises of the security claim.

## References

- O'Connor, Aumasson, Neves and Wilcox-O'Hearn. [*BLAKE3: One Function, Fast Everywhere*](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf). 2021 specification.
- Porechna, Benisek, Travers, Carpenter, Olovsson, Kuthoore and Newman. [*Free State Words, Claws and Lists: A Collision Attack on 39-Step SHA-256 in One MiB*](https://arxiv.org/abs/2611.38903). November 2026.
- Li, Liu and Wang. [*New Records in Collision Attacks on SHA-2*](https://doi.org/10.1007/978-3-031-58716-0_6). EUROCRYPT 2024.
- Song, Liao and Guo. [*Non-full Sbox Linearization: Applications to Collision Attacks on Round-Reduced Keccak*](https://doi.org/10.1007/978-3-319-63715-0_15). CRYPTO 2017.
- Eigen Labs / HashSmash. [*Reduced-Round Collision Cryptanalysis Frontier*](https://hashsma.sh).
- Deegan, Pruden, Aumasson and Wilcox-O'Hearn. [*SLH-DSA-B: Creating a BLAKE3 Variant of SLH-DSA*](https://www.conor.computer/blog/creating-a-blake3-variant-to-slh-dsa). 2025.
- Bernstein et al. [*SPHINCS: Practical Stateless Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-46800-5_15). EUROCRYPT 2015.
- Hülsing, Rijneveld and Song. [*Mitigating Multi-target Attacks in Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-49384-7_15). PKC 2016.
- Bernstein et al. [*The SPHINCS+ Signature Framework*](https://doi.org/10.1145/3319535.3363229). CCS 2019. Hülsing and Kudinov. [*Recovering the Tight Security Proof of SPHINCS+*](https://doi.org/10.1007/978-3-031-22972-5_1). ASIACRYPT 2022.
- Castelnovi, Martinelli and Prest. [*Grafting Trees: A Fault Attack Against the SPHINCS Framework*](https://doi.org/10.1007/978-3-319-79063-3_8). PQCrypto 2018.
- Bellare and Rogaway. [*The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs*](https://doi.org/10.1007/11761679_25). EUROCRYPT 2006.
- Bennett, Bernstein, Brassard and Vazirani. [*Strengths and Weaknesses of Quantum Computing*](https://doi.org/10.1137/S0097539796300933). SIAM Journal on Computing, 1997.
- NIST. [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), *Module-Lattice-Based Digital Signature Standard*; [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205), *Stateless Hash-Based Digital Signature Standard*. 2024.
- Baum et al. [*Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from VOLE-in-the-Head*](https://doi.org/10.1007/978-3-031-38554-4_19). CRYPTO 2023. See also the [FAEST v3 specification](https://faest.info/faest-spec-v3.0.pdf).
- Hülsing et al. [*SPHINCS+C*](https://doi.org/10.1109/SP46215.2023.10179381). IEEE S&P 2023. Khovratovich, Kudinov and Wagner. [*At the Top of the Hypercube*](https://doi.org/10.1007/978-3-032-01887-8_4). CRYPTO 2025. Abri and Katz. [*Shorter Hash-Based Signatures Using Forced Pruning*](https://doi.org/10.1007/978-3-032-35398-6_19). CRYPTO 2026.
