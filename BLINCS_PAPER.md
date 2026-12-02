# BLINCS: Stateless hash-based signatures with single-compression public targets

## Abstract

BLINCS is a stateless hash-based signature design for a budget of at most $2^{40}$ signatures per key. Its central design constraint is that every 128-bit public hash evaluation has one addressed honest target and fits in one keyed BLAKE3 compression. A verifier reads a 5,760-byte signature and hashes the raw message in one pass, starting at byte zero. The verifying key is 32 bytes.

We separate four security claims. First, a deterministic classification reduces fresh-message forgery to explicit events in the message hash, hypertree, forest, and subset selector. Second, in the single-user **adaptive classical random-oracle model**, we bound those events, including recovery of an earlier Winternitz state at an address never used for signing. The subset analysis grants the adversary its choice of the most heavily used leaf; its exact-rational **per-trial coverage bound** has negative-logarithm floor 130.04 at the design budget. Third, for concrete keyed BLAKE3, we identify the hash-property games that suffice in place of the random oracle. This is a conditional reduction, not a numerical security result for BLAKE3. Fourth, we prove a quantum search bound for a fixed classical signing transcript. It is not an adaptive quantum random-oracle unforgeability theorem.

The engineering tradeoff is explicit. BLINCS uses a lower signing budget than the $2^{64}$ budget of the SLH-DSA comparators and benefits from a top-tree cache. Its base-64 chains reduce signature size but increase verification work relative to base-16 chains. Verification after signing detects invalid signatures; it does not establish that a *valid* signature was computed without a fault.

## 1. Construction and specification

### 1.1 Parameters and notation

The parameter identifier is `BLINCS-BLAKE3-q40-7-7-7-7-14`, with protocol byte `0x55`. Write $H_K(I)$ for keyed BLAKE3 with a 32-byte key $K$ and input byte string $I$. A 16-byte result means the first 16 output bytes; a 32-byte result is not truncated. Concatenation is denoted by $\|$. Integers denoted by `le` are fixed-width little-endian integers. A tag written as `0A`, for example, denotes one hexadecimal byte, not two text characters.

| Parameter | Value |
|---|---:|
| Public tree and chain value width $n$ | 16 B |
| Signing budget $q_s$ | $\le 2^{40}$ |
| Bottom address width | 42 bits |
| FORS forest | 15 trees, each of height 12 |
| Hypertree heights, bottom to top | $7,7,7,7,14$ |
| Winternitz base and chain count | $w=64$, $L=24$ |
| Salt $R$ | 32 B |
| Secret seed `sk_seed` | 32 B, uniform |
| Public seed `pk_seed` | 16 B, independently uniform |
| Verifying key | `vk = pk_seed || root`, 32 B |
| Public compression key | `pk_key32 = pk_seed || 0^16`, 32 B |
| Optional top-tree cache | 16,383 internal nodes, 262,128 B |

In byte strings, $0^m$ below means $m$ zero **bytes**. “Keyed” describes the BLAKE3 invocation; it does not imply that the key is secret. In particular, both `vk` and `pk_key32` are public.

### 1.2 The twelve hash domains

Define the 12-byte header
\[
D(t,a,b,i)=\mathtt{55}\|t\|a\|b\|\operatorname{le64}(i).
\]
The first four fields are one byte each. In the table, $P=\mathtt{pk\_key32}$, $S=\mathtt{sk\_seed}$, and $L',R'$ are ordered 16-byte children. The two raw-message domains have no tag on the message stream: separation there is by derived key, a fact accounted for in the security proof.

| Key | Tag and function | Input | Input B | Output B |
|---|---|---|---:|---:|
| $S$ | `01 PRF_PAIR` | $D(\mathtt{01},\ell,\mathrm{role},i)\|\operatorname{le32}(\mathrm{pair})$ | 16 | 32 |
| $S$ | `02 PRF_KEY` | $D(\mathtt{02},0,0,J)\|0^4$ | 16 | 16 |
| $S$ | `03 KDF_SALT` | $\mathtt{55\,03}\|0^{30}\|\mathtt{vk}\|\mathtt{opt\_rand}$ | 96 | 32 |
| $K_{\rm salt}$ | `H_SALT` | raw $M$ | $\lvert M\rvert$ | 32 |
| `vk` | `04 KDF_MSG` | $\mathtt{55\,04}\|0^6\|R$ | 40 | 32 |
| `vk` | `05 H_SUBSET` | $\mathtt{55\,05}\|0^2\|\operatorname{le64}(J)\|K_J\|\mu$ | 60 | 32 |
| $K_1$ | `H_MSG` | raw $M$ | $\lvert M\rvert$ | 32 |
| $P$ | `06 FORS_LEAF` | $D(\mathtt{06},0,0,J)\|\operatorname{le32}(g)\|s$ | 32 | 16 |
| $P$ | `07 CHAIN_STEP` | $D(\mathtt{07},\ell,c,i)\|\operatorname{le32}(p)\|z$ | 32 | 16 |
| $P$ | `08 WOTS_OTK_NODE` | $D(\mathtt{08},\ell,h,i)\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |
| $P$ | `09 NODE` | $D(\mathtt{09},\ell,h,\mathrm{tree})\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |
| $P$ | `0A H_COMMIT_NODE` | $D(\mathtt{0A},0,h,J)\|\operatorname{le32}(u)\|L'\|R'$ | 48 | 16 |

`opt_rand` is 32 bytes. For tag `01`, bytes $[0,16)$ and $[16,32)$ are the even and odd secret values of a pair. For FORS use $(\ell,\mathrm{role},i,\mathrm{pair})=(\mathtt{FF},0,J,\lfloor g/2\rfloor)$; for Winternitz use $(\ell,1,i,\lfloor c/2\rfloor)$.

For a message of $m$ bytes the intrinsic BLAKE3 compression count is
\[
c(m)=
\begin{cases}
1,&m=0,\\
\lceil m/64\rceil+\lceil m/1024\rceil-1,&m>0.
\end{cases}
\]
In particular, all five public 128-bit domains use **one** compression: counter zero and flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH`, numerically 27. The 40-byte message-key derivation and 60-byte subset call also take one compression. Only `KDF_SALT` and the two raw-message calls can exceed one block; their outputs are 256 bits.

### 1.3 Addressing, chains, and trees

**Forest.** Set $J=\operatorname{le64}(\mu[0:8])\bmod 2^{42}$. Read the first 180 bits of the subset output as fifteen successive little-endian 12-bit fields $x_t$, one per tree. The global forest leaf number is $g=4096t+x_t$. Hash its secret with `FORS_LEAF`. At height $h=0,\ldots,11$, the parent uses `NODE` with layer `FF`, tree $J$, and index $\lfloor g/2^{h+1}\rfloor$. The bit of the leaf index at height $h$ determines whether the running value is the left or right child. The commitment tree is a complete binary tree on the ordered list
\[
(K_J,\mathrm{root}_0,\ldots,\mathrm{root}_{14}).
\]
Use `H_COMMIT_NODE` with parent index within its level. This takes 15 calls. In particular, $K_J$ is authenticated; it is not a free field that the forger can change while keeping the honest commitment opening.

**Hypertree.** At layer $\ell$, discard the address bits already consumed by lower layers to obtain the Winternitz key index $i$. Its low $h_\ell$ bits select the leaf; the remaining bits identify the tree. Use the global key index $i$ for the chain and Winternitz fold. Within the Merkle tree, use the tree identifier, child height, and parent index within the level for `NODE`. As in the forest, siblings are supplied from bottom to top and ordered by the path bit.

**Winternitz encoding.** Interpret the 16-byte target $y$ as a little-endian 128-bit integer $Y = \sum_{j=0}^{15} y[j]\,2^{8j}$. Extract 22 little-endian base-64 digits $v_c = \lfloor Y / 2^{6c}\rfloor \bmod 64$ for $c = 0,\ldots,21$ (so $v_{21} \in \{0,1,2,3\}$), compute the integer checksum
\[
s=\sum_{c=0}^{21}(63-v_c)\in[60,1386],
\]
and append its two little-endian base-64 digits $v_{22} = s \bmod 64$ and $v_{23} = \lfloor s/64\rfloor \in [0,21]$. Chain $c \in [0,24)$ has states $z_0,\ldots,z_{63}$, with $z_0$ from `PRF_PAIR` and $z_{p+1}$ from `CHAIN_STEP` at position $p$. The signature releases $z_{63-v_c}$; verification takes $v_c$ steps. Fold the 24 endpoints with `WOTS_OTK_NODE`, by adjacent ordered pairs:
\[
24\longrightarrow12\longrightarrow6\longrightarrow3\longrightarrow2\longrightarrow1.
\]
At child height 3 promote the singleton unchanged. There are 23 hash calls, not 24.

Two facts about this encoding are useful. First, increasing at least one message digit without decreasing another strictly decreases the checksum integer, so at least one checksum digit must decrease. Distinct valid encodings are therefore incomparable in componentwise order. Second, if $V=\sum_{c=0}^{23} v_c$, then
\[
V=1386-63\lfloor s/64\rfloor.
\]
For uniform input, 21 message digits are uniform six-bit digits and $v_{21}$ is uniform on $\{0,1,2,3\}$. The residue of $s$ modulo 64 is uniform because $v_0,\ldots,v_{20}$ are independent uniform six-bit digits. Substituting the corresponding means in $\mathbb E\lfloor s/64\rfloor=(\mathbb E s-\mathbb E(s\bmod64))/64$ gives
\[
\min V=63,\qquad \mathbb E V=90{,}279/128=705.3046875,\qquad \max V=1{,}386.
\]
No lookup table or large-integer division is needed.

### 1.4 Algorithms and wire format

**KeyGen.** Sample the two seeds independently. Compute all Winternitz public leaves of the top tree at layer 4, fold them with `NODE`, and publish `pk_seed || root`. The secret signer retains its seed and public parameters. It may cache the top tree’s internal nodes; these nodes are regenerable and must have integrity when used.

**Sign.**

1. Derive $K_{\rm salt}$ with `KDF_SALT`, compute $R=H_{K_{\rm salt}}(M)$, and erase $K_{\rm salt}$. Compute $K_1$ with `KDF_MSG` on $R$, then $\mu=H_{K_1}(M)$. Extract $J$, derive $K_J$ with `PRF_KEY`, and obtain the fifteen indices with `H_SUBSET`.
2. Build the forest at $J$. For each selected leaf, emit its secret and twelve siblings. Commit to $K_J$ and the fifteen forest roots.
3. Starting with the commitment root, sign the current target with the addressed Winternitz key, emit its authentication path, and use the resulting honest subtree root as the next target. Repeat through layer 4.
4. Serialize as below. **Verify the entire candidate signature before release**; release nothing on failure. Salt derivation, message hashing, and verification after signing must all read the same stable message.

**Verify.** Reject unless the signature length is exactly 5,760 bytes. Read $R,K_J$ from the first 48 bytes. Derive $K_1$ and stream raw $M$ from byte zero into `H_MSG`. Derive $J$ and the fifteen subset indices. Reconstruct the forest roots and the commitment. At each hypertree layer decode the current target, advance the supplied chain states to the endpoints, fold the endpoints, and follow the authentication path. Accept exactly when the final root equals the root in the verifying key. The address $J$ is never transmitted. No message copy, rewind, or unkeyed prehash is required by verification.

| Half-open byte interval | Contents |
|---|---|
| $[0,32)$ | $R$ |
| $[32,48)$ | $K_J$ |
| $[48,3168)$ | 15 forest records: 16-byte secret, then twelve 16-byte siblings |
| $[3168,5152)$ | Layers 0–3, each a 384-byte Winternitz signature immediately followed by a 112-byte path |
| $[5152,5760)$ | Layer 4: 384-byte Winternitz signature followed by a 224-byte path |

There are no padding bits. The length is 5,760 B, or 5.625 KiB.

### 1.5 Exact work

Write $v_\ell$ for the **sum** of the verifier’s chain steps at layer $\ell$, and $c(M)=c(|M|)$. Key generation costs
\[
16{,}384(12+1{,}512+23)+16{,}383=25{,}362{,}431
\]
compressions. The three summands per leaf are secret-pair derivations, chain steps, and endpoint folds.

| Operation | Exact compressions | Min / model mean / max on 0 or 64 B | Model mean on 1 KiB / 4 KiB |
|---|---|---|---|
| Cached Sign, including verification after signing | $949{,}617+3c(M)+\sum_{\ell=0}^3v_\ell$ | 949,872 / 952,441.2 / 955,164 | 952,486.2 / 952,639.2 |
| Verify | $369+c(M)+\sum_{\ell=0}^4v_\ell$ | 685 / 3,896.5 / 7,300 | 3,911.5 / 3,962.5 |

The means use uniform target inputs; they are not timing measurements. In cached signing the top chain prefixes and their verification suffixes sum to complete chains, canceling $v_4$. An internal-node cache does not contain the sibling *leaf* needed at the bottom of the top authentication path. Uncached signing adds top-tree recomputation.

The security-relevant verifier count is smaller than its total work:
\[
C_{128}=15(1+12)+15+5\cdot23+42+\sum_{\ell=0}^4v_\ell
       =367+\sum_{\ell=0}^4v_\ell\le7{,}297.
\]
It counts only public 128-bit targets and is independent of the length of the proposed forgery message.

## 2. Deterministic classification

Fix the seeds and all function values. There is then an honest, finite directed acyclic graph of forest, Winternitz, commitment, and Merkle evaluations, whether or not a signer ever computes the whole graph. A **tweak** specifies the domain and address of a call, not its secret, state, or child payload. A **merge** means a verifier evaluation at the honest tweak on a *different payload* that returns the honest output. Equal bit strings at *different* tweaks are not merges.

Every Winternitz address has a **canonical target**: at layer zero it is the honest forest commitment for that address; higher up it is the honest child subtree root. In particular, “canonical” does not mean “previously signed.”

**Theorem 1 (fresh-message classification).** Suppose verification accepts on $M^*$, distinct from every signed message. At least one of the following holds:

1. **Message target:** $\mu^*=\mu_i$ for some signing record $i$.
2. **Hypertree event:** a merge at a hypertree `NODE`, a `WOTS_OTK_NODE`, or a `CHAIN_STEP`; or an **earlier honest state**. In the latter case there is a forged target $x_S\ne x_{\rm can}$ and a chain $c$ such that
   \[
   p_S=63-v_c(x_S)<63-v_c(x_{\rm can}),
   \qquad \mathrm{sig}[c]=z^{\rm hon}_{p_S}.
   \]
3. **Commitment merge:** a merge at `H_COMMIT_NODE`.
4. **Forest merge:** a merge at a forest `NODE` or `FORS_LEAF`.
5. **Unopened secret:** a supplied forest secret equals the honest secret at its selected address, and that leaf was never opened by signing.
6. **Subset coverage:** every selected forest leaf was opened by signing at $J^*$, $K_{J^*}^*=K_{J^*}^{\rm hon}$, and $\mu^*$ differs from every signed digest.

**Proof.** The elementary backward step is this: if an evaluated node has the honest output at its tweak, then either its whole ordered payload is honest or the evaluation witnesses a merge. Apply the step starting at the accepted top root. In the absence of a hypertree-node merge it forces the running child on the path, down to the Winternitz public leaf, to equal its honest counterpart. Applying the same argument to the endpoint fold forces every endpoint to be honest in the absence of a fold merge. Promotion of a singleton is equality, so requires no hash argument.

Compare the target used at this address by verification with the canonical target. If they differ, checksum incomparability gives a chain with $v_c(x_S)>v_c(x_{\rm can})$, hence $p_S<63-v_c(x_{\rm can})$. The verified walk ends at the honest endpoint. Walking backward on this chain, either a differing state steps into the honest next state, which is a chain merge, or the supplied **start state itself** equals $z^{\rm hon}_{p_S}$. This proves event 2 in the differing-target case. The reasoning used no signing record at this address.

Otherwise the verified target equals the canonical target. It is the root to which we apply the same descent at the layer below. Iteration forces equality at the forest commitment unless event 2 has occurred. Descent through the commitment either witnesses event 3 or gives the honest $K_{J^*}$ and every honest forest root in its prescribed position. Descent through the fifteen forest paths and their leaf hashes either witnesses event 4 or forces each supplied secret to equal the honest secret at the selected address.

If a forced secret has not been opened, event 5 holds. If all have been opened, separate the case of an old $\mu^*$ (event 1). In the remaining case the digest is fresh and the authenticated $K_{J^*}$ is honest, giving event 6. In particular the subset input in event 6 cannot be a signed subset input. ∎

**Mechanization boundary.** The reported Lean 4.36.0 development uses core `Init`, with 58 theorems, no `sorry`, and the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Its scope includes abstract classification, honest completeness, checksum incomparability, fixed-width header injectivity, address separation, and non-vacuity checks. Address injectivity here means distinct **nodes** at a given domain and level have distinct addresses. The map $x\mapsto\lfloor(4096t+x)/2^{h+1}\rfloor$ is intentionally *not* injective on descendant leaves: descendants of one parent must address the same parent. The mechanization uses abstract digests and subset outputs. It does not verify the byte parser, BLAKE3, the probabilistic game hops, the occupancy certificates, or the quantum argument.

## 3. Unrouted coverage without ITSR

Consider $U$ independent keys and at most $q_s$ novel signing draws per key. Assume that, conditional on the preceding history, the probability of routing a novel draw to any fixed address is at most $\alpha$. Marginal uniformity alone does not suffice. Exact replays open nothing new. Let $M_U$ be the largest novel load at **any** address of **any** key. If the load at the chosen address is $r$, each of its fifteen trees contains at most $\min(r,4096)$ opened indices. A fresh uniform subset output selects independently across trees, so the chance of full coverage is at most
\[
p(r)=\left(\frac{\min(r,4096)}{4096}\right)^{15}.
\]

For a particular key, address, and choice of $r$ signing slots, iterated conditional expectation bounds the probability of hits in all chosen slots by $\alpha^r$. A union bound yields
\[
\Pr[M_U\ge r]\le\min\left(1,U2^{42}\binom{q_s}{r}\alpha^r\right).
\]
No independence between loads at different addresses is used. Write $p(M_U)$ as a sum of increments $p(r)-p(r-1)$ times the indicators of $M_U\ge r$. For any cutoff $r_{\rm cut}\le4096$, bound the remaining indicators by that of $M_U\ge r_{\rm cut}+1$. Taking expectations gives
\[
\begin{aligned}
\mathbb E p(M_U)\le B_{U,\alpha}:={}&
\sum_{r=1}^{r_{\rm cut}}(p(r)-p(r-1))
 \min\left(1,U2^{42}\binom{q_s}{r}\alpha^r\right)\\
&+(1-p(r_{\rm cut}))U2^{42}
 \binom{q_s}{r_{\rm cut}+1}\alpha^{r_{\rm cut}+1}.
\end{aligned}
\]
This is an **unrouted** bound: after seeing all openings the forger may choose the heaviest address. There is no forger-side random-routing premise and no interleaved target subset resilience (ITSR) assumption in the counting argument.

All arithmetic can be rational. For example, one may take the full cutoff 4096, generate $\binom{q_s}{r}\alpha^r$ from the preceding term by multiplying by $(q_s-r+1)\alpha/r$ until the binomial coefficient vanishes, and accumulate the clipped sum. To certify a hundredth-bit floor $m/100$, test $B^{100}2^m\le1<B^{100}2^{m+1}$ by integer arithmetic rather than rounding a floating-point logarithm.

| Change from $U=1,\ q_s=2^{40},\ \alpha=2^{-42}$ | Floor of $-\log_2 B_{U,\alpha}$, per trial |
|---|---:|
| None | 130.04 |
| $U=2^{10},2^{20},2^{30},2^{40}$, same budget per key | 126.72, 123.98, 121.27, 118.85 |
| $\alpha=(1+\varepsilon)2^{-42}$, $\varepsilon=1\%,10\%$ | 130.03, 129.83 |
| $q_s=2^{41},2^{42},2^{44}$ | 125.93, 120.91, 107.71 |

These are coverage numbers, not whole-scheme security levels. In particular, replacing the maximum load by the load at a randomly routed address would answer a different question.

## 4. Single-user adaptive classical random-oracle security

The experiment samples the two seeds, runs KeyGen, and gives the verifying key to a classical adversary. It has at most $q_s\le2^{40}$ adaptive signing queries and $q_h$ direct queries to a single random function
\[
\mathcal O:\{0,1\}^{256}\times\{0,1\}^*\longrightarrow\{0,1\}^{256}.
\]
Short results use truncation. The adversary wins by producing an accepting signature on a message not queried for signing. The `opt_rand` schedule may be adversarial, frozen, or repeating. It does not have access to secret signer memory.

**Theorem 2.** With $C_{128}$ a ceiling on the final verifier’s public 128-bit evaluations, for which $7{,}297$ always suffices,
\[
\begin{aligned}
\operatorname{Adv}^{\rm EUF\text{-}CMA}\le {}&
(q_h+1)B_{1,2^{-42}}+
\frac{3q_h+C_{128}+135}{2^{128}}\\
&+\frac{6q_sq_h+4q_h+3q_s^2+6q_s+5}{2^{256}}.
\end{aligned}
\]
As always a probability bound may be capped at one. We prove the result in five steps.

### Lemma 1. Typed-oracle game

Separate the logical roles as follows:

| Role | Ideal interface |
|---|---|
| $S$ | Secret tagged function on inputs `01`–`03` |
| $A$ | Raw salt hash on a salt-key identity and $M$ |
| $D$ | Public message-key derivation on $R$ |
| $M$ | Raw message hash on $(K_1,M)$, with one common table for equal keys |
| $T$ | Public subset hash on $(J,K_J,\mu)$ |
| $P$ | Public hash on $(\mathrm{tag},\mathrm{tweak},\mathrm{payload})$ for `06`–`0A` |

Use independent random-function tables for the roles, with independent uniform values at new inputs and replay at old inputs. The secret interface is internal, not an oracle handed to the adversary. A salt-key identity can be indexed by its `opt_rand` value; Lemma 5 pays for any unintended equality of its raw key with another role or a distinct salt identity. Public queries have the same query budget as in the single-oracle experiment. Unused upper halves of public truncated results can be completed with independent memoized bits for a caller requesting the full output.

**Proof.** Within each tagged role, fixed-width fields distinguish its logical inputs. Pair generation uses disjoint halves of a uniform 256-bit result, giving two independent uniform starts. Raw calls retain their entire message as input. For a repeated pair `(opt_rand, M)`, every step of honest signing repeats exactly; replaying the signature changes neither the distribution nor the set of openings. For a novel pair the salt-role input at that identity is fresh. These rules specify the typed experiment. They do **not** presume that all derived 256-bit keys in the single oracle are distinct; the explicit cost of that distinction is deferred to Lemma 5. ∎

### Lemma 2. Eager honest fixture and all six merge predicates

In the typed game the probability of any differing-input merge is at most
\[
(q_h+C_{128})/2^{128}.
\]

**Proof.** Construct the entire finite honest public graph in topological order. At each tweak $t$, form its one honest payload $a_t$ from the appropriate secrets or previously constructed values. Sample an independent uniform 128-bit $y_t$. Answer the public function by
\[
P(t,x)=
\begin{cases}
y_t,&x=a_t,\\
P_{\rm bg}(t,x),&x\ne a_t,
\end{cases}
\]
where $P_{\rm bg}$ is independent. One honest payload per tweak is essential: layer, key index, chain and position separate chain steps; the tag separates endpoint folds; tree, height and parent index separate tree nodes; `FF` separates forest nodes from hypertree nodes. Two computations of the *same* honest node are one evaluation. Induction in topological order now gives exactly the random-function distribution.

For this lemma alone one can reveal the whole honest fixture. At a first differing-input evaluation the background result is still uniform independently of its specified target $y_t$. Repeating an evaluation creates no new opportunity. Honest signing uses only the fixture; at most $q_h+C_{128}$ adversarial and final-verifier evaluations can test a background value. Union bounding proves the claim simultaneously for hypertree-node, endpoint-fold, chain-step, commitment-node, forest-node, and forest-leaf merges. There is no birthday term for arbitrary equal outputs in the fixture. ∎

### Lemma 3. Adaptive hidden-state disclosure

The unopened-secret event costs at most $(q_h+15)/2^{128}$. The earlier-honest-state event in the absence of merges costs at most $(q_h+120)/2^{128}$.

**Proof: forest.** Presample the secret and honest public label at each forest leaf as an independent pair $(s,y)$ of uniform 128-bit strings. Build the honest parents from labels, not secrets. In a comparison game, while the leaf is unopened answer external queries at its tweak from a background table. Silently flag a guess of $s$. On opening, release $s$ and install the entry mapping $s$ to $y$. This changes no previously observed answer before the first flagged guess. At the time of a test the addressed unopened secret is independent of the comparison transcript: its label and all public ancestors were constructed without using it, and any sibling secret from the same pair is an independent half. The argument does not condition on the leaf *remaining* unopened in the future. There are at most $q_h$ external tests and fifteen final candidate secrets. A union bound in the comparison game proves the first claim.

**Proof: Winternitz.** At every address and chain define the canonical cut
\[
p_{\rm cut}=63-v_c(x_{\rm can}).
\]
Construct the graph from the forest commitments upward. When the canonical target becomes available, sample independent uniform strict-prefix states $z_0,\ldots,z_{p_{\rm cut}-1}$ and an independent uniform cut anchor $z_{p_{\rm cut}}$. Construct the released suffix, endpoints, folds, and parents from the anchor upward. In the real fixture the designated step at each prefix position maps $z_p$ to $z_{p+1}$. This is the correct distribution because different positions use distinct tweaks. In the cut game answer external prefix-position calls entirely from the background table, silently flagging a query that specifies $z_p$ itself.

This construction works **simultaneously across layers**. A higher cut depends on lower roots, but those roots depend only on anchors and suffixes, not on the strict-prefix strings discarded from the comparison interface. Signing releases only canonical anchors and public authentication material. The construction includes addresses never queried for signing. Thus a direct query at a strict-prefix tweak tests at most one independent hidden value: its position $p$ is part of the query. It does not test all 63 positions.

For final verification consider a chain walk up to its first contact with an honest strict prefix. If contact is at its start, this is one candidate guess. If contact is later, the preceding differing state stepped to the honest next state: the real walk already witnessed a chain merge. Consequently, until a merge or a correct start guess, an internal verifier step cannot cause the comparison to diverge by contacting a hidden prefix. There are at most $5\cdot24=120$ starts. The comparison games agree until a direct hit or such a verifier contact. Bounding guesses in the cut game and excluding merges gives the second claim. In particular there is no multiplicative $w=64$ loss. ∎

### Lemma 4. Padded table, adaptive coverage, and message targets

In addition to a programming cost
\[
\frac{3q_sq_h+\tfrac32q_s(q_s-1)}{2^{256}},
\]
the subset-coverage event costs at most $(q_h+1)B_{1,2^{-42}}$, and the message-target event costs at most $(q_h+1)q_s/2^{256}$.

**Proof.** Before interaction draw a full independent table
\[
\mathcal T=((\widetilde\mu_i,\widetilde X_i))_{i=1}^{q_s}
\]
of pairs of uniform 256-bit strings. Compute $\widetilde J_i$ from $\widetilde\mu_i$, and indices $\widetilde x_{i,t}$ from $\widetilde X_i$. Define upper-envelope sets
\[
\overline C_t(j)=\{\widetilde x_{i,t}:\widetilde J_i=j,\ 1\le i\le q_s\}.
\]
The experiment need not use every slot. Exact replays take no slot and no fresh salt draw. On a novel pair, draw the fresh salt-role output $R_i$; **abort on a collision with an earlier fresh salt**. Otherwise derive $K_{1,i}=D(R_i)$ and assign
\[
M(K_{1,i},M_i):=\widetilde\mu_i,\qquad
T(\widetilde J_i,K_{\widetilde J_i},\widetilde\mu_i):=\widetilde X_i.
\]
Here $M(\cdot,\cdot)$ denotes the message-role oracle. Until an abort or conflict, these are assignments of fresh uniform values at fresh inputs. All actual opened sets are subsets of their envelopes, even if the adversary stops signing based on earlier openings.

The following conservative tests suffice; the entries are numerators over $2^{256}$:

| Possible conflict | Numerator |
|---|---:|
| Repeated fresh salt output | $\binom{q_s}{2}$ |
| Salt $R_i$ already queried to $D$ by the adversary | $q_sq_h$ |
| Fresh message key equals an earlier adversarial message-role key or honest message key | $q_sq_h+\binom{q_s}{2}$ |
| Fresh slot digest equals an earlier adversarial subset-query digest or honest slot digest already used | $q_sq_h+\binom{q_s}{2}$ |

For each test, lazy sampling at the next fresh draw and a union bound over possible earlier entries suffice. Unused slots are not revealed. The sum gives the stated programming cost.

For the coverage estimate, **now fix the full table**, including unused slots. Implement all unprogrammed subset calls with an independent memoized background function. At its first evaluation, at any adaptively chosen input with address $j$, the relevant 180 output bits are independent uniform bits. The chance of landing in $\prod_t\overline C_t(j)$ is at most $p(\widetilde M)$, where $\widetilde M$ is the largest slot load. This argument also covers a query made *before* the chosen leaf is opened. On a conflict-free execution event 6 requires a fresh, nonprogrammed subset input; if its output was seen previously, count its **first** evaluation. There are at most $q_h+1$ trials including final verification. Taking expectation over $\mathcal T$ and applying §3 yields the claim. This bounding argument uses background trials, not a claim that conditioning on successful programming leaves arbitrary outputs unbiased.

Finally, $M^*$ fresh implies that $(K_1^*,M^*)$ was not programmed by signing. With the table fixed, each first background message-role evaluation hits the set of slot digests with probability at most $q_s/2^{256}$. Count at most $q_h+1$ evaluations, including the verifier. This bounds event 1 independently of whether the forged $K_J$ is honest. ∎

### Lemma 5. Coupling to one keyed random oracle

The coupling cost is at most
\[
\frac{2q_sq_h+4q_h+\tfrac32q_s^2+\tfrac{13}{2}q_s+5}{2^{256}}.
\]

**Proof.** In a raw query both the 32-byte key and the entire input must coincide to cause an alias. The following matrix lists **all** pairs of roles from Lemma 1. “Tags” means serialized inputs are disjoint even at identical keys. An equality in an off-diagonal cell is the key equality conservatively excluded for a raw/tagged or raw/raw pair. Let $s$ denote the secret seed, $a$ a salt key, $d$ an evaluated message key, $v$ the verifying key and $k$ the public compression key.

| Role | $S$: secret tags | $A$: raw salt | $D$: derivation | $M$: raw message | $T$: subset | $P$: public tree |
|---|---|---|---|---|---|---|
| $S$ | Same secret table | $s=a$ | Tags | $s=d$ | Tags | Tags |
| $A$ | $a=s$ | Replay same identity; check distinct identities | $a=v$ | $a=d$ | $a=v$ | $a=k$ |
| $D$ | Tags | $v=a$ | Memoize by $R$ | $v=d$ | Tags | Tags |
| $M$ | $d=s$ | $d=a$ | $d=v$ | Same raw key and message: same entry | $d=v$ | $d=k$ |
| $T$ | Tags | $v=a$ | Tags | $v=d$ | Memoize full input | Tags |
| $P$ | Tags | $k=a$ | Tags | $k=d$ | Tags | Memoize tweak and payload |

To simulate direct queries, recognize correctly keyed public tagged inputs; use consistent raw background entries elsewhere, with the message-role table serving raw message queries. Supply memoized upper halves where the protocol truncates. Direct access under a hidden key is charged separately. Until a charged event, all observed entries can thus be filled from the same lazy single-oracle table. In particular, $v=k$ when the root is all zero does **not** require an abort. The public tag sets would remain disjoint.

Here is the accounting, again in numerators over $2^{256}$:

1. **Secret key public.** Charge $s\in\{v,k\}$, at cost 2. In the typed construction $s$ itself is uniform independently of the public fixture.
2. **Direct hidden-key queries.** There is one secret seed and at most $q_s$ salt keys for distinct `opt_rand` identities. Charge $(q_s+1)q_h$. This includes a direct key guess made before a salt identity is used.
3. **Salt-key aliases.** Charge each new identity against $\{s,v,k\}$ and earlier distinct salt identities: $3q_s+\binom{q_s}{2}$. Reusing `opt_rand` uses the same identity intentionally.
4. **Message-key aliases.** Include every distinct $R$ evaluated by honest signing, direct derivation queries, **and final verification**. There are at most $q_h+q_s+1$. Compare each derived key against $\{s,v,k\}$ and every salt identity, at total cost $(q_h+q_s+1)(q_s+3)$. For a salt-key/message-key pair test equality when the later key is created: either creation order is covered. Distinct adversarial derivations that happen to return the same message key need no general abort; identical raw message-key inputs already share their table.

These bounds follow by testing fresh uniform keys against earlier values, or direct guesses against hidden keys in the typed comparison. They do not assume honest and adversarial addresses were selected nonadaptively. Summing gives
\[
2+(q_s+1)q_h+3q_s+\binom{q_s}{2}+(q_h+q_s+1)(q_s+3)
=2q_sq_h+4q_h+\tfrac32q_s^2+\tfrac{13}{2}q_s+5.
\]
∎

**Completion of Theorem 2.** Apply Theorem 1. Lemmas 2 and 3 contribute $3q_h+C_{128}+15+120$ over $2^{128}$. Lemma 4 contributes the coverage term. The remaining numerator over $2^{256}$ is exactly
\[
\begin{aligned}
&2q_sq_h+4q_h+\tfrac32q_s^2+\tfrac{13}{2}q_s+5\\
&\quad+3q_sq_h+\tfrac32q_s(q_s-1)+(q_h+1)q_s\\
&=6q_sq_h+4q_h+3q_s^2+6q_s+5.
\end{aligned}
\]
This proves the bound. At $q_s=2^{40},q_h=2^{128}$ the *leading cross term alone* is $6\cdot2^{-88}$. It is small compared with the linear $q_h/2^{128}$ contribution at that query count, **not** smaller than $2^{-128}$.

## 5. What must be true of concrete BLAKE3?

### 5.1 Choice of primitive and interpretation of round margins

The rationale for BLAKE3 starts with cryptanalytic margin, not a timing ratio. For SHA-256, Li, Liu and Wang (EUROCRYPT 2024) gave the first 38-step collision attack and a 39-step differential characteristic, and Porechna et al. ([arXiv:2611.38903](https://arxiv.org/abs/2611.38903), November 2026) showed a two-block collision attack on **39 of 64 steps** costing about $2^{98.7}$ compression-equivalents in 1 MiB of memory (resting on stated heuristic premises and not run at full scale), leaving **25 of 64 steps untouched** (39%). For SHA3-256 the cited classical frontier is 5 of 24 rounds (Song, Liao and Guo, CRYPTO 2017), leaving **19 of 24 rounds untouched** (79%; the cited 6-round results are quantum, not classical). For BLAKE3 the [HashSmash frontier](https://hashsma.sh) lists **exploratory targets** of 1–2 of 7 rounds, leaving **5 of 7 rounds untouched** (71%) relative to the higher target. The [BLAKE3 specification](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf) (O’Connor, Aumasson, Neves and Wilcox-O’Hearn, 2021) provides the primitive and keying convention.

These observations have three limitations. An exploratory target is not a peer-reviewed collision result. A SHA-256 step, a BLAKE3 round of eight quarter-rounds, and a Keccak round on a 1,600-bit state are not common units of security or research effort. And the relevant public BLINCS problem is not free full-hash collision finding. Reduced-round compression-function distinguishers and preimage studies in the BLAKE2/BLAKE3 family are reported around 3–4 rounds; neither these observations nor the full-hash frontiers give a concrete advantage bound for the addressed seven-round games below. The frontier comparison is an orientation across heterogeneous designs rather than an exhaustive primary-source survey of every reduced-round compression-function distinguisher.

Native `KEYED_HASH` mode is the second reason for the choice. It avoids placing a prefixed key in the message block, allowing both ordered 16-byte children and their full address to fit in one compression. Independent calls can be batched with SIMD, while a scalar verifier needs no lookup tables. The use of many separately addressed calls, notably the 23-call endpoint fold, is a cost as well as a simplification of the hash assumption.

### 5.2 Theorem 3: standard-model property decomposition

A distinction matters here: a reduction to a **transcript-aware** hash property is not a reduction to ordinary single-target preimage resistance with an independently sampled challenge. Targets in BLINCS have dependencies, and some honest states are disclosed. We specify the property experiments by their common environment and success tests so that the decomposition does not silently omit this auxiliary information.

Use two PRF hybrids. In the first replace the secret tagged function on `01`–`03` by a random function, preserving repeats, paired outputs, and truncation. In the second replace raw salt hashing by an independent random function per distinct salt-key identity, preserving replay. The salt PRF advantage is for the **collection** of hidden keys actually used; it is not a single-key advantage substituted without a multi-key loss. Leave derivation, message hashing, subset hashing, and all tree computations concrete.

For the remaining games generate the verifying key and answer adaptive signing queries in this last hybrid. Retain the canonical honest values and the record of openings for scoring. The adversary has the public algorithms and the same signing information as a forger; it is **not** given the hidden fixture. Define five search success tests:

- **M-eTCR:** output $R^*,M^*$ with fresh $M^*$ whose derived digest equals a signed digest. The key is derived from the proposed $R^*$, not fixed by the challenger independently of the proposal.
- **SM-TCR:** output a public tweak and differing payload mapping to its honest output. One game spans all six merge predicates at the five public tags.
- **Winternitz SM-PRE:** name a chain, a position strictly before its canonical cut, and the exact honest state there. Canonical cuts are defined for unused as well as used addresses.
- **FORS SM-PRE:** name an unopened forest address and its exact honest leaf secret.
- **U-TSR:** exhibit a fresh subset input with honest $K_J$, fresh digest and corresponding address, whose fifteen indices are all covered at that address. The signing transcript and its routing distribution are part of this experiment.

**Theorem 3.** Grouping the two secret-key PRF uses as one property family, these six property families suffice. With advantages evaluated for the corresponding simulations and witness extractors,
\[
\begin{aligned}
\operatorname{Adv}^{\rm EUF\text{-}CMA}\le {}&
\operatorname{Adv}^{\rm PRF}_{\rm sk}
+\operatorname{Adv}^{\rm PRF}_{K_{\rm salt}}
+\operatorname{Adv}^{\rm M\text{-}eTCR}_{H_{\rm msg}}\\
&+\operatorname{Adv}^{\rm SM\text{-}TCR}_{F_{\rm B3}}
+\operatorname{Adv}^{\rm SM\text{-}PRE}_{\rm WOTS,F_{\rm B3}}
+\operatorname{Adv}^{\rm SM\text{-}PRE}_{\rm FORS,F_{\rm B3}}
+\operatorname{Adv}^{\rm U\text{-}TSR}_{H_{\rm sub},F_{\rm B3}} .
\end{aligned}
\]

**Proof.** A distinguisher for the first hybrid implements KeyGen, Sign and final verification, routing the secret tagged calls through its challenge interface. Its acceptance bit is fresh-message forgery success, so the change in success is bounded by its PRF advantage. After this replacement, distinct salt identities have independent uniform derived key values; the second distinguisher uses its real-or-random salt interfaces for their raw-message calls. No other signer operation needs the salt key value. This bounds the second change by the salt PRF advantage.

In the last hybrid apply Theorem 1, which is deterministic and makes no random-oracle assumption. For a message target, output the forged salt and message. For a merge, follow the accepted verification against the canonical computation and output the differing payload and tweak. For an earlier state, output the indicated chain position and supplied start. For an unopened secret, output the selected address and supplied secret. In the remaining case output the authenticated fresh subset input. Equivalently, a property challenger retaining the fixture can score the witnesses on the supplied verification trace. Each success test can be checked from the finite fixture and signing record without assuming the others hard. The union bound and the two hybrid differences give the formula. ∎

This statement counts **seven advantage terms**, not six terms: there are two PRF uses. The reduction identifies sufficient, falsifiable, scheme-specific targets. It neither proves logical minimality among all possible assumptions nor gives the search terms numerical bounds for BLAKE3. Resource estimates for concrete reductions must include the cost of simulating signing and identifying canonical witnesses, not just the running time of the forger.

### 5.3 BLAKE3 property and failure-mode table

| Surface | Property or distribution needed | What failure means; what is not implied |
|---|---|---|
| Secret `01`–`03`, including 96-byte `KDF_SALT` | PRF under the secret seed, on its tagged inputs | Seed recovery permits universal signing. An arbitrary PRF distinguisher is not necessarily seed recovery. |
| Raw `H_SALT` | Hidden-key PRF with repeat consistency across salt identities | Predictable salting under a frozen RNG can defeat honest load control. The reported unhedged overload scenario is about $2^{54}$ work in 4,000 queries; it is not a result against the specified hedged signer. |
| `KDF_MSG` and raw `H_MSG` | 256-bit M-eTCR for a fresh message and an adversarial proposed salt | A signed digest match defeats digest freshness. No public unkeyed prehash is interposed. |
| Tags `06`–`0A` | Addressed honest-target second-preimage resistance, SM-TCR, of single-compression $F_{\rm B3}$ | A differing payload with the honest output invalidates the backward equality argument. A collision between two freely chosen nonhonest inputs does not. |
| `07 CHAIN_STEP` | Exact hidden-state recovery resistance below a canonical cut | Exposing an earlier state defeats that chain’s disclosure boundary. Inverting one step does not by itself sign an arbitrary new target. |
| `06 FORS_LEAF` | Exact hidden-secret recovery resistance with adaptive openings | Recovery opens that leaf; the other trees and the hypertree still matter. A different secret with the same leaf hash is instead an SM-TCR witness. |
| `05 H_SUBSET` | U-TSR on 60 bytes, with honest $K_J$ and fresh digest | Covered outputs defeat the new-opening argument. Omitting $R$ removes an independent knob **at fixed $\mu$**; changing $R$ can still change $\mu$. |
| Honest routing on the low 42 digest bits | Conditional cap $\alpha$ when invoking the occupancy estimate | Marginal uniformity is insufficient. A concrete U-TSR assertion must account for the actual signing distribution; the ROM coverage estimate is not automatically a BLAKE3 estimate. |
| `0A H_COMMIT_NODE` | The same addressed SM-TCR property; include $K_J$ as a child | Without binding $K_J$, equality of the commitment opening would not force the honest subset key. The key is secret on unopened addresses, public on opened ones. |

No term requires **free 128-bit collision resistance**, **multiblock chaining for a 128-bit public call**, or **counter grinding or pruning**. The classical ROM proof does not postulate ITSR. The concrete decomposition still has a subset-resilience term: removing an ITSR assumption from a counting proof does not prove that a fixed public BLAKE3 subset function behaves randomly.

## 6. Static quantum search

**Proposition 4.** Generate all $Uq_s$ honest records classically and independently of the *unprogrammed background* subset oracle. Fix the resulting covered sets $C_t(u,j)$. Restrict the search domain to fresh inputs, excluding every honest programmed input, or reject such inputs when scoring the output. Give the adversary $Q$ superposition queries to the XOR oracle for the independent 180-bit background output. Then
\[
\Pr[\mathrm{static\ subset\ win}]
\le \min\{1,(2Q+1)^2B_{U,\alpha}\}.
\]

**Proof.** Condition on the honest transcript and let $p_*=p(M_U)$. For an input $x$ at key and address $(u,j)$, mark the outputs in $\prod_t C_t(u,j)$, of density $p_x\le p_*$. If $p_*=1$, use the trivial conditional bound one.

Otherwise construct two coupled functions. Independently for each $x$, draw $b_x$ with probability $p_x$ of one. Draw $G(x)$ uniformly from the **unmarked** outputs, independently of the bits. Set $H(x)=G(x)$ when $b_x=0$, and when $b_x=1$ draw $H(x)$ uniformly from the marked outputs. A zero-density marked set never needs a draw. Thus $H$ is exactly a random function, and $G$ is independent of the locations where the two functions can differ.

Purify the computation and telescope the difference of the final states by changing one oracle call at a time, with the preceding queries in the baseline computation made to $G$. If the squared query amplitude at $x$ before such a call is $w_x$, the squared norm change at that call is at most $4\sum_x w_x b_x$: both XOR unitaries agree off the marked locations. The baseline weights are independent of the bits, so the expectation is at most $4p_*$. Unitary invariance and Cauchy–Schwarz on the sum of $Q$ changes give
\[
\mathbb E\bigl\|\,|\psi_Q^H\rangle-|\psi_Q^G\rangle\,\bigr\|^2
\le4Q^2p_*.
\]
The baseline output, scored using the hidden bits, has success probability at most $p_*$. Project both final states onto successful outputs for the same bits and apply the triangle inequality in root-mean-square norm. The square root of the conditional success probability is at most $\sqrt{p_*}+2Q\sqrt{p_*}$. Squaring, averaging over the transcript, and using $\mathbb E p(M_U)\le B_{U,\alpha}$ proves the claim. ∎

Honest programmed inputs cannot be treated as fresh background entries: their outputs helped define coverage. Nor may one fix the honest transcript by this argument if previous quantum queries influenced it. **Adaptive QROM EUF-CMA remains open.** So does a complete multi-user adaptive EUF-CMA reduction: the multi-user occupancy bound alone does not handle cross-user raw keys, adaptive target-user selection, or public-seed collisions of order $\binom U2/2^{128}$.

## 7. Operational security

**Hedging and budget.** Hedging is mandatory. The salt depends on the secret seed, verifying key, `opt_rand`, and message. Repeating both `opt_rand` and the message reproduces the signature and makes no new openings. A stuck RNG therefore does not supply a public, predictable message-routing function. This protection is not a license to ignore key lifetime: rotate well below $2^{40}$ signatures. The over-budget entries in §3 quantify only coverage degradation.

**Streaming and message integrity.** A verifier can start hashing at byte zero without first buffering the message. The signer cannot assume a nonrepeatable input stream: all three reads must see identical bytes. Successful verification authenticates the bytes that were read; it cannot protect a subsequently modified image in untrusted RAM.

**Faults and tree grafting.** A fault that changes only a passed root, without matching lower material, produces an inconsistency that verification after signing detects. The more serious case, identified for the SPHINCS framework by Castelnovi, Martinelli and Prest (PQCrypto 2018), is a *coherent* noncanonical subtree. If its lower material verifies to its noncanonical root and the signer authenticates that root at the next Winternitz address, the released signature can verify correctly. A fault-free use of the same address then authenticates a second target. This violates the canonical-target invariant of Theorem 1’s **honest signing** model; it does not contradict the theorem.

The exposed construction surface includes the forest commitment and **all four lower hypertree layers**, together about 98% of signing work. A noncanonical forest commitment affects the layer-0 signing target. For faulty lower hypertree layers 0, 1, 2, and 3, the respective subtree scopes are $2^7,2^{14},2^{21},2^{28}$ bottom addresses. The largest is $1/16{,}384$ of the bottom space. Scope describes what is authenticated above the fault, not a guarantee that one fault enables forgery on every descendant.

Mandatory verification after signing costs about 0.4% of signing work and catches nonverifying results. Against active physical faults, the specified additional defense is **independent double signing**: sample `opt_rand` once, sign the same stable message twice with that same value, and release only after a glitch-hardened comparison of all signature bytes. The computations must not share vulnerable mutable state or an unverified cache. The cost is approximately twice that of signing. The independence condition matters: comparing two executions that consume the same corrupted intermediate is not an independent check.

**Side channels.** On release, $R$, the opened $K_J$, the selected forest secrets and paths, the Winternitz verification counts, and the authentication paths are public. That does not describe the signer’s working set. It hashes **61,440 forest secrets** at the selected address; 61,425 are not released in that signature. Strict Winternitz prefixes, unopened $K_J$ values, the seed, and the ephemeral salt key require protection. Use constant-time secret processing and erase $K_{\rm salt}$ immediately after computing $R$. Production wrappers must address stack, register, and SIMD temporaries; the SIMD library does not promise to zeroize them.

## 8. Comparisons

### Table A. Platform-independent properties

Operation counts below are **not times**. BLAKE3 compressions, SHA-256 compressions, Keccak permutations, lattice arithmetic, and VOLE verification are not interchangeable units.

| Scheme | Basis and budget | Verifying key / signature | Intrinsic work or distinguishing cost |
|---|---|---|---|
| BLINCS | Keyed BLAKE3; $q_s\le2^{40}$ | 32 / 5,760 B | KG 25.36M; cached Sign 952.4k including self-verification; Verify 3,896.5 model-mean compressions on 64 B. Optional 256 KiB cache; no lookup tables. |
| SLH-DSA-B-128s | Experimental BLAKE3 substitution in SLH-DSA; $2^{64}$ | 32 / 7,856 B | KG 293k; Sign ~2.28M uncached, ~1.99M top-cached; Verify ~2,423 compressions. |
| SLH-DSA-B-128f | Same family; $2^{64}$ | 32 / 17,088 B | KG 4.6k; Sign ~103k; Verify ~6,669 compressions. |
| SLH-DSA-SHA2-128s | FIPS 205; $2^{64}$ | 32 / 7,856 B | KG ~382k; Sign ~3.8–4.6M; Verify ~2.5–3.5k compressions. |
| SLH-DSA-SHAKE-128s | FIPS 205; $2^{64}$ | 32 / 7,856 B | KG ~255k; Sign ~2.5–3.1M, ~1.91M cached lower+FORS; Verify ~2.4k permutations. |
| ML-DSA-44 | FIPS 204; module lattices and SHAKE; no forest occupancy cap | 1,312 / 2,420 B | NTT and rejection sampling; different reduction and secret-polynomial leakage considerations. |
| FAEST-EM-128s / 128s / 128f | AES or EM, VOLE-in-the-Head and Fiat–Shamir; no forest occupancy cap | 32 / 3,466, 4,066, 5,170 B | No Winternitz grafting surface; substantial verifier proof work. |
| leanSPHINCS literature line | Keccak-256, compressed/hypercube Winternitz and forced-pruning techniques; $2^{32}$ | 32 B / ~3.2–4.5 KiB depending on variant | Uses subset assumptions and grinding/pruning; no local timing reported. |

The closest primitive comparison is [SLH-DSA-B](https://www.conor.computer/blog/creating-a-blake3-variant-to-slh-dsa) (Deegan, Pruden, Aumasson and Wilcox-O’Hearn, 2025). It uses unkeyed BLAKE3 with FIPS 205 `ADRS.type` separation inside the tree; **unkeyed does not mean unaddressed**. In 128s, an 80-byte binary hash costs two compressions, a 608-byte endpoint compression ten, and a 272-byte forest compression five. BLINCS instead makes more individually addressed fixed-width calls, each fitting one compression. Its base-64 chains account for much of its roughly $1.6\times$ verification-compression premium over SLH-DSA-B-128s. Both designs support one-pass pure verification; the cited SLH variants hash a 48-byte prefix before the message and use a 16-byte salt, whereas BLINCS hashes the raw message under a derived key.

### Table B. Same-host Apple M6 timings

Single-thread, 64-byte message unless indicated. The BLINCS implementation is unaudited. Times are measurements of the indicated implementations, not consequences of the security reduction.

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

For SIMD BLINCS the reported P99 values are 6.74 ms for signing and 52.8 µs for verification; minimum verification time was 41.2 µs. Single-thread key generation amortized to 6.57 ns per compression; **separately**, 12-thread key generation took 34.9 ms.

The observed $17.7\times$ signing and $2.6\times$ verification ratios against scalar SLH-DSA-B-128s are **not** controlled estimates of the gain from changing hash domains. The comparison changes four things: fused SIMD versus scalar hashing, cached versus uncached signing, a $2^{40}$ versus $2^{64}$ design budget, and the single-compression construction. The cache does not accelerate standalone verification. The scalar BLINCS verification vector took 4,087 compressions; proportional scaling to the model mean of about 3,897 gives **~167 µs, an estimate**, about $1.35\times$ slower than scalar SLH-DSA-B-128s. SIMD batching reverses that ordering in the reported implementations.

**Embedded evidence.** A related 5,752-byte verifier, *not the specified 5,760-byte verifier*, executed 2.37–2.95M retired Thumb-2 instructions in Cortex-M33 emulation on messages of 0–4,096 B. Reported stack use was 1,064–1,120 B for a single chunk and 2,080 B for multiple chunks; code size was 10.5–11.2 KiB, with no lookup tables. These are neither measured silicon cycles nor measurements of the final wire format.

### Table C. Matched-budget parameter sketches, not implementations

At $q_s=2^{64}$ the sketches use $b=66$ and widen the address index from 8-byte `le64` to **12-byte `le96`**. Thus the subset input becomes 64 bytes and ordered-node inputs 52 bytes. The sponge counting convention is direct fixed-width `key32 || input`, **not KMAC**. Fixed public calls are at most 96 bytes before sponge padding and fit within either the 168-byte SHAKE128 rate or the 136-byte SHAKE256/Keccak-256 rate. FIPS 205 SHAKE-128s uses SHAKE256: the comparison matches budget and primitive *family*, not exact primitive or API.

| Sketch | Heights (bottom to top); forest | Signature | Cached lower+FORS permutations | Static per-trial floor |
|---|---|---:|---:|---:|
| SHAKE128, $q_s=2^{64}$, W16 | $[9^6,12]$; $16\times2^{12}$ | 8,352 B | 1,939,450 | 130.93 |
| SHAKE128, $q_s=2^{64}$, W64 | $[7^6,10,14]$; $16\times2^{12}$ | 7,504 B | 2,937,849 | 130.93 |
| SHAKE128, $q_s=2^{64}$, W64 | $[9^6,12]$; $16\times2^{12}$ | 7,120 B | 4,919,290 | 130.93 |
| Keccak-256, $q_s=2^{32}$, $b=35$, W64 | $[7^3,14]$; $16\times2^{11}$ | 5,216 B | 676,349 | 130.58 |

Here $[9^6,12]$ denotes six layers of height 9 followed by a top layer of height 12 ($6\cdot 9 + 12 = 66$), $[7^6,10,14]$ denotes six layers of height 7 followed by layers of height 10 and 14 ($6\cdot 7 + 10 + 14 = 66$), and $[7^3,14]$ denotes three layers of height 7 followed by height 14 ($3\cdot 7 + 14 = 35$). All sketches retain a 32-byte salt. Compared with the 7,856-byte SLH-DSA-128s signature, the three $2^{64}$ sketches are respectively 496 B larger, 352 B smaller, and 736 B smaller. The W16 sketch is close to the cited ~1.91M cached lower+FORS permutation count for SLH-DSA-SHAKE-128s. The $2^{32}$ sketch has model-mean verification of ~3,159 permutations. None of these counts is a measured running time.

## 9. Conclusion

BLINCS’s strongest result is the alignment between the construction and its classical proof: verification either follows one addressed honest computation or exhibits a specific merge, hidden-state disclosure, digest match, or covered subset. That alignment explains both why free collision resistance is unnecessary and why authenticating $K_J$, fixing a canonical cut even at unused addresses, and counting the final verifier’s calls matter.

The limits are equally specific. The coverage certificate is per trial. The concrete BLAKE3 reduction is conditional. The quantum result is static. Verification after signing does not enforce canonical computation under coherent faults. For deployment evaluation, those distinctions matter more than either a reduced-round percentage or a single favorable host timing.

### Selected references

- O’Connor, Aumasson, Neves and Wilcox-O’Hearn. *BLAKE3: One Function, Fast Everywhere*. 2021 specification.
- Porechna, Benisek, Travers, Carpenter, Olovsson, Kuthoore and Newman. [*Free State Words, Claws and Lists: A Collision Attack on 39-Step SHA-256 in One MiB*](https://arxiv.org/abs/2611.38903). arXiv:2611.38903, November 2026.
- Li, Liu and Wang. [*New Records in Collision Attacks on SHA-2*](https://doi.org/10.1007/978-3-031-58716-0_6). EUROCRYPT 2024.
- Song, Liao and Guo. [*Non-full Sbox Linearization: Applications to Collision Attacks on Round-Reduced Keccak*](https://doi.org/10.1007/978-3-319-63715-0_15). CRYPTO 2017.
- Eigen Labs / HashSmash. [*Reduced-Round Collision Cryptanalysis Frontier*](https://hashsma.sh). 2026.
- Deegan, Pruden, Aumasson and Wilcox-O’Hearn. [*SLH-DSA-B: Creating a BLAKE3 Variant of SLH-DSA (PQC Suite B)*](https://www.conor.computer/blog/creating-a-blake3-variant-to-slh-dsa). November 2025.
- Bernstein et al. [*SPHINCS: Practical Stateless Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-46800-5_15). EUROCRYPT 2015.
- Hülsing, Rijneveld and Song. [*Mitigating Multi-target Attacks in Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-49384-7_15). PKC 2016.
- Bernstein et al. [*The SPHINCS+ Signature Framework*](https://doi.org/10.1145/3319535.3363229). CCS 2019. Hülsing and Kudinov. [*Recovering the Tight Security Proof of SPHINCS+*](https://doi.org/10.1007/978-3-031-22972-5_1). ASIACRYPT 2022.
- Castelnovi, Martinelli and Prest. [*Grafting Trees: A Fault Attack Against the SPHINCS Framework*](https://doi.org/10.1007/978-3-319-79063-3_8). PQCrypto 2018.
- Bellare and Rogaway. [*The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs*](https://doi.org/10.1007/11761679_25). EUROCRYPT 2006.
- NIST. [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), *Module-Lattice-Based Digital Signature Standard*; [FIPS 205](https://doi.org/10.6028/NIST.FIPS.205), *Stateless Hash-Based Digital Signature Standard*. 2024.
- Baum et al. [*Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from VOLE-in-the-Head*](https://doi.org/10.1007/978-3-031-38554-4_19). CRYPTO 2023. See also the [FAEST v3 specification](https://faest.info/faest-spec-v3.0.pdf).
- Hülsing et al. [*SPHINCS+C*](https://doi.org/10.1109/SP46215.2023.10179381). IEEE S&P 2023. Khovratovich, Kudinov and Wagner. [*At the Top of the Hypercube*](https://doi.org/10.1007/978-3-032-01887-8_4). CRYPTO 2025. Abri and Katz. [*Shorter Hash-Based Signatures Using Forced Pruning*](https://doi.org/10.1007/978-3-032-35398-6_19). CRYPTO 2026.
