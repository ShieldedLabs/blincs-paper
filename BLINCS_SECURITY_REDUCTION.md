# Security Analysis of BLINCS

## Abstract

We present a complete security reduction for BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`), a stateless hash-based signature scheme built from keyed BLAKE3 for keys limited to at most $q_s \le 2^{40}$ signatures. Following the tweakable-hash-function framework of SPHINCS+, we separate the structural security reduction of the signature scheme from the analysis of the underlying keyed hash calls. Every public 128-bit tree, commitment, leaf, and Winternitz chain evaluation in BLINCS reduces to a single call to BLAKE3's 64-byte compression function $f_{\mathrm{B3}}$ acting as a typed tweakable hash function $\mathrm{Th}$ on 128-bit inputs ($F$) and 256-bit inputs ($H$), eliminating multi-block 128-bit tree hashes altogether. In addition, omitting the message randomizer $R$ from the FORS subset hash and committing to a per-address subset key $K_J$ replaces interleaved target subset resilience (ITSR) with an unrouted target subset resilience notion (`u-tsr`).

We first prove a concrete standard-model EU-CMA reduction for BLINCS (Theorem 1) in terms of the pseudorandomness of a joint 256-bit-output `PRF` and the salt-hash collection `PRF_salt`, chosen-key `m-etcr` of `H_msg`, chosen-setup `u-tsr` of `(H_msg, H_sub)`, and the tweakable-hash properties `sm-tcr`, `sm-ud`, `sm-ow`, and `sm-ow-open` of `Th` and `F`. Crucially, because signing never reveals any Winternitz cut predecessor $z_{p_{\mathrm{cut}}-1}$ (nor $z_{62}$ on unused keys), the hypertree and FORS preimage cases contribute one `sm-ow` and one `sm-ow-open` term, respectively, eliminating both the decisional second-preimage assumption (`sm-dspr`) and its unproven multi-target quantum conjecture. We then give one-sided generic upper bounds, an exact-rational maximum-load occupancy bound ($-\log_2 B_{1,2^{-42}} \ge 130.04$ per fresh granted-address subset trial), a direct adaptive proof in the **ideal 64-byte BLAKE3 compression function model** (Theorem 2, tying the nine single-block domains and `KDF_SALT` directly to $f_{\mathrm{B3}}$ and treating the raw hashes as a classical parameterized tree mode with the key in its template), and a static quantum subset-search bound (Proposition 3). Theorem 5 gives a separate adaptive multi-user bound with quantum access to a single shared ideal compression function and classical access to signing.

---

## 1. Functional Abstraction of BLINCS

To keep the security reduction independent of low-level serialization details, we describe BLINCS in terms of five abstract cryptographic components, mirroring the presentation of SPHINCS+ (Bernstein et al., CCS 2019).

### 1.1 Parameters and Key Structure

BLINCS is parameterized by an output length $n = 128$ bits (16 bytes) for public tree and chain nodes, a key and message-digest length $\kappa = 256$ bits (32 bytes), a hypertree of total height $h = 42$ partitioned into $d = 5$ layers of bottom-to-top heights
\[
(h_0, h_1, h_2, h_3, h_4) = (7, 7, 7, 7, 14),
\]
a FORS few-time signature forest consisting of $k = 15$ binary Merkle trees of height $a = 12$ ($t = 2^{12} = 4{,}096$ leaves per tree), and a classic Winternitz one-time signature over base $w = 64$ with $\mathrm{len}_1 = 22$ message chains and $\mathrm{len}_2 = 2$ checksum chains ($\mathrm{len} = 24$ chains of length $w - 1 = 63$). The usage budget is $q_s \le 2^{40}$ signatures per key pair.

A key pair consists of:
- a secret seed $\mathrm{SK.seed} \in \{0,1\}^\kappa$,
- an independent public seed $\mathrm{PK.seed} \in \{0,1\}^n$, and
- the root $\mathrm{PK.root} \in \{0,1\}^n$ of the top (layer-4) hypertree.

The verifying key is $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root}) \in \{0,1\}^\kappa$, and the public parameter for tweakable hashing is sampled from $\mathcal{P} = \{s \parallel 0^n : s \in \{0,1\}^n\} \subset \{0,1\}^\kappa$ as $P = (\mathrm{PK.seed} \parallel 0^n)$.

### 1.2 Abstract Cryptographic Components

BLINCS uses five primitives:

1. **Typed tweakable hash function $\mathrm{Th}$:** Let $\mathcal{T} = \mathcal{T}_F \sqcup \mathcal{T}_H$ be a partitioned tweak space with input-length map $\alpha : \mathcal{T} \to \{n, 2n\}$ assigning $\alpha(T) = n$ for $T \in \mathcal{T}_F$ and $\alpha(T) = 2n$ for $T \in \mathcal{T}_H$. The function $\mathrm{Th}$ maps each legal triple $(P, T, M)$ with $P \in \mathcal{P}$, $T \in \mathcal{T}$, and $|M| = \alpha(T)$ to an $n$-bit digest $\mathrm{Th}_{P,T}(M) \in \{0,1\}^n$. We write $F_{P,T} : \{0,1\}^n \to \{0,1\}^n$ for the restriction to $T \in \mathcal{T}_F$ (`FORS_LEAF`, `CHAIN_STEP`) and $H_{P,T} : \{0,1\}^{2n} \to \{0,1\}^n$ for the restriction to $T \in \mathcal{T}_H$ (`WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`). In contrast to SPHINCS+, BLINCS never invokes a multi-block tweakable hash $\mathrm{Th}_\ell$ on concatenated Winternitz endpoints or FORS roots; instead, it folds 24 Winternitz endpoints via a 23-call binary tree of calls to $H$ (promoting the third node at height 3 unchanged), and folds the 16-element vector $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{14})$ via a 15-call complete binary tree of calls to $H$. Distinct virtual nodes and chain steps map injectively to distinct tweaks in $\mathcal{T}$ (both across tags and within each tag, including FORS and hypertree uses of `NODE`).
2. **Joint secret-key PRF:** A single tagged pseudorandom function $\mathrm{PRF} : \{0,1\}^\kappa \times \mathcal{T}_{\mathrm{prf}} \to \{0,1\}^\kappa$ keyed by $\mathrm{SK.seed}$ returning full $\kappa$-bit (256-bit) outputs. `PRF_PAIR` splits each 256-bit output into two independent 128-bit halves for even/odd FORS leaf secrets and WOTS chain starts; `PRF_KEY` truncates the 256-bit output to its first 128 bits to form the per-address subset key $K_J \in \{0,1\}^n$; and `KDF_SALT` uses the full 256-bit output as the per-randomness salt key $K_{\mathrm{salt}} \in \{0,1\}^\kappa$.
3. **Salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$:** A collection of keyed hash functions indexed by optional randomness $\mathrm{opt\_rand} \in \{0,1\}^\kappa$: for a key pair $(S, v)$, `KDF_SALT` derives $K_{\mathrm{salt}} = \mathrm{PRF}(S, \mathrm{addr}_{\mathrm{salt}}(v, \mathrm{opt\_rand}))$, and `H_SALT` computes the message randomizer $R = \mathrm{H\_SALT}_{K_{\mathrm{salt}}}(M) \in \{0,1\}^\kappa$.
4. **Message-digest function $H_{\mathrm{msg}}$:** On verifying key $v$, randomizer $R \in \{0,1\}^\kappa$, and arbitrary message $M \in \{0,1\}^*$, $H_{\mathrm{msg}}(v, R, M)$ derives $K_1 = \mathrm{KDF\_MSG}_v(R)$ and outputs $\mu = \mathrm{H\_MSG}_{K_1}(M) \in \{0,1\}^\kappa$. The $h$-bit bottom address is extracted directly from $\mu$ as $J = \mathrm{low}_{42}(\mu) \in \{0,1\}^{42}$.
5. **Subset-selection function $H_{\mathrm{sub}}$:** On verifying key $v$, bottom address $J$, subset key $K_J \in \{0,1\}^n$, and digest $\mu$, $H_{\mathrm{sub}}(v, J, K_J, \mu)$ outputs $k = 15$ leaf indices $(x_0, \dots, x_{14}) \in [0, t-1]^{15}$ (parsed from the first 180 bits of `H_SUBSET`). Crucially, the randomizer $R$ is *not* an input to $H_{\mathrm{sub}}$.

**Construction 1 (Keyed BLAKE3 compression-function instantiation).** Let $f_{\mathrm{B3}}(h, m, t, b, d) \in \{0,1\}^{256}$ denote BLAKE3's 7-round, 64-byte compression function taking a 32-byte chaining value $h$, a 64-byte zero-padded message block $m$, a 64-bit chunk counter $t$, a byte-length counter $b \in [0, 64]$, and an 8-bit domain-flag byte $d$. In `BLINCS-BLAKE3-q40-7-7-7-7-14`:
- **Nine of the twelve domains** (`PRF_PAIR`, `PRF_KEY`, `KDF_MSG`, `H_SUBSET`, `FORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`) have fixed input lengths $\le 60$ bytes and consist of **a single call to $f_{\mathrm{B3}}(K, \mathrm{pad}(I), 0, |I|, 27)$** (flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH` $= 27$), truncated to 16 bytes for `PRF_KEY` and `06`–`0A`.
- **`KDF_SALT`** (96 bytes) consists of **two sequential calls to $f_{\mathrm{B3}}$** inside a single chunk (`CHUNK_START | KEYED_HASH` $= 17$ on bytes `[0, 64)` followed by `CHUNK_END | ROOT | KEYED_HASH` $= 26$ on bytes `[64, 96)`).
- **Only `H_SALT` and `H_MSG`** invoke BLAKE3's full keyed binary Merkle-tree mode on arbitrary-length raw messages $M$ under keys $K_{\mathrm{salt}}$ and $K_1$.

The ten structured domains carry globally disjoint 1-byte tags `0x01`–`0x0A` (`0x01`–`0x03` under $\mathrm{SK.seed}$, `0x04`–`0x05` under $v$, `0x06`–`0x0A` under $P$).

### 1.3 Signing and Verification Overview

Given a message $M$ and optional randomness $\mathrm{opt\_rand}$, signing derives $R$ via $\mathrm{PRF}_{\mathrm{salt}}$, computes $\mu = H_{\mathrm{msg}}(v, R, M)$ and $J = \mathrm{low}_{42}(\mu)$, derives $K_J$ via `PRF_KEY`, and obtains $(x_0, \dots, x_{14}) = H_{\mathrm{sub}}(v, J, K_J, \mu)$. At bottom address $J$, the signer opens leaf $x_r$ in each FORS tree $r \in [0, k-1]$, folds $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{k-1})$ into the FORS commitment $\mathrm{val}_0$ using $H$, and authenticates $\mathrm{val}_0$ upward through the five hypertree layers. At layer $\ell \in [0, d-1]$, the running 16-byte target $y$ is encoded into 24 base-64 digits $(v_0, \dots, v_{23})$ consisting of 22 message digits and two little-endian base-64 digits of the checksum $s = \sum_{c=0}^{21}(63 - v_c)$; on chain $c$, the signer releases state $z_{63 - v_c}$ and the authentication path for the layer-$\ell$ subtree.

Verification reads $(R, K_J)$ from the signature, computes $\mu = H_{\mathrm{msg}}(v, R, M)$, $J = \mathrm{low}_{42}(\mu)$, and $(x_0, \dots, x_{14}) = H_{\mathrm{sub}}(v, J, K_J, \mu)$, reconstructs the 15 FORS roots and the commitment $\mathrm{val}_0$ (using the transmitted $K_J$ as child 0), advances each Winternitz chain $c$ by $v_c$ steps to $z_{63}$, folds the 24 endpoints via $H$, climbs the layer-$\ell$ authentication path, and accepts if and only if the recovered layer-4 root equals $\mathrm{PK.root}$.

---

## 2. Security Notions

We adopt the standard EU-CMA and $\kappa$-bit-output PRF definitions and follow the tweakable-hash security definitions of SPHINCS+ (Bernstein et al., CCS 2019), refined in three ways: (i) `Th` is explicitly typed over input lengths $\alpha(T) \in \{n, 2n\}$ under $P \leftarrow_R \mathcal{P}$; (ii) single-function multi-target undetectability (`sm-ud`, Hülsing and Kudinov, ASIACRYPT 2022) handles iterated Winternitz chains without assuming uniform preimage distributions on chain outputs; and (iii) decisional second-preimage resistance (`sm-dspr`) and its factor-3 collision penalty are replaced entirely by pure preimage search: **multi-target one-wayness (`sm-ow`)** for Winternitz chains and **selective-opening multi-target one-wayness (`sm-ow-open`)** for FORS leaves.

In all multi-target definitions below, let $p \le |\mathcal{T}|$. For a set of $p$ tweaks $\{T_i\}_{i=1}^p$, define
\[
\mathrm{DIST}\bigl(\{T_i\}_{i=1}^p\bigr) = 1 \iff \forall\, i \neq j \in [1, p],\; T_i \neq T_j.
\]
We write $\mathrm{InSec}^{\mathrm{notion}}(\cdot\,; \xi, \dots)$ for the maximum success probability or advantage of any adversary running in total time at most $\xi$ under the stated query budget.

### 2.1 Typed Tweakable Hash Function Properties

**Definition 1 (Typed tweakable hash function).** Let $n \in \mathbb{N}$, $\mathcal{P} = \{s \parallel 0^n : s \in \{0,1\}^n\}$ be the public-parameter space, $\mathcal{T} = \mathcal{T}_F \sqcup \mathcal{T}_H$ be the partitioned tweak space, and $\alpha : \mathcal{T} \to \{n, 2n\}$ assign $\alpha(T) = n$ on $\mathcal{T}_F$ and $\alpha(T) = 2n$ on $\mathcal{T}_H$. A typed tweakable hash function is an efficient family $\mathrm{Th}$ mapping every legal triple $(P, T, M)$ with $|M| = \alpha(T)$ to an output $\mathrm{Th}(P, T, M) \in \{0,1\}^n$.

**Definition 2 (`sm-tcr`).** Single-function, multi-target collision resistance for distinct tweaks on $\mathrm{Th}$ is defined via a two-stage adversary $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$. In stage 1, $\mathcal{A}_1$ makes at most $p$ legal queries $Q = \{(T_i, M_i)\}_{i=1}^p$ ($|M_i| = \alpha(T_i)$) to an oracle $\mathrm{Th}(P, \cdot, \cdot)$ for $P \leftarrow_R \mathcal{P}$, without learning $P$. In stage 2, $\mathcal{A}_2(Q, S, P)$ outputs $(j, M)$ with $|M| = \alpha(T_j)$. Its success probability is
\[
\mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{\mathrm{Th}, p}(\mathcal{A}) = \Pr\left[
\begin{array}{l}
P \leftarrow_R \mathcal{P};\; S \leftarrow \mathcal{A}_1^{\mathrm{Th}(P,\cdot,\cdot)}();\; (j, M) \leftarrow \mathcal{A}_2(Q, S, P) : \\
\mathrm{Th}(P, T_j, M_j) = \mathrm{Th}(P, T_j, M) \;\wedge\; M \neq M_j \;\wedge\; \mathrm{DIST}\bigl(\{T_i\}_{i=1}^p\bigr)
\end{array}
\right],
\]
and $\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi, p) = \max_{\mathcal{A}} \mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{\mathrm{Th}, p}(\mathcal{A})$.

**Definition 3 (`sm-ud`).** Single-function, multi-target undetectability for distinct tweaks applies to $F : \mathcal{P} \times \mathcal{T}_F \times \{0,1\}^n \to \{0,1\}^n$. In stage 1, $\mathcal{A}_1$ outputs $p$ distinct tweaks $\{T_i\}_{i=1}^p \subseteq \mathcal{T}_F$ and state $S$. The challenger samples $P \leftarrow_R \mathcal{P}$ and $b \leftarrow_R \{0,1\}$. For each $i \in [1, p]$, if $b = 0$ the challenger samples $x_i \leftarrow_R \{0,1\}^n$ and returns $y_i = F(P, T_i, x_i)$; if $b = 1$ it returns $y_i \leftarrow_R \{0,1\}^n$. In stage 2, $\mathcal{A}_2(P, \{y_i\}_{i=1}^p, S)$ outputs a guess $b'$. Its advantage is
\[
\mathrm{Adv}^{\mathrm{sm\text{-}ud}}_{F, p}(\mathcal{A}) = \Bigl|\Pr[b' = 1 \mid b = 0] - \Pr[b' = 1 \mid b = 1]\Bigr|,
\]
and $\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi, p) = \max_{\mathcal{A}} \mathrm{Adv}^{\mathrm{sm\text{-}ud}}_{F, p}(\mathcal{A})$.

**Definition 4 (`sm-ow`, single-function multi-target one-wayness for distinct tweaks).** In stage 1, $\mathcal{A}_1$ outputs $p$ distinct tweaks $\{T_i\}_{i=1}^p \subseteq \mathcal{T}_F$ and state $S$. The challenger samples $P \leftarrow_R \mathcal{P}$ and independent uniform inputs $x_1, \dots, x_p \leftarrow_R \{0,1\}^n$, computes $y_i = F(P, T_i, x_i)$, and gives $(P, \{y_i\}_{i=1}^p, S)$ to $\mathcal{A}_2$. The adversary outputs $(j, x') \in [1, p] \times \{0,1\}^n$ and wins iff $F(P, T_j, x') = y_j$ and $\mathrm{DIST}(\{T_i\}_{i=1}^p) = 1$. We write $\mathrm{InSec}^{\mathrm{sm\text{-}ow}}(F; \xi, p)$ for the maximum winning probability of a time-$\xi$ adversary.

**Definition 5 (`sm-ow-open`, selective-opening multi-target one-wayness for distinct tweaks).** Identical to Definition 4, except that in stage 2, $\mathcal{A}_2$ is additionally given an opening oracle $\mathrm{Open}(i)$ that on query $i \in [1, p]$ returns $x_i$ and records $i$ in a set $S_{\mathrm{open}}$ (at most $q_{\mathrm{open}}$ queries allowed). The adversary outputs $(j, x') \in [1, p] \times \{0,1\}^n$ and wins iff $j \notin S_{\mathrm{open}}$, $F(P, T_j, x') = y_j$, and $\mathrm{DIST}(\{T_i\}_{i=1}^p) = 1$. We write $\mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(F; \xi, p, q_{\mathrm{open}})$ for the maximum winning probability of a time-$\xi$ adversary.

Both search terms enter Theorem 1 with coefficient one. The collision and chain-distribution terms of that theorem are still required. Section 4.2 treats the ideal distinct-row experiment with classical openings.

### 2.2 Chosen-Key Message-Digest and Unrouted Subset-Selection Properties

Because the verifying key $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$ is computed from the signer's virtual tree, both games below allow the adversary to register $v$ (and in `u-tsr`, the frozen address-key map) in a setup stage before its first oracle query, retaining its setup state.

**Definition 6 (`m-etcr`, chosen-key message-digest extended target collision resistance).** Let $H_{\mathrm{msg}} : \mathcal{V} \times \{0,1\}^\kappa \times \{0,1\}^* \to \{0,1\}^\kappa$. In a setup stage, $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ outputs a verifying key $v \in \mathcal{V}$ and internal state $S$. Thereafter $\mathcal{A}_2(S)$ has access to an oracle $\mathcal{O}_{\mathrm{msg}}(M_i)$ that on query $M_i$ (repeated $M_i$ allowed) samples an independent fresh randomizer $R_i \leftarrow_R \{0,1\}^\kappa$ and returns $(R_i, \mu_i = H_{\mathrm{msg}}(v, R_i, M_i))$. After at most $q_s$ oracle queries, $\mathcal{A}_2$ outputs $(R^*, M^*)$ and wins if
\[
M^* \notin \{M_1, \dots, M_{q_s}\} \;\wedge\; H_{\mathrm{msg}}(v, R^*, M^*) \in \{\mu_1, \dots, \mu_{q_s}\}.
\]
We denote the maximum winning probability of a time-$\xi$ adversary by $\mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi, q_s)$.

**Definition 7 (`u-tsr`, chosen-setup unrouted target subset resilience).** Let $H_{\mathrm{msg}}$ be as above and let $H_{\mathrm{sub}} : \mathcal{V} \times \{0,1\}^h \times \{0,1\}^n \times \{0,1\}^\kappa \to [0, t-1]^k$. Write $\mathrm{SET}(J, (x_0, \dots, x_{k-1})) = \{(J, 0, x_0), \dots, (J, k-1, x_{k-1})\}$. In a setup stage, $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ registers and freezes a verifying key $v \in \mathcal{V}$ together with a fixed address-key mapping $K : \{0,1\}^h \to \{0,1\}^n$ (represented explicitly or via a deterministic circuit whose size and evaluation time are charged to $\xi$) and retains state $S$. Thereafter $\mathcal{A}_2(S)$ has access to an oracle $\mathcal{O}_{\mathrm{sub}}(M_i)$ that on query $M_i$ (repeated $M_i$ allowed) samples an independent fresh randomizer $R_i \leftarrow_R \{0,1\}^\kappa$, computes $\mu_i = H_{\mathrm{msg}}(v, R_i, M_i)$ and $J_i = \mathrm{low}_{42}(\mu_i)$, evaluates $X_i = H_{\mathrm{sub}}(v, J_i, K(J_i), \mu_i)$, and returns $(R_i, \mu_i, X_i)$. After at most $q_s$ oracle queries, $\mathcal{A}_2$ outputs $(R^*, M^*)$ and wins if, writing $\mu^* = H_{\mathrm{msg}}(v, R^*, M^*)$ and $J^* = \mathrm{low}_{42}(\mu^*)$,
\[
\begin{aligned}
M^* \notin \{M_1, \dots, M_{q_s}\}
&\;\wedge\; \mu^* \notin \{\mu_1, \dots, \mu_{q_s}\} \\
&\;\wedge\; \mathrm{SET}\bigl(J^*, H_{\mathrm{sub}}(v, J^*, K(J^*), \mu^*)\bigr) \subseteq \bigcup_{i=1}^{q_s} \mathrm{SET}(J_i, X_i).
\end{aligned}
\]
We denote the maximum winning probability of a time-$\xi$ adversary by $\mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi, q_s)$.

**Definition 8 (Real-or-random salt collection $\mathrm{PRF}_{\mathrm{salt}}$).** Index salt identities by the 32-byte label $\mathrm{opt\_rand} \in \{0,1\}^\kappa$. In the real experiment, each distinct label receives an independent uniform key $K_{\mathrm{salt}} \leftarrow_R \{0,1\}^\kappa$ and evaluates $\mathrm{H\_SALT}_{K_{\mathrm{salt}}}(M)$ (where accidentally equal keys implement the same concrete function); in the ideal experiment, distinct labels implement independent random functions on $\{0,1\}^*$, consistent on repeated `(opt_rand, M)` queries. We write $\mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi, q_s)$ for the maximum distinguishing advantage of a time-$\xi$ adversary making at most $q_s$ queries.

---

## 3. Standard-Model Security Reduction for BLINCS

We now prove the concrete standard-model reduction for BLINCS, requiring **zero** random oracle, **zero** free collision resistance, and **zero** decisional second-preimage resistance (`sm-dspr`).

**Theorem 1 (Concrete standard-model EU-CMA reduction for BLINCS).** For parameters $n, \kappa, h, d, w, \mathrm{len}, t, k$ as in Section 1 and any adversary $\mathcal{A}$ running in time at most $\xi$ and making at most $q_s$ adaptive signing queries,
\[
\begin{aligned}
\mathrm{InSec}^{\mathrm{eu\text{-}cma}}(\mathrm{BLINCS}; \xi, q_s) \;\le\;&
  \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}; \xi_1, q_1)
  + \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi_2, q_s) \\
& + \mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi_3, q_s)
  + \mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi_4, q_s) \\
& + \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi_5, q_2)
  + (w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi_6, q_{3,\mathrm{step}}) \\
& + \mathrm{InSec}^{\mathrm{sm\text{-}ow}}(F; \xi_{7a}, q_{3,\mathrm{wots}})
  + \mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(F; \xi_{7b}, q_{3,\mathrm{fors}}, 15 q_s),
\end{aligned}
\]
where:
- writing $N_{\mathrm{wots}} = \sum_{\ell=0}^{d-1} 2^{h - \sum_{j < \ell} h_j}$ for the total number of Winternitz keys across all five layers, the target and query counts satisfy
  \[
  \begin{aligned}
  q_1 &\le 2^h(kt/2 + 1) + N_{\mathrm{wots}}\cdot \mathrm{len}/2 + q_s, \\
  q_{3,\mathrm{fors}} &= 2^h kt, \qquad q_{3,\mathrm{step}} = N_{\mathrm{wots}}\cdot \mathrm{len}, \qquad q_{3,\mathrm{wots}} = q_{3,\mathrm{step}}\cdot (w - 1), \\
  q_2 &< q_{3,\mathrm{fors}} + q_{3,\mathrm{wots}} + 2^h\bigl(k(t-1) + 15\bigr) + 24 N_{\mathrm{wots}};
  \end{aligned}
  \]
- each reduction running time is $\xi_i = \xi + \tau_i$, where $\tau_1, \tau_2, \tau_3$ bound normal key-generation, $q_s$-query signing simulation, and verification work (the short-message estimate excludes general message processing, oracle I/O, table operations and extraction; all must be included in the time budgets), $\tau_4$ additionally includes representing and evaluating the frozen map $K : \{0,1\}^h \to \{0,1\}^n$ ($\tau_4 = O(2^h)$ for an explicit table), and $\tau_5, \tau_6, \tau_{7a}, \tau_{7b}$ include constructing and storing the virtual $F/H$ structure of size $q_2$ (on the order of $2^{59}$ public primitive evaluations for $h = 42$; for Claim 6, $\tau_6 = \max_{r} \tau_{6, r}$).

*Remark on virtual-tree time vs. visited-only descent.* Just as in Theorem 17 of SPHINCS+ (CCS 2019), the two-stage non-adaptive games `sm-tcr`, `sm-ud`, `sm-ow`, and `sm-ow-open` require stage 1 to commit to tweaks before learning $P$, yielding concrete virtual-structure times $\xi_5, \xi_6, \xi_{7a}, \xi_{7b} = \xi + O(2^{59})$ for fixed $h = 42$. Section 3.1 also states the **top-down visited-only** variant of Lemma 1, proving that any forgery touching an unused Winternitz key stops immediately at that visited layer (never descending into unvisited subtrees), which locates a witness but does not lower the simulator cost in Theorem 1. An endpoint fixed at key generation may belong to a key that is subsequently asked to sign; online tweak registration alone does not simulate that release.

### 3.1 Deterministic Classification of Forgery Traces (Full and Visited-Only)

Fix all secret values and function tables; they determine a canonical honest virtual computation, including keys never queried during signing. Every Winternitz key $(\ell, i)$ has a **canonical target** $x_{\mathrm{can}}$ (the honest FORS commitment at $\ell = 0$, or the honest child subtree root at $\ell > 0$) and a chain-$c$ **canonical cut** $p_{\mathrm{cut}} = 63 - v_c(x_{\mathrm{can}})$.

**Lemma 1 (Fresh-message trace classification).** Suppose verification accepts a candidate $(M^*, \sigma^*)$ with $M^* \notin \{M_1, \dots, M_{q_s}\}$, producing derived digest $\mu^*$, bottom address $J^* = \mathrm{low}_{42}(\mu^*)$, and transmitted subset key $K^*$. Then at least one of the following holds:
1. **`msgTarget`:** $\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$.
2. **`hypertree`:** The verification trace contains a second preimage (differing payload yielding the honest output at the same tweak) in a hypertree call to $H$ (`NODE`, `WOTS_OTK_NODE`) or a suffix call to $F$ (`CHAIN_STEP` at position $p \ge p_{\mathrm{cut}}$); *or* at some layer $\ell$ with verified target $x_S \neq x_{\mathrm{can}}$ and some chain $c$ with $v_c(x_S) > v_c(x_{\mathrm{can}})$ (hence $p_{\mathrm{cut}} \ge 1$), the verifier's computed state $x'$ at position $p_{\mathrm{cut}} - 1$ satisfies $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = z_{p_{\mathrm{cut}}}$, where $z_{p_{\mathrm{cut}}}$ is the honest canonical cut anchor.
3. **`commit`:** The verification trace contains a second preimage in an `H_COMMIT_NODE` call to $H$.
4. **`forsTree`:** The verification trace contains a second preimage in a FORS `NODE` call to $H$.
5. **`unopenedSecret`:** $K^* = K_{J^*}$ (the honest address key), and at some selected FORS leaf $(J^*, g)$ never opened by signing, the supplied secret $s'$ satisfies $F_{P, T_{\mathrm{leaf}}}(s') = y_{\mathrm{hon}}$, where $y_{\mathrm{hon}}$ is the honest leaf hash.
6. **`subsetCover`:** $\mu^* \notin \{\mu_1, \dots, \mu_{q_s}\}$, $K^* = K_{J^*}$, and every selected FORS leaf at $J^*$ was opened by some prior signing query.

*Proof.* Begin at $\mathrm{PK.root}$ and walk verification backwards. At any honest $H$-node, either the ordered 2-child payload equals the honest payload or the call witnesses a second preimage under $H$. Descending a hypertree authentication path and the 23-call `WOTS_OTK_NODE` fold without an $H$-collision forces all 24 Winternitz endpoints to equal the honest endpoints (singleton promotion at height 3 preserves equality without a hash call). If the verified target $x_S$ differs from $x_{\mathrm{can}}$, the Winternitz checksum is an antichain: if no message digit strictly increases, then some message digit strictly decreases, strictly increasing $s = \sum_{c=0}^{21}(63 - v_c)$ and forcing at least one checksum digit to strictly increase; hence some chain $c$ always satisfies $v_c(x_S) > v_c(x_{\mathrm{can}})$. Since $v_c(x_S) \le 63$, this forces $v_c(x_{\mathrm{can}}) \le 62$, so $p_{\mathrm{cut}} = 63 - v_c(x_{\mathrm{can}}) \ge 1$ and $p_S = 63 - v_c(x_S) < p_{\mathrm{cut}}$. Walking backwards from the honest endpoint $z_{63}$ through positions $62, \dots, p_{\mathrm{cut}}$, either some suffix step witnesses a second preimage under $F$ at $p \ge p_{\mathrm{cut}}$, or the verifier's state at $p_{\mathrm{cut}}$ equals the honest cut anchor $z_{p_{\mathrm{cut}}}$, so its state $x'$ at position $p_{\mathrm{cut}} - 1$ satisfies $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = z_{p_{\mathrm{cut}}}$.

If instead $x_S = x_{\mathrm{can}}$ at every layer $\ell = 4, 3, 2, 1, 0$, then the recovered FORS commitment equals the honest commitment at $J^*$. Descending the 15-call `H_COMMIT_NODE` tree without a `commit` collision forces equality of all 16 ordered children, **including child 0, $K^* = K_{J^*}$** (even if $J^*$ was never signed). Descending the 15 FORS Merkle paths without a `forsTree` collision forces all 15 recovered leaf hashes to equal the honest leaf hashes $y_{\mathrm{hon}}$. If any selected leaf was never opened by signing, its supplied secret $s'$ gives `unopenedSecret`. Otherwise every selected leaf was opened by signing; then either $\mu^*$ repeats a signed digest (`msgTarget`) or $\mu^*$ is fresh (`subsetCover`). $\square$

**Corollary 1 (Visited-only top-down termination).** Define the *visited structure* $\mathcal{V}_{\mathrm{vis}}$ to contain only the layer-4 top tree (built at `KeyGen`) plus the FORS forests and lower subtrees ($\ell = 0..3$) touched by the $q_s$ signing queries (at most $2.54 \times 10^7 + 9.46 \times 10^5 q_s$ public tweaks). Whenever top-down descent from $\mathrm{PK.root}$ reaches a Winternitz key $(\ell, i^*)$ in $\mathcal{V}_{\mathrm{vis}}$ that was **never used to sign**, first compare the authentication path and endpoint fold. Either they exhibit an $H$ second preimage, or all endpoints are honest. In the latter case every valid 16-byte target $x_S$ has $\sum_{c=0}^{23} v_c(x_S) \ge 63 > 0$, so the first chain $c$ with $v_c(x_S) \ge 1$ immediately produces a preimage $x'$ of the honest endpoint $z_{63} = F_{P, T_{62}}(z_{62})$ (where $z_{62}$ was never revealed), **without descending into any unvisited child subtree or referencing $x_{\mathrm{can}}$**. Thus every accepted fresh-message forgery witnesses a collision or preimage entirely inside $\mathcal{V}_{\mathrm{vis}}$ (or `msgTarget` / `subsetCover`).

*Mechanization note.* The abstract deterministic classification of Lemma 1 (relying only on the real cut-predecessor edge and real suffix, so it holds identically in `GAME.6` below) is machine-checked in Lean 4.36.0 (`ufors_fresh_message_classification`, using `honestHtOfSecrets` and `honestForsOfSecrets`, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound`).

### 3.2 Sequence of Games and Proof of Theorem 1

We bound the EU-CMA success probability of any time-$\xi$ adversary $\mathcal{A}$ making at most $q_s$ signing queries via the following sequence of games. After the two PRF replacements (`GAME.1` and `GAME.2`), `GAME.3`–`GAME.5` keep the exact same signing experiment and add three cumulative final winning exclusions corresponding to the trace branches of Lemma 1: first excluding digest reuse (`msgTarget`) and subset coverage (`subsetCover`), then excluding any differing-payload merge into an honest $H$-node or Winternitz suffix $F$-call ($p \ge p_{\mathrm{cut}}$), leaving only missing preimages (`GAME.6`):

- **`GAME.0`:** The real EU-CMA experiment for BLINCS.
- **`GAME.1`:** Identical to `GAME.0`, except that all outputs of the joint $\kappa$-bit-output $\mathrm{PRF}(\mathrm{SK.seed}, \cdot)$ are replaced by truly random independent $\kappa$-bit strings (split into two independent $n$-bit halves for `PRF_PAIR`, truncated to $n$ bits for `PRF_KEY`, and used in full for `KDF_SALT`).
- **`GAME.2`:** Identical to `GAME.1`, except that the salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$ is replaced by independent random functions per distinct $\mathrm{opt\_rand}$ label (consistent on repeated `(opt_rand, M)` queries).
- **`GAME.3`:** Identical to `GAME.2` (same signing experiment), except that $\mathcal{A}$ is declared lost if its accepted fresh-message forgery triggers `msgTarget` ($\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$).
- **`GAME.4`:** Identical to `GAME.3` (same `GAME.2` signing experiment, retaining `GAME.3`'s winning exclusion), except that $\mathcal{A}$ is additionally declared lost if its accepted fresh-message forgery triggers `subsetCover` (fresh $\mu^*$, honest $K^* = K_{J^*}$, and all 15 selected FORS leaves previously opened at $J^*$).
- **`GAME.5`:** Identical to `GAME.4` (same `GAME.2` signing experiment, retaining `GAME.4`'s winning exclusions), except that $\mathcal{A}$ is additionally declared lost if the verification trace of $(M^*, \sigma^*)$ contains any second preimage for an honest virtual-tree input to $H$ (`NODE`, `WOTS_OTK_NODE`, `H_COMMIT_NODE`) or to $F$ at a Winternitz suffix position $p \ge p_{\mathrm{cut}}$.
- **`GAME.5`$(r)$** ($r = 0, 1, \dots, w - 2$, batched across all five layers by chain step): Define `GAME.5`$(0) :=$ `GAME.5`. For each $r \in \{0, \dots, w - 2\}$, construct the virtual fixture bottom-up: sample $P \leftarrow_R \mathcal{P}$, all FORS leaf secrets, and all address keys $K_J$, and compute all FORS trees and commitments to fix every layer-0 canonical target and cut. Then, inductively for $\ell = 0, \dots, d - 1$, knowing every layer-$\ell$ canonical target $x_{\mathrm{can}}^{(\ell)}$ and cut $p_{\mathrm{cut}} = 63 - v_c(x_{\mathrm{can}}^{(\ell)})$, start each layer-$\ell$ chain $(\ell, i, c)$ with an independent uniform state $z_{p_{\mathrm{init}}} \leftarrow_R \{0,1\}^n$ at position
  \[
  p_{\mathrm{init}}(r, p_{\mathrm{cut}}) := \min\!\bigl(r,\, \max(p_{\mathrm{cut}} - 1, 0)\bigr),
  \]
  and compute $z_{p_{\mathrm{init}}+1}, \dots, z_{63}$ forward via $F_{P, \cdot}$ (strict-prefix states below $p_{\mathrm{init}}$ are never used by signing, verification, or the `GAME.5` exclusion test). Fold the 24 endpoints and climb the layer-$\ell$ Merkle trees to fix layer $\ell + 1$'s canonical targets and cuts. The winning predicate is the `GAME.5` predicate evaluated against the current hybrid's simulated fixture. For $r = 0$, $p_{\mathrm{init}} = 0$ on every chain, matching `GAME.5` identically. For $r = w - 2 = 62$, since $p_{\mathrm{cut}} \le 63$, every chain across all five layers with $p_{\mathrm{cut}} \ge 1$ has $p_{\mathrm{init}} = p_{\mathrm{cut}} - 1$, hence a freshly uniform, never-revealed cut predecessor $z_{p_{\mathrm{cut}}-1} \leftarrow_R \{0,1\}^n$ with cut anchor $z_{p_{\mathrm{cut}}} = F_{P, T_{p_{\mathrm{cut}}-1}}(z_{p_{\mathrm{cut}}-1})$ (and every chain with $p_{\mathrm{cut}} = 0$ has uniform $z_0$ and its full real suffix). Set `GAME.6` $:=$ `GAME.5`$(w - 2)$.

**Claim 1.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.1}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.0}}(\mathcal{A})\bigr| \le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}; \xi_1, q_1)$.

*Proof.* Construct a distinguisher $M_1^{\mathcal{A}}$ running in time $\xi_1 = \xi + \tau_1$ against the joint $\kappa$-bit-output $\mathrm{PRF}$ that simulates `GAME.0` by routing every `PRF_PAIR`, `PRF_KEY`, and `KDF_SALT` call to its $\kappa$-bit oracle (splitting/truncating outputs as specified) and outputting 1 iff $\mathcal{A}$ outputs a valid fresh-message forgery. $\square$

**Claim 2.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.2}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.1}}(\mathcal{A})\bigr| \le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi_2, q_s)$.

*Proof.* Construct a distinguisher $M_2^{\mathcal{A}}$ running in time $\xi_2 = \xi + \tau_2$ against $\mathrm{PRF}_{\mathrm{salt}}$ that runs `GAME.1`, routing each signing query's `(opt_rand, M)` salt computation to its challenge oracle and outputting 1 iff $\mathcal{A}$ forges. No other step requires $K_{\mathrm{salt}}$. $\square$

**Claim 3.** $\mathrm{Succ}^{\mathrm{GAME.2}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.3}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi_3, q_s)$.

*Proof.* Construct an `m-etcr` adversary $M_3^{\mathcal{A}} = (\mathcal{A}_1, \mathcal{A}_2)$ running in time $\xi_3 = \xi + \tau_3$: in setup ($\mathcal{A}_1$), generate a `GAME.2` key pair and signing fixture using truly random secret values, obtain its exact verifying key $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$, and register $v$ with the `m-etcr` challenger while retaining the correlated fixture in $S$. In stage 2 ($\mathcal{A}_2$), run $\mathcal{A}(v)$: return the cached signature on an exact `(opt_rand, M_i)` replay, and on any novel `(opt_rand, M_i)` pair query $\mathcal{O}_{\mathrm{msg}}(M_i)$ to obtain $(R_i, \mu_i)$ and complete the signature using the correlated fixture. When $\mathcal{A}$ outputs $(M^*, \sigma^*)$, extract $R^*$ and output $(R^*, M^*)$. Whenever `msgTarget` occurs, $M_3^{\mathcal{A}}$ wins `m-etcr`. $\square$

**Claim 4.** $\mathrm{Succ}^{\mathrm{GAME.3}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.4}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi_4, q_s)$.

*Proof.* Construct a chosen-setup `u-tsr` adversary $M_4^{\mathcal{A}} = (\mathcal{A}_1, \mathcal{A}_2)$ running in time $\xi_4 = \xi + \tau_4$: in setup ($\mathcal{A}_1$), generate the `GAME.2` fixture using random FORS leaf secrets, WOTS chain starts, and address-key map $K : J \mapsto K_J$, compute $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$, register and freeze $(v, K)$ with the `u-tsr` challenger, and retain the remaining fixture secrets in $S$. In stage 2 ($\mathcal{A}_2$), run $\mathcal{A}(v)$: return the cached signature on an exact `(opt_rand, M_i)` replay, and on each novel `(opt_rand, M_i)` pair query $\mathcal{O}_{\mathrm{sub}}(M_i)$ to obtain $(R_i, \mu_i, X_i)$ and complete the FORS openings and hypertree signatures honestly. When $\mathcal{A}$ outputs $(M^*, \sigma^*)$, extract $R^*$ and output $(R^*, M^*)$. Whenever `subsetCover` occurs, $M_4^{\mathcal{A}}$ wins `u-tsr`. $\square$

**Claim 5.** $\mathrm{Succ}^{\mathrm{GAME.4}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.5}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi_5, q_2)$.

*Proof.* Construct an `sm-tcr` adversary $M_5^{\mathcal{A}} = (\mathcal{A}_1, \mathcal{A}_2)$ running in time $\xi_5 = \xi + \tau_5$ against typed $\mathrm{Th}$ (under $P \leftarrow_R \mathcal{P}$). In stage 1 ($\mathcal{A}_1$), sample random FORS leaf secrets, WOTS chain starts, and address keys $K_J$, construct the entire virtual structure bottom-up using the oracle $\mathrm{Th}(P, \cdot, \cdot)$ on all $q_2$ distinct tweaks of $\mathcal{T}_F \sqcup \mathcal{T}_H$, and record every queried $(T_j, M_j)$ and its output. In stage 2 ($\mathcal{A}_2$), receive $P$, form $v$, run $\mathcal{A}(v)$, and answer signing queries identically to `GAME.4`. On output $(M^*, \sigma^*)$, run verification, inspect every call to $H$ and every suffix call to $F$ ($p \ge p_{\mathrm{cut}}$) against the recorded table, and output the first differing $(j, M)$ producing the honest output. Whenever the difference event occurs, $M_5^{\mathcal{A}}$ wins `sm-tcr`. $\square$

**Claim 6.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.5}}(\mathcal{A})\bigr| \le (w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi_6, q_{3,\mathrm{step}})$.

*Proof.* For each step $r \in \{1, \dots, w - 2\}$, construct an `sm-ud` distinguisher $M_r^{\mathcal{A}}$ against $F$ running in time $\xi_{6, r} \le \xi_6$ that bridges `GAME.5`$(r - 1)$ and `GAME.5`$(r)$ across all $d = 5$ layers simultaneously:
1. In stage 1 (before learning $P$), submit the $q_{3,\mathrm{step}} = N_{\mathrm{wots}}\cdot \mathrm{len}$ distinct tweaks $T_{\ell, i, c, r - 1} \in \mathcal{T}_F$ for chain position $p = r - 1$ across all layers $\ell \in \{0, \dots, d - 1\}$, keys $i$, and chains $c \in \{0, \dots, \mathrm{len} - 1\}$. Receive $P \in \mathcal{P}$ and challenge outputs $Y = \{y_{\ell, i, c}\}_{\ell, i, c}$ generated independently across all $(\ell, i, c)$ conditional on $(P, b)$.
2. Using $P$, sample all FORS leaf secrets and address keys $K_J$ independently uniformly and build all FORS trees and commitments, fixing every layer-0 canonical target $x_{\mathrm{can}}^{(0)}$ and cut $p_{\mathrm{cut}}(0, i, c)$ independently of $Y$ given $(P, b)$.
3. Inductively for $\ell = 0, \dots, d - 1$: the lower-layer construction uses only $P$, local randomness for layers $< \ell$, and the challenge outputs $Y_{<\ell} = \{y_{\ell', i', c'}\}_{\ell' < \ell}$. Hence all layer-$\ell$ canonical targets $x_{\mathrm{can}}^{(\ell)}$ and cuts $p_{\mathrm{cut}}(\ell, i, c)$ are deterministic functions of $(P, \text{local coins}_{<\ell}, Y_{<\ell})$ and are conditionally independent of layer $\ell$'s challenge block $Y_\ell = \{y_{\ell, i, c}\}_{i, c}$ given $(P, b)$ and layers $0, \dots, \ell - 1$. For each layer-$\ell$ chain $(\ell, i, c)$:
   - if $p_{\mathrm{cut}} \le r$, ignore $y_{\ell, i, c}$, set $p_{\mathrm{init}} = \max(p_{\mathrm{cut}} - 1, 0) \le r - 1$ (identical in `GAME.5`$(r - 1)$ and `GAME.5`$(r)$), sample a fresh local $z_{p_{\mathrm{init}}} \leftarrow_R \{0,1\}^n$, and compute $z_{p_{\mathrm{init}}+1}, \dots, z_{63}$ using $P$;
   - if $p_{\mathrm{cut}} \ge r + 1$, set $z_r := y_{\ell, i, c}$ and compute $z_{r+1}, \dots, z_{63}$ using $P$.
   Fold the 24 endpoints and climb the layer-$\ell$ Merkle trees using $P$ to fix layer $\ell + 1$'s canonical targets and cuts.
4. Form $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$, run $\mathcal{A}(v)$, and answer every signing query using the simulated fixture (every chain has $p_{\mathrm{init}} \le p_{\mathrm{cut}}$, so its released cut anchor $z_{p_{\mathrm{cut}}}$ and full suffix $z_{p_{\mathrm{cut}}}, \dots, z_{63}$ are always available). Evaluate the `GAME.5` winning predicate **on the simulated fixture** (which inspects only FORS values, $K_J$, $H$-nodes, and suffix $F$-positions $p \ge p_{\mathrm{cut}}$, never any strict-prefix state below $p_{\mathrm{cut}}$) and output 1 iff $\mathcal{A}$ wins.

By induction on $\ell = 0, \dots, d - 1$, conditional on $(P, b)$ and layers $0, \dots, \ell - 1$: when $b = 0$, every chain with $p_{\mathrm{cut}} \ge r + 1$ receives $z_r = F(P, T_{\ell, i, c, r-1}, x_{\ell, i, c})$ for an independent uniform $x_{\ell, i, c}$, matching `GAME.5`$(r - 1)$'s conditional law identically; when $b = 1$, every such chain receives an independent uniform $z_r = y_{\ell, i, c}$, matching `GAME.5`$(r)$'s conditional law identically; and chains with $p_{\mathrm{cut}} \le r$ match both games identically. Therefore $M_r^{\mathcal{A}}$ simulates `GAME.5`$(r - 1)$ identically when $b = 0$ and `GAME.5`$(r)$ identically when $b = 1$. Summing over all $w - 2 = 62$ transitions proves the claim. $\square$

**Claim 7 (Direct one-wayness bound for `GAME.6`).**
\[
\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) \;\le\;
  \mathrm{InSec}^{\mathrm{sm\text{-}ow}}(F; \xi_{7a}, q_{3,\mathrm{wots}})
  + \mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(F; \xi_{7b}, q_{3,\mathrm{fors}}, 15 q_s).
\]

*Proof.* By Lemma 1 and the exclusion rules of `GAME.3`–`GAME.5`, every winning forgery $(M^*, \sigma^*)$ in `GAME.6` triggers at least one of two events:
- **Event $E_{\mathrm{wots}}$:** At some layer $\ell$ with $x_S \neq x_{\mathrm{can}}$ and some chain $c$ with $p_{\mathrm{cut}} \ge 1$, the verifier's state $x'$ at position $p_{\mathrm{cut}} - 1$ satisfies $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = z_{p_{\mathrm{cut}}}$, where $z_{p_{\mathrm{cut}}} = F_{P, T_{p_{\mathrm{cut}}-1}}(z_{p_{\mathrm{cut}}-1})$ for a freshly uniform, never-revealed $z_{p_{\mathrm{cut}}-1}$.
- **Event $E_{\mathrm{fors}}$:** At some selected FORS leaf $(J^*, g)$ never opened by signing, the supplied secret $s'$ satisfies $F_{P, T_{J^*, g}}(s') = y_{J^*, g}$, where $y_{J^*, g} = F_{P, T_{J^*, g}}(s_{J^*, g})$ for a freshly uniform, never-opened $s_{J^*, g}$.

We bound each event directly at factor 1:

1. **Bounding $\Pr[E_{\mathrm{wots}}]$ via plain `sm-ow` (no opening oracle):** Construct an `sm-ow` adversary $M_{7a}^{\mathcal{A}}$ running in time $\xi_{7a} = \xi + \tau_{7a}$:
   - In stage 1, submit all $q_{3,\mathrm{wots}}$ distinct Winternitz chain-step tweaks $T_{\ell, i, c, p} \in \mathcal{T}_F$ ($p \in [0, w-2]$). Receive $P \in \mathcal{P}$ and challenge images $\{y_{\ell, i, c, p}\}$.
   - Sample all FORS leaf secrets $s_{J, g} \leftarrow_R \{0,1\}^n$ and address keys $K_J \leftarrow_R \{0,1\}^n$ locally, and build all FORS trees and commitments using $P$, obtaining every layer-0 canonical target and cut.
   - Inductively for $\ell = 0, \dots, d-1$: knowing each layer-$\ell$ chain's canonical cut $p_{\mathrm{cut}}$, if $p_{\mathrm{cut}} = 0$ sample an independent uniform $z_0 \leftarrow_R \{0,1\}^n$ and compute the suffix $z_1, \dots, z_{63}$ via $P$; if $p_{\mathrm{cut}} \ge 1$ set $z_{p_{\mathrm{cut}}} := y_{\ell, i, c, p_{\mathrm{cut}}-1}$ directly from the `sm-ow` challenge (discarding unused pre-cut challenges $p \neq p_{\mathrm{cut}} - 1$) and compute the suffix $z_{p_{\mathrm{cut}}+1}, \dots, z_{63}$ via $P$. Fold the 24 endpoints and climb the layer-$\ell$ Merkle trees via $P$ to obtain layer $\ell + 1$'s canonical targets.
   - Run $\mathcal{A}(v)$ and answer every signing query using the locally generated FORS secrets and the stored cut anchors $z_{p_{\mathrm{cut}}}$ (no hidden preimage $u_{\ell, i, c, p}$ is ever needed!). The view of $\mathcal{A}$ matches `GAME.6` identically.
   - Whenever $(M^*, \sigma^*)$ wins `GAME.6` and triggers $E_{\mathrm{wots}}$, extract the verifier's state $x'$ at position $p_{\mathrm{cut}} - 1$ and the index $j$ of tweak $T_{\ell, i, c, p_{\mathrm{cut}}-1}$, and output $(j, x')$. Since $F_{P, T_j}(x') = z_{p_{\mathrm{cut}}} = y_j$, $M_{7a}^{\mathcal{A}}$ wins `sm-ow` with probability at least $\Pr[\text{win in GAME.6}\land E_{\mathrm{wots}}]$.

2. **Bounding $\Pr[E_{\mathrm{fors}}]$ via `sm-ow-open`:** Construct an `sm-ow-open` adversary $M_{7b}^{\mathcal{A}}$ running in time $\xi_{7b} = \xi + \tau_{7b}$:
   - In stage 1, submit all $q_{3,\mathrm{fors}} = 2^h kt$ distinct FORS leaf tweaks $T_{J, g} \in \mathcal{T}_F$. Receive $P \in \mathcal{P}$, challenge images $\{y_{J, g}\}$, and oracle $\mathrm{Open}(\cdot)$ (budget $15 q_s$).
   - Sample all address keys $K_J \leftarrow_R \{0,1\}^n$ locally; compute all FORS Merkle trees and commitments directly from $\{y_{J, g}\}$ using $P$; construct all five Winternitz layers locally according to `GAME.6`'s distribution using $P$.
   - Run $\mathcal{A}(v)$. On each signing query selecting 15 FORS leaves $(J_i, g_r)$, call $\mathrm{Open}(J_i, g_r)$ to obtain $s_{J_i, g_r}$ (caching exact replays and repeated leaf openings, so at most $15 q_s$ calls to $\mathrm{Open}$ are made) and complete the signature honestly. The view of $\mathcal{A}$ matches `GAME.6` identically.
   - Whenever $(M^*, \sigma^*)$ wins `GAME.6` and triggers $E_{\mathrm{fors}}$, identify the unopened FORS leaf $(J^*, g)$ (never queried to $\mathrm{Open}$) and output $(j, s')$, where $j$ is the index of $T_{J^*, g}$ and $s'$ is the supplied secret. Since $j \notin S_{\mathrm{open}}$ and $F_{P, T_j}(s') = y_j$, $M_{7b}^{\mathcal{A}}$ wins `sm-ow-open` with probability at least $\Pr[\text{win in GAME.6}\land E_{\mathrm{fors}}]$.

By a union bound, $\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) \le \Pr[E_{\mathrm{wots}}] + \Pr[E_{\mathrm{fors}}]$, proving Claim 7. Combining Claims 1–7 completes the proof of Theorem 1. $\square$

---

## 4. Generic Bounds and Ideal Compression Function Analysis

This section distinguishes the occupancy calculation, distinct-tweak search, and the full adaptive classical experiment. Only in the last experiment does the adversary see the internal compression interface of the message hashes.

### 4.1 Exact-Rational Maximum-Load Occupancy Bound

Consider $U$ independent keys and at most $n = q_s$ novel draws per key satisfying the **conditional routing premise**: conditional on the preceding history of novel draws, the probability that the next draw hits any fixed bottom address $J \in \{0,1\}^{42}$ is at most $\alpha$. Let $M_U$ be the maximum load over all $U \cdot 2^{42}$ bottom addresses.

*(Scope of $\alpha = 2^{-42}$.)* Consider two requests for the same message under distinct salt labels at one key, with no prequeries, in the separated ideal experiment of Section 4.3 before slot programming. Write $\delta=2^{-256}$. The two iid randomizers $R_1,R_2$ coincide with probability $\delta$. If they differ, their `KDF_MSG` outputs still coincide with probability $\delta$. Either coincidence forces the same raw digest; only for distinct derived keys are the two raw digests independent. Thus in this experiment
\[
\Pr[J_2=J_1]=\delta+(1-\delta)\bigl[\delta+(1-\delta)2^{-42}\bigr].
\]
This is not a formula for arbitrary live signing histories. Theorems 2 and 5 apply the exact routing ceiling $\alpha=2^{-42}$ to the **iid padded novel-slot table**, not to the live transcript.

When a bottom address has load $r$, each of its $k = 15$ FORS trees has at most $\min(r, t)$ opened leaves ($t = 4{,}096$). A fresh uniform subset selects independently across the 15 trees, so the probability of landing entirely inside the opened leaves at any bottom address is at most
\[
p(r) = \left(\frac{\min(r, 4096)}{4096}\right)^{15}.
\]
For any fixed key, bottom address, and $r$ slots, iterated conditioning bounds the probability that all $r$ slots hit that address by $\alpha^r$. A union bound over keys, bottom addresses, and $\binom{n}{r}$ slot choices gives
\[
\Pr[M_U \ge r] \le \min\left\{1,\; a_r\right\}, \qquad a_r := U \cdot 2^{42}\binom{n}{r}\alpha^r,
\]
without assuming independence among loads at different addresses. Writing $\Delta p(r) = p(r) - p(r - 1)$ and summing by parts up to any cutoff $c \le 4{,}096$ gives the exact rational upper bound
\[
\mathbb{E}\bigl[p(M_U)\bigr] \le B_{U,\alpha} := \sum_{r=1}^{c} \Delta p(r)\min(1, a_r) + \bigl(1 - p(c)\bigr) a_{c+1}.
\]
Stopping at the first $r$ with unclipped $a_r < 2^{-220}$ ($c = r - 1$, giving $c = 43$ for the single-key baseline) and verifying the integer inequality $2^m N^{100} \le D^{100} < 2^{m+1} N^{100}$ for $B_{U,\alpha} = N/D$ certifies the exact hundredths floor $\lfloor 100(-\log_2 B_{U,\alpha}) \rfloor = m$ without floating-point rounding:

| Keys $U$ | Draws $n$ per key | Conditional ceiling $\alpha$ | Certified floor of $-\log_2 B_{U,\alpha}$ |
|---:|---:|---:|---:|
| $1$ | $2^{40}$ | $2^{-42}$ | **130.04** |
| $2^{10}, 2^{20}, 2^{30}, 2^{40}$ | $2^{40}$ | $2^{-42}$ | 126.72, 123.98, 121.27, 118.85 |
| $1$ | $2^{40}$ | $1.01\cdot 2^{-42},\; 1.10\cdot 2^{-42}$ | 130.03, 129.83 |
| $1$ | $2^{41}, 2^{42}, 2^{44}$ | $2^{-42}$ | 125.93, 120.91, 107.71 |

### 4.2 Generic search bounds and their scope

Fix distinct target rows of an ideal $n$-bit function independently of its table. Give the images to the adversary, with classical adaptive openings and no preprocessing correlated with the table. Write $N=2^n$ and $\rho=1/N+(1-1/N)/N$. The `sm-ow` and `sm-ow-open` success probabilities are at most $(q+1)\rho$ for $q$ classical queries and $(2Q+1)^2\rho$ for $Q$ quantum queries, capped at one.

For each row independently draw a uniform planted input and image. Mark the planted input and independently mark every other input with probability $1/N$. Output the image on marks and independent uniform non-image values elsewhere. This gives exactly the challenged random-function law. Compare to an oracle that suppresses marks in every unopened row and uses the real row after a classical opening. In each branch of the comparison computation the marks of still-unopened rows are independent of its state given the images and non-image backgrounds. An opening releases the planted input in both experiments. The expected squared change of a quantum query is at most $4\rho$; the comparison output names an eligible mark with probability at most $\rho$. Telescoping the queries and projecting onto success gives the bound. The classical argument counts first hits and the final guess. Neither argument grants coherent openings.

Theorem 1 uses the actual advantages in its stated games. In particular, a salt-collection estimate that counts only direct primitive queries would be false even for a one-block message. For $m$ distinct labels on that message put $D=2^{256}$ and $a=(D)_m/D^m$, where $(D)_m$ is the falling factorial. All answers are distinct with probability $a$ for independent functions per label, but $a^2$ for iid keys applied to one ideal table: the keys and then their outputs must be distinct. This test has advantage $a(1-a)$ without a single direct oracle query. Proposition 3 bounds an independent static experiment, not the adaptive chosen-setup game of Definition 7.

### 4.3 Direct Adaptive Proof in the Ideal 64-Byte BLAKE3 Compression Function Model

Rather than modeling arbitrary-length keyed BLAKE3 as a monolithic variable-input-length random oracle, we model only BLAKE3's **fixed-input 64-byte compression function**
\[
f_{\mathrm{B3}} : \{0,1\}^{256} \times \{0,1\}^{512} \times \{0,1\}^{64} \times \{0,\dots,64\} \times \{0,1\}^8 \longrightarrow \{0,1\}^{256}
\]
as a random function. Under Construction 1, the adversary receives direct query access to $f_{\mathrm{B3}}(h, m, t, b, d)$ on arbitrary chaining values, blocks, chunk counters, lengths, and flags—exposing BLAKE3's actual internal block and binary tree structure.

Let $V_\ell = \sum_{c=0}^{23} v_c \in [63, 1386]$ be the verifier's Winternitz chain-step sum at layer $\ell$, so verification makes at most $C_{128} = 367 + 5 \cdot 1386 = 7{,}297$ public 128-bit single-compression calls (`06`–`0A`), independent of $|M^*|$. Let $q_c$ be the number of direct compression-function queries to $f_{\mathrm{B3}}$ made by $\mathcal{A}$, and let $\sigma$ be a deterministic upper bound on total $f_{\mathrm{B3}}$ compression evaluations in either experiment for supported byte strings with valid length and chunk counters (including all internal compressions executed by `KeyGen`, the $n = q_s$ signing queries, and final verification).

**Theorem 2 (Direct adaptive classical bound in the ideal $f_{\mathrm{B3}}$ model).** Model BLAKE3's 64-byte compression function $f_{\mathrm{B3}}$ as a random function. For any classical adversary $\mathcal{A}$ making at most $n = q_s \le 2^{40}$ adaptive signing queries (with arbitrary public-history-chosen, frozen, or repeating `opt_rand`) and at most $q_c$ direct queries to $f_{\mathrm{B3}}$ (total compression evaluations capped by $\sigma$),
\[
\mathrm{Adv}^{\mathrm{eu\text{-}cma}}_{f_{\mathrm{B3}}}(\mathcal{A}) \;\le\;
  (q_c + 1)\, B_{1, 2^{-42}}
  + \frac{3 q_c + C_{128} + 135}{2^{128}}
  + \frac{6 n q_c + 4 q_c + 3 n^2 + 6 n + 5 + \binom{\sigma}{2} + (2n + 1) q_c}{2^{256}}.
\]

*Proof.* Compare the real and ideal interfaces in Stage A, then apply the single-oracle estimate to the unconditional ideal experiment.

**Stage A (From ideal $f_{\mathrm{B3}}$ to keyed VIL oracle $\mathcal{O}$).** Consider how Construction 1 invokes $f_{\mathrm{B3}}$:
- All nine fixed-input domains (`01`, `02`, `04`–`0A`) call $f_{\mathrm{B3}}(K, \mathrm{pad}(I), 0, |I|, 27)$ once (`ROOT = 1`, `CHUNK_START = CHUNK_END = KEYED_HASH = 1`).
- `KDF_SALT` (96 bytes) makes two calls under secret $S$: block 0 with flag `17` (`CHUNK_START | KEYED_HASH`, `ROOT = 0`) yielding a hidden 256-bit intermediate chaining value $h_1$, and block 1 with flag `26` (`CHUNK_END | ROOT | KEYED_HASH`) on $h_1$.
- Raw-message `H_SALT` (under $K_{\mathrm{salt}}$) and `H_MSG` (under $K_1$) execute BLAKE3's keyed binary Merkle-tree mode (`KEYED_HASH` set on every block and parent node; chunk blocks with `ROOT = 0`, parent nodes with flag `20` or root flag `28`, single-chunk multi-block roots with flag `26`, and single-block $|M| \le 64$ calls with flag `27`).

Apply Daemen, Mennink and Van Assche, Theorem 1 (random arbitrary function), to the fixed-output restriction. Encode each primitive tuple injectively. In their parameterized mode take the parameter assignment to be the unrestricted 256-bit key $K$. Template $Z(|I|,K)$ places $K$ as frame bits at every chunk start and every parent; continuations instead use a chaining pointer in that field. Thus their ideal input $(I,Z)$ identifies exactly $(K,I)$, including for a single empty block. All queries to the primitive and construction here request just 256 bits. This is a classical comparison, not a quantum mode theorem.

Here are the three template conditions. A proper subtree without the root lacks `ROOT`; one with the root but a missing descendant cannot be complete because the flags determine the number and positions of chaining pointers at each node. An incomplete final tree has a radical: walk the attached nodes in fixed order to the first missing child, taking the CV field at a continuation or the indicated block half at a parent. A key field at a start or parent is never a pointer, even if its value equals a known CV. For formal recognition restrict to extendible canonical final subtrees: chunk positions/counters, lengths, ordered parent geometry, flags, common literal key and zero padding must be consistent with the template. The complete-tree extractor recovers the message from ordered block fragments of the specified lengths and the key from the literal starts/parents; regenerate the template and check it. None of these tests treats a nonzero padding byte as part of a shorter message. Given a candidate byte length the template geometry is fixed; check the attached portion against this geometry and check the visible key literals for equality. For the fixed BLAKE3 byte-length domain, an exhaustive loop over the finitely many allowed lengths is already a constant (albeit impractical) factor times the size of the attached portion; whole candidate trees need not be materialized. No time-tight simulator is claimed here.

Their Algorithm 2 caches by full primitive input and makes at most one ideal query per direct call in the fixed-output restriction. Their theorem charges $\binom{\sigma}{2}/2^{256}$, including a fresh CV that later fills a pending child reference of a previously queried parent; merely counting equal outputs would miss this case. A single classical distinguisher samples the secret key, runs key generation, signing, the forger and verification, sends construction calls to the left interface and forwards direct queries to the right. Its distinguishing advantage bounds the difference in win probabilities; the displayed additional $(2n+1)q_c/2^{256}$ is unnecessary slack.

**Stage B (Adaptive single-oracle bound on $\mathcal{O}$ with $h \le q_c$).** In the unconditional ideal system from Stage A, $\mathcal{A}$ interacts with a single keyed VIL random oracle $\mathcal{O}$ via at most $q_h \le q_c$ direct queries and $n = q_s$ adaptive signing queries:
1. *Typed separation & coupling:* Partition $\mathcal{O}$ into six lazy roles—secret tags (`01`–`03`), raw salt by `opt_rand` identity, public derivation (`04`), one shared raw message table indexed by actual `(K_1, M)`, public subset (`05`), and public trees (`06`–`0A`)—dispatched via an exact-byte parser (rejecting noncanonical encodings; distinct tags cannot alias even if $v = P$ when $\mathrm{PK.root} = 0^n$). Coupling costs $(2n q_c + 4 q_c + \tfrac{3}{2} n^2 + \tfrac{13}{2} n + 5) / 2^{256}$.
2. *Addressed merges:* Construct the honest public graph topologically with independent uniform 128-bit labels on honest payloads and independent background off-payload. Even revealing the fixture for this comparison, each direct or final-verifier off-payload call targets one tweak, costing at most $(q_c + C_{128}) / 2^{128}$.
3. *Hidden states below the disclosure boundary:* Keep the fixture hidden in two separate comparisons; honest signing and its self-check still use the fixture. For FORS, sample leaf secrets independently of their labels, answer external queries at unopened leaves from the background, and install the honest entry when the leaf opens. For WOTS, sample the strict-prefix states independently of one another and of the cut anchor and build the suffix and higher targets from the anchor. Answer external strict-prefix calls from the background. In each comparison silently flag a query that tests the hidden input at its specified tweak. The original and altered answers agree up to the first such hit.

   Suppose the first verifier hit on a strict WOTS prefix is at position $p<p_{\mathrm{cut}}$ **after** the verifier's starting position on that chain. Its preceding step at $p-1$ used an input different from $z_{p-1}$ (otherwise there was an earlier hit) and returned $z_p$. That is an addressed merge already charged in step 2. For the hidden-input case not already charged to a merge or a direct hit, it therefore suffices to test the $5\cdot24=120$ supplied chain starts and the 15 supplied FORS secrets. In each altered computation the indexed input remains uniform while hidden. Counting silent guesses there gives $(q_c+120)/2^{128}$ for WOTS and $(q_c+15)/2^{128}$ for FORS, totaling $(2q_c+135)/2^{128}$. These are unconditional bounds; we do not condition the guess probabilities on the absence of merges or previous hits.
4. *Padded novel-slot table, coverage, and message targets:* Pre-sample $n$ iid uniform pairs $(\widetilde{\mu}_i, \widetilde{X}_i)$ (for which $\alpha = 2^{-42}$ holds exactly) defining opening envelopes across all $n$ slots. Replays consume no slot; novel signing pairs program $(d_i, M_i) \mapsto \widetilde{\mu}_i$ and $(\widetilde{J}_i, K_{\widetilde{J}_i}, \widetilde{\mu}_i) \mapsto \widetilde{X}_i$ up to programming conflicts costing $(3n q_c + 3\binom{n}{2}) / 2^{256}$. Fixing the unconditioned padded table, every first background subset evaluation hits its envelope with probability at most $p(\widetilde{M})$ regardless of query order (costing $(q_c + 1) B_{1, 2^{-42}}$ after averaging), and every first background message evaluation on fresh $M^*$ hits a padded digest with probability at most $n / 2^{256}$ (costing $(q_c + 1) n / 2^{256}$).

Summing Stage A and Stage B yields Theorem 2. $\square$

*Numerical illustration.* At $n = 2^{40}$ signatures and $q_c = 2^{64}$ direct compression-function queries (with $\sigma_{\mathrm{hon}} \approx 2^{60}$ honest signing compressions on 64-byte messages, so $\sigma \approx 2^{64}$), the leading term of Theorem 2 is $(3 + 2^{-2.04})\,2^{-64} \approx 2^{-62.30}$, the fixed 128-bit term is $7{,}432 / 2^{128}$, and the entire 256-bit term—including the $\binom{\sigma}{2}/2^{256} \approx 2^{-129}$ internal chaining-value collision term—is negligible.

### 4.4 Static quantum subset search and a multi-user reduction

**Proposition 3 (Static quantum subset search).** Generate the honest signing transcript classically under the conditional routing premise of Section 4.1, independently of the unprogrammed background subset oracle (with no setup choices informed by that background oracle). Give an adversary the classical transcript and $Q$ quantum superposition queries to the 180-bit XOR oracle for fresh background subset inputs (with no prior side information correlated with that background conditional on the transcript; honest programmed inputs are identical in both hybrids and excluded from scoring). Then
\[
\Pr[\text{static subset win}] \le \min\bigl\{1,\; (2Q + 1)^2 B_{U,\alpha}\bigr\}.
\]

*Proof.* Condition on the classical transcript $T$, fixing $p_* = p(M_U)$ for $T$. If $p_* = 1$ the claim is trivial. Otherwise, for each fresh input $x$ at $(u, j)$, let $p_x \le p_*$ be the density of outputs landing in $\prod_{r=0}^{14} C_r(u, j)$. Sample independent $b_x \sim \mathrm{Bernoulli}(p_x)$ and independent unmarked $G(x)$; set $H(x) = G(x)$ if $b_x = 0$, and sample $H(x)$ uniformly from marked outputs if $b_x = 1$. Then $H$ has the exact random-function law and $G$ is independent of $\{b_x\}$ given $T$. Purifying the $Q$-query computation and telescoping one query at a time against the baseline $G$-computation (whose squared query amplitudes $w_x$ are independent of $\{b_x\}$ given $T, G$) gives squared single-step change at most $4\sum_x w_x b_x$, whose conditional expectation is at most $4p_*$. By Cauchy–Schwarz, $\mathbb{E}\bigl\||\psi_Q^H\rangle - |\psi_Q^G\rangle\bigr\|^2 \le 4Q^2 p_*$. Since the baseline state succeeds against $\{b_x\}$ with probability at most $p_*$, projecting onto marked outputs and applying the root-mean-square triangle inequality yields conditional success probability at most $(\sqrt{p_*} + 2Q\sqrt{p_*})^2 = (2Q + 1)^2 p_*$. Averaging over $T$ at the end and substituting $\mathbb{E}[p_*] \le B_{U,\alpha}$ completes the proof. $\square$

At $n = 2^{40}, \alpha = 2^{-42}$, $(2Q + 1)^2 B_{U,\alpha}$ reaches unity at $2Q + 1 \approx 2^{65.02}$ for $U = 1$ and $2^{59.425}$ for $U = 2^{40}$. The proposition does not allow signing queries interleaved with quantum access to the compression function. Its threshold is not an adaptive EU-CMA work factor.

**Corollary 4 (multi-user lifting with a factor $U$).** Generate $U$ independent honest keys using one shared public primitive. Allow at most $s$ classical signing requests overall and $n$ per key, chosen adaptively; a win names one key and a message fresh for that key. If the adversary succeeds with probability $p$, a single-user forger succeeds with probability $p/U$. This holds for a classical or quantum-accessible public primitive, without corruptions or superposition access to signing.

*Proof.* Before generating any simulated key choose a target index uniformly. Insert the challenge at that index. Locally generate all other keys and run their signers using the same public oracle, not independent per-user copies. Forward target signing requests unmodified. The joint view is the real one for every target choice, including all public-seed and raw-key coincidences. Output the named forgery only when the indices agree, otherwise fail. If $c_{\max}$ caps the raw-message compression count, the single-user algorithm makes at most $(U-1)\,25{,}362{,}431+\min(s,(U-1)n)(955{,}164+3c_{\max})$ additional direct primitive queries, all classical, besides the original adversarial budget. Charge local I/O, simulation and storage as well. Substitution in Theorem 2 yields a classical multi-user bound; the reduction alone supplies no single-user QROM estimate. $\square$

---

## 5. Adaptive multi-user security in the compression QROM

A quantum adversary may query a compression input before it appears in a signature, and revisit it after seeing the signature. The classical mode simulator of Theorem 2 does not answer such queries. Here we work with the compression table itself. At an honest classical evaluation we can move one table cell, even if it is entangled with the adversary, provided all subsequent lookups follow the move. Comparing that operation with taking a fresh cell gives a bound on the cost of making the honest signing slots independent.

**Experiment.** Generate $U\ge1$ independent honest key pairs. Give the adversary all verifying keys, $Q$ quantum XOR queries to one random function on the compression tuples of Section 4.3 with **256-bit** outputs, and adaptive classical `Sign` calls on $(u,\mathrm{opt\_rand},M)$. There are at most $s$ such calls in total and $n\le2^{40}$ per user. A forgery names a user $u$, a message never signed for $u$, and an accepting signature. The same message may have been signed for other users. Signing is atomic; labels may repeat. There are no corruptions, coherent signing queries, or prior advice correlated with the oracle. Messages have valid byte lengths and counters, with $c(|M|)\le c_{\max}$ on all signing requests and the attempted forgery. The theorem bounds queries, not the efficiency of a simulator for arbitrary quantum interfaces.

Use $D=2^{256}$, $N=2^{128}$, $C=7297$, $q=Q+7299+c_{\max}$, and the following deterministic padded budget:
\[
\begin{aligned}
T=8\big(&1+U+Q+25{,}362{,}431 U\\
 &+s(955{,}164+3c_{\max})+7299+c_{\max}\big).
\end{aligned}
\]
The verifier uses at most $C$ tree queries, two structured message queries and $c_{\max}$ raw queries. The sign cap is a conservative bound for the cached algorithm, including the self-check. The factor eight allows separate elementary slots for registering, relocating, reading, forwarding and padding; common local computation does not cost an oracle query. Let $B=B_{U,2^{-42}}$ with $n$ padded slots per user as in Section 4.1. Define
\[
\begin{aligned}
a&=\binom U2/N, & b&=(\tbinom T2+2UT)/D,\\
L&=4q^2/N+(2q+\sqrt C)^2/N+4q^2 B, & e_0&=4\sqrt{T^3/D}.
\end{aligned}
\]

**Theorem 5 (adaptive multi-user EU-CMA, ideal compression QROM).** In the experiment above the forgery probability is at most
\[
\min\left\{1,\quad
  \frac{\binom U2 + 10 q^2}{2^{128}}
  + 5 q^2 B
  + \frac{512 (T + 1)^3}{2^{256}}
\right\}.
\]
More sharply, in terms of $a, b, L, e_0$ defined above, the proof establishes the upper bound
\[
\min\left\{1,\quad a+\frac{400(T+1)^3}{D}
       +\left(\sqrt{\min(1,L+b)}+e_0\right)^2\right\},
\]
from which the displayed three-term summary bound follows algebraically (losing at most a factor of $1.25$). This includes single-user adaptive EU-CMA by setting $U=1$. It is neither a quantum indifferentiability theorem for BLAKE3 nor a bound against the concrete seven-round primitive.

### 5.1 Two events in the real game

The chance that two public seeds coincide is at most $a$. Henceforth generate distinct public seeds. The $P_i$ are then distinct, as are the $v_i$, and $P_i=v_j$ is possible only for $i=j$. Tags still separate the relevant calls in that case.

Log full inputs and outputs of the **honest** compression computations, including final verification and the signing-time digests. On a fresh forgery whose digest repeats one signed for the winning user, compare the two actual raw `H_MSG` evaluations. Unequal root tuples with equal outputs exhibit a full-output collision. At equal tuples compare the producers of their reference fields recursively: at a continuation follow its chaining input, and at a parent follow its ordered block halves. At starts and parents the key field is literal. Without a collision the two finite traces agree to the leaves; their ordered fragments, valid lengths, and hence message bytes agree, contradicting freshness. This argument does not require equal raw keys in advance. A collision finder runs the actual experiment and scans its classical logs; it does not inspect quantum queries or construct the full virtual fixture. For a random function with range size $D$, Chung, Fehr, Huang and Liao, Theorem 5.29 with one query per time step, bounds this event by $400(T+1)^3/D$ (use $(2\exp(1)\sqrt{10}+\sqrt2)^2<400$). It remains to bound fresh acceptance with a digest not signed for the winning user.

### 5.2 An experiment with independent signing slots

The comparison uses three types of compression evaluations:

- **Private entries.** `PRF_PAIR`, `PRF_KEY`, the first `KDF_SALT` block under $S_i$, its last block under the first block's CV, and every `H_SALT` block and parent. A repeat of a logical entry uses its stored full answer.
- **Public entries installed by signing.** On a novel triple $(u,\mathrm{opt\_rand},M)$ these are `KDF_MSG` at $(v_u,R)$, every block and parent of `H_MSG` under the derived key $d$, and `H_SUBSET` at $(v_u,J,K_J,\mu)$. Future external queries at these **full tuples** must return the installed values. Exact replays reuse the signature and do not create a slot.
- **Ordinary evaluations.** These include all public tree hashes. In the comparison, normal lookups use public installations if present, otherwise the ordinary background. They do not consult the private directory. Keep the full 256-bit answers even where the signer uses only half.

Give each seed, salt-KDF intermediate, salt key and raw internal CV a logical identifier. All labels for user $u$ share one first `KDF_SALT` entry, indexed by $(S_u,v_u)$: its 64-byte block consists of `55 03`, 30 zero bytes and $v_u$ (counter 0, flags 17). Reuse that entry without registering or swapping it again. Register the second block by the first block's output identifier and the literal 32-byte `opt_rand` label (counter 0, length 32, flags 26).

For the raw hashes, the `H_SALT` scope is per user and label; the `H_MSG` scope is per user and novel slot. Within a scope reuse an ordinary block by input identifier, literal padded block, counter, length and flags; for a parent use the literal key identifier and the two ordered child identifiers. A chunk start uses the key; a continuation uses its predecessor identifier. Keyed roots have flag 27 for one block, 26 for a multiblock single chunk, and 28 for a parent. The `ROOT` **bit**, not one flag word, separates root from nonroot. Logical salt roots in one scope agree exactly on repeated messages, by descent through their identifiers. In the reference experiment each new entry returns a fresh uniform scratch word. Thus for a novel triple the salt root $R$, public derivation $d$, digest $\mu$ and full subset output $X$ are new independent uniform words. During the message phase obtain $K_J$ from its private entry. Do not perform external queries or background tree work between beginning that phase and installing the subset entry.

The **reserved names** are the numerical encodings of the seeds $S_i$, first salt-KDF CVs, salt keys, raw nonroot CVs, and the $R,d,\mu$ of consumed slots. Intentional reuses are one name. Flag two distinct reserved names with the same encoding, or a reserved name equal to a $P_i$ or $v_i$. Test after each new draw, before its next use, and also when a verifying key first materializes. Off the flags the numerical tuple and logical entry directories agree on reuse: raw scopes have different keys and continuation handles, their parent payloads are ordered, 04 and 05 include $R$ and $\mu$ respectively, and 01, 02 and the first block of 03 under a single seed have disjoint encodings. Tree payloads, secrets and PRF halves need not be numerically distinct. In the reference, key generation uses seed-independent logical PRF answers and the public tree background. Thus the verifying keys are independent of the **reserved-name tape** (not of the tree). There are at most $T$ allocated names. The probability of any flag in the reference is at most $b$ by deferred sampling of independent tapes; one need not test unconsumed slots.

**Relocating a cell.** Purify the ordinary random function by a table with each 256-bit cell initially in the uniform state $|+\rangle$. Keep classical histories and an untouched $|+\rangle$ scratch cell for each new registration. In the real implementation swap the registered ordinary cell $x$ into the scratch at its first logical use. Then read its answer there; on a repeat, do not swap. All subsequent lookups, including quantum lookups at private entries, follow this permutation. More formally, on history $h$, if $V_h$ is the accumulated cell permutation, the lookup satisfies $O_h V_h=V_h O_f$ on every input. Compute and **uncompute** the routing index; retain no hit bit or copy of an adversarial query. Before a flag this is an exact realization of the real oracle, including prior superposition accesses to $x$.

In the reference implementation omit each swap and read the fresh scratch. Ordinary lookups forward at public entries but not private ones. Each experiment stops on **its own** first flag; count a stop as a win, or otherwise score fresh nonrepeat acceptance. For weight estimates extend the reference silently past flags: private interning always uses identifiers, even on a numerical coincidence. Private numerical directory writes and flag bits never control public lookups or logical choices. Resolve conflicts among public installations by a fixed first-entry rule; never install raw public entries under any $P_i$ or $v_i$, and install 04 and 05 only at their declared tags and verifying key. All raw public installations occur after key generation. On **every** history of this silent extension, including after a flag, the signer returns the logical signature and performs its self-check along the logical trace, not by rerunning numerical `Verify` against the sanitized directory. On a good prefix the real self-check retraces the same slot and canonical tree nodes, so the two rules agree. External lookups and final verification still use the numerical interface. A stopped-prefix weight is dominated by the corresponding unrestricted weight on orthogonal classical histories; we do not assume that conditioning on no flag preserves independence.

**Norm estimate.** In the Fourier basis, for each supported configuration $\beta$ of the ordinary table there are at most $T$ nonzero coordinates: a background XOR query changes at most one per basis branch. The union of their locations across configurations need not be small. Skipping a swap on an untouched $|+\rangle$ changes the squared norm by at most four times the weight on $\beta_x\ne0$. Changing a lookup on a set of input tuples costs at most four times its query weight there. There are three cases.

1. At a private registration the chaining field is a selected secret numerical name: $S_i$, the salt-KDF intermediate, a salt key, or a hidden continuation. In the silent reference, conditional on nonencoding logical controls, the private encodings are iid uniform and the *marginal* of the ordinary table, external registers and active public interface is independent of them. Indeed a new logical scratch answer does not read the row named by its encoding; neither $R$ nor a released PRF half is its generating row's name. Every coherent public lookup acts by the same map for each assignment of private encodings. Numeric private ledger and flag records are excluded from the marginal. Induction over these operations proves the invariant. For any $\beta$ at most $T$ words are chaining fields of occupied coordinates. The weight for the selected secret name is therefore at most $T/D$ on average.
2. At an ordinary lookup that differs by private forwarding, query weight on any of the at most $T$ hidden names is at most $T/D$ on average by the same invariant. Previously installed **public** entries are forwarded in both computations; their locations need not be secret.
3. At entry into a novel signing transaction fix the classical request. For a weight estimate resolve $\beta$ at that instant: its projectors commute with reference operations up to and including the subset installation since the message phase does not access the background. At the 04 registration the fresh $R$ occurs injectively in the tuple. At 05 the fresh $\mu$ does also, irrespective of its effect on $J,K_J$. At each raw `H_MSG` block the chaining field is the new $d$ or a local continuation handle from this transaction; geometry and symbolic reuse depend on the request, not the fresh encodings. Thus each registration has mean occupied-cell weight at most $T/D$ against that pre-transaction configuration. No analogous claim is needed for the same public handle after signing. The analysis of a swap requires its *new answer cell* to be untouched; do not presample it as a classical record in this comparison.

Pad the chronological evolution to $T$ elementary opportunities. Telescoping on reference prefixes and applying Cauchy–Schwarz bounds the squared norm difference by $T$ times the sum of the expected squared one-step changes. Sum the first two types chronologically. For the third reindex the nonnegative weights by signing ordinal and intra-call offset: at most $s(2+c_{\max})$ public registration slots, inactive ones costing zero. This is a sum over classical records, not postselection on a future transcript. Even allowing $T$ steps of each type the squared bound is $12T^3/D\le e_0^2$. A common success projector on the recorded outcomes consequently gives
\[
\sqrt{\Pr[\text{stopped real win}]}\le
\sqrt{\Pr[\text{stopped reference win}]}+e_0.
\]
The flag probability bound $b$ is for the reference **only**; $e_0^2$ alone is not an additive probability error.

### 5.3 Three searches in the reference experiment

Now, **after** the comparison, presample all $n$ iid slots per user, including unused ones. This gives the same reference distribution. At each distinct honest public tree tweak sample an independent uniform full output, determine its one honest payload in topological order, and install the output there in an independent fallback table. The row has not previously been used to choose that payload. This is exact joint sampling of the honest fixture and ideal tree rows, not a change to an oracle already seen by the adversary. Repeated visits to a subtree use the same nodes. Signing, including its logical self-check even after a flag, reads only this fixture and its slots. The at most $q$ remaining oracle lookups are those of the adversary and of final numerical verification. Log the classical verifier's tuples **and their computed answers**. Work in the unrestricted, sanitized reference of Section 5.2. All three comparisons below are to this same game, separately.

**Addressed equality.** Fix the fixture. At every off-payload input of a canonical tree row the event that the low half equals the honest low half has independent probability $1/N$. Couple to a background with a different low half at every such input by independent marks of density $1/N$ and conditional sampling of the full outputs. In the no-mark computation the recorded verifier pairs cannot exhibit an off-payload equality. Its expected query weight at marks is at most $1/N$; telescoping costs at most $2q/\sqrt N$ in root-mean-square norm. Projecting onto equality of the recorded answers bounds its real-reference probability by $4q^2/N$.

**Hidden inputs.** Enlarge each user's FORS openings to the envelope from *all* its padded slots. Remove the honest-input override from every strict WOTS prefix row $p<p_{\rm cut}$ and every out-of-envelope FORS leaf row. At these tweaks use only the independent fallback. The altered external computation is independent of the omitted inputs: fix lower-target labels and hence cuts, not predecessor encodings. If $0<p<p_{\rm cut}$ the override producing $z_p$ was removed as well; starts and leaf secrets are independent private halves. Other overrides and signing need the cut anchors, suffixes and authentication labels, not the omitted values. Thus a tuple can guess only one indexed uniform input, and mean differing query weight is at most $1/N$. In the altered computation the logged verifier makes at most $C$ guesses, giving success at most $C/N$. Projection on the recorded guesses and the norm triangle inequality bound the original probability by $(2q+\sqrt C)^2/N$.

**Coverage.** Fix the padded slots and tree labels, not the transcript chosen by the forger. Write $E_{u,J,r}$ for the padded set in FORS tree $r$. A uniform 05 answer at $(u,J)$ has conditional coverage density $d_{u,J}=\prod_{r=0}^{14} (|E_{u,J,r}|/4096)$. If $m$ is the maximum load over all keys and addresses then every $|E_{u,J,r}|\le\min(m,4096)$, so $d_*:=\max_{u,J}d_{u,J}\le p(m)$. Section 4.1 gives $\mathbb E d_*\le B$. Mask the **fallback** at every eligible canonical 05 input to exclude covered answers, including future-slot coordinates before consumption. Couple with independent marks of the corresponding densities; use identical installed patches at consumed slots in both computations. If $d_*=1$ the conditional bound below is trivial. Otherwise a final nonrepeat digest cannot use a consumed 05 patch for that user. Other users' verifying keys differ, and the sanitized raw patches cannot override this cell. Hence the recorded nonrepeat coverage event is impossible in the masked computation. Telescoping and projecting cost at most $4q^2d_*$ in probability. Average this squared estimate to get $4q^2 B$. No independence of the adversary's adaptive signing transcript and its earlier quantum queries is presumed.

By Lemma 1, absent an addressed equality a changed WOTS target forces verification through a strict-prefix edge; a valid preimage there must be the omitted input. Otherwise commitment equality forces the true $K_J$ and all the honest selected leaf images. Either a selected leaf lies outside the envelope and its honest input was guessed, or all selections are covered. This exhausts fresh nonrepeat acceptance in the reference. The three probabilities sum to $L$, so stopped reference success is at most $\min(1,b+L)$. Substituting into the norm inequality and adding the two real-game charges of Section 5.1 establishes the sharp bound of Theorem 5.

To obtain the three-term summary bound, apply $(x+y)^2 \le \frac{7}{6}x^2 + 7y^2$ (Young's inequality with parameter $1/6$) to $(\sqrt{\min(1,L+b)} + e_0)^2$, giving at most $\frac{7}{6}(L+b) + 7 e_0^2$. Since $q = Q + 7{,}299 + c_{\max} \ge 7{,}300$ and $C = 7{,}297$, we have $\sqrt{C} < q/16$, whence
\[
\frac{7}{6}\!\left(4 q^2 + (2q + \sqrt{C})^2\right) \le \frac{7}{6}\!\left(4 + \Bigl(2 + \frac{1}{16}\Bigr)^2\right) q^2 = \frac{14{,}791}{1{,}536}\,q^2 < 10 q^2,
\]
and $\frac{7}{6}\cdot 4 q^2 B = \frac{14}{3} q^2 B \le 5 q^2 B$. Finally, $U \le T$ implies $\binom{T}{2} + 2UT \le \frac{5}{2} T^2$, so
\[
\frac{7}{6}\bigl(\tbinom{T}{2} + 2UT\bigr) + 7\cdot 16 T^3 \le \frac{35}{12} T^2 + 112 T^3 < 112 (T + 1)^3,
\]
and adding $400(T + 1)^3$ gives $512(T + 1)^3$. Combining with $a = \binom{U}{2}/2^{128}$ proves the displayed three-term bound. Moreover, whenever $L + b \le 1$, we have $10q^2/N + 5q^2 B \le \frac{5}{4}L \le \frac{5}{4}(L+b)$, $a \le \frac{5}{4}a$, and $512(T+1)^3 \le \frac{5}{4}\bigl(400(T+1)^3 + 16T^3\bigr)$ (as $12(T+1)^3 \le 20T^3$ for all $T \ge 6$), while $L+b > 1$ makes both bounds equal $1$; hence the three-term bound never exceeds $1.25$ times the sharp bound. This completes the proof of Theorem 5. $\square$

**Scale of the bound.** For messages of at most one compression in the raw hash, $s=n=2^{40}$ and $Q=2^{40}$, the sharp upper bound is at most $2^{-44.83}$ for one key and $2^{-43.85}$ for $U=1024$ keys with the same **total** signing budget (the three-term summary bound gives $2^{-44.51}$ and $2^{-43.53}$, respectively). If all 1024 keys instead sign $2^{40}$ times, the sharp bound gives $2^{-28.70}$ ($2^{-28.40}$ in the three-term form) at that $Q$. For one key at $Q=2^{64}$ both bounds give only one. These are upper bounds on success at specified budgets, not estimates of an attack cost. The total-compression cubic term can render the theorem vacuous for large populations or long messages.

## References

- D. J. Bernstein, A. Hülsing, S. Kölbl, R. Niederhagen, J. Rijneveld, and P. Schwabe. *The SPHINCS+ Signature Framework*. CCS 2019 (full version: https://sphincs.org/data/sphincs+-paper.pdf).
- A. Hülsing and M. Kudinov. *Recovering the Tight Security Proof of SPHINCS+*. ASIACRYPT 2022.
- A. Hülsing, J. Rijneveld, and F. Song. *Mitigating Multi-target Attacks in Hash-Based Signatures*. PKC 2016.
- G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche. *Sufficient Conditions for Sound Tree and Sequential Hashing Modes*. International Journal of Information Security, 13(4):335–353, 2014.
- J. Daemen, B. Mennink, and G. Van Assche. *Sound Hashing Modes of Arbitrary Functions, Permutations, and Block Ciphers*. ToSC 2018(4), 197–228, Theorem 1 and Algorithm 2.
- J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn. *BLAKE3: One Function, Fast Everywhere*. Section 4.3, Mode of Operation.
- D. J. Bernstein, D. Hopwood, A. Hülsing, T. Lange, R. Niederhagen, L. Papachristodoulou, M. Schneider, P. Schwabe, and Z. Wilcox-O'Hearn. *SPHINCS: Practical Stateless Hash-Based Signatures*. EUROCRYPT 2015.
- K.-M. Chung, S. Fehr, Y.-H. Huang, and T.-N. Liao. *On the Compressed-Oracle Technique, and Post-Quantum Security of Proofs of Sequential Work*. EUROCRYPT 2021; arXiv:2010.11658, Theorem 5.29.
- C. H. Bennett, E. Bernstein, G. Brassard, and U. Vazirani. *Strengths and Weaknesses of Quantum Computing*. SIAM Journal on Computing, 26(5):1510–1523, 1997.
