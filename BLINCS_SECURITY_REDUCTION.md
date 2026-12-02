# Security Analysis of BLINCS

## Abstract

We present a complete security reduction for BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`), a stateless hash-based signature scheme built from keyed BLAKE3 for keys limited to at most $q_s \le 2^{40}$ signatures. Following the tweakable-hash-function framework of SPHINCS+, we separate the structural security reduction of the signature scheme from the analysis of the underlying keyed hash calls. Every public 128-bit tree, commitment, leaf, and Winternitz chain evaluation in BLINCS reduces to a single call to BLAKE3's 64-byte compression function $f_{\mathrm{B3}}$ acting as a typed tweakable hash function $\mathrm{Th}$ on 128-bit inputs ($F$) and 256-bit inputs ($H$), eliminating multi-block 128-bit tree hashes altogether. In addition, omitting the message randomizer $R$ from the FORS subset hash and committing to a per-address subset key $K_J$ replaces interleaved target subset resilience (ITSR) with an unrouted target subset resilience notion (`u-tsr`).

We first prove a concrete standard-model EU-CMA reduction for BLINCS (Theorem 1) in terms of the pseudorandomness of a joint 256-bit-output `PRF` and the salt-hash collection `PRF_salt`, chosen-key `m-etcr` of `H_msg`, chosen-setup `u-tsr` of `(H_msg, H_sub)`, and the tweakable-hash properties `sm-tcr`, `sm-ud`, `sm-ow`, and `sm-ow-open` of `Th` and `F`. Crucially, because signing never reveals any Winternitz cut predecessor $z_{p_{\mathrm{cut}}-1}$ (nor $z_{62}$ on unused keys), the entire five-layer hypertree reduces at factor 1 to plain multi-target one-wayness (`sm-ow`), while FORS reduces at factor 1 to selective-opening multi-target one-wayness (`sm-ow-open`), eliminating both the decisional second-preimage assumption (`sm-dspr`) and its unproven multi-target quantum conjecture. We then give one-sided generic upper bounds, an exact-rational maximum-load occupancy bound ($-\log_2 B_{1,2^{-42}} \ge 130.04$ per fresh granted-address subset trial), a direct adaptive proof in the **ideal 64-byte BLAKE3 compression function model** (Theorem 2, tying the nine single-block domains and `KDF_SALT` directly to $f_{\mathrm{B3}}$ and lifting raw-message `H_SALT`/`H_MSG` via BLAKE3's BDPA tree-hashing indifferentiability), and a static quantum subset-search bound (Proposition 3).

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

Notice why replacing `sm-dspr` + `3·sm-tcr(F)` with `sm-ow` and `sm-ow-open` is strictly cleaner: both are pure preimage-search (one-wayness) games, neither involves the decisional `SPexists` predicate, both enter Theorem 1 with coefficient **1**, and both enjoy **proved** (not merely conjectured) quantum multi-target upper bounds $O((Q + 1)^2 / 2^n)$ in ideal models.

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
  + d(w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi_6, q_{3,\mathrm{wots}}) \\
& + \mathrm{InSec}^{\mathrm{sm\text{-}ow}}(F; \xi_{7a}, q_{3,\mathrm{wots}})
  + \mathrm{InSec}^{\mathrm{sm\text{-}ow\text{-}open}}(F; \xi_{7b}, q_{3,\mathrm{fors}}, 15 q_s),
\end{aligned}
\]
where:
- writing $N_{\mathrm{wots}} = \sum_{\ell=0}^{d-1} 2^{h - \sum_{j < \ell} h_j}$ for the total number of Winternitz keys across all five layers, the target and query counts satisfy
  \[
  \begin{aligned}
  q_1 &\le 2^h(kt/2 + 1) + N_{\mathrm{wots}}\cdot \mathrm{len}/2 + q_s, \\
  q_{3,\mathrm{fors}} &= 2^h kt, \qquad q_{3,\mathrm{wots}} = N_{\mathrm{wots}}\cdot \mathrm{len}(w - 1), \\
  q_2 &< q_{3,\mathrm{fors}} + q_{3,\mathrm{wots}} + 2^h\bigl(k(t-1) + 15\bigr) + 24 N_{\mathrm{wots}};
  \end{aligned}
  \]
- each reduction running time is $\xi_i = \xi + \tau_i$, where $\tau_1, \tau_2, \tau_3$ bound normal key-generation, $q_s$-query signing simulation, and verification work (about $2.54 \times 10^7 + 9.52 \times 10^5 q_s$ primitive evaluations), $\tau_4$ additionally includes representing and evaluating the frozen map $K : \{0,1\}^h \to \{0,1\}^n$ ($\tau_4 = O(2^h)$ for an explicit table), and $\tau_5, \tau_6, \tau_{7a}, \tau_{7b}$ include constructing and storing the virtual $F/H$ structure of size $q_2$ (on the order of $2^{59}$ public primitive evaluations for $h = 42$; for Claim 6, $\tau_6 = \max_{\ell, r} \tau_{\ell, r}$).

*Remark on virtual-tree time vs. visited-only descent.* Just as in Theorem 17 of SPHINCS+ (CCS 2019), the two-stage non-adaptive games `sm-tcr`, `sm-ud`, `sm-ow`, and `sm-ow-open` require stage 1 to commit to tweaks before learning $P$, yielding concrete virtual-structure times $\xi_5, \xi_6, \xi_{7a}, \xi_{7b} = \xi + O(2^{59})$ for fixed $h = 42$. Section 3.1 also states the **top-down visited-only** variant of Lemma 1, proving that any forgery touching an unused Winternitz key stops immediately at that visited layer (never descending into unvisited subtrees), which removes the $2^{42}$ dependence entirely whenever tweak submission is online or in the ideal compression function model of Section 4.3.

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

**Corollary 1 (Visited-only top-down termination).** Define the *visited structure* $\mathcal{V}_{\mathrm{vis}}$ to contain only the layer-4 top tree (built at `KeyGen`) plus the FORS forests and lower subtrees ($\ell = 0..3$) touched by the $q_s$ signing queries (at most $2.54 \times 10^7 + 9.46 \times 10^5 q_s$ public tweaks). Whenever top-down descent from $\mathrm{PK.root}$ reaches a Winternitz key $(\ell, i^*)$ in $\mathcal{V}_{\mathrm{vis}}$ that was **never used to sign**, every valid 16-byte target $x_S$ has $\sum_{c=0}^{23} v_c(x_S) \ge 63 > 0$, so the first chain $c$ with $v_c(x_S) \ge 1$ immediately produces a preimage $x'$ of the honest endpoint $z_{63} = F_{P, T_{62}}(z_{62})$ (where $z_{62}$ was never revealed), **without descending into any unvisited child subtree or referencing $x_{\mathrm{can}}$**. Thus every accepted fresh-message forgery witnesses a collision or preimage entirely inside $\mathcal{V}_{\mathrm{vis}}$ (or `msgTarget` / `subsetCover`).

*Mechanization note.* The abstract deterministic classification of Lemma 1 (relying only on the real cut-predecessor edge and real suffix, so it holds identically in `GAME.6` below) is machine-checked in Lean 4.36.0 (`ufors_fresh_message_classification`, using `honestHtOfSecrets` and `honestForsOfSecrets`, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound`).

### 3.2 Sequence of Games and Proof of Theorem 1

We bound the EU-CMA success probability of any time-$\xi$ adversary $\mathcal{A}$ making at most $q_s$ signing queries via the following sequence of games:

- **`GAME.0`:** The real EU-CMA experiment for BLINCS.
- **`GAME.1`:** Identical to `GAME.0`, except that all outputs of the joint $\kappa$-bit-output $\mathrm{PRF}(\mathrm{SK.seed}, \cdot)$ are replaced by truly random independent $\kappa$-bit strings (split into two independent $n$-bit halves for `PRF_PAIR`, truncated to $n$ bits for `PRF_KEY`, and used in full for `KDF_SALT`).
- **`GAME.2`:** Identical to `GAME.1`, except that the salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$ is replaced by independent random functions per distinct $\mathrm{opt\_rand}$ label (consistent on repeated `(opt_rand, M)` queries).
- **`GAME.3`:** Identical to `GAME.2`, except that $\mathcal{A}$ is declared lost if its accepted fresh-message forgery triggers `msgTarget` ($\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$).
- **`GAME.4`:** Identical to `GAME.3`, except that $\mathcal{A}$ is declared lost if its accepted fresh-message forgery triggers `subsetCover` (fresh $\mu^*$, honest $K^* = K_{J^*}$, and all 15 selected FORS leaves previously opened at $J^*$).
- **`GAME.5`:** Identical to `GAME.4`, except that $\mathcal{A}$ is declared lost if the verification trace of $(M^*, \sigma^*)$ contains any second preimage for an honest virtual-tree input to $H$ (`NODE`, `WOTS_OTK_NODE`, `H_COMMIT_NODE`) or to $F$ at a Winternitz suffix position $p \ge p_{\mathrm{cut}}$.
- **`GAME.5`$(\ell, r)$** ($\ell = 0, \dots, d-1$ bottom-up; $r = 0, \dots, w - 2$): Define `GAME.5`$(0, 0) :=$ `GAME.5` and `GAME.5`$(\ell, 0) :=$ `GAME.5`$(\ell - 1, w - 2)$ for $\ell > 0$. For each layer $\ell$ and step $r \in \{1, \dots, w - 2\}$, `GAME.5`$(\ell, r)$ modifies `GAME.5`$(\ell, r-1)$ by replacing, for every layer-$\ell$ Winternitz chain with $p_{\mathrm{cut}} \ge r + 1$, the state $z_r = F_{P, T_{r-1}}(z_{r-1})$ with a fresh uniform string $z_r \leftarrow_R \{0,1\}^n$ (computing $z_{r+1}, \dots, z_{63}$ forward from $z_r$; chains with $p_{\mathrm{cut}} \le r$ keep their `GAME.5`$(\ell, r-1)$ law). The winning predicate is the `GAME.5` predicate evaluated against the current hybrid's simulated fixture. At the end of layer $\ell$ (`GAME.5`$(\ell, w-2)$), every layer-$\ell$ chain with $p_{\mathrm{cut}} \ge 1$ has a freshly uniform, never-revealed cut predecessor $z_{p_{\mathrm{cut}}-1} \leftarrow_R \{0,1\}^n$ with cut anchor $z_{p_{\mathrm{cut}}} = F_{P, T_{p_{\mathrm{cut}}-1}}(z_{p_{\mathrm{cut}}-1})$ (and every chain with $p_{\mathrm{cut}} = 0$ has uniform $z_0$ and its full real suffix). Set `GAME.6` $:=$ `GAME.5`$(d-1, w-2)$.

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

**Claim 6.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.5}}(\mathcal{A})\bigr| \le d(w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi_6, q_{3,\mathrm{wots}})$.

*Proof.* For adjacent hybrids `GAME.5`$(\ell, r-1)$ and `GAME.5`$(\ell, r)$ ($\ell \in [0, d-1]$, $r \in [1, w-2]$), construct an `sm-ud` distinguisher $M_{\ell, r}^{\mathcal{A}}$ against $F$ running in time $\xi_{\ell, r} \le \xi_6$:
1. In stage 1 (before learning $P$), submit all distinct tweaks for layer $\ell$, chain position $p = r - 1$ (at most $q_{3,\mathrm{wots}}$ tweaks in $\mathcal{T}_F$). Receive $P \in \mathcal{P}$ and challenge outputs $\{y_{\ell, i, c}\}$.
2. Using $P$, build FORS trees, commitments, and lower layers $0, \dots, \ell - 1$ according to `GAME.5`$(\ell, 0)$, fixing every layer-$\ell$ canonical target $x_{\mathrm{can}}^{(\ell)}$ and cut $p_{\mathrm{cut}}$ (conditionally independent of the hidden layer-$\ell$ `sm-ud` inputs given $P$).
3. For each layer-$\ell$ chain $(\ell, i, c)$: if $p_{\mathrm{cut}} \le r$, ignore $y_{\ell, i, c}$ and generate the chain identically to `GAME.5`$(\ell, r-1)$; if $p_{\mathrm{cut}} \ge r + 1$, set $z_r := y_{\ell, i, c}$ and compute $z_{r+1}, \dots, z_{63}$ using $P$. Finish layers $\ell, \dots, d-1$, form $v$, run $\mathcal{A}(v)$, and answer signing queries (signing never requires $z_{r-1}$ when $p_{\mathrm{cut}} \ge r + 1$).
4. Evaluate the `GAME.5` winning predicate **on the simulated fixture** and output 1 iff $\mathcal{A}$ wins.

When $b = 0$, $M_{\ell, r}^{\mathcal{A}}$ simulates `GAME.5`$(\ell, r-1)$; when $b = 1$, it simulates `GAME.5`$(\ell, r)$. Summing over all $d(w - 2)$ transitions proves the claim. $\square$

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
   - Whenever $(M^*, \sigma^*)$ wins `GAME.6` and triggers $E_{\mathrm{wots}}$, extract the verifier's state $x'$ at position $p_{\mathrm{cut}} - 1$ and the index $j$ of tweak $T_{\ell, i, c, p_{\mathrm{cut}}-1}$, and output $(j, x')$. Since $F_{P, T_j}(x') = z_{p_{\mathrm{cut}}} = y_j$, $M_{7a}^{\mathcal{A}}$ wins `sm-ow` with probability $\Pr[E_{\mathrm{wots}}]$.

2. **Bounding $\Pr[E_{\mathrm{fors}}]$ via `sm-ow-open`:** Construct an `sm-ow-open` adversary $M_{7b}^{\mathcal{A}}$ running in time $\xi_{7b} = \xi + \tau_{7b}$:
   - In stage 1, submit all $q_{3,\mathrm{fors}} = 2^h kt$ distinct FORS leaf tweaks $T_{J, g} \in \mathcal{T}_F$. Receive $P \in \mathcal{P}$, challenge images $\{y_{J, g}\}$, and oracle $\mathrm{Open}(\cdot)$ (budget $15 q_s$).
   - Sample all address keys $K_J \leftarrow_R \{0,1\}^n$ locally; compute all FORS Merkle trees and commitments directly from $\{y_{J, g}\}$ using $P$; construct all five Winternitz layers locally according to `GAME.6`'s distribution using $P$.
   - Run $\mathcal{A}(v)$. On each signing query selecting 15 FORS leaves $(J_i, g_r)$, call $\mathrm{Open}(J_i, g_r)$ to obtain $s_{J_i, g_r}$ (caching exact replays and repeated leaf openings, so at most $15 q_s$ calls to $\mathrm{Open}$ are made) and complete the signature honestly. The view of $\mathcal{A}$ matches `GAME.6` identically.
   - Whenever $(M^*, \sigma^*)$ wins `GAME.6` and triggers $E_{\mathrm{fors}}$, identify the unopened FORS leaf $(J^*, g)$ (never queried to $\mathrm{Open}$) and output $(j, s')$, where $j$ is the index of $T_{J^*, g}$ and $s'$ is the supplied secret. Since $j \notin S_{\mathrm{open}}$ and $F_{P, T_j}(s') = y_j$, $M_{7b}^{\mathcal{A}}$ wins `sm-ow-open` with probability $\Pr[E_{\mathrm{fors}}]$.

By a union bound, $\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) \le \Pr[E_{\mathrm{wots}}] + \Pr[E_{\mathrm{fors}}]$, proving Claim 7. Combining Claims 1–7 completes the proof of Theorem 1. $\square$

---

## 4. Generic Bounds and Ideal Compression Function Analysis

We now state one-sided generic upper bounds for the standard-model notions of Theorem 1, derive the exact-rational maximum-load occupancy bound, and prove a direct adaptive bound in the **ideal 64-byte BLAKE3 compression function model**—strictly weaker and closer to concrete BLAKE3 than modeling arbitrary-length keyed BLAKE3 as a monolithic variable-input-length random oracle.

### 4.1 Exact-Rational Maximum-Load Occupancy Bound

Consider $U$ independent keys and at most $n = q_s$ novel draws per key satisfying the **conditional routing premise**: conditional on the preceding history of novel draws, the probability that the next draw hits any fixed bottom address $J \in \{0,1\}^{42}$ is at most $\alpha$. Let $M_U$ be the maximum load over all $U \cdot 2^{42}$ bottom addresses.

*(Scope of $\alpha = 2^{-42}$.)* In live signing histories under an ideal hash, querying the same message $M$ under two distinct salt labels has conditional probability $2^{-\kappa} + (1 - 2^{-\kappa})2^{-42} > 2^{-42}$ of repeating the first address (via an accidental salt collision), and public prequeries can introduce coupling conflicts. In Theorem 2 below, the exact $\alpha = 2^{-42}$ occupancy bound is applied strictly to the **iid padded novel-slot table**, after charging all salt-collision and programming conflicts separately in the $2^{-256}$ ledger.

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

### 4.2 One-Sided Generic Upper Bounds (No Unproven `dspr` Conjecture)

In an ideal model for keyed single-compression $f_{\mathrm{B3}}$ ($n = 128$, $\kappa = 256$), every property in Theorem 1 has a **proved** one-sided generic upper bound against $q$ classical or $Q$ quantum queries (no unproven quantum `dspr` conjecture remains):

| Model | `PRF` ($\kappa$-bit key) | `PRF_salt` ($q_s$ keys) | `sm-tcr` / `sm-ud` | `sm-ow` / `sm-ow-open` | `m-etcr` | `u-tsr` (static bg.) |
|---|---|---|---|---|---|---|
| Classical ($q$) | $\le q/2^\kappa$ | $\le q_s q/2^\kappa$ | $O\bigl((q + 1)/2^n\bigr)$ | $O\bigl((q + 1)/2^n\bigr)$ | $O\bigl((q + 1) q_s / 2^\kappa\bigr)$ | $\le (q + 1)\, B_{1, 2^{-42}}$ |
| Quantum ($Q$) | $O\bigl((Q+1)^2/2^\kappa\bigr)$ | $O\bigl(q_s (Q+1)^2/2^\kappa\bigr)$ | $O\bigl((Q + 1)^2 / 2^n\bigr)$ | $O\bigl((Q + 1)^2 / 2^n\bigr)$ | $O\bigl((Q + 1)^2 q_s / 2^\kappa\bigr)$ | $\le \min\bigl\{1,\; (2Q + 1)^2 B_{1, 2^{-42}}\bigr\}$ |

*(Note: For `sm-ow-open`, because inputs $x_1, \dots, x_p$ are independent and tweaks $T_i$ are distinct, opening $x_i$ for $i \in S_{\mathrm{open}}$ reveals zero information about $x_j$ for any $j \notin S_{\mathrm{open}}$ in the ideal model; thus its classical and quantum multi-target search bounds match plain `sm-ow`, $O((q+1)/2^n)$ classically and $O((Q+1)^2/2^n)$ quantumly via Zhandry / Hülsing–Rijneveld–Song.)*

### 4.3 Direct Adaptive Proof in the Ideal 64-Byte BLAKE3 Compression Function Model

Rather than modeling arbitrary-length keyed BLAKE3 as a monolithic variable-input-length random oracle, we model only BLAKE3's **fixed-input 64-byte compression function**
\[
f_{\mathrm{B3}} : \{0,1\}^{256} \times \{0,1\}^{512} \times \{0,1\}^{64} \times \{0,\dots,64\} \times \{0,1\}^8 \longrightarrow \{0,1\}^{256}
\]
as a random function. Under Construction 1, the adversary receives direct query access to $f_{\mathrm{B3}}(h, m, t, b, d)$ on arbitrary chaining values, blocks, chunk counters, lengths, and flags—exposing BLAKE3's actual internal block and binary tree structure.

Let $V_\ell = \sum_{c=0}^{23} v_c \in [63, 1386]$ be the verifier's Winternitz chain-step sum at layer $\ell$, so verification makes at most $C_{128} = 367 + 5 \cdot 1386 = 7{,}297$ public 128-bit single-compression calls (`06`–`0A`), independent of $|M^*|$. Let $q_c$ be the number of direct compression-function queries to $f_{\mathrm{B3}}$ made by $\mathcal{A}$, and let $\sigma = q_c + \sigma_{\mathrm{hon}}$ be the total number of $f_{\mathrm{B3}}$ compression evaluations across the entire experiment (including all internal compressions executed by `KeyGen`, the $n = q_s$ signing queries, and final verification).

**Theorem 2 (Direct adaptive classical bound in the ideal $f_{\mathrm{B3}}$ model).** Model BLAKE3's 64-byte compression function $f_{\mathrm{B3}}$ as a random function. For any classical adversary $\mathcal{A}$ making at most $n = q_s \le 2^{40}$ adaptive signing queries (with arbitrary public-history-chosen, frozen, or repeating `opt_rand`) and at most $q_c$ direct queries to $f_{\mathrm{B3}}$ (total compression evaluations $\sigma = q_c + \sigma_{\mathrm{hon}}$),
\[
\mathrm{Adv}^{\mathrm{eu\text{-}cma}}_{f_{\mathrm{B3}}}(\mathcal{A}) \;\le\;
  (q_c + 1)\, B_{1, 2^{-42}}
  + \frac{3 q_c + C_{128} + 135}{2^{128}}
  + \frac{6 n q_c + 4 q_c + 3 n^2 + 6 n + 5 + \binom{\sigma}{2} + (2n + 1) q_c}{2^{256}}.
\]

*Proof.* The proof proceeds in two clean stages: first lifting $f_{\mathrm{B3}}$ to a keyed variable-input-length random oracle $\mathcal{O}$ via BLAKE3's binary tree-hashing indifferentiability, and then applying our five-step adaptive single-oracle bound.

**Stage A (From ideal $f_{\mathrm{B3}}$ to keyed VIL oracle $\mathcal{O}$).** Consider how Construction 1 invokes $f_{\mathrm{B3}}$:
- All nine fixed-input domains (`01`, `02`, `04`–`0A`) call $f_{\mathrm{B3}}(K, \mathrm{pad}(I), 0, |I|, 27)$ once (`ROOT = 1`, `CHUNK_START = CHUNK_END = KEYED_HASH = 1`).
- `KDF_SALT` (96 bytes) makes two calls under secret $S$: block 0 with flag `17` (`CHUNK_START | KEYED_HASH`, `ROOT = 0`) yielding a hidden 256-bit intermediate chaining value $h_1$, and block 1 with flag `26` (`CHUNK_END | ROOT | KEYED_HASH`) on $h_1$.
- Raw-message `H_SALT` (under $K_{\mathrm{salt}}$) and `H_MSG` (under $K_1$) execute BLAKE3's keyed binary Merkle-tree mode (`KEYED_HASH` set on every block and parent node; chunk blocks with `ROOT = 0`, parent nodes with flag `20` or root flag `28`, single-chunk multi-block roots with flag `26`, and single-block $|M| \le 64$ calls with flag `27`).

By Bertoni, Daemen, Peeters, and Van Assche (IJIS 2014, verified for BLAKE3's tree mode in Section 5.1 of the BLAKE3 specification), BLAKE3's keyed mode satisfies **tree-decodability**, **message-completeness**, and **final-node separation**: the root flag (`ROOT = 1`) appears exclusively at the final compression of a hash evaluation, every chunk length $b$, chunk counter $t$, and `PARENT` / `CHUNK_START` / `CHUNK_END` flag encodes the tree geometry unambiguously, and no internal non-root compression can alias a root compression. Build the standard BDPA indifferentiability simulator $\mathcal{S}^{\mathcal{O}}$ answering direct $f_{\mathrm{B3}}(h, m, t, b, d)$ queries:
- For any non-root query (`ROOT = 0`), return a lazily sampled uniform 256-bit string and record the tree edge $(h, m, t, b, d) \mapsto h_{\mathrm{out}}$.
- For any root query (`ROOT = 1` with `KEYED_HASH = 1`), trace backward through recorded non-root edges to check whether the query decodes uniquely to a complete valid BLAKE3 keyed tree for some $(K, I)$ (for flag `27` and $t = 0$, this decodes immediately to the single-block message $I = m[0:b)$ under key $K = h$). If it decodes uniquely, query $\mathcal{O}(K, I)$ (at most one query to $\mathcal{O}$ per direct query to $f_{\mathrm{B3}}$, so $q_h \le q_c$) and return the result; otherwise return a lazily sampled uniform 256-bit string.

The simulation deviates from the real ideal-$f_{\mathrm{B3}}$ experiment only if: (i) two distinct compression calls across the $\sigma$ total evaluations produce an internal 256-bit chaining-value collision (or an internal non-root output hits a root/key chaining value), probability at most $\binom{\sigma}{2} / 2^{256}$; or (ii) a direct adversary query guesses one of the at most $n$ hidden `KDF_SALT` intermediate chaining values $h_1$ or secret `KDF_SALT` / `H_SALT` keys before exposure, bounded conservatively by $(2n + 1) q_c / 2^{256}$ (including the `KDF_SALT` hidden block-1 state).

**Stage B (Adaptive single-oracle bound on $\mathcal{O}$ with $h \le q_c$).** Conditioned on no Stage-A deviation, $\mathcal{A}$ interacts with a single keyed VIL random oracle $\mathcal{O}$ via at most $q_h \le q_c$ direct queries and $n = q_s$ adaptive signing queries:
1. *Typed separation & coupling:* Partition $\mathcal{O}$ into six lazy roles—secret tags (`01`–`03`), raw salt by `opt_rand` identity, public derivation (`04`), one shared raw message table indexed by actual `(K_1, M)`, public subset (`05`), and public trees (`06`–`0A`)—dispatched via an exact-byte parser (rejecting noncanonical encodings; distinct tags cannot alias even if $v = P$ when $\mathrm{PK.root} = 0^n$). Coupling costs $(2n q_c + 4 q_c + \tfrac{3}{2} n^2 + \tfrac{13}{2} n + 5) / 2^{256}$.
2. *Addressed merges:* Construct the honest public graph topologically with independent uniform 128-bit labels on honest payloads and independent background off-payload. Even revealing the fixture for this comparison, each direct or final-verifier off-payload call targets one tweak, costing at most $(q_c + C_{128}) / 2^{128}$.
3. *Hidden states below the disclosure boundary:* In separate comparisons keeping the fixture hidden (while honest internal signing and self-checks read the honest fixture), sample unopened FORS secrets independently of their labels and sample strict-prefix Winternitz states $z_0, \dots, z_{p_{\mathrm{cut}}-1}$ independently of cut anchors $z_{p_{\mathrm{cut}}}$ (so higher cuts do not depend on omitted strict prefixes). Silently flagging external guesses across $q_c$ direct queries, $15$ final FORS secrets, and $5 \cdot 24 = 120$ final chain starts costs at most $(2 q_c + 135) / 2^{128}$.
4. *Padded novel-slot table, coverage, and message targets:* Pre-sample $n$ iid uniform pairs $(\widetilde{\mu}_i, \widetilde{X}_i)$ (for which $\alpha = 2^{-42}$ holds exactly) defining opening envelopes across all $n$ slots. Replays consume no slot; novel signing pairs program $(d_i, M_i) \mapsto \widetilde{\mu}_i$ and $(\widetilde{J}_i, K_{\widetilde{J}_i}, \widetilde{\mu}_i) \mapsto \widetilde{X}_i$ up to programming conflicts costing $(3n q_c + 3\binom{n}{2}) / 2^{256}$. Fixing the unconditioned padded table, every first background subset evaluation hits its envelope with probability at most $p(\widetilde{M})$ regardless of query order (costing $(q_c + 1) B_{1, 2^{-42}}$ after averaging), and every first background message evaluation on fresh $M^*$ hits a padded digest with probability at most $n / 2^{256}$ (costing $(q_c + 1) n / 2^{256}$).

Summing Stage A and Stage B yields Theorem 2. $\square$

*Numerical illustration.* At $n = 2^{40}$ signatures and $q_c = 2^{64}$ direct compression-function queries (with $\sigma_{\mathrm{hon}} \approx 2^{60}$ honest signing compressions on 64-byte messages, so $\sigma \approx 2^{64}$), the leading term of Theorem 2 is $(3 + 2^{-2.04})\,2^{-64} \approx 2^{-62.30}$, the fixed 128-bit term is $7{,}432 / 2^{128}$, and the entire 256-bit term—including the $\binom{\sigma}{2}/2^{256} \approx 2^{-129}$ internal chaining-value collision term—is negligible.

### 4.4 Static Quantum Subset-Search Bound and Open Quantum Questions

**Proposition 3 (Static quantum subset search).** Generate the honest signing transcript classically under the conditional routing premise of Section 4.1, independently of the unprogrammed background subset oracle (with no setup choices informed by that background oracle). Give an adversary the classical transcript and $Q$ quantum superposition queries to the 180-bit XOR oracle for fresh background subset inputs (with no prior side information correlated with that background conditional on the transcript; honest programmed inputs are identical in both hybrids and excluded from scoring). Then
\[
\Pr[\text{static subset win}] \le \min\bigl\{1,\; (2Q + 1)^2 B_{U,\alpha}\bigr\}.
\]

*Proof.* Condition on the classical transcript $T$, fixing $p_* = p(M_U)$ for $T$. If $p_* = 1$ the claim is trivial. Otherwise, for each fresh input $x$ at $(u, j)$, let $p_x \le p_*$ be the density of outputs landing in $\prod_{r=0}^{14} C_r(u, j)$. Sample independent $b_x \sim \mathrm{Bernoulli}(p_x)$ and independent unmarked $G(x)$; set $H(x) = G(x)$ if $b_x = 0$, and sample $H(x)$ uniformly from marked outputs if $b_x = 1$. Then $H$ has the exact random-function law and $G$ is independent of $\{b_x\}$ given $T$. Purifying the $Q$-query computation and telescoping one query at a time against the baseline $G$-computation (whose squared query amplitudes $w_x$ are independent of $\{b_x\}$ given $T, G$) gives squared single-step change at most $4\sum_x w_x b_x$, whose conditional expectation is at most $4p_*$. By Cauchy–Schwarz, $\mathbb{E}\bigl\||\psi_Q^H\rangle - |\psi_Q^G\rangle\bigr\|^2 \le 4Q^2 p_*$. Since the baseline state succeeds against $\{b_x\}$ with probability at most $p_*$, projecting onto marked outputs and applying the root-mean-square triangle inequality yields conditional success probability at most $(\sqrt{p_*} + 2Q\sqrt{p_*})^2 = (2Q + 1)^2 p_*$. Averaging over $T$ at the end and substituting $\mathbb{E}[p_*] \le B_{U,\alpha}$ completes the proof. $\square$

At $n = 2^{40}, \alpha = 2^{-42}$, $(2Q + 1)^2 B_{U,\alpha}$ reaches unity at $2Q + 1 \approx 2^{65.02}$ for $U = 1$ and $2^{59.425}$ for $U = 2^{40}$. Extending Theorem 2 and Proposition 3 to a full **adaptive QROM** EU-CMA proof (with quantum superposition access to $f_{\mathrm{B3}}$ interleaved with adaptive classical signing queries) and to **multi-user EU-CMA** (accounting for cross-user raw keys and $\binom{U}{2}/2^{128}$ public-seed collisions) remains open.

---

## References

- D. J. Bernstein, A. Hülsing, S. Kölbl, R. Niederhagen, J. Rijneveld, and P. Schwabe. *The SPHINCS+ Signature Framework*. CCS 2019 (full version: https://sphincs.org/data/sphincs+-paper.pdf).
- A. Hülsing and M. Kudinov. *Recovering the Tight Security Proof of SPHINCS+*. ASIACRYPT 2022.
- A. Hülsing, J. Rijneveld, and F. Song. *Mitigating Multi-target Attacks in Hash-Based Signatures*. PKC 2016.
- G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche. *Sufficient Conditions for Sound Tree and Sequential Hashing Modes*. International Journal of Information Security, 13(4):335–353, 2014.
- J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn. *BLAKE3: One Function, Fast Everywhere*. 2021 specification (Section 5.1, Tree Hashing Indifferentiability).
- D. J. Bernstein, D. Hopwood, A. Hülsing, T. Lange, R. Niederhagen, L. Papachristodoulou, M. Schneider, P. Schwabe, and Z. Wilcox-O'Hearn. *SPHINCS: Practical Stateless Hash-Based Signatures*. EUROCRYPT 2015.
- C. H. Bennett, E. Bernstein, G. Brassard, and U. Vazirani. *Strengths and Weaknesses of Quantum Computing*. SIAM Journal on Computing, 26(5):1510–1523, 1997.
