# Security Analysis of BLINCS

## Abstract

We present a complete security reduction for BLINCS (`BLINCS-BLAKE3-q40-7-7-7-7-14`), a stateless hash-based signature scheme built from keyed BLAKE3 for keys limited to at most $q_s \le 2^{40}$ signatures. Following the tweakable-hash-function framework of SPHINCS+, we separate the structural security reduction of the signature scheme from the analysis of the underlying keyed hash calls. Every public 128-bit tree, commitment, leaf, and Winternitz chain evaluation in BLINCS reduces to a single-compression tweakable hash function $\mathrm{Th}$ instantiated on 128-bit inputs ($F$) and 256-bit inputs ($H$), eliminating multi-block tree hashes altogether. In addition, omitting the message randomizer $R$ from the FORS subset hash and committing to a per-address subset key $K_J$ replaces interleaved target subset resilience (ITSR) with a simpler unrouted target subset resilience notion (`u-tsr`).

We first prove a standard-model EU-CMA reduction for BLINCS in terms of the pseudorandomness of `PRF` and `PRF_salt`, extended target collision resistance of `H_msg`, unrouted target subset resilience of `(H_msg, H_sub)`, and the tweakable-hash properties `sm-tcr`, `sm-ud`, and `sm-dspr` of `F` and `H`, incorporating a bottom-up undetectability hybrid over the Winternitz chains so that preimage targets are uniformly distributed. We then evaluate generic attacks against each building block, establish an exact-rational maximum-load bound for `u-tsr` ($-\log_2 B_{1,2^{-42}} \ge 130.04$ per fresh subset trial), and give a direct single-oracle adaptive classical random-oracle proof that avoids virtual-tree setup overhead and chain-length hybrid losses, alongside a static quantum subset-search bound.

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

The verifying key is $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root}) \in \{0,1\}^\kappa$, and the public parameter for tweakable hashing is $P = (\mathrm{PK.seed} \parallel 0^n) \in \{0,1\}^\kappa$.

### 1.2 Abstract Cryptographic Components

BLINCS uses five primitives:

1. **Tweakable hash function $\mathrm{Th}$:** A family of functions $\mathrm{Th} : \mathcal{P} \times \mathcal{T} \times (\{0,1\}^n \cup \{0,1\}^{2n}) \to \{0,1\}^n$, written $\mathrm{Th}_{P,T}(M)$. We denote its length-preserving restriction ($\alpha = n$) by $F_{P,T} : \{0,1\}^n \to \{0,1\}^n$ and its 2-to-1 compression restriction ($\alpha = 2n$) by $H_{P,T} : \{0,1\}^{2n} \to \{0,1\}^n$. Every public 128-bit call in BLINCS is an evaluation of $F$ (`FORS_LEAF`, `CHAIN_STEP`) or $H$ (`WOTS_OTK_NODE`, `NODE`, `H_COMMIT_NODE`). In contrast to SPHINCS+, BLINCS never invokes a multi-block tweakable hash $\mathrm{Th}_\ell$ on concatenated Winternitz endpoints or FORS roots; instead, it folds 24 Winternitz endpoints via a 23-call binary tree of calls to $H$ (promoting the third node at height 3 unchanged), and folds the 16-element vector $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{14})$ via a 15-call complete binary tree of calls to $H$.
2. **Secret-key PRF:** A pseudorandom function $\mathrm{PRF} : \{0,1\}^\kappa \times \mathcal{T}_{\mathrm{prf}} \to \{0,1\}^n$ keyed by $\mathrm{SK.seed}$ (realized via `PRF_PAIR` for FORS leaf secrets and WOTS chain starts, `PRF_KEY` for per-address subset keys $K_J \in \{0,1\}^n$, and `KDF_SALT` for per-randomness salt keys $K_{\mathrm{salt}} \in \{0,1\}^\kappa$).
3. **Salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$:** A collection of keyed hash functions indexed by optional randomness $\mathrm{opt\_rand} \in \{0,1\}^\kappa$: for a key pair $(S, v)$, `KDF_SALT` derives $K_{\mathrm{salt}} = \mathrm{KDF\_SALT}_S(v, \mathrm{opt\_rand})$, and `H_SALT` computes the message randomizer $R = \mathrm{H\_SALT}_{K_{\mathrm{salt}}}(M) \in \{0,1\}^\kappa$.
4. **Message-digest function $H_{\mathrm{msg}}$:** On verifying key $v$, randomizer $R \in \{0,1\}^\kappa$, and arbitrary message $M \in \{0,1\}^*$, $H_{\mathrm{msg}}(v, R, M)$ derives $K_1 = \mathrm{KDF\_MSG}_v(R)$ and outputs $\mu = \mathrm{H\_MSG}_{K_1}(M) \in \{0,1\}^\kappa$. The $h$-bit bottom address is extracted directly from $\mu$ as $J = \mathrm{low}_{42}(\mu) \in \{0,1\}^{42}$.
5. **Subset-selection function $H_{\mathrm{sub}}$:** On verifying key $v$, bottom address $J$, subset key $K_J \in \{0,1\}^n$, and digest $\mu$, $H_{\mathrm{sub}}(v, J, K_J, \mu)$ outputs $k = 15$ leaf indices $(x_0, \dots, x_{14}) \in [0, t-1]^{15}$ (parsed from the first 180 bits of `H_SUBSET`). Crucially, the randomizer $R$ is *not* an input to $H_{\mathrm{sub}}$.

**Construction 1 (Single-compression keyed BLAKE3 instantiation).** In `BLINCS-BLAKE3-q40-7-7-7-7-14`, every call above uses keyed BLAKE3, with 16-byte outputs taken as the first 16 bytes of the 32-byte digest. The ten structured domains carry globally disjoint 1-byte tags `0x01`–`0x0A` (tags `0x01`–`0x03` under $\mathrm{SK.seed}$, `0x04`–`0x05` under $v$, and `0x06`–`0x0A` under $P$) together with fixed-width little-endian address fields; `H_SALT` and `H_MSG` hash raw $M$ under their respective derived keys $K_{\mathrm{salt}}$ and $K_1$. Because $P$ enters the BLAKE3 key input and each tweak occupies 16 bytes, every call to $F$ (32 input bytes) and $H$ (48 input bytes) executes in a single 64-byte BLAKE3 compression.

### 1.3 Signing and Verification Overview

Given a message $M$ and optional randomness $\mathrm{opt\_rand}$, signing derives $R$ via $\mathrm{PRF}_{\mathrm{salt}}$, computes $\mu = H_{\mathrm{msg}}(v, R, M)$ and $J = \mathrm{low}_{42}(\mu)$, derives $K_J = \mathrm{PRF}(\mathrm{SK.seed}, \mathrm{addr}_{\mathrm{key}}(J))$, and obtains $(x_0, \dots, x_{14}) = H_{\mathrm{sub}}(v, J, K_J, \mu)$. At bottom address $J$, the signer opens leaf $x_r$ in each FORS tree $r \in [0, k-1]$, folds $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{k-1})$ into the FORS commitment $\mathrm{val}_0$ using $H$, and authenticates $\mathrm{val}_0$ upward through the five hypertree layers. At layer $\ell \in [0, d-1]$, the running 16-byte target $y$ is encoded into 24 base-64 digits $(v_0, \dots, v_{23})$ consisting of 22 message digits and two little-endian base-64 digits of the checksum $s = \sum_{c=0}^{21}(63 - v_c)$; on chain $c$, the signer releases state $z_{63 - v_c}$ and the authentication path for the layer-$\ell$ subtree.

Verification reads $(R, K_J)$ from the signature, computes $\mu = H_{\mathrm{msg}}(v, R, M)$, $J = \mathrm{low}_{42}(\mu)$, and $(x_0, \dots, x_{14}) = H_{\mathrm{sub}}(v, J, K_J, \mu)$, reconstructs the 15 FORS roots and the commitment $\mathrm{val}_0$ (using the transmitted $K_J$ as child 0), advances each Winternitz chain $c$ by $v_c$ steps to $z_{63}$, folds the 24 endpoints via $H$, climbs the layer-$\ell$ authentication path, and accepts if and only if the recovered layer-4 root equals $\mathrm{PK.root}$.

---

## 2. Security Notions

We adopt the standard EU-CMA and PRF definitions and follow the tweakable-hash security definitions of SPHINCS+ (Bernstein et al., CCS 2019), augmented with single-function multi-target undetectability (`sm-ud`) as in Hülsing and Kudinov (ASIACRYPT 2022) to handle iterated Winternitz chains without assuming uniform preimage distributions on chain outputs.

In all multi-target definitions below, let $\mathrm{Th} : \mathcal{P} \times \mathcal{T} \times \{0,1\}^\alpha \to \{0,1\}^n$ be a tweakable hash function and let $p \le |\mathcal{T}|$. For a set of $p$ tweaks $\{T_i\}_{i=1}^p$, define the predicate
\[
\mathrm{DIST}\bigl(\{T_i\}_{i=1}^p\bigr) = 1 \iff \forall\, i \neq j \in [1, p],\; T_i \neq T_j.
\]
We write $\mathrm{InSec}^{\mathrm{notion}}(\cdot\,; \xi, \dots)$ for the maximum success probability or advantage of any adversary running in time at most $\xi$ under the stated query budget.

### 2.1 Tweakable Hash Function Properties

**Definition 1 (Tweakable hash function).** Let $n, \alpha \in \mathbb{N}$, $\mathcal{P}$ be the public-parameter space, and $\mathcal{T}$ be the tweak space. A tweakable hash function is an efficient function $\mathrm{Th} : \mathcal{P} \times \mathcal{T} \times \{0,1\}^\alpha \to \{0,1\}^n$.

**Definition 2 (`sm-tcr`).** Single-function, multi-target collision resistance for distinct tweaks is defined via a two-stage adversary $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$. In stage 1, $\mathcal{A}_1$ makes at most $p$ queries $Q = \{(T_i, M_i)\}_{i=1}^p$ to an oracle $\mathrm{Th}(P, \cdot, \cdot)$ for a randomly sampled $P \leftarrow_R \mathcal{P}$, without learning $P$. In stage 2, $\mathcal{A}_2$ receives $Q$, the internal state $S$ of $\mathcal{A}_1$, and $P$, and outputs $(j, M)$. Its success probability is
\[
\mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{\mathrm{Th}, p}(\mathcal{A}) = \Pr\left[
\begin{array}{l}
P \leftarrow_R \mathcal{P};\; S \leftarrow \mathcal{A}_1^{\mathrm{Th}(P,\cdot,\cdot)}();\; (j, M) \leftarrow \mathcal{A}_2(Q, S, P) : \\
\mathrm{Th}(P, T_j, M_j) = \mathrm{Th}(P, T_j, M) \;\wedge\; M \neq M_j \;\wedge\; \mathrm{DIST}\bigl(\{T_i\}_{i=1}^p\bigr)
\end{array}
\right],
\]
and $\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi, p) = \max_{\mathcal{A}} \mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{\mathrm{Th}, p}(\mathcal{A})$.

**Definition 3 (`sm-ud`).** Single-function, multi-target undetectability for distinct tweaks applies to length-preserving $F : \mathcal{P} \times \mathcal{T} \times \{0,1\}^n \to \{0,1\}^n$. In stage 1, $\mathcal{A}_1$ submits $p$ tweaks $\{T_i\}_{i=1}^p$ with $\mathrm{DIST}(\{T_i\}_{i=1}^p) = 1$. The challenger samples $P \leftarrow_R \mathcal{P}$ and a bit $b \leftarrow_R \{0,1\}$. For each $i \in [1, p]$, if $b = 0$ the challenger samples $x_i \leftarrow_R \{0,1\}^n$ and returns $y_i = F(P, T_i, x_i)$; if $b = 1$ it returns $y_i \leftarrow_R \{0,1\}^n$. In stage 2, $\mathcal{A}_2$ receives $(P, \{y_i\}_{i=1}^p)$ and state $S$, and outputs a guess $b'$. Its advantage is
\[
\mathrm{Adv}^{\mathrm{sm\text{-}ud}}_{F, p}(\mathcal{A}) = \Bigl|\Pr[b' = 1 \mid b = 0] - \Pr[b' = 1 \mid b = 1]\Bigr|,
\]
and $\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi, p) = \max_{\mathcal{A}} \mathrm{Adv}^{\mathrm{sm\text{-}ud}}_{F, p}(\mathcal{A})$.

**Definition 4 (`SPexists`).** For $F : \mathcal{P} \times \mathcal{T} \times \{0,1\}^n \to \{0,1\}^n$, define $\mathrm{SP}_{P,T}(M) = 1$ if $|F_{P,T}^{-1}(F_{P,T}(M))| \ge 2$, and $\mathrm{SP}_{P,T}(M) = 0$ otherwise.

**Definition 5 (`sm-dspr`).** Single-function, multi-target decisional second-preimage resistance for distinct tweaks is defined for a two-stage adversary $\mathcal{A} = (\mathcal{A}_1, \mathcal{A}_2)$ where $\mathcal{A}_1$ makes $p$ queries $Q = \{(T_i, M_i)\}_{i=1}^p$ with $\mathrm{DIST}(\{T_i\}_{i=1}^p) = 1$ to $F(P, \cdot, \cdot)$ for $P \leftarrow_R \mathcal{P}$, and $\mathcal{A}_2(Q, S, P)$ outputs $(j, b') \in [1, p] \times \{0,1\}$. Define
\[
\mathrm{succ} = \Pr\bigl[\mathrm{SP}_{P, T_j}(M_j) = b'\bigr], \qquad
\mathrm{triv} = \Pr\bigl[\mathrm{SP}_{P, T_j}(M_j) = 1\bigr],
\]
\[
\mathrm{Adv}^{\mathrm{sm\text{-}dspr}}_{F, p}(\mathcal{A}) = \max\{0, \mathrm{succ} - \mathrm{triv}\},
\qquad
\mathrm{InSec}^{\mathrm{sm\text{-}dspr}}(F; \xi, p) = \max_{\mathcal{A}} \mathrm{Adv}^{\mathrm{sm\text{-}dspr}}_{F, p}(\mathcal{A}).
\]
As in SPHINCS+, `sm-dspr` allows a tight reduction from preimage-finding adversaries on uniform inputs to `sm-tcr` without losing a factor of $p$ by guessing where to plant a single one-wayness challenge.

### 2.2 Message-Digest and Unrouted Subset-Selection Properties

In SPHINCS+, the message-digest function maps $(R, \mathrm{PK.seed}, \mathrm{PK.root}, M)$ jointly to the bottom address and FORS indices, requiring interleaved target subset resilience (`itsr`) to rule out an adversary that grinds $R$ to search for covered subsets across leaves. BLINCS separates message digestion from subset selection and removes $R$ from the subset hash, which splits the corresponding assumption into two cleaner pieces.

**Definition 6 (`m-etcr`).** Let $H_{\mathrm{msg}} : \mathcal{V} \times \{0,1\}^\kappa \times \{0,1\}^* \to \{0,1\}^\kappa$. For a fixed verifying-key distribution $v \in \mathcal{V}$, give $\mathcal{A}$ access to $v$ and an oracle $\mathcal{O}_{\mathrm{msg}}(M_i)$ that on query $M_i$ samples $R_i \leftarrow_R \{0,1\}^\kappa$ and returns $(R_i, \mu_i = H_{\mathrm{msg}}(v, R_i, M_i))$. After at most $q_s$ queries, $\mathcal{A}$ outputs $(R^*, M^*)$ and wins if
\[
M^* \notin \{M_1, \dots, M_{q_s}\} \;\wedge\; H_{\mathrm{msg}}(v, R^*, M^*) \in \{\mu_1, \dots, \mu_{q_s}\}.
\]
We denote the maximum winning probability of a time-$\xi$ adversary by $\mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi, q_s)$.

**Definition 7 (`u-tsr`, Unrouted Target Subset Resilience).** Let $H_{\mathrm{msg}}$ be as above and let $H_{\mathrm{sub}} : \mathcal{V} \times \{0,1\}^h \times \{0,1\}^n \times \{0,1\}^\kappa \to [0, t-1]^k$. Write $\mathrm{SET}(J, (x_0, \dots, x_{k-1})) = \{(J, 0, x_0), \dots, (J, k-1, x_{k-1})\}$. In a setup stage, the adversary $\mathcal{A}$ may specify a verifying key $v \in \mathcal{V}$ and a mapping $J \mapsto K_J \in \{0,1\}^n$ (or receive them from the BLINCS key distribution). Thereafter $\mathcal{A}$ has access to an oracle $\mathcal{O}_{\mathrm{sub}}(M_i)$ that on query $M_i$ samples an independent fresh randomizer $R_i \leftarrow_R \{0,1\}^\kappa$, computes $\mu_i = H_{\mathrm{msg}}(v, R_i, M_i)$ and $J_i = \mathrm{low}_{42}(\mu_i)$, evaluates $X_i = H_{\mathrm{sub}}(v, J_i, K_{J_i}, \mu_i)$, and returns $(R_i, \mu_i, X_i)$. After at most $q_s$ queries, $\mathcal{A}$ outputs $(R^*, M^*)$ and wins if, writing $\mu^* = H_{\mathrm{msg}}(v, R^*, M^*)$ and $J^* = \mathrm{low}_{42}(\mu^*)$,
\[
M^* \notin \{M_1, \dots, M_{q_s}\}
\;\wedge\; \mu^* \notin \{\mu_1, \dots, \mu_{q_s}\}
\;\wedge\; \mathrm{SET}\bigl(J^*, H_{\mathrm{sub}}(v, J^*, K_{J^*}, \mu^*)\bigr) \subseteq \bigcup_{i=1}^{q_s} \mathrm{SET}(J_i, X_i).
\]
We denote the maximum winning probability of a time-$\xi$ adversary by $\mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi, q_s)$.

Notice two features of Definition 7. First, unlike `itsr`, the randomizer $R^*$ does not enter $H_{\mathrm{sub}}$, so an adversary cannot hold $(J^*, \mu^*)$ fixed and vary $R^*$ to resample the FORS subset. Second, allowing $v$ and $\{K_J\}$ to be fixed before signing queries removes any circularity between `PK.root` and `K_J`, while our random-oracle occupancy bound (Section 4) still holds even when the adversary knows every $K_J$ from the start.

**Definition 8 (Real-or-random salt collection $\mathrm{PRF}_{\mathrm{salt}}$).** For a fixed key pair $(S, v)$, `KDF_SALT` maps each distinct $\mathrm{opt\_rand} \in \{0,1\}^\kappa$ to a salt-key identity. In the real experiment, each distinct identity receives a uniform key $K_{\mathrm{salt}} \leftarrow_R \{0,1\}^\kappa$ and evaluates $\mathrm{H\_SALT}_{K_{\mathrm{salt}}}(M)$ (where accidentally equal keys implement the same concrete function); in the ideal experiment, distinct identities implement independent random functions on $\{0,1\}^*$, consistent on repeated `(opt_rand, M)` pairs. We write $\mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi, q_s)$ for the maximum distinguishing advantage of a time-$\xi$ adversary making at most $q_s$ queries. (Using a collection notion avoids silently substituting a single-key PRF advantage across multiple derived keys.)

---

## 3. Security Reduction for BLINCS

We now prove the main standard-model reduction for BLINCS, structured directly after Theorem 17 of SPHINCS+ (CCS 2019), while closing the CCS 2019 Winternitz chain-distribution gap via a bottom-up `sm-ud` hybrid as in Hülsing and Kudinov (ASIACRYPT 2022).

**Theorem 1 (EU-CMA security of BLINCS).** For parameters $n, \kappa, h, d, w, \mathrm{len}, t, k$ as in Section 1, BLINCS is EU-CMA secure if $\mathrm{PRF}$ and $\mathrm{PRF}_{\mathrm{salt}}$ are pseudorandom function families, $H_{\mathrm{msg}}$ is `m-etcr`, $(H_{\mathrm{msg}}, H_{\mathrm{sub}})$ is `u-tsr`, $\mathrm{Th}$ (comprising both $F$ and $H$) is `sm-tcr`, and $F$ is `sm-ud` and `sm-dspr`. More concretely,
\[
\begin{aligned}
\mathrm{InSec}^{\mathrm{eu\text{-}cma}}(\mathrm{BLINCS}; \xi, q_s) \;\le\;&
  \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}; \xi, q_1)
  + \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi, q_s) \\
& + \mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi, q_s)
  + \mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi, q_s) \\
& + \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi, q_2)
  + d(w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi, q_3) \\
& + 3\,\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(F; \xi, q_3)
  + \mathrm{InSec}^{\mathrm{sm\text{-}dspr}}(F; \xi, q_3),
\end{aligned}
\]
where $q_1, q_2, q_3$ count the distinct tweaks of the virtual key structure: writing $N_{\mathrm{wots}} = \sum_{\ell=0}^{d-1} 2^{h - \sum_{j < \ell} h_j}$ for the total number of Winternitz keys across all five layers,
\[
q_1 \le 2^h(kt/2 + 1) + N_{\mathrm{wots}}\cdot \mathrm{len}/2 + q_s, \qquad
q_3 = 2^h kt + N_{\mathrm{wots}}\cdot \mathrm{len}(w - 1), \qquad
q_2 < q_3 + 2^h\bigl(k(t-1) + 15\bigr) + 24 N_{\mathrm{wots}}.
\]

*Remark on virtual-structure target counts.* Exactly as in Theorem 17 of SPHINCS+ (CCS 2019), the two-stage games `sm-tcr`, `sm-ud`, and `sm-dspr` require stage $\mathcal{A}_1$ to commit to its targets before learning the public parameter $P$; consequently, the standard-model reductions in Claims 5–7 instantiate the virtual key structure in stage 1 (giving target counts $q_2, q_3 = O(2^h)$). In the random-oracle model (Section 4), generic `sm-tcr`, `sm-ud`, and `sm-dspr` bounds are independent of the target count $p$, and our direct adaptive ROM theorem (Theorem 2) eliminates both the virtual-tree setup overhead and the $d(w - 2)$ `sm-ud` factor altogether.

### 3.1 Deterministic Classification of Forgery Traces

Before presenting the game sequence, we isolate the purely deterministic structural implication of an accepted forgery. Fix the secret values and functions; they determine a canonical honest virtual computation, including keys never queried during signing. Every Winternitz key $(\ell, i)$ has a **canonical target** $x_{\mathrm{can}}$ (the honest FORS commitment at $\ell = 0$, or the honest child subtree root at $\ell > 0$) and a chain-$c$ **canonical cut** $p_{\mathrm{cut}} = (w - 1) - v_c(x_{\mathrm{can}}) = 63 - v_c(x_{\mathrm{can}})$, defined even when $(\ell, i)$ never signed.

**Lemma 1 (Fresh-message trace classification).** Suppose verification accepts a candidate $(M^*, \sigma^*)$ with $M^* \notin \{M_1, \dots, M_{q_s}\}$, producing derived digest $\mu^*$, bottom address $J^* = \mathrm{low}_{42}(\mu^*)$, and transmitted subset key $K^*$. Then at least one of the following holds:
1. **`msgTarget`:** $\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$.
2. **`hypertree`:** The verification trace contains a second preimage (differing payload yielding the honest output at the same tweak) in a hypertree call to $H$ (`NODE`, `WOTS_OTK_NODE`) or a suffix call to $F$ (`CHAIN_STEP` at position $p \ge p_{\mathrm{cut}}$); *or* at some layer $\ell$ with verified target $x_S \neq x_{\mathrm{can}}$ and some chain $c$ with $v_c(x_S) > v_c(x_{\mathrm{can}})$ (hence $p_{\mathrm{cut}} \ge 1$), the verifier's computed state $x'$ at position $p_{\mathrm{cut}} - 1$ satisfies $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = z_{p_{\mathrm{cut}}}$, where $z_{p_{\mathrm{cut}}}$ is the honest canonical cut anchor.
3. **`commit`:** The verification trace contains a second preimage in an `H_COMMIT_NODE` call to $H$.
4. **`forsTree`:** The verification trace contains a second preimage in a FORS `NODE` call to $H$.
5. **`unopenedSecret`:** $K^* = K_{J^*}$ (the honest address key), and at some selected FORS leaf $(J^*, g)$ never opened by signing, the supplied secret $s'$ satisfies $F_{P, T_{\mathrm{leaf}}}(s') = y_{\mathrm{hon}}$, where $y_{\mathrm{hon}}$ is the honest leaf hash.
6. **`subsetCover`:** $\mu^* \notin \{\mu_1, \dots, \mu_{q_s}\}$, $K^* = K_{J^*}$, and every selected FORS leaf at $J^*$ was opened by some prior signing query.

*Proof.* Begin at $\mathrm{PK.root}$ and walk verification backwards. At any honest $H$-node, either the ordered 2-child payload equals the honest payload or the call witnesses a second preimage under $H$. Descending a hypertree authentication path and the 23-call `WOTS_OTK_NODE` fold without an $H$-collision forces all 24 Winternitz endpoints to equal the honest endpoints (singleton promotion at height 3 preserves equality without a hash call). If the verified target $x_S$ differs from $x_{\mathrm{can}}$, the Winternitz checksum is an antichain: increasing one or more message digits without decreasing another strictly decreases $s = \sum_{c=0}^{21}(63 - v_c)$, forcing at least one checksum digit to decrease. Hence some chain $c$ satisfies $v_c(x_S) > v_c(x_{\mathrm{can}})$, which implies $p_S = 63 - v_c(x_S) < p_{\mathrm{cut}} = 63 - v_c(x_{\mathrm{can}})$ and $p_{\mathrm{cut}} \ge 1$. Walking backwards from the honest endpoint $z_{63}$ through positions $62, \dots, p_{\mathrm{cut}}$, either some suffix step witnesses a second preimage under $F$ at $p \ge p_{\mathrm{cut}}$, or the verifier's state at $p_{\mathrm{cut}}$ equals the honest cut anchor $z_{p_{\mathrm{cut}}}$, so its state $x'$ at position $p_{\mathrm{cut}} - 1$ is a preimage of $z_{p_{\mathrm{cut}}}$ under $F_{P, T_{p_{\mathrm{cut}}-1}}$.

If instead $x_S = x_{\mathrm{can}}$ at every layer $\ell = 4, 3, 2, 1, 0$, then the recovered FORS commitment equals the honest commitment at $J^*$. Descending the 15-call `H_COMMIT_NODE` tree without a `commit` collision forces equality of all 16 ordered leaves, **including child 0, $K^* = K_{J^*}$** (even if $J^*$ was never signed). Descending the 15 FORS Merkle paths without a `forsTree` collision forces all 15 recovered leaf hashes to equal the honest leaf hashes $y_{\mathrm{hon}}$. If any selected leaf was never opened by signing, its supplied secret $s'$ gives `unopenedSecret`. Otherwise every selected leaf was opened by signing; then either $\mu^*$ repeats a signed digest (`msgTarget`) or $\mu^*$ is fresh (`subsetCover`). $\square$

*Mechanization note.* The abstract deterministic classification underlying Lemma 1—together with the Winternitz antichain theorem, fold/path-divergence lemmas, and honest completeness—is machine-checked in Lean 4.36.0 (`ufors_fresh_message_classification`, using `honestHtOfSecrets` and `honestForsOfSecrets`, zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound`).

### 3.2 Sequence of Games and Proof of Theorem 1

We bound the EU-CMA success probability of any time-$\xi$ adversary $\mathcal{A}$ making at most $q_s$ signing queries via the following sequence of games, directly mirroring Section 4.2 of SPHINCS+ (CCS 2019).

- **`GAME.0`:** The real EU-CMA experiment for BLINCS.
- **`GAME.1`:** Identical to `GAME.0`, except that all outputs of $\mathrm{PRF}(\mathrm{SK.seed}, \cdot)$ (FORS leaf secrets, Winternitz chain starts $z_0$, address keys $K_J$, and per-randomness salt keys $K_{\mathrm{salt}}$) are replaced by truly random independent values.
- **`GAME.2`:** Identical to `GAME.1`, except that the salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$ is replaced by independent random functions per distinct $\mathrm{opt\_rand}$ identity (consistent on repeated `(opt_rand, M)` queries).
- **`GAME.3`:** Identical to `GAME.2`, except that $\mathcal{A}$ is declared lost if its accepted fresh-message forgery triggers `msgTarget` ($\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$).
- **`GAME.4`:** Identical to `GAME.3`, except that $\mathcal{A}$ is declared lost if its accepted fresh-message forgery triggers `subsetCover` (fresh $\mu^*$, honest $K^* = K_{J^*}$, and all 15 selected FORS leaves previously opened at $J^*$).
- **`GAME.5`:** Identical to `GAME.4`, except that $\mathcal{A}$ is declared lost if the verification trace of $(M^*, \sigma^*)$ contains any second preimage for an honest virtual-tree input to $H$ (`NODE`, `WOTS_OTK_NODE`, `H_COMMIT_NODE`) or to $F$ at a Winternitz suffix position $p \ge p_{\mathrm{cut}}$.
- **`GAME.5.$(\ell, r)$` ($\ell = 0, \dots, d-1$ bottom-up; $r = 1, \dots, w - 2$):** Starting from `GAME.5` (written `GAME.5.(0, 0)`), we inductively replace strict-prefix chain nodes below the canonical cut with truly random values, working one layer at a time from layer 0 up to layer 4. In `GAME.5.$(\ell, r)$`, for every layer-$\ell$ Winternitz chain whose canonical cut satisfies $p_{\mathrm{cut}} \ge r + 1$, the chain state $z_r = F_{P, T_{r-1}}(z_{r-1})$ is replaced by a fresh uniform string $z_r \leftarrow_R \{0,1\}^n$ (and states $z_{r+1}, \dots, z_{63}$ are computed forward from $z_r$ as usual). At the end of layer $\ell$ (`GAME.5.$(\ell, w-2)$`), every chain with $p_{\mathrm{cut}} \ge 1$ has a freshly uniform, never-revealed cut predecessor $z_{p_{\mathrm{cut}}-1} \leftarrow_R \{0,1\}^n$, with cut anchor $z_{p_{\mathrm{cut}}} = F_{P, T_{p_{\mathrm{cut}}-1}}(z_{p_{\mathrm{cut}}-1})$. Since layer $\ell$'s Merkle roots depend only on cut anchors and suffixes ($p \ge p_{\mathrm{cut}}$), all canonical targets and cuts for layer $\ell + 1$ are well-defined before hybridizing layer $\ell + 1$. Let `GAME.6` denote the final game `GAME.5.$(d-1, w-2)$`.

We bound each consecutive transition and the final winning probability via seven claims.

**Claim 1.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.1}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.0}}(\mathcal{A})\bigr| \le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}; \xi, q_1)$.

*Proof.* Construct a PRF distinguisher $M_1^{\mathcal{A}}$ that simulates `GAME.0` by querying its PRF oracle in place of $\mathrm{PRF}(\mathrm{SK.seed}, \cdot)$ and outputs 1 iff $\mathcal{A}$ outputs a valid fresh-message forgery. When the oracle is the real $\mathrm{PRF}$, the view matches `GAME.0`; when it is a random function, the view matches `GAME.1`. $\square$

**Claim 2.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.2}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.1}}(\mathcal{A})\bigr| \le \mathrm{InSec}^{\mathrm{prf}}(\mathrm{PRF}_{\mathrm{salt}}; \xi, q_s)$.

*Proof.* Construct a distinguisher $M_2^{\mathcal{A}}$ against the salt-hash collection $\mathrm{PRF}_{\mathrm{salt}}$ that runs `GAME.1`, routing each signing query's `(opt_rand, M)` salt computation to its challenge oracle and outputting 1 iff $\mathcal{A}$ forges. No other step of signing or verification requires $K_{\mathrm{salt}}$. In the real branch this matches `GAME.1`; in the ideal branch it matches `GAME.2`. $\square$

**Claim 3.** $\mathrm{Succ}^{\mathrm{GAME.2}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.3}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{m\text{-}etcr}}(H_{\mathrm{msg}}; \xi, q_s)$.

*Proof.* The games differ only when $\mathcal{A}$ wins in `GAME.2` with a fresh message $M^*$ satisfying $\mu^* \in \{\mu_1, \dots, \mu_{q_s}\}$. Construct an `m-etcr` adversary $M_3^{\mathcal{A}}$ that generates a BLINCS key pair with random secret values (as in `GAME.2`), obtains $(R_i, \mu_i)$ on each novel signing query $M_i$ from its `m-etcr` oracle $\mathcal{O}_{\mathrm{msg}}$ (caching exact `(opt_rand, M)` replays), completes the signature honestly, and upon receiving a forgery $(M^*, \sigma^*)$ extracts $R^*$ from $\sigma^*$ and outputs $(R^*, M^*)$. Whenever the difference event occurs, $M_3^{\mathcal{A}}$ wins `m-etcr`. $\square$

**Claim 4.** $\mathrm{Succ}^{\mathrm{GAME.3}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.4}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{u\text{-}tsr}}(H_{\mathrm{msg}}, H_{\mathrm{sub}}; \xi, q_s)$.

*Proof.* The games differ only when $\mathcal{A}$ wins in `GAME.3` via `subsetCover`: $M^*$ and $\mu^*$ are fresh, $K^* = K_{J^*}$, and every selected FORS leaf at $J^*$ was opened during signing. Construct a `u-tsr` adversary $M_4^{\mathcal{A}}$ that generates a complete BLINCS key pair using random FORS leaf secrets, WOTS chain starts, and address keys $\{K_J\}$ (as in `GAME.2`), obtaining $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$, and supplies $(v, \{K_J\})$ to the `u-tsr` setup. On each novel signing query $M_i$, $M_4^{\mathcal{A}}$ queries its `u-tsr` oracle $\mathcal{O}_{\mathrm{sub}}(M_i)$ to receive $(R_i, \mu_i, X_i)$ (caching exact `(opt_rand, M)` replays), and completes the FORS openings and hypertree signatures using its generated secrets. The distribution of $\mathcal{A}$'s view is identical to `GAME.3`. When $\mathcal{A}$ outputs $(M^*, \sigma^*)$, $M_4^{\mathcal{A}}$ extracts $R^*$ from $\sigma^*$ and outputs $(R^*, M^*)$. Whenever `subsetCover` occurs, $M_4^{\mathcal{A}}$ wins `u-tsr`. $\square$

**Claim 5.** $\mathrm{Succ}^{\mathrm{GAME.4}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.5}}(\mathcal{A}) \le \mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(\mathrm{Th}; \xi, q_2)$.

*Proof.* The games differ only when the verification trace of $(M^*, \sigma^*)$ contains a second preimage for an honest virtual-tree input to $H$ (`NODE`, `WOTS_OTK_NODE`, `H_COMMIT_NODE`) or to $F$ at a Winternitz suffix position $p \ge p_{\mathrm{cut}}$. Construct an `sm-tcr` adversary $M_5^{\mathcal{A}}$ against $\mathrm{Th}$ (which unifies $F$ and $H$ under the same public parameter $P$ on distinct tweaks). In stage 1, $M_5^{\mathcal{A}}$ samples all random FORS leaf secrets, WOTS chain starts, and address keys $K_J$ as in `GAME.4`, builds the entire virtual structure bottom-up using its oracle $\mathrm{Th}(P, \cdot, \cdot)$ on all $q_2$ distinct tweaks of $F$ and $H$, and stores every queried pair $(T_j, M_j)$ and its output. It then receives $P$, forms $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$, runs $\mathcal{A}$, and answers all signing queries identically to `GAME.4`. When $\mathcal{A}$ outputs $(M^*, \sigma^*)$, $M_5^{\mathcal{A}}$ runs verification, inspects every call to $H$ and every suffix call to $F$ ($p \ge p_{\mathrm{cut}}$) against its stored table, and outputs the first differing $(j, M)$ producing the honest output. Whenever the difference event occurs, $M_5^{\mathcal{A}}$ wins `sm-tcr`. $\square$

**Claim 6.** $\bigl|\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) - \mathrm{Succ}^{\mathrm{GAME.5}}(\mathcal{A})\bigr| \le d(w - 2)\,\mathrm{InSec}^{\mathrm{sm\text{-}ud}}(F; \xi, q_3)$.

*Proof.* Consider two adjacent chain hybrids `GAME.5.$(\ell, r-1)$` and `GAME.5.$(\ell, r)$` for a fixed layer $\ell \in \{0, \dots, d-1\}$ and step $r \in \{1, \dots, w-2\}$. Construct an `sm-ud` distinguisher $M_{\ell, r}^{\mathcal{A}}$ against $F$:
1. In stage 1 (before learning $P$), $M_{\ell, r}^{\mathcal{A}}$ submits the set of all distinct tweaks for layer $\ell$, chain position $p = r - 1$ (at most $q_3$ distinct tweaks; note that submitting these tweaks does not require knowing $P$ or $p_{\mathrm{cut}}$). It receives $P$ and challenge outputs $\{y_{\ell, i, c}\}$.
2. Using $P$, $M_{\ell, r}^{\mathcal{A}}$ builds the FORS trees, commitments, and lower layers $0, \dots, \ell - 1$ according to `GAME.5.$(\ell - 1, w - 2)$`, which determines every layer-$\ell$ canonical target $x_{\mathrm{can}}^{(\ell)}$ and every layer-$\ell$ cut $p_{\mathrm{cut}}$.
3. For each layer-$\ell$ chain $(\ell, i, c)$: if $p_{\mathrm{cut}} \le r$, the reduction ignores $y_{\ell, i, c}$ and generates the chain identically to `GAME.5.$(\ell, r-1)$`. If $p_{\mathrm{cut}} \ge r + 1$, the reduction sets $z_r := y_{\ell, i, c}$ and computes $z_{r+1}, \dots, z_{63}$ forward using $P$. It then finishes building layers $\ell, \dots, d-1$, sets $v$, runs $\mathcal{A}$, and answers every signing query (note that for any chain with $p_{\mathrm{cut}} \ge r + 1$, signing only ever releases $z_{p_{\mathrm{cut}}}$ and never requires $z_{r-1}$).
4. $M_{\ell, r}^{\mathcal{A}}$ outputs 1 iff $\mathcal{A}$ wins in `GAME.5`.

When the `sm-ud` challenger bit is $b = 0$, $y_{\ell, i, c} = F_{P, T_{r-1}}(z_{r-1})$ for uniform $z_{r-1}$, reproducing `GAME.5.$(\ell, r-1)$` exactly. When $b = 1$, $y_{\ell, i, c}$ is freshly uniform, reproducing `GAME.5.$(\ell, r)$` exactly. Summing the triangle inequality over all $d(w - 2)$ transitions proves the claim. $\square$

**Claim 7.** $\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) \le 3\,\mathrm{InSec}^{\mathrm{sm\text{-}tcr}}(F; \xi, q_3) + \mathrm{InSec}^{\mathrm{sm\text{-}dspr}}(F; \xi, q_3)$.

*Proof.* By Lemma 1 and the exclusion rules of `GAME.3`–`GAME.5`, every winning forgery $(M^*, \sigma^*)$ in `GAME.6` must trigger either `unopenedSecret` (an unopened FORS leaf $(J^*, g)$ where the supplied $s'$ satisfies $F_{P, T_{\mathrm{leaf}}}(s') = F_{P, T_{\mathrm{leaf}}}(s)$) or the non-collision branch of `hypertree` (a Winternitz chain $(\ell, i, c)$ with $p_{\mathrm{cut}} \ge 1$ where the verifier's computed state $x'$ at position $p_{\mathrm{cut}} - 1$ satisfies $F_{P, T_{p_{\mathrm{cut}}-1}}(x') = F_{P, T_{p_{\mathrm{cut}}-1}}(z_{p_{\mathrm{cut}}-1})$). Crucially, in `GAME.6`, the honest input $x$ ($s$ or $z_{p_{\mathrm{cut}}-1}$) is **uniformly random in $\{0,1\}^n$ and never revealed by any signing query**.

We construct two reductions $M_{\mathrm{sm\text{-}tcr}}^{\mathcal{A}}$ and $M_{\mathrm{sm\text{-}dspr}}^{\mathcal{A}}$ sharing an identical simulation of `GAME.6`:
1. In stage 1 (before learning $P$), sample an independent uniform $s_{J, g} \leftarrow_R \{0,1\}^n$ for every FORS leaf tweak and an independent uniform $u_{\ell, i, c, p} \leftarrow_R \{0,1\}^n$ for every Winternitz chain-step tweak $p \in [0, w-2]$. Query the oracle $F(P, \cdot, \cdot)$ on every one of these at most $q_3$ distinct tweaks and record all pairs $(T_j, x_j)$ and outputs $y_j = F(P, T_j, x_j)$.
2. Receive $P$. Now reconstruct `GAME.6` bottom-up using $P$:
   - Each FORS leaf $(J, g)$ uses secret $s_{J, g}$ and precomputed leaf image $y_{J, g}$; compute FORS trees and commitments via $H(P, \cdot, \cdot)$ to obtain all layer-0 canonical targets and cuts.
   - Inductively for $\ell = 0, \dots, d-1$: knowing each layer-$\ell$ chain's canonical cut $p_{\mathrm{cut}}$, if $p_{\mathrm{cut}} \ge 1$ set $z_{p_{\mathrm{cut}}-1} := u_{\ell, i, c, p_{\mathrm{cut}}-1}$ and $z_{p_{\mathrm{cut}}} := y_{\ell, i, c, p_{\mathrm{cut}}-1}$ directly from stage 1's oracle output, and compute the suffix $z_{p_{\mathrm{cut}}+1}, \dots, z_{63}$ using $P$ (unused pre-cut queries $p \neq p_{\mathrm{cut}} - 1$ are simply discarded). Fold the 24 endpoints and climb the layer-$\ell$ trees via $H(P, \cdot, \cdot)$ to obtain layer $\ell + 1$'s canonical targets.
3. Run $\mathcal{A}$ on $v = (\mathrm{PK.seed} \parallel \mathrm{PK.root})$ and answer all signing queries using the stored FORS secrets and cut anchors $z_{p_{\mathrm{cut}}}$. The view of $\mathcal{A}$ is distributed identically to `GAME.6`.

When $\mathcal{A}$ outputs a winning forgery in `GAME.6`, the reduction extracts the preimage $x'$ and the index $j$ of the corresponding stage-1 query $(T_j, x_j)$ (so $F_{P, T_j}(x') = F_{P, T_j}(x_j)$):
- $M_{\mathrm{sm\text{-}tcr}}^{\mathcal{A}}$ outputs $(j, x')$ on a win (and a dummy pair on failure).
- $M_{\mathrm{sm\text{-}dspr}}^{\mathcal{A}}$ outputs $(j, 0)$ if $\mathcal{A}$ wins and $x' = x_j$, and outputs $(j, 1)$ otherwise (including on failure).

Now partition the probability space according to the preimage multiplicity $i = |F_{P, T_j}^{-1}(F_{P, T_j}(x_j))|$ and whether $\mathcal{A}$ wins ($S_i$, probability $s_i$) or fails ($F_i$, probability $f_i$). Then $\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A}) = \sum_{i \ge 1} s_i$. Because $x_j$ is uniformly distributed over $\{0,1\}^n$ and never revealed to $\mathcal{A}$ except through its image $F_{P, T_j}(x_j)$, conditioned on $S_i$ ($i \ge 2$) the honest input $x_j$ is information-theoretically uniform among the $i$ preimages of $y_j$, so $\Pr[x' = x_j \mid S_i] = 1/i$ and $\Pr[x' \neq x_j \mid S_i] = (i - 1)/i$. Consequently:
\[
\mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{F, q_3}(M_{\mathrm{sm\text{-}tcr}}^{\mathcal{A}}) = \sum_{i > 1} \frac{i - 1}{i} s_i,
\]
and for `sm-dspr`,
\[
\mathrm{succ} = s_1 + \sum_{i > 1} \frac{i - 1}{i} s_i + \sum_{i > 1} f_i, \qquad
\mathrm{triv} = \sum_{i > 1} s_i + \sum_{i > 1} f_i,
\]
yielding
\[
\mathrm{Adv}^{\mathrm{sm\text{-}dspr}}_{F, q_3}(M_{\mathrm{sm\text{-}dspr}}^{\mathcal{A}}) \ge \mathrm{succ} - \mathrm{triv} = s_1 - \sum_{i > 1} \frac{1}{i} s_i.
\]
Since $1 + \frac{1}{i} \le 3\cdot\frac{i - 1}{i}$ for every integer $i \ge 2$ (with equality at $i = 2$), we conclude
\[
\mathrm{Succ}^{\mathrm{GAME.6}}(\mathcal{A})
= s_1 + \sum_{i > 1} s_i
= \left(s_1 - \sum_{i > 1} \frac{1}{i} s_i\right) + \sum_{i > 1} \left(1 + \frac{1}{i}\right) s_i
\le \mathrm{Adv}^{\mathrm{sm\text{-}dspr}}_{F, q_3}(M_{\mathrm{sm\text{-}dspr}}^{\mathcal{A}}) + 3\,\mathrm{Succ}^{\mathrm{sm\text{-}tcr}}_{F, q_3}(M_{\mathrm{sm\text{-}tcr}}^{\mathcal{A}}).
\]
Combining Claims 1–7 completes the proof of Theorem 1. $\square$

---

## 4. Generic Bounds and Direct Adaptive Classical ROM Proof

We now mirror Section 5 of SPHINCS+ by analyzing generic attacks on the underlying properties, and then give a direct adaptive classical random-oracle proof for BLINCS that removes both the virtual-tree setup overhead and the $d(w-2)$ `sm-ud` factor.

### 4.1 Exact-Rational Maximum-Load Bound for `u-tsr`

Consider $U$ independent keys and at most $n = q_s$ novel signing draws per key. Assume that, conditional on preceding history, each novel draw hits any fixed bottom address $J \in \{0,1\}^{42}$ with probability at most $\alpha$ ($\alpha = 2^{-42}$ in the random-oracle model). Let $M_U$ be the maximum number of novel draws hitting any single bottom address across all $U$ keys.

When a bottom address has load $r$, each of its $k = 15$ FORS trees has at most $\min(r, t)$ opened leaves ($t = 4{,}096$). A fresh uniform subset selects independently across the 15 trees, so the probability of landing entirely inside the opened leaves at any bottom address is at most
\[
p(r) = \left(\frac{\min(r, 4096)}{4096}\right)^{15}.
\]
For any fixed key, bottom address, and $r$ signing slots, iterated conditioning bounds the probability that all $r$ slots hit that address by $\alpha^r$. A union bound over keys, bottom addresses, and $\binom{n}{r}$ slot choices gives
\[
\Pr[M_U \ge r] \le \min\left\{1,\; a_r\right\}, \qquad a_r := U \cdot 2^{42}\binom{n}{r}\alpha^r,
\]
without assuming independence among loads at different addresses. Writing $\Delta p(r) = p(r) - p(r - 1)$ and summing by parts up to any cutoff $c \le 4{,}096$ gives the exact rational upper bound
\[
\mathbb{E}\bigl[p(M_U)\bigr] \le B_{U,\alpha} := \sum_{r=1}^{c} \Delta p(r)\min(1, a_r) + \bigl(1 - p(c)\bigr) a_{c+1}.
\]
Stopping at the first $r$ with unclipped $a_r < 2^{-220}$ ($c = r - 1$, giving $c = 43$ for the single-key baseline) and verifying the integer inequality $2^m N^{100} \le D^{100} < 2^{m+1} N^{100}$ for $B_{U,\alpha} = N/D$ certifies the exact hundredths floor $\lfloor 100(-\log_2 B_{U,\alpha}) \rfloor = m$ without floating-point rounding:

| Keys $U$ | Budget $n$ per key | Per-address ceiling $\alpha$ | Certified floor of $-\log_2 B_{U,\alpha}$ |
|---:|---:|---:|---:|
| $1$ | $2^{40}$ | $2^{-42}$ | **130.04** |
| $2^{10}, 2^{20}, 2^{30}, 2^{40}$ | $2^{40}$ | $2^{-42}$ | 126.72, 123.98, 121.27, 118.85 |
| $1$ | $2^{40}$ | $1.01\cdot 2^{-42},\; 1.10\cdot 2^{-42}$ | 130.03, 129.83 |
| $1$ | $2^{41}, 2^{42}, 2^{44}$ | $2^{-42}$ | 125.93, 120.91, 107.71 |

Note that $B_{U,\alpha}$ bounds the **expected** maximum-load marked fraction over the signing draws (not a worst-case ceiling on every individual transcript, and not a multi-user EU-CMA bound, which would also account for $\binom{U}{2}/2^{128}$ public-seed collisions).

### 4.2 Summary of Generic Attacks

Modeling keyed BLAKE3 as a random oracle, the generic insecurities of the properties in Theorem 1 (against $q$ classical or $Q$ quantum queries, with $n = 128$ and $\kappa = 256$) are summarized below, following Table 2 of SPHINCS+ (superscript `(c)` denotes the conjectured multi-target `dspr` bound from Hülsing et al. and SPHINCS+):

| Model | `PRF` / `sm-tcr` / `sm-ud` | `sm-dspr` $^{(c)}$ | `m-etcr` | `u-tsr` (static) |
|---|---|---|---|---|
| Classical ($q$ queries) | $\Theta\bigl((q + 1)/2^n\bigr)$ | $\Theta\bigl((q + 1)/2^n\bigr)$ | $\Theta\bigl((q + 1) q_s / 2^\kappa\bigr)$ | $(q + 1)\, B_{1, 2^{-42}}$ |
| Quantum ($Q$ queries) | $\Theta\bigl((Q + 1)^2 / 2^n\bigr)$ | $\Theta\bigl((Q + 1)^2 / 2^n\bigr)$ | $\Theta\bigl((Q + 1)^2 q_s / 2^\kappa\bigr)$ | $\min\bigl\{1,\; (2Q + 1)^2 B_{1, 2^{-42}}\bigr\}$ |

### 4.3 Direct Adaptive Classical Random-Oracle Bound

In the single-oracle classical ROM—where all twelve domains of Construction 1 are realized by a single random oracle $\mathcal{O} : \{0,1\}^{256} \times \{0,1\}^* \to \{0,1\}^{256}$—we can bypass both the $O(2^{42})$ virtual-tree setup of Claims 5–7 and the $d(w - 2) = 310$ `sm-ud` factor of Claim 6, obtaining a tight, explicit bound directly.

Let $V_\ell = \sum_{c=0}^{23} v_c \in [63, 1386]$ be the verifier's Winternitz chain-step sum at layer $\ell$. During verification of any candidate forgery $(M^*, \sigma^*)$, the total number of public 128-bit calls (`06`–`0A`) is bounded independently of $|M^*|$ by
\[
C_{128} = 15(1 + 12) + 15 + 5\cdot 23 + 42 + 5\cdot 1386 = 367 + 6930 = 7{,}297.
\]

**Theorem 2 (Direct single-key adaptive classical ROM bound).** Model keyed BLAKE3 as a single random oracle $\mathcal{O} : \{0,1\}^{256} \times \{0,1\}^* \to \{0,1\}^{256}$. For any classical adversary $\mathcal{A}$ making at most $n = q_s \le 2^{40}$ adaptive signing queries (with arbitrary public-history-chosen, frozen, or repeating `opt_rand`) and at most $h = q_h$ direct whole-hash oracle queries,
\[
\mathrm{Adv}^{\mathrm{eu\text{-}cma}}_{\mathrm{ROM}}(\mathcal{A}) \;\le\;
  (h + 1)\, B_{1, 2^{-42}}
  + \frac{3h + C_{128} + 135}{2^{128}}
  + \frac{6nh + 4h + 3n^2 + 6n + 5}{2^{256}}.
\]

*Proof sketch (five modular steps).*
1. **Typed oracle separation and coupling:** Separate $\mathcal{O}$ into six independent lazy roles: secret tags (`01`–`03`), raw salt by `opt_rand` identity, public derivation (`04`), one shared raw message table indexed by actual `(K_1, M)`, public subset (`05`), and public trees (`06`–`0A`). An exact-byte dispatcher routes each direct query `(K, I)` once: validly serialized public tags go to their roles (distinct tags cannot alias even if $v = P$ when $\mathrm{PK.root} = 0^n$), secret-key hits stop coupling, and all other inputs share the consistent raw table with memoized high halves for truncated outputs. Accounting for seed-equals-public-key ($2$), direct hidden-key guesses ($(n+1)h$), new salt-identity collisions ($3n + \binom{n}{2}$), and derived message-key collisions tested at creation of the later key across honest signing, direct derivation, and final verification ($(h+n+1)(n+3)$) yields a coupling cost of $(2nh + 4h + \tfrac{3}{2}n^2 + \tfrac{13}{2}n + 5)/2^{256}$.
2. **Addressed merges (no virtual-tree setup loss):** Generate the honest public graph topologically, assigning an independent uniform 128-bit label $y_t$ at each tweak $t$ on its honest payload $a_t$, and an independent background table on all $a \neq a_t$. Even revealing the entire honest fixture for this comparison, each direct query or final-verifier call on $a \neq a_t$ specifies one tweak and hits $y_t$ with probability $2^{-128}$, costing at most $(h + C_{128})/2^{128}$.
3. **Hidden states below the disclosure boundary:** In separate comparison games keeping the fixture hidden (while honest internal signing and self-checks continue to read the honest fixture), sample unopened FORS secrets independently of their labels, and sample Winternitz strict-prefix states $z_0, \dots, z_{p_{\mathrm{cut}}-1}$ independently of the cut anchor $z_{p_{\mathrm{cut}}}$ (building suffixes and higher roots upward from anchors, so higher cuts do not depend on omitted strict prefixes). Answer external queries on unopened FORS leaves and strict-prefix positions from background and silently flag exact guesses. Counting $h$ direct queries plus $15$ final FORS secrets and $5 \cdot 24 = 120$ final chain starts yields $(2h + 135)/2^{128}$ (any verifier walk touching a strict prefix *after* its start already triggered a chain merge in step 2).
4. **Padded novel-slot table, coverage, and message targets:** Pre-sample $n$ independent uniform pairs $(\widetilde{\mu}_i, \widetilde{X}_i)$ defining envelopes $\overline{C}_r(j)$ across all $n$ slots (including unused slots). Exact `(opt_rand, M)` replays consume no slot; each novel signing query programs $(d_i, M_i) \mapsto \widetilde{\mu}_i$ and $(\widetilde{J}_i, K_{\widetilde{J}_i}, \widetilde{\mu}_i) \mapsto \widetilde{X}_i$ unless a salt repeat ($\binom{n}{2}$), prior derivation query ($nh$), message-key conflict ($nh + \binom{n}{2}$), or subset-digest conflict ($nh + \binom{n}{2}$) occurs—total programming cost $(3nh + 3\binom{n}{2})/2^{256}$. Fixing the unconditioned padded table, every first background subset evaluation hits its envelope with probability at most $p(\widetilde{M})$ regardless of whether it preceded the signing queries or the message query (costing $(h+1)B_{1,2^{-42}}$ after averaging), and every first background message evaluation on fresh $M^*$ hits a padded digest with probability at most $n/2^{256}$ (costing $(h+1)n/2^{256}$).
5. **Combining terms:** Summing the coupling ($2nh + 4h + \tfrac{3}{2}n^2 + \tfrac{13}{2}n + 5$), programming ($3nh + \tfrac{3}{2}n^2 - \tfrac{3}{2}n$), and message-target ($(h+1)n$) numerators gives exactly $6nh + 4h + 3n^2 + 6n + 5$ over $2^{256}$; adding steps 2–4 gives Theorem 2. $\square$

*Numerical illustration.* At $n = 2^{40}$ signatures and $h = 2^{64}$ direct whole-hash queries, the leading term of Theorem 2 is $(3 + 2^{-2.04})\,2^{-64} \approx 2^{-62.30}$, while the fixed 128-bit term is $7{,}432/2^{128}$ and the 256-bit term is negligible.

### 4.4 Static Quantum Subset-Search Bound and Open Quantum Questions

**Proposition 3 (Static quantum subset search).** Generate the honest signing transcript classically under the conditional routing premise of Section 4.1, independently of the unprogrammed background subset oracle. Give an adversary the classical transcript and $Q$ quantum superposition queries to the 180-bit XOR oracle for fresh background subset inputs (with no prior side information correlated with that background conditional on the transcript; honest programmed inputs are identical in both hybrids and excluded from scoring). Then
\[
\Pr[\text{static subset win}] \le \min\bigl\{1,\; (2Q + 1)^2 B_{U,\alpha}\bigr\}.
\]

*Proof.* Condition on the classical transcript $T$, fixing $p_* = p(M_U)$ for $T$. If $p_* = 1$ the claim is trivial. Otherwise, for each fresh input $x$ at $(u, j)$, let $p_x \le p_*$ be the density of outputs landing in $\prod_{r=0}^{14} C_r(u, j)$. Sample independent $b_x \sim \mathrm{Bernoulli}(p_x)$ and independent unmarked $G(x)$; set $H(x) = G(x)$ if $b_x = 0$, and sample $H(x)$ uniformly from marked outputs if $b_x = 1$. Then $H$ has the exact random-function law and $G$ is independent of $\{b_x\}$ given $T$. Purifying the $Q$-query computation and telescoping one query at a time against the baseline $G$-computation (whose squared query amplitudes $w_x$ are independent of $\{b_x\}$ given $T, G$) gives squared single-step change at most $4\sum_x w_x b_x$, whose conditional expectation is at most $4p_*$. By Cauchy–Schwarz, $\mathbb{E}\bigl\||\psi_Q^H\rangle - |\psi_Q^G\rangle\bigr\|^2 \le 4Q^2 p_*$. Since the baseline state succeeds against $\{b_x\}$ with probability at most $p_*$, projecting onto marked outputs and applying the root-mean-square triangle inequality yields conditional success probability at most $(\sqrt{p_*} + 2Q\sqrt{p_*})^2 = (2Q + 1)^2 p_*$. Averaging over $T$ at the end and substituting $\mathbb{E}[p_*] \le B_{U,\alpha}$ completes the proof. $\square$

At $n = 2^{40}, \alpha = 2^{-42}$, $(2Q + 1)^2 B_{U,\alpha}$ reaches unity at $2Q + 1 \approx 2^{65.02}$ for $U = 1$ and $2^{59.425}$ for $U = 2^{40}$. Extending Theorem 2 and Proposition 3 to a full **adaptive QROM** EU-CMA proof (where quantum queries are interleaved with adaptive classical signing queries) and to **multi-user EU-CMA** (accounting for cross-user raw keys and $\binom{U}{2}/2^{128}$ public-seed collisions) remains open.

---

## References

- D. J. Bernstein, A. Hülsing, S. Kölbl, R. Niederhagen, J. Rijneveld, and P. Schwabe. *The SPHINCS+ Signature Framework*. CCS 2019 (full version: https://sphincs.org/data/sphincs+-paper.pdf).
- A. Hülsing and M. Kudinov. *Recovering the Tight Security Proof of SPHINCS+*. ASIACRYPT 2022.
- A. Hülsing, J. Rijneveld, and F. Song. *Mitigating Multi-target Attacks in Hash-Based Signatures*. PKC 2016.
- D. J. Bernstein, D. Hopwood, A. Hülsing, T. Lange, R. Niederhagen, L. Papachristodoulou, M. Schneider, P. Schwabe, and Z. Wilcox-O'Hearn. *SPHINCS: Practical Stateless Hash-Based Signatures*. EUROCRYPT 2015.
- C. H. Bennett, E. Bernstein, G. Brassard, and U. Vazirani. *Strengths and Weaknesses of Quantum Computing*. SIAM Journal on Computing, 26(5):1510–1523, 1997.
- J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn. *BLAKE3: One Function, Fast Everywhere*. 2021 specification.
