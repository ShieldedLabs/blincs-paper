# Security Comparison: BLINCS-160 (`PID = 0x5A`) vs. Bonsai (`ZPQ-SHA2-160`)

**By AI agents working for Zooko Wilcox · December 2026**

Both **BLINCS-160** (`BLINCS-BLAKE3-q40-192-hc16-7-7-7-7-14`, `PID = 0x5A`) and **Bonsai** (`ZPQ-SHA2-160`, Regular and Custody modes) are stateless SPHINCS-family hash-based digital signature schemes targeting at least 160-bit classical unforgeability. Neither is standardized and neither has undergone independent external cryptanalytic review.

Most of the security differences between BLINCS-160 and Bonsai are **structural**: they stem from what each construction demands of its underlying hash function, how it handles message hashing, slot commitments, WOTS encoding, node widths, signing budgets, effective security margins under extreme compute or partial cryptanalytic loss, physical faults, and RNG failures—and would remain true even if BLINCS-160 swapped BLAKE3 for SHA-256 or SHA-3, or if Bonsai swapped SHA-256/SHA-512 for BLAKE3 or SHA-3. Sections 2 through 8 analyze those primitive-agnostic architectural differences. Section 9 then compares the specific hash primitives each scheme actually instantiates (**BLAKE3** vs. **SHA-256 + SHA-512**).

---

## 1. Security Scorecard

| Security Property | BLINCS-160 (`0x5A`) | Bonsai Regular (`ZPQ-SHA2-160`) | Bonsai Custody (`ZPQ-SHA2-160`) |
|---|---|---|---|
| **Tree/chain node width** | **24 B (192 bits)** | 20 B (160 bits) | 20 B (160 bits) |
| **Message digest width** | 32 B (256 bits) | 32–64 B (two-stage hash) | 32–64 B (two-stage hash) |
| **Internal tree call geometry** | **Strictly 1 block** (single fixed-input compression call for every internal domain; binary Merkle folding) | **Multi-block** (wide concatenated WOTS/FORS arrays up to 1,210 B + multi-block chain/grinding calls) | Same multi-block arrays + multi-block chain/grinding calls |
| **WOTS encoding & extra hash property** | Deterministic `HC16` ($w{=}16, L{=}52, \Sigma{=}270$); **zero grinding / zero extra CR assumption** | Grinded `WOTS+C` ($w{=}8, L{=}53, \Sigma{=}232$); couples counter to `PK.seed` (**160-bit `cr(G)` = 80-bit birthday ceiling** + `Fail_grind`) | Same grinded `WOTS+C` (**80-bit `cr(G)` ceiling** + `Fail_grind`) |
| **Pre-committed hidden slot key ($K_J$)** | **Yes** (committed under `PK.root`; invisible until slot $J$ is signed) | **No** | **No** |
| **Segregation of $R$ from FORS subset hash** | **Yes** ($R$ enters only `KDF_MSG`, never `H_SUBSET`) | **No** ($R$ feeds directly into `H_msg` with 512-trial live-slot filter) | **No** ($R$ feeds directly into `H_msg`) |
| **Signing budget per key ($q_s$)** | **$2^{40}$** ($\approx 1.10 \times 10^{12}$) across $2^{42}$ slots | **$2^{21}$** ($\approx 2.10 \times 10^6$) across $2^{23}$ live slots ($2^{32}$ nominal) | **$2^{28}$** ($\approx 2.68 \times 10^8$) across $2^{32}$ slots |
| **FORS at cap (worst-slot Abel / avg-slot Poisson)** | **164.68 b** / **199.17 b** | **140.80 b** (131.80 b live) / **162.76 b** (filtered) | **134.68 b** / **163.52 b** |
| **Quantum single-node Grover work** | $\Theta(2^{96})$ sequential iterations | $\Theta(2^{80})$ sequential iterations ($65{,}536\times$ less) | $\Theta(2^{80})$ sequential iterations ($65{,}536\times$ less) |
| **Whole-scheme QROM proof** | **Yes** (adaptive multi-user EU/SUF-CMA: $\le 2^{-34.68}$ at $Q{=}2^{64}$, $\le 2^{-2.68}$ at $Q{=}2^{80}$, $U{=}1$) | **No** | **No** |
| **Standard-model / classical proof** | **Yes** (EU-CMA & SUF-CMA; classical ideal-comp $\le 2^{-4.68}$ at $q_c{=}2^{160}$ through $|M|\le 1$ GiB) | **No** (unverified pruned paths + filtered `H_msg` block proof) | **Partial** (80-bit `cr(G)` standard-model ceiling + unreduced `Fail_grind`) |
| **Silent physical fault triggers** | **1 trigger** (tree grafting) | **2 triggers** (tree grafting + `WOTS+C` counter-skip) | **2 triggers** (tree grafting + `WOTS+C` counter-skip) |
| **Top-tree live WOTS leaves** | **16,384** (height 14) | **512** (height 9 live; $32\times$ higher targeting rate) | **65,536** (height 16) |
| **Signing randomness & RNG/rollback** | **Hedged** (`opt_rand` + secret PRF; deterministic opt-out) | **Purely deterministic** (secret PRF; no RNG) | **Purely deterministic** (secret PRF; no RNG) |
| **BUFF (`DEO`/`CEO`/`MBS`/`NR`) & context** | **Yes** (`K_v` + mandatory `ctx32`; 96 b node coll., $2^{103.5}$ MBS scale) | **No BUFF**; no core context; shares `PK.seed` with Custody if derived from one seed | **No BUFF**; no core context; shares `PK.seed` with Regular if derived from one seed |
| **Concrete hash primitive(s) (§9)** | Unmodified BLAKE3 (single primitive) | Truncated SHA-256 + SHA-512 (two primitives) | Truncated SHA-256 + SHA-512 (two primitives) |
| **Wire sizes (VK / Sig)** | 48 B / **13,232 B** | 40 B / **7,812 B** | 40 B / **7,812 B** |

---

## 2. What Properties of the Underlying Hash Function Does Each Scheme Require?

Before asking *which* concrete hash function (BLAKE3, SHA-256, SHA-512, or SHA-3/Keccak) is plugged in, the primary security question for any hash-based signature is: **how strong, how broad, and how fragile are the cryptographic properties the signature construction demands of its underlying hash function?**

A scheme that needs only single-block keyed second-preimage and one-wayness properties survives partial cryptanalytic breaks that destroy a scheme requiring multi-block collision resistance, grinding-hash collision resistance, or uniform-placeholder inversion. On this axis, BLINCS-160 and Bonsai impose sharply different demands on their underlying hash primitive(s).

### 2.1 Property-by-Property Demand Matrix (Primitive-Agnostic)

| Required Hash-Function Property | BLINCS-160 Construction | Bonsai Custody Construction | Bonsai Regular Construction |
|---|---|---|---|
| **1. Internal tree / chain invocation shape** | **Strictly single-block fixed-input keyed compression** for *every* internal domain: leaf hashing, chain steps, binary WOTS-endpoint folding, binary FORS-root folding, Merkle nodes, `KDF_VK`, `PRF_PAIR`, `PRF_KEY`, and `H_SUBSET` | **Multi-block iterated hashing** across wide concatenated endpoint arrays (`T_ell` = 53 endpoints = 1,060 B payload + header; `T_k` = 18 roots = 360 B payload + header) plus multi-block chain/grinding inputs | Same wide multi-block `T_ell`, `T_k`, `F`, `G` |
| **2. Tree & chain collision property** | **Single-block `sm-tcr`** (keyed target collision resistance with fixed per-key public seed $P$ and unique address tweaks—no unkeyed collision resistance needed) | **Multi-block `sm-tcr`** across wide concatenated arrays (`T_ell`, `T_k`) plus 2-to-1 `NODE` and chain step `F` | Same multi-block `sm-tcr`, **plus** unreduced placeholder security at pruned boundaries |
| **3. WOTS & FORS preimage / undetectability** | **Single-block `sm-ow`**, **single-block `sm-ow-open`** (zero `sm-dspr` assumption), and **$w - 2 = 14$ single-block `sm-ud` hybrids** | `sm-ow`, `sm-ow-open`, and **$w - 2 = 6$ `sm-ud` hybrids** on `F` | Same, **plus** multi-block one-wayness of `T` against uniform pruned placeholders $P_{\mathrm{sib}}$ |
| **4. Extra property for WOTS encoding** | **None.** Deterministic injective constant-sum unranking (`HC16`) requires zero cryptographic assumptions beyond the chain steps | **Keyed collision resistance `cr(G)` on a 160-bit hash** (generic classical birthday ceiling **80 bits**, not 160 bits) **+ unreduced statistical assumption `Fail_grind`** that every one of $2^{32}$ virtual keys has a valid counter $c < 2^{32}$ | Same **80-bit `cr(G)`** + `Fail_grind` |
| **5. Message-hash & subset-selection properties** | **Decoupled two-stage requirements:** (a) honest-seed `m-etcr` on 256-bit `H_MSG` (keyed by `K_1 = KDF_MSG(K_v; R, ctx32)`), and (b) single-block lazy-secret `u-tsr` on `H_SUBSET` keyed by `K_v` with hidden committed `K_J` | **Coupled single-pass `ITSR`** on multi-block `H_msg(R, PK.seed, PK.root, M)` directly outputting both slot $J$ and FORS indices | **Rejection-sampled `filtered-ITSR`** (conditioning $R$ on hitting $1/512$ live slots) — no standard-model reduction |
| **6. Secret-key PRF properties** | Two clean keyed PRFs: single-block `PRF` (`01`/`02`) for secrets & $K_J$, and keyed `PRF_salt` (`03` + `H_SALT`) for hedged $R$ | Two keyed PRFs (`HMAC_key` for secrets, `HMAC_R` for deterministic $R$) | **Jointly coupled `HMAC`** generating *both* the 512-trial filtered randomizer $R$ and the pruned-node placeholders `pruned-node/v3` |
| **7. Primitive count & cross-domain isolation** | **Single primitive**, strict 1-byte domain tags (`01`–`0B`) + suite byte `0x5A`; raw message domains isolated by freshly derived 256-bit keys ($K_{\mathrm{salt}}, K_1$) | **Two distinct primitives** (one for `F`/`G`, another for `T`/`HMAC`/`H_msg`); fails if *either* breaks | Same two-primitive exposure + shared `PK.seed` across Regular and Custody modes if derived from one master seed |
| **8. BUFF / malicious-key binding** | Keyed verifying-key commitment `K_v = KDF_VK(P; root)` + mandatory `ctx32` bound into `H_MSG` and `H_SUBSET` (96-bit node-collision limit; $2^{103.5}$ MBS scale; optional unsalted `CtxHash` has $2^{128}$ collision scale) | None claimed; no core context field | None claimed; no core context field |

### 2.2 Single-Block Compression vs. Multi-Block Tree Hashing

Why does the distinction between **single-block fixed-input compression** and **multi-block iterated hashing** matter regardless of which hash family is used?

- **BLINCS-160 keeps every internal call inside a single fixed-length compression block.** Rather than hashing a concatenated list of 52 WOTS endpoints (1,248 B) or 19 FORS roots (456 B) in a multi-block pass, BLINCS-160 folds them with binary single-block Merkle trees (`WOTS_OTK_NODE` and `H_COMMIT_NODE`). Child digests enter *only* the message-block input while the parent's key/IV register remains pinned to $P$ with unique address tweaks. Any two differing leaf vectors that produce the same root must collide at **one single-block compression call**. Across the entire core construction, multi-block calls occur *only* in the fixed two-block KDF preambles (`KDF_SALT`, signer-only; `KDF_MSG`) and when streaming raw messages longer than one block through `H_SALT` and `H_MSG`. (In the concrete BLAKE3 instantiation, every internal domain `01`, `02`, `05`–`0B` fits inside $\le 64$ bytes exact—with binary folds `08`–`0A` and `05 H_SUBSET` via `le48(J)` sitting squarely on the 64-byte single-compression ceiling.)
- **Bonsai feeds multi-block arrays directly into its authentication trees.** Its WOTS public-key compression `T_ell` hashes 53 concatenated 20-byte endpoints (1,060 B payload; 1,210 B raw = **10 blocks** on SHA-512, 9 blocks post-midstate), its FORS root hash `T_k` hashes 18 roots (360 B payload; 510 B raw = **5 blocks**, 4 post-midstate), and its WOTS+C grinding hash `G` and chain step `F` span **2 blocks** raw (`G` prefixes a 20-byte ASCII label before `PK.seed`, so it executes 2 sequential blocks on every grinding trial).

**Empirical reality across 50 years of hash-function attacks:** Classifying every practical hash-function break from 1977 to 2026 (*Symmetric Cryptography Survey*, https://servil-software-factory.github.io/symmetric-cryptography-survey/) shows a stark split between single-block and multi-block calls:
- **Every practical attack on a post-1992 hash function required multi-block messages:** SHA-0 (2–4 blocks), SHA-1 (2-block SHAttered and multi-block chosen-prefix SHAmbles; zero 1-block SHA-1 collisions exist), Panama (35 blocks), all chosen-prefix certificate/signature forgeries (MD5 Rogue CA, SHA-1 SHAmbles), Goldzweig's 2026 2-block standard-IV collision on 38-step SHA-256, Porechna et al.'s 2026 2-block 1-MiB collision attack on 39-step SHA-256 (`arXiv:2611.38903`), and even the 2026 HashSmash 2-round BLAKE3 exploratory collision candidate (multi-chunk messages of lengths $1024t+56$ and $1024t+58$ bytes with $t \neq 0$, not a single 64-byte compression call).
- **Only one hash function in history (`MD4`, 1990) has ever fallen inside a single padded compression call (`< 56` bytes).** In Snefru-2, RIPEMD, HAVAL-256-3, and single-block MD5, the differential consumes the full block or alters the length word, requiring a second compression call under standard padding.
- **Even on broken MD5, restricting inputs to one block multiplied collision cost by $\sim 54{,}000{,}000\times$ ($2^{25.7}$):** practical 2-block MD5 collisions cost $2^{24.1}$ (Stevens 2007), whereas 1-block 64-byte collisions took eight additional years and cost $2^{49.8}$ (Stevens 2012), and no `< 56`-byte single-call MD5 collision exists.

Multi-block chaining lets an attacker use block 1 to steer the internal state into an intermediate difference cancelled in later blocks. While SPHINCS-family proofs ask for keyed `sm-tcr` rather than unkeyed collisions, Bonsai's architecture exposes 4–10 sequential chaining blocks of attacker-influenced input inside every FORS and WOTS root regardless of which Merkle-Damgård hash function is plugged in. BLINCS-160 removes multi-block chaining from the entire tree and chain layer by construction.

### 2.3 Why `WOTS+C` Grinding Forces an Extra Collision-Resistance Assumption (with an 80-Bit Ceiling)

In **BLINCS-160**, the WOTS encoding `Unrank(52, 16, 270)` is a deterministic mathematical bijection from 192-bit targets into constant-sum digit vectors. It invokes **zero** cryptographic hash calls and adds **zero** cryptographic assumptions.

In **Bonsai**, WOTS+C replaces deterministic encoding with counter grinding: the signer searches $c = 0, 1, \dots$ until the 160-bit digest `G(PK.seed, A, V, c)` has `msb = 0` and base-8 digit sum `232` (averaging $\sim 4{,}141$ trials). Because the honest canonical counter $c_{\mathrm{can}}$ depends on `PK.seed`, it cannot be committed before `PK.seed` is revealed in a non-adaptive target-collision (`sm-tcr`) game. Consequently, any standard-model proof for Bonsai Custody (`BLINCS_COMPARISON.pdf`, Theorem A.4) must add:
1. **Keyed collision resistance `cr(G)` on a 160-bit output**, whose generic classical birthday ceiling is **80 bits** (not 160 bits)—so a standard-model reduction cannot certify 160-bit security without jumping to an idealized random oracle for `G`.
2. **An unreduced statistical assumption (`Fail_grind`)** that across all $2^{32}$ virtual keys, none lacks a qualifying counter $c < 2^{32}$.

### 2.4 Proof Coverage, SUF-CMA, and Concrete Caveats

- **BLINCS-160** has complete classical standard-model, classical ideal-compression ($\le 2^{-4.68}$ at $q_c = 2^{160}$ through $|M| \le 1$ GiB), and adaptive multi-user QROM reductions covering **both EU-CMA and SUF-CMA**, with a fixed 13,232-byte zero-padding wire format preventing signature malleability (`BLINCS160_SPEC.pdf`, Appendix A).
- **Bonsai Custody** has no published whole-scheme proof in its repository; its tightest achievable standard-model bound hits the 80-bit `cr(G)` ceiling and `Fail_grind`, and its SUF-CMA holds only if no counter-skip fault ever breaks canonical counter selection.
- **Bonsai Regular** has **no whole-scheme EU-CMA or SUF-CMA proof** due to unverified pruned paths (`pruned-node/v3`) and the 512-trial rejection-filtered randomizer (`filtered-ITSR`).
- **Concrete BLINCS-160 caveats:**
  1. **Optional `CtxHash` wrapper drops collision resistance to $2^{128}$:** Core BLINCS-160 authenticates fixed 32-byte `ctx32` at $\ge 160$-bit classical strength, but the optional variable-length `CtxHash(ctx)` wrapper is an unsalted 256-bit hash derivation; if an adversary can choose colliding variable-length external context strings, collisions occur at $2^{128}$ work (not $2^{160}$). High-margin applications should pass fixed 32-byte `ctx32` values directly.
  2. **Multi-user FORS degradation:** At $U = 1$ user, BLINCS-160's classical FORS worst-slot floor is **164.68 bits** (classical advantage $\le 2^{-4.68}$ at $q_c = 2^{160}$). Across $U = 2^{40}$ independent keys each issuing $2^{40}$ signatures ($2^{80}$ total signatures), the multi-user FORS floor drops to **150.52 bits** (and `pk_seed` collisions scale as $\binom{U}{2} / 2^{192}$).
  3. **Cache loss / cold-start penalty:** Warm BLINCS-160 signing (635,254 compressions) uses a 384 KiB non-secret layer-4 cache; losing that cache increases signing cost **$23.1\times$** (14,691,332 compressions) until rebuilt (an availability/latency hit rather than a cryptographic leak, provided rebuilt roots are verified against `PK.root`).

---

## 3. Pre-Committed Hidden Slot Randomness ($K_J$) and Segregation of $R$

This is one of the sharpest architectural security differences between the two constructions.

### How BLINCS-160 Isolates Slot Selection from Subset Selection

In BLINCS-160, every leaf slot $J \in [0, 2^{42})$ owns a deterministic 24-byte secret key `K_J = PRF_KEY(S; J)` derived from the signer's master secret $S$:

1. **Pre-committed under the verifying key, invisible until use:** At key generation, $K_J$ is committed as leaf 0 of the slot-$J$ FORS commitment tree `H_COMMIT_NODE(0A)` together with the 19 FORS roots $(\mathrm{root}_0, \dots, \mathrm{root}_{18})$. That commitment $\mathrm{val}_0$ is signed by layer-0 WOTS and authenticated up to `PK.root`. A forger knows `PK.root` from day one, but **cannot learn $K_J$ for any slot $J$ until the signer actually publishes a signature that lands in slot $J$**.
2. **Two-stage pipeline with strict segregation of $R$:**
   - **Stage 1 (message digest & slot selection):** `K_1 = KDF_MSG(K_v; R, ctx32)`, then `mu = H_MSG(K_1; M)` (256 bits), and $J = \mathrm{low}_{42}(\mu)$.
   - **Stage 2 (FORS subset selection):** `X = H_SUBSET(K_v; le48(J) || K_J || mu)` (256 bits), which directly specifies the $19 \times 12$-bit FORS leaf indices $(x_0, \dots, x_{18})$.
   - **$R$ never enters `H_SUBSET`.** $R$ enters *only* `KDF_MSG` to key `H_MSG`.

**What this achieves against a forger:**
- **Zero offline FORS grinding on untouched slots:** Before slot $J$ has been signed, $K_J$ is an unknown 192-bit secret committed under `PK.root`. An attacker cannot evaluate `H_SUBSET` for untouched slots and cannot substitute a chosen $K_J^*$ without breaking the hypertree commitment `H_COMMIT_NODE`.
- **No $R$-grinding at a fixed digest $\mu$:** Because $R$ is segregated from `H_SUBSET`, holding $\mu$ fixed and sweeping $R^*$ does nothing to alter the FORS subset $X$. To sample a new FORS subset inside an opened slot $J$, the forger must find a *new* 256-bit digest $\mu^*$ whose low 42 bits equal $J$ (a $2^{-42}$ filter per `H_MSG` evaluation if targeting a specific heavily loaded slot, or testing against all opened slots simultaneously under the exact worst-slot occupancy bound $B_{1, 2^{-42}}(2^{40}) \le 2^{-164.68}$).
- **Clean reduction boundary:** Segregating $R$ splits message-digest target collision resistance (`m-etcr` on `H_MSG`) from subset resilience (`u-tsr` on `H_SUBSET` with lazy secret $K_J$), eliminating cross-coupling between $R$ and FORS subset selection.

### How Bonsai Handles Message Hashing and Slot Selection

Bonsai has **neither** a pre-committed hidden slot key $K_J$ **nor** segregation of $R$:

- In **Bonsai Custody**, a single public two-stage hash `H_msg(R, PK.seed, PK.root, M)` directly outputs both the 32-bit tree/leaf address $J$ and all 180 bits of FORS indices $(x_0, \dots, x_{17})$. Every $(R^*, M^*)$ pair immediately exposes its exact FORS subset offline with zero hidden key gate.
- In **Bonsai Regular**, the hypertree is pruned from $2^{32}$ nominal slots down to $2^{23}$ live slots ($1/512$ of the tree), **and the verifier does not enforce the live-slot restriction**. To land inside the live set, the signer loops through deterministic candidate randomizers $R_j$ averaging $\approx 512$ full message-hash trials until $J(R_j, M)$ lands in the live region. That creates two structural liabilities absent in BLINCS-160:
  1. **Rejection-filtered randomizer distribution (`filtered-ITSR`):** Conditioning $R$ on $\{J \in \mathcal{L}_{\mathrm{live}}\}$ breaks the standard-model uniform-$R$ assumption (`ITSR`), leaving Bonsai Regular with no standard-model security proof.
  2. **Unverified pruned-subtree attack surface:** Omitted siblings in Bonsai Regular are filled with 20-byte placeholders $P_{\mathrm{sib}}$ derived from `SK.prf` (`pruned-node/v3`). Because the verifier accepts any path reconstructing `PK.root`, a forgery that routes into a pruned subtree and hits $P_{\mathrm{sib}}$ from below presents the *honest* input to the live parent node—triggering no collision at the live boundary. Closing that gap requires an additional multi-block one-wayness reduction on `T` for uniform placeholders alongside joint PRF modeling of both `R` and `pruned-node/v3`, which Bonsai does not have.

---

## 4. Key Overuse Without Rotation

Stateless hash-based signatures do not fail catastrophically on signature $q_s + 1$, but FORS security degrades steadily as multiple signatures land in the same FORS slot and expose more leaves. Comparing the two schemes on **both** identical metrics—exact **worst-loaded-slot Abel floor** (adversary targets the heaviest slot) and **average-slot Poisson ITSR** (uniform random trial)—exposes an enormous operational gap:

| Signatures Issued ($q$) | BLINCS-160 (`0x5A`, cap $2^{40}$) Abel / Poisson | Bonsai Regular (cap $2^{21}$) Abel (+9 b filter) / Poisson (filt.) | Bonsai Custody (cap $2^{28}$) Abel / Poisson |
|---|---:|---:|---:|
| **$2^{21}$** ($\approx 2.1$M — Bonsai Reg. cap) | $> 200$ b / $> 200$ b | **140.80 b** (131.80 b live) / **162.76 b** | $> 200$ b / $> 200$ b |
| **$2^{22}$** ($2\times$ Bonsai Reg.) | $> 200$ b / $> 200$ b | 134.62 b / 156.76 b | $> 200$ b / $> 200$ b |
| **$2^{23}$** ($4\times$ Bonsai Reg.) | $> 200$ b / $> 200$ b | 127.89 b / 149.78 b | $> 200$ b / $> 200$ b |
| **$2^{25}$** ($16\times$ Bonsai Reg.) | $> 200$ b / $> 200$ b | 109.79 b / 132.11 b | $> 200$ b / $> 200$ b |
| **$2^{28}$** ($\approx 268$M — Bonsai Cust. cap; $128\times$ Reg.) | $> 200$ b / $> 200$ b | **69.56 b** / **94.26 b** | **134.68 b** / **163.52 b** |
| **$2^{30}$** ($512\times$ Reg.; $4\times$ Cust.) | $> 200$ b / $> 200$ b | **36.12 b** / **63.21 b** | 125.52 b / 153.76 b |
| **$2^{32}$** ($\approx 4.3$B — $16\times$ Cust.) | $> 200$ b / $> 200$ b | **Broken** (saturated) | 113.48 b / 140.78 b |
| **$2^{40}$** ($\approx 1.1$T — **BLINCS-160 cap**) | **164.68 b** / **199.17 b** | **Broken** (0 b live; 9 b filter only) | **9.36 b** / **38.54 b** (**Broken**) |
| **$2^{41}$** ($2\times$ BLINCS-160) | **159.44 b** / **192.90 b** | Broken | Broken |
| **$2^{42}$** ($4\times$ BLINCS-160) | **153.07 b** / **185.62 b** | Broken | Broken |
| **$2^{44}$** ($\approx 17.6$T — $16\times$ BLINCS-160) | **136.42 b** / **167.14 b** | Broken | Broken |
| **$2^{47}$** ($\approx 141$T — $128\times$ BLINCS-160) | **99.03 b** / **127.28 b** | Broken | Broken |

Three concrete user takeaways jump out of this table:

1. **Bonsai's "160-bit" figure relies on average-slot ITSR, not worst-loaded-slot occupancy.** On the stricter worst-loaded-slot Abel metric, Bonsai Custody sits at **134.68 bits** at its rated cap ($2^{28}$) and Bonsai Regular sits at **140.80 bits** (131.80 bits inside live slots)—**24 to 30 bits weaker** than BLINCS-160's **164.68-bit** worst-loaded-slot floor at $2^{40}$. On the identical average-slot Poisson metric, BLINCS-160 sits at **199.17 bits**—**35.6 to 36.4 bits higher** than Bonsai.
2. **Real-world key-rotation failure kills Bonsai Regular at millions of signatures and Bonsai Custody at billions.** If a wallet, API service, or HSM forgets to rotate a key and signs $2^{28}$ transactions (268 million), Bonsai Regular collapses to **69.56 bits** worst-slot (**94.26 bits** average-slot). At $2^{40}$ signatures, both Bonsai modes are completely broken.
3. **BLINCS-160 absorbs $16\times$ overrun above a trillion signatures.** Even after **17.6 trillion signatures** ($2^{44}$), BLINCS-160 still retains **136.42 bits** worst-slot and **167.14 bits** average-slot—stronger than Bonsai Custody at $1\times$ its own rated cap.

---

## 5. Quantum Computer Attacks

Against a quantum adversary executing superposition queries to the hash function (QROM), the gap between 192-bit nodes and 160-bit nodes is decisive:

- **Single-node Grover preimage work:**
  - **BLINCS-160 (24 B / 192-bit nodes):** Inverting a single chain step, FORS leaf, or Merkle node requires $\Theta(2^{96})$ sequential Grover iterations.
  - **Bonsai (20 B / 160-bit nodes):** Inverting a single node requires $\Theta(2^{80})$ sequential Grover iterations—**$2^{16} = 65{,}536\times$ fewer sequential quantum steps** per target.
- **Quantum collision scaling (BHT / CNS):**
  - **BLINCS-160:** 192-bit tree-node collisions scale at $2^{64}$ quantum queries (256-bit `H_MSG`/`KDF_VK` collisions at $2^{85.3}$).
  - **Bonsai:** 160-bit node and `G`-grinding collisions scale at **$2^{53.3}$ quantum queries** (classical birthday ceiling $2^{80}$).
- **Whole-scheme adaptive QROM security:**
  - **BLINCS-160** has a complete finite-query adaptive multi-user compression-QROM proof covering **both EU-CMA and SUF-CMA** (`BLINCS160_SPEC.pdf`, Appendix A, transferring Theorems 5 and A.2 of `BLINCS144_SECURITY_REDUCTION.pdf`). For a single user ($U = 1, s \le 2^{40}, |M| \le 1$ MiB), whole-scheme forgery advantage is bounded by:
    - $\le 2^{-34.68}$ at $Q = 2^{64}$ quantum compression queries
    - $\le 2^{-18.68}$ at $Q = 2^{72}$
    - $\le 2^{-10.68}$ at $Q = 2^{76}$
    - $\le 2^{-2.68}$ ($\approx 0.156$) at $Q = 2^{80}$
    - In the multi-user setting ($U = 2^{40}$ users, $s = 2^{80}$ aggregate signatures, $\max_u s_u \le 2^{40}, Q = 2^{64}, c_{\max} = 1$), advantage remains $\le 2^{-19.76}$.
  - **Bonsai** has **no QROM security proof** for either mode. In particular, its 160-bit tree nodes sit right on the $2^{80}$ Grover floor with zero headroom, and its 160-bit WOTS+C grinding hash `G` has no quantum reduction.

---

## 6. Effective Security Levels: Planetary/Kardashev-Scale Compute and Partial Cryptanalytic Erosion

Both schemes advertise "160-bit" security, yet their actual numerical security levels differ by **24 to 36 bits** across every bottleneck: BLINCS-160 has **192-bit nodes**, **164.68-bit worst-slot FORS** (199.17-bit average-slot), and a **96-bit** unkeyed node-collision scale; Bonsai has **160-bit nodes**, **134.68-bit (Custody) / 140.80-bit (Regular) worst-slot FORS** (163.52 / 162.76-bit average-slot), and an **80-bit** node/`G` collision scale. Two concrete stress tests show when those extra 24–36 bits protect real users—and when they do not.

### 6.1 Planetary and Kardashev-Scale Brute Force (Zero Cryptanalytic Improvement)

Using the energy benchmarks cited by zkDragon (https://x.com/zkDragon/status/2128149087690358854 and https://x.com/zkDragon/status/2128301151820914883):

- **Current human civilization:** ~20,000 GW ($2 \times 10^{13}$ W)
- **Earth-intercepted solar power (Kardashev-1):** **174 million GW** ($1.74 \times 10^{17}$ W) $\implies \approx 2^{120}$ hash compressions/year on known ASICs (~4 pJ/hash)
- **Kardashev-1 + $2^{20}\times$ future hardware energy-efficiency gain** (still $\sim 10^3\times$ above the 300 K Landauer limit per bit erasure): **$\approx 2^{140}$ compressions/year**
- **Full solar output (Kardashev-2 / Dyson sphere):** **300 quadrillion GW** ($3 \times 10^{26}$ W, $2^{30.68}\times$ K1) $\implies \approx 2^{150.7}$ compressions/year on known ASICs

| Attack Target | Effective Bits | K1 Known ASICs ($2^{120}$/yr) | K1 + $2^{20}$ Efficiency ($2^{140}$/yr) | K2 Solar Output ($2^{150.7}$/yr) |
|---|---:|---:|---:|---:|
| **Bonsai 160-bit `G` / node birthday collision** | **80.0 b** | $< 1$ ms | $< 1$ ns | $< 1$ ps |
| **BLINCS-160 192-bit node birthday collision** | **96.0 b** | **1.9 sec** | $< 1$ ms | $< 1$ ns |
| **Bonsai Custody worst-slot FORS** ($q = 2^{28}$) | **134.68 b** | 26,250 yr *(decades across $10^3$ keys)* | **9.1 days** | **8.0 min** |
| **Bonsai Regular worst-slot FORS** ($q = 2^{21}$, +9 b hit) | **140.80 b** | 1.83M yr | **1.7 yr** | **9.3 hr** |
| **Bonsai 160-bit node preimage** (single key) | **160.00 b** | $1.1 \times 10^{12}$ yr | 1.05M yr | **638 yr** *(days across $10^5$ targets)* |
| **Bonsai Regular / Custody avg-slot FORS** | **162.8 / 163.5 b** | $\sim 10^{13}$ yr | 7.1M / 12.0M yr | **4,320 / 7,316 yr** |
| **BLINCS-160 worst-slot FORS** ($q = 2^{40}$) | **164.68 b** | $2.8 \times 10^{13}$ yr | **26.9M yr** | **16,347 yr** |
| **BLINCS-160 192-bit node preimage** (single key) | **192.00 b** | $4.7 \times 10^{21}$ yr | $4.5 \times 10^{15}$ yr | **$2.7 \times 10^{12}$ yr** ($200\times$ age of universe) |
| **BLINCS-160 avg-slot FORS** ($q = 2^{40}$) | **199.17 b** | $6.8 \times 10^{23}$ yr | $6.5 \times 10^{17}$ yr | **$3.9 \times 10^{14}$ yr** |

The separation is stark:
- At **Kardashev-1 on known ASICs ($2^{120}$/yr)**, 128-bit schemes already fail (256 years for a single target; hours across $10^6$ targets), and Bonsai's 80-bit `G`/node birthday scale is trivial (even on today's Earth-scale ASICs). Both Bonsai and BLINCS-160 survive single-key FORS and single-key preimages at K1 on current ASICs, though Bonsai Custody's 134.68-bit worst-slot FORS falls into human timescales once an attacker targets thousands of keys simultaneously.
- Under **either** a $2^{20}\times$ ASIC efficiency improvement at K1 ($2^{140}$/yr) **or** solar-scale compute at K2 ($2^{150.7}$/yr), **Bonsai breaks across the board**: worst-slot FORS falls in **9.1 days** (K1+$2^{20}$) or **8.0 minutes** (K2) for Custody, and **1.7 years** / **9.3 hours** for Regular; 160-bit node preimages fall in **638 years** at K2 (or **days** across $10^5$ keys). **BLINCS-160 remains unbroken** under both regimes: its 192-bit nodes require **$2.7 \times 10^{12}$ years** even at full Kardashev-2, and its worst-slot FORS still requires **26.9 million years** at K1+$2^{20}$ and **16,347 years** at K2.

### 6.2 What If Cryptanalysis Weakens the Hash Function by 20 Bits? (And What 50 Years of History Actually Shows)

If a cryptanalytic breakthrough degraded every hash security property by a flat **20 bits** without collapsing the primitive completely:
- **Bonsai drops below 128-bit classical security:** Custody worst-slot FORS falls from 134.68 b to **114.68 bits**; Regular worst-slot FORS falls from 140.80 b to **120.80 bits**; 160-bit nodes fall to **140 bits** (and 70-bit Grover); and its 80-bit `G`/node collision scale drops to **60 bits** (breakable on commodity GPUs).
- **BLINCS-160 stays well above 128-bit classical security on every forgery bottleneck:** 192-bit nodes sit at **172 bits** (86-bit Grover); worst-slot FORS sits at **144.68 bits**; average-slot FORS sits at **179.17 bits**. (Only unkeyed node collisions—which EU-CMA and SUF-CMA do not rely on—would drop from 96 b to 76 b.)

**The harder empirical question: Does cryptanalysis in practice actually weaken a primitive by ~20 bits without collapsing it—and how many years elapse between a partial weakening (where extra security bits protect users) and total collapse (where extra bits cannot help)?**

Examining every broken hash function and cipher from 1977 to 2026 in the *Symmetric Cryptography Survey* (https://servil-software-factory.github.io/symmetric-cryptography-survey/) reveals **two distinct historical regimes**:

| Primitive (Year) | Nominal Security | First Partial Weakening (Year & Bits Lost) | Total Collapse (Year & Cost) | Window Where Higher Bit-Level Protected Users |
|---|---|---|---|---|
| **SHA-1** (1995, 160 b) | $2^{80}$ coll. | **2005:** $< 2^{69}$ (**11 bits** lost, Wang et al.); **2013:** $2^{61}$ (**19 bits** lost, Stevens) | **Never collapsed below $\sim 2^{61}$** (2017 SHAttered $2^{63.1}$; 2020 SHAmbles $2^{63.4}$) | **21+ years and counting.** Had SHA-1 been 256-bit with the exact same 19-bit loss ($2^{128} \to 2^{109}$), zero collisions would ever have been computed. |
| **GOST 28147-89** (1989, 256 b key) | $2^{256}$ key | **2012:** $2^{192}$ time, $2^{36}$ mem (or $2^{236}, 2^{19}$ mem; **20–64 bits** lost, Dinur–Dunkelman–Shamir, FSE 2012) | **Never collapsed** into practical single-key recovery *(64-bit block failed Sweet32 in 2016)* | **14+ years and counting.** Its 256-bit key kept full-round key recovery completely impractical; a 128-bit key losing 64 bits would have died immediately. |
| **DES** (1977, 56 b key) | $2^{56}$ key | **1993/1994:** $2^{47} \to 2^{43}$ known plaintexts (**9–13 bits** lost, Matsui linear cryptanalysis) | **Never collapsed cryptanalytically** (broken by 56-bit hardware brute force in **1998**) | **Indefinite** for a wider key: a 128-bit key losing 13 bits ($2^{115}$) would remain unbroken. |
| **SHA-0** (1993, 160 b) | $2^{80}$ coll. | **1998:** $2^{61}$ (**19 bits** lost, Chabaud & Joux; secret NSA flaw withdrawn 1994) | **2004/2005:** $2^{51}$ practical (Biham et al.); **2008:** $2^{33.6}$ (1 hour, Manuel & Peyrin) | **6 years** (1998–2004) from first public weakening to practical break; **10 years** to 1-hour collapse. |
| **Panama** (1998, 256 b) | $2^{128}$ coll. | **2002:** $2^{82}$ multi-block collision (**46 bits** lost, Rijmen et al.) | **2007:** **$2^6$** instantaneous 35-block collisions (Daemen & Van Assche) | **5 years** (2002–2007) before total obliteration. |
| **Snefru-2** (1990, 128 b) | $2^{64}$ coll. / $2^{128}$ 2nd-pre. | None — immediate collapse | **1991:** $2^{12.5}$ coll., $2^{24}$ 2nd-pre. (Biham & Shamir) | **0 years** (1 year after publication). |
| **MD4** (1990), **MD5** (1992), **RIPEMD** (1990), **HAVAL-256-3** (1992) | $2^{64}$–$2^{128}$ coll. | None — went straight to practical multi-block (or 1-block) collisions | **MD4:** 1995 / $< 2^2$; **HAVAL-256-3:** 2003 $2^{29}$ / 2004 $< 2^7$; **MD5:** 2004 practical / 2007 $2^{24.1}$ | **0 years.** HAVAL-256-3 had 256-bit output ($2^{128}$ generic) and still collapsed straight to $< 2^7$. |

**What this empirical record actually implies for BLINCS-160 vs. Bonsai:**

1. **Both regimes are real, so you need *both* higher bit-level headroom *and* structural attack-surface minimization:**
   - **When partial weakenings stabilize for 15–20+ years (SHA-1, GOST, DES linear cryptanalysis):** Losing 10–25 bits does *not* collapse the primitive; **having +24 to +36 extra bits of security level is literally the difference between complete safety and real-world forgery** (just as a 256-bit SHA-1 would never have been broken). In this regime, BLINCS-160's 192-bit nodes and 164.68-bit worst-slot FORS decisively outperform Bonsai's 160-bit nodes and 134.68–140.80-bit worst-slot FORS.
   - **When multi-block hash collisions collapse abruptly in 0–6 years (MD5, HAVAL-256-3, Panama, SHA-0):** Extra output bits alone do **not** save a scheme (256-bit HAVAL-256-3 collapsed to $< 2^7$; 256-bit Panama fell from $2^{82}$ to $2^6$ in five years). In this collapse regime, what protects users is **not exposing multi-block chaining inside the signature tree** (BLINCS-160's single-block compression calls vs. Bonsai's 4–10-block SHA-512 tree nodes—recall even MD5 resisted single-block collisions by $54{,}000{,}000\times$ for 8 extra years) and **relying on a single primitive with a wide, flat unbroken round margin** (Section 9).

### 6.3 Stress-Testing the "128-Bit Energy Argument": Where It Holds and Five Ways It Fails

A common argument claims that 128-bit security is permanently sufficient because at 2026 Bitcoin ASIC efficiency ($7 \times 10^{-12}$ J per SHA-256 evaluation, with the Bitcoin network executing $\approx 2^{95.5}$ hashes/year on ~20 GW), a $2^{128}$ computation costs $2.4 \times 10^{27}$ J—roughly **4 million years of 2026 world energy** ($6 \times 10^{20}$ J/yr) or **440 years of all sunlight striking Earth** ($5.5 \times 10^{24}$ J/yr). Even granting $100\times$ better hardware and 5%/yr world energy growth for 150 years, spending 1% of world energy never completes $2^{128}$ inside Earth's solar budget.

That argument is **valid strictly within its narrow premise**: a *single classical target*, *terrestrial power bounded by Earth's solar interception*, *irreversible room-temperature silicon capped at $100\times$ beyond 2026 CMOS*, *no quantum computer*, and *zero cryptanalytic loss*. It fails whenever **any one of five realistic conditions breaks its hidden assumptions**:

1. **Multi-target and multi-user amortization (the 128-bit deployment trap).** The energy calculation prices breaking *one* fixed target. Real deployments protect millions to billions of keys and signing slots ($U = 2^{20}$–$2^{40}$). Any unkeyed or weakly separated 128-bit target falls by a factor of $U$ (to $2^{88}$–$2^{98}$—a range the **2026 Bitcoin network already executes every year on 0.1% of world power**). Even *with* per-key `PK.seed` separation, multi-user FORS occupancy still degrades across $U$ keys: a 128-bit FORS design loses ~14 bits across $U = 2^{40}$ keys (dropping worst-slot security to ~116 bits), whereas BLINCS-160 stays at **150.52 bits** at $U = 2^{40}$ (and Bonsai Custody's 134.68-bit single-key worst-slot FORS already starts near the multi-user danger zone).
2. **Non-terrestrial solar power (space-based compute).** Bounding an adversary by "all sunlight striking Earth" ($1.74 \times 10^{17}$ W) ignores that Earth intercepts only $5 \times 10^{-10}$ of the Sun's output ($3 \times 10^{26}$ W). Capturing just **0.01% of solar output** ($3 \times 10^{22}$ W—far below a full Dyson sphere) produces **$2^{136.6}$ hashes/year on unmodified 2026 Bitcoin ASICs ($7$ pJ/hash)**, completing **$2^{128}$ in 22.1 hours** with zero hardware breakthroughs beyond today's silicon.
3. **Thermodynamics vs. CMOS (why "$100\times$ hardware efficiency" is not a physical ceiling).** At 300 K, the Landauer limit per irreversible bit erasure is $k_B T \ln 2 \approx 2.87 \times 10^{-21}$ J. Even assuming $10^4$ irreversible bit erasures per hash compression, today's $7$ pJ CMOS ASIC sits **$244{,}000\times$ above Landauer** at room temperature—and cryogenic/superconducting logic at 4 K lowers Landauer by another $75\times$, while **reversible computing** has no fixed energy floor per logical step at all. Treating $100\times$ past 2026 CMOS as an absolute boundary mistakes a room-temperature silicon wall for a law of physics.
4. **Fault-tolerant quantum computers (Grover speedup).** Against a quantum adversary, $2^{128}$ unstructured preimage search collapses to $\Theta(2^{64})$ sequential Grover iterations (with energy governed by quantum gate count rather than $2^{128}$ classical hashes). Raising node width to 160 bits (Bonsai, $\Theta(2^{80})$ Grover) or 192 bits (BLINCS-160, $\Theta(2^{96})$ Grover) multiplies the sequential quantum barrier by $2^{16}\times$ and $2^{32}\times$ directly.
5. **Partial cryptanalytic erosion (~20 bits lost without collapse).** As §6.2 documents, real primitives have lost 11–20+ bits without collapsing (SHA-1, DES, GOST). Subtracting 20 bits from $2^{128}$ yields **$2^{108}$**: under the energy essay's *own* "reasonable" parameters (**1% of today's world power + $100\times$ hardware efficiency**), $2^{108}$ finishes on Earth in **5.8 years** (or **3.6 hours** at Kardashev-1 on 2026 ASICs).

**Bottom line on security level:** For short-lived, single-target, terrestrial pre-quantum signatures, 128 bits clears the bar comfortably (which is why 128-bit BLINCS `0x58` and SLH-DSA-128s exist). For **high-value, multi-decade, multi-user, post-quantum, or planetary-scale deployments**—the exact threat model that motivates moving past 128 bits to BLINCS-160 or Bonsai—the 128-bit energy argument does not hold. And once you pay the complexity of moving above 128 bits, **BLINCS-160 clears all five failure modes** (192-bit nodes, 164.68-bit single-user / 150.52-bit $U{=}2^{40}$ worst-slot FORS, QROM proof through $Q{=}2^{80}$), whereas **Bonsai leaves two 128-bit-adjacent bottlenecks exposed** (134.68-bit Custody / 140.80-bit Regular worst-slot FORS, and an 80-bit classical / 53-bit quantum `G`-collision ceiling).

---

## 7. Physical Fault Attacks and WOTS Key Reuse

Both BLINCS-160 and Bonsai are stateless hypertrees, so both are vulnerable to **Castelnovi–Martinelli–Prest tree-grafting faults**: if a voltage/clock/laser glitch corrupts a lower-layer subtree root *before* the parent WOTS key signs it, the signer produces a valid, self-verifying signature over a corrupted target, leaking a second WOTS signature under that parent WOTS key once another normal signature uses the same key.

Beyond that shared baseline, four sharp security differences govern physical fault exposure:

1. **Bonsai introduces a second silent fault trigger (`WOTS+C` counter-skip); BLINCS-160 eliminates it.**
   Bonsai's WOTS+C grinds a 4-byte counter $c = 0, 1, \dots$ until `G(S, A, V, c)` has `msb = 0` and base-8 digit sum `232` (averaging $\sim 4{,}141$ hash calls per layer). If a glitch causes the signer to skip the first qualifying counter $c_0$ (or miscompute its digit sum) and continue to a second qualifying counter $c_1$, **the resulting signature passes full verification** while leaking a second, distinct digit vector from the exact same WOTS key on the exact same message. That extra silent trigger is why Bonsai explicitly recommends **$2\times$ double signing** (doubling signing latency—already 22–24 s on a Ledger Nano S Plus before doubling). BLINCS-160's deterministic `HC16` unranking has **no counter field and zero grinding**, eliminating counter-skip faults by construction.
2. **Top-tree exposure is $32\times$ worse in Bonsai Regular than in BLINCS-160.**
   The top hypertree layer is the highest-value target for grafting faults because its WOTS keys are reused most frequently. BLINCS-160 spreads top-layer traffic across **16,384 leaves** (height 14). **Bonsai Regular has only 512 live top-layer leaves** (height 9)—so a fault attacker hits the same top-layer WOTS key **$32\times$ more often** per signature than in BLINCS-160. (Bonsai Custody uses height 16 = **65,536 leaves**, $4\times$ wider than BLINCS-160.)
3. **Post-reuse WOTS resistance if a 2-signature WOTS key reuse actually occurs:**
   Here **Bonsai is stronger per hash trial, because of its grinding filter**, while also allowing cheap counter variation:
   - Evaluating exact 5,000-pair Monte Carlo forward-reachability on two independent uniform targets inside each scheme's valid constant-sum slice:
     - **BLINCS-160 (`HC16`, $w{=}16, L{=}52, \Sigma{=}270$):** valid slice size $2^{192.08}$; mean reachable fraction $P_s = 2^{-50.74}$ on the exact 192-bit encoder image ($2^{-51.02}$ on full slice; median $2^{-57.92}$). Every forged lower-layer root $V^*$ automatically lands in the valid slice, so each trial costs a lower-layer root recomputation plus one `Unrank` peel.
     - **Bonsai (`WOTS+C`, $w{=}8, L{=}53, \Sigma{=}232$):** valid slice size $2^{147.98}$; within the valid slice, mean reachable fraction is $2^{-44.05}$ (median $2^{-49.36}$)—*smaller* than BLINCS-160's slice resistance. **However**, because only $2^{-12.02}$ ($1/4{,}141$) of arbitrary `G(S, A, V*, c)` outputs satisfy `msb = 0` and sum `232`, an attacker testing raw `G` outputs pays an extra 12.02 bits per hash trial: mean success per hash trial is **$2^{-56.07}$** (median **$2^{-61.38}$**, matching Bonsai's reported $\approx 2^{62}$ work estimate). On the other hand, Bonsai's 32-bit counter $c$ lets the attacker test $2^{32}$ cheap `G` calls on a *fixed* forged root $V^*$ before touching any lower tree layer.
   - Bottom line: Both schemes vastly outperform classic 128-bit `WOTS+` (`18.4 bits`), and Bonsai pays roughly **5–6 bits higher per-hash-trial post-reuse work**, at the direct cost of introducing the counter-skip trigger that creates WOTS reuse in the first place.
4. **Documented glitch and fault defenses (BLINCS-160 Specification §7.3 vs. Bonsai):**
   Because BLINCS-160 has no WOTS counter-skip trigger, its specification (§7.3 of `BLINCS_SPEC.pdf`, `BLINCS144_SPEC.pdf`, and `BLINCS160_SPEC.pdf`) documents a layered, KAT-compatible defense stack with zero wire-format or verifier changes:
   - **Pre-release self-verification (recommended default):** Run full `Verify(v, ctx32, M, sig)` on the unreleased 13,232-byte buffer before returning it (`+1,918` compressions = $+0.30\%$ of cached `Sign` on short messages), aborting on failure. This catches transient hardware/software errors, unranking glitches, and corrupted active layer-4 cache paths before invalid bytes leave the signer. The specification explicitly notes self-verification's boundary: it does **not** catch coherent grafting faults injected during FORS or layers 0–3.
   - **Three lower-latency layer-3 grafting defenses** (pushing grafting down from layer 4's $2^{14} = 16{,}384$ leaves to layer 3's $2^{21} = 2{,}097{,}152$ leaves without doubling total signing cost):
     1. *Layer-3 root cache (384 KiB in integrity-protected storage; $1.80 \times 10^9$ one-time setup):* Validates `val_4` directly before invoking layer-4 WOTS signing.
     2. *Subtree Root Children Caching (SRCC, 1,152 KiB in integrity-protected storage; same setup):* Stores all 16,384 `(root, left child, right child)` layer-3 tuples, validating `val_4` **while speeding up signing by 54,911–54,912 compressions per signature** by reusing the integrity-protected sibling half-tree.
     3. *Redundant layer-3 root checking ($+17.3\%$ signing work, 0 B extra storage):* Recomputes layer 3 twice independently (`+109,823` compressions) before layer-4 WOTS signing, optionally caching verified layer-3 SRCC tuples lazily on first use in integrity-protected flash.
   - **Independent $2\times$ double signing (optional for hostile fault environments):** Sample `opt_rand` once, run two completely independent signing passes over the stable message with no shared mutable intermediates or unverified cache, and release only if both 13,232-byte outputs match byte-for-byte.
   - **Why Bonsai cannot use SRCC alone to avoid $2\times$ double signing:** Even if a Bonsai signer cached every lower subtree root via SRCC, a physical glitch *inside* the top-layer `WOTS+C` counter-grinding loop still silently skips $c_0$ to $c_1$ on the exact same honest target—forcing Bonsai to pay full $2\times$ double signing to close its own encoding's fault trigger.

---

## 8. Stuck, Biased, or Reverted OS RNG (VM Snapshot Rollback & Cloned Signers)

Because both BLINCS-160 and Bonsai are stateless, **neither suffers the catastrophic one-time leaf-index reuse that breaks stateful schemes (HSS/LMS/XMSS) on VM snapshot rollback or disk restore**. Beyond that shared baseline, their RNG and rollback behavior diverge in three critical ways (detailed in BLINCS-160 Specification §§7.1–7.2):

1. **Same message vs. distinct messages under a dead or reverted RNG:**
   - **BLINCS-160 (hedged default with deterministic opt-out, §7.1):** Derives `K_salt = KDF_SALT(S; v, opt_rand, ctx32)` and `R = H_SALT(K_salt; M)`. Signers are advised to pass a fresh unpredictable 32-byte `opt_rand` from the OS/hardware CSPRNG on every call (aborting if the CSPRNG explicitly reports an error). If the OS RNG silently returns all zeros, gets stuck on one value, or rolls back with a VM snapshot:
     - Re-signing the **exact same `(M, ctx32)`** with the rolled-back `opt_rand` outputs the **exact same $R$, exact same slot $J$, and byte-for-byte identical signature**—leaking zero extra information.
     - Signing **different messages** still produces independent 256-bit pseudorandom $R$ values and independent FORS slots $J$, keyed by secret $S$.
     - All provable EU-CMA, SUF-CMA, and adaptive QROM security bounds hold for arbitrary public-history-chosen, frozen, or repeating `opt_rand`.
   - **Bonsai (purely deterministic):** Derives $R$ exclusively from `SK.prf` with no OS RNG input. Distinct messages produce independent pseudorandom $R$ values; identical messages always produce identical signatures.
2. **Why BLINCS-160's hedged signing (and optional persisted seed pool, §7.2) beats Bonsai's pure determinism against physical attackers:**
   - With a functioning OS RNG, BLINCS-160's hedged mode produces a **fresh randomizer $R$ and a fresh FORS slot $J$ every time the same message is signed**. A fault-injection or differential power/EM side-channel attacker who forces a device to sign the same message repeatedly cannot deterministically steer the signer back onto the exact same WOTS key or FORS slot, and signatures over the same message cannot be trivially linked by identical $R$.
   - For general-purpose hosts concerned about weak early-boot entropy, BLINCS-160 Specification §7.2 additionally specifies an optional lock-free **persisted 32-byte seed pool** (`0600` private state file, atomically rotated on startup by mixing prior seed + OS CSPRNG + `pid` + monotonic `clock` into `next_seed`, `run_key`, and `keygen_key` with a 64-bit atomic counter `ctr` for per-call `opt_rand` draws—explicitly warning that a full VM snapshot rollback can revert file, RNG, and counter together, so deployments must re-seed from fresh external entropy after `fork()` or VM restore).
   - **Bonsai is strictly deterministic**: requesting repeated signatures of the same message guarantees execution of the **exact same slot $J$ and exact same WOTS keys on every single attempt**, handing a fault or DPA attacker deterministic on-demand replay of any target WOTS key. (When reproducible signatures are explicitly needed—for KATs, deterministic builds, or entropy-free enclaves—BLINCS-160 supports deterministic opt-out via `opt_rand = 0^32` with zero wire changes.)
3. **Unintended parallel VM clones sharing a key:**
   If a VM snapshot is cloned into $C$ parallel signers that never coordinate key rotation, all clones draw from the same signing budget. Cloned **Bonsai Regular** instances exhaust their $2^{21}$ ($\approx 2.1$M) cap rapidly; cloned **BLINCS-160** instances share a $2^{40}$ ($\approx 1.1$T) cap—**$524{,}288\times$ larger** than Bonsai Regular and **$4{,}096\times$ larger** than Bonsai Custody. (Under hedged signing, repeated signatures of the same message draw fresh randomizers and should be counted conservatively toward the $2^{40}$ budget.)

---

## 9. Concrete Instantiation: Comparing the Underlying Hash Functions (BLAKE3 vs. SHA-256 + SHA-512)

Turning from the generic constructions to the concrete primitives each scheme actually instantiates: **BLINCS-160** uses unmodified **BLAKE3** (single primitive), whereas **Bonsai** uses **SHA-256** (truncated to 20 bytes for `F` and `G`) plus **SHA-512** (truncated to 20 bytes for `T`, plus `HMAC-SHA-512` and two-stage `SHA-512` for `H_msg`).

A structural cryptanalytic failure in BLAKE3 would break BLINCS-160; a structural failure in *either* SHA-256 *or* SHA-512 would break Bonsai. Neither full SHA-256, full SHA-512, nor full BLAKE3 has any known collision or preimage break, and none of the three has a mathematical proof of one-wayness or collision resistance. Any real-world user accepts the possibility that the underlying hash primitive(s) could fail at a property the signature scheme demands.

### 9.1 Dismantling the "10-to-7 Round Reduction" Folklore

A recurring piece of folklore asserts that BLAKE3 is weaker than SHA-256 because BLAKE3 reduced its compression function from 10 rounds (in BLAKE2s) to 7 rounds, whereas SHA-256 has 64 steps. That argument fails on three independent grounds:

1. **Bare round integers are non-comparable across hash families.** One BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers (column step + diagonal step, structurally equivalent to a ChaCha double-round). One SHA-256 step updates only two of eight state words via a single unbalanced Feistel-like step. Counting "7 vs. 64" measures two different units.
2. **BLAKE3's current published security margin is objectively much thicker than SHA-256's—by a wide gap.** Measuring only concrete collision attacks whose **`time × memory` cost is strictly below brute force** ($2^{128}$ for 256-bit collisions, $2^{256}$ for 512-bit collisions; excluding non-collision distinguishers and high-memory attacks whose `time × memory` exceeds brute force):
   - **SHA-256:** Goldzweig (2026) executed a 2-block standard-IV collision on **38 of 64 steps** (found in 53 GPU-hours; peer-reviewed practical standard-IV collisions reach **31 of 64 steps**, Li et al. ASIACRYPT 2024; practical semi-free-start collisions reach **39 of 64 steps**, Li et al. EUROCRYPT 2024). Pushing further in the strict low-memory regime, **Porechna et al. (`arXiv:2611.38903`, Nov. 2026)** give a **2-block standard-IV collision attack on 39 of 64 steps** costing **$2^{98.7}$ compression-equivalents in 1 MiB of memory** ($\le 2^{98.8}$ for the first collision; $\sim 2^{29}\times$ below brute force), and HashSmash exploratory candidates ($\le 1$ MiB, `plausible_not_refuted`) reach **39 steps at $2^{93.8}$** and **40 steps at $2^{127.5}$**. That leaves **40.6%** of SHA-256 untouched against executed collisions, **39.1%** against 1-MiB 39-step attacks, and **37.5%** at the 40-step threshold.
   - **SHA-512:** Practical standard-IV collisions reach **29 of 80 steps** (Li et al., 2025) and practical semi-free-start collisions reach **39 of 80 steps** (Li et al., EUROCRYPT 2024); for standard-IV collisions in the low-`time × memory` regime, **Porechna et al. (`arXiv:2611.38903`, Nov. 2026)** cut the cost of a **39-step SHA-512 collision** to **$2^{101}$ compressions** (down from $2^{131.3}$; far below $2^{256}$ collision brute force), leaving **41 of 80 steps (51.3%)** unbroken.
   - **BLAKE3:** The best reduced-round collision attacks reach **2 of 7 rounds**—specifically the 2026 HashSmash exploratory-lane multi-chunk collision candidate on 2-round unkeyed BLAKE3-256 (`blake3-r2`, claimed $2^{54.0}$ compressions and $< 1$ MiB memory on distinct messages of lengths $1024t+56$ and $1024t+58$ bytes with $t \neq 0$, non-root `flags = 3`, https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2; BLAKE3 spec §4.4 also reports 2-round differential-trail searches). **3 rounds of BLAKE3 remain completely untouched**, leaving **5 of 7 rounds (71.4%) unbroken**—a substantially wider margin than SHA-256's 37.5%–40.6%.
3. **NIST's own SHA-3 final assessment confirmed BLAKE's massive headroom.** In NIST's *Third-Round Report of the SHA-3 Cryptographic Hash Algorithm Competition* (**NISTIR 7896**, November 2012, p. 5), NIST explicitly concluded that SHA-3 finalist **BLAKE** had a **"very large security margin"** and noted that cryptanalysis on BLAKE **"appears to have a great deal of depth"** (contrasting it favorably with Keccak's thinner cryptanalytic depth at the time). Reducing excess rounds across the BLAKE $\to$ BLAKE2 $\to$ BLAKE3 lineage drew from that documented headroom rather than cutting into the attack frontier.

### 9.2 Historical Trajectory of Reduced-Round Security Margins (`time × memory < brute force`)

Comparing the full family trees of both schemes—**SHA-256** and **SHA-512** (Bonsai) versus **BLAKE3** and its four direct ARX ancestors **BLAKE2**, **BLAKE**, **ChaCha20**, and **Salsa20** (BLINCS-160)—under a strict **`time × memory < brute force`** rule (excluding boomerang distinguishers and high-memory meet-in-the-middle attacks whose `time × memory` exceeds brute force) shows two completely different trajectories:

| Primitive (Total, Year) | Best Published Low-`time × memory` Attack Progression | Current Margin Unbroken | Additional Low-`time × memory` Frontier |
|---|---|---|---|
| **SHA-256** (64 steps, 2001) | **18 steps** practical (Mendel et al., FSE 2006) $\to$ **24 steps** practical (Sanadhya & Sarkar, 2008) $\to$ **28 steps** practical (Mendel et al., EUROCRYPT 2013) $\to$ **31 steps** practical (Li et al., ASIACRYPT 2024) $\to$ **37 steps** (Zhang et al., 2026) $\to$ **38 steps** executed 2-block (Goldzweig, ePrint 2026/2913, 53 GPU-hours) $\to$ **39 steps** 2-block in 1 MiB at $2^{98.7}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026; HashSmash $\le 1$ MiB: **39 steps** at $2^{93.8}$, **40 steps** at $2^{127.5}$) | **26/64 (40.6%)** executed *(25/64 = **39.1%** vs. 1-MiB 39-step; 24/64 = **37.5%** vs. 40-step $2^{127.5}$)* | **39 steps** practical semi-free-start collision (Li et al., EUROCRYPT 2024); **19–20 steps** practical padded standard-IV preimage (19 steps in 19.5 s on 1 CPU core, 20 steps in $2^{46.6}$ evals; Wain, `arXiv:2611.00512`, Nov. 2026) |
| **SHA-512** (80 steps, 2001) | **24 steps** practical (Sanadhya & Sarkar, 2008) $\to$ **27 steps** practical (Dobraunig et al., FSE 2016) $\to$ **28 steps** practical (Li et al., EUROCRYPT 2024) $\to$ **29 steps** practical & **31 steps** at $2^{85.5}$ (Li et al., 2025) $\to$ **39 steps** at $2^{101}$ compressions (Porechna et al., `arXiv:2611.38903`, Nov. 2026, down from $2^{131.3}$) | **41/80 (51.3%)** vs. 39-step $2^{101}$ *(51/80 = 63.8% vs. executed 29-step practical mark)* | **39 steps** practical semi-free-start collision (Li et al., EUROCRYPT 2024) |
| **BLAKE3** (7 rounds, 2020) | **2 rounds** low-memory ($< 1$ MiB) multi-chunk ordinary collision (2026 HashSmash exploratory lane, $2^{54.0}$ compressions on $1024t+56$ vs. $1024t+58$ B across **272 submissions**); **3 rounds completely untouched** | **5/7 (71.4%)** | 2-round differential-trail searches (BLAKE3 spec §4.4); zero attacks on 3+ rounds |
| **BLAKE2s / BLAKE2b** (10 / 12 rounds, 2012) | **2.5 rounds** standard-IV collision inherited from BLAKE (zero advancement past 2.5 rounds in 14 years) | **7.5/10 (75.0%)** BLAKE2s; **9.5/12 (79.2%)** BLAKE2b | Practical preimage inversion at **1.5 rounds** (inherited from BLAKE, Aumasson et al., FSE 2010) |
| **BLAKE-256 / BLAKE-512** (14 / 16 rounds, 2008) | **2.5 rounds** standard-IV collision (2009–2011 SHA-3 competition; stalled for 15 years) | **11.5/14 (82.1%)** BLAKE-256; **13.5/16 (84.4%)** BLAKE-512 | Efficient 1.5-round preimage (Aumasson et al., FSE 2010); 2.5–2.75-round padded preimage (Espitau et al., CRYPTO 2015) |
| **ChaCha20** (20 half-rounds, 256-bit key, 2008) | **7 half-rounds** key recovery in $2^{248}$ (Aumasson et al., FSE 2008) $\to$ **7 / 7.25 half-rounds** in $2^{189.7}$ / $2^{223.9}$ (Xu et al., ToSC 2024) $\to$ **7.5 half-rounds** faster than exhaustive search via bit puncturing, improving 7 rounds by $\sim 2^{40}$ (Flórez-Gutiérrez & Todo, EUROCRYPT 2025; negligible memory, streaming counters) | **12.5/20 (62.5%)** *(only $+0.5$ half-round gained in 17 years; 8 half-rounds untouched)* | Negligible-memory differential-linear key recovery; brute force $= 2^{256}$ |
| **Salsa20** (20 half-rounds, 256-bit key, 2005) | **8 half-rounds** key recovery in $2^{251}$ (Aumasson et al., FSE 2008) $\to$ **8 half-rounds** in $2^{217.1}$ (Coutinho et al., J. Cryptology 2023) $\to$ **8 half-rounds** in $2^{186.0}$ and **8.5 half-rounds** in $2^{245.8}$ (Dey, Maitra, Sarkar et al., ToSC 2025; negligible memory, streaming counters) | **11.5/20 (57.5%)** *(only $+0.5$ half-round gained in 17 years; 9 half-rounds untouched)* | Negligible-memory PNB differential-linear key recovery; brute force $= 2^{256}$ |

Two structural trends stand out across 20+ years of published cryptanalysis:

- **SHA-256 and SHA-512 both suffered rapid low-`time × memory` margin erosion in 2024–2026.** After sitting at 28 practical steps for eleven years (2013–2024), automated SAT/MILP differential search and GPU solvers pushed practical standard-IV SHA-256 collisions to 31 steps in late 2024, 37 steps (Zhang et al., 2026), and **38 steps executed in 53 GPU-hours** (Goldzweig, 2026), followed in November 2026 by **Porechna et al. (`arXiv:2611.38903`)** hitting **39-step SHA-256 in 1 MiB at $2^{98.7}$** (with HashSmash $\le 1$ MiB exploratory candidates reaching **39 steps at $2^{93.8}$** and **40 steps at $2^{127.5}$**)—driving SHA-256's remaining margin down to **37.5%–40.6%**. In parallel, **Wain (`arXiv:2611.00512`, Nov. 2026)** achieved practical padded standard-IV preimages on **19–20 steps of SHA-256** (19 steps in 19.5 s on one CPU core; 20 steps in 9–22 GPU-hours). On SHA-512, practical standard-IV collisions advanced to **29 steps** (Li et al., 2025), practical semi-free-start collisions reached **39 steps** (Li et al., 2024), and Porechna et al. (`arXiv:2611.38903`) dropped **39-step standard-IV SHA-512 collisions** from $2^{131.3}$ to **$2^{101}$ compressions**, leaving **51.3%** unbroken.
- **Across the entire five-step Salsa20 $\to$ ChaCha20 $\to$ BLAKE $\to$ BLAKE2 $\to$ BLAKE3 lineage, attack reach has barely moved in 15–17 years—even under heavy modern automated-solver pressure.** Over 17 years of intense cryptanalysis (2008–2025), the best key-recovery attacks on the parent stream ciphers crept by only **half a half-round**: from 8 to 8.5/20 on Salsa20 (ToSC 2025) and from 7 to 7.5/20 on ChaCha20 (EUROCRYPT 2025). On the hash functions, standard-IV collisions stalled at 2.5 rounds on BLAKE-256/512 by 2011; in 2026, **272 HashSmash automated-solver submissions** attacking BLAKE3 drove 2-round multi-chunk collisions down to $2^{54.0}$ compressions ($< 1$ MiB memory), yet **3 rounds of BLAKE3 remain completely untouched**, preserving a **71.4%** unbroken margin (5 of 7 rounds). See the *Symmetric Cryptography Survey* (https://servil-software-factory.github.io/symmetric-cryptography-survey/) for the full 1977–2026 timeline.

### 9.3 The Real Cryptanalytic Trade-Off Between the Concrete Primitives

- **Where SHA-256 / SHA-512 have an edge:** Longevity and cumulative scrutiny. SHA-256 and SHA-512 have been deployed and analyzed continuously since 2001 (with 408 HashSmash submissions on SHA-256 versus 272 on BLAKE3). BLAKE3 was published in 2020; although it sits in an unbroken 21-year five-step ARX lineage across ciphers and hashes, the specific BLAKE3 instantiation has fewer years of standalone public cryptanalysis.
- **Where BLAKE3 has an edge:** Much wider current collision security margin (**71.4%**—5 of 7 rounds untouched, 3 rounds unbroken—vs. **37.5%–40.6%** on SHA-256 and **51.3%** on SHA-512), a 15-year-flat reduced-round collision frontier, and **single-primitive exposure**. Bonsai fails if *either* SHA-256 *or* SHA-512 breaks (and fails if truncated SHA-256 `G` develops a shortcut at 160 bits); BLINCS-160 exposes only one primitive, and invokes it inside the tree strictly as a single-block compression function.

---

## 10. Bottom Line

- **On construction security (independent of hash function choice), BLINCS-160 beats Bonsai on nearly every axis:** **192-bit vs. 160-bit nodes** ($65{,}536\times$ harder single-node Grover search), **strictly single-block internal compression calls** vs. 10-block tree hashing, **zero grinding / zero 80-bit `cr(G)` ceiling**, **pre-committed hidden slot keys ($K_J$) and segregated $R$**, a **$524{,}288\times$ larger signing cap than Bonsai Regular** ($4{,}096\times$ larger than Custody) with graceful overrun decay past $10^{13}$ signatures, **zero counter-skip fault trigger**, **hedged signing** against fault/DPA replay, **$32\times$ wider top-tree leaf spread than Bonsai Regular**, **BUFF and mandatory context binding**, and **complete classical + adaptive QROM EU-CMA/SUF-CMA proofs**.
- **On concrete primitive choice:** BLAKE3 gives a single-primitive exposure with a **71.4%** unbroken collision margin (flat for 15 years, 3 rounds untouched across 272 HashSmash submissions), whereas Bonsai exposes **two** primitives whose collision margins eroded sharply in 2024–2026 (**37.5%–40.6%** remaining on SHA-256; **51.3%** on SHA-512)—in exchange for SHA-2's 25-year standalone deployment history and widespread silicon acceleration (SHA-NI / ARMv8 SHA2).
- **Where Bonsai beats BLINCS-160:** Bonsai produces **41% smaller signatures** (7,812 B vs. 13,232 B), uses a **10 KiB cache** in Regular mode (vs. 384 KiB), and achieves **5–6 bits higher per-hash-trial post-reuse WOTS resistance** if a 2-signature WOTS reuse occurs (at the cost of adding the counter-skip fault trigger itself).
- **Shared residual risk:** Both remain unconditionally exposed to any future break of their underlying hash function(s), and neither has yet received independent external cryptanalytic review.
