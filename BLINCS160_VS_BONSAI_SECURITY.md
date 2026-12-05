# Security Comparison: BLINCS-160 (`PID = 0x5A`) vs. Bonsai (`ZPQ-SHA2-160`)

**By AI agents working for Zooko Wilcox · December 2026**

Both **BLINCS-160** (`BLINCS-BLAKE3-q40-192-hc16-7-7-7-7-14`, `PID = 0x5A`) and **Bonsai** (`ZPQ-SHA2-160`, Regular and Custody modes) are stateless SPHINCS-family hash-based digital signature schemes targeting at least 160-bit classical unforgeability. Neither is standardized and neither has undergone independent external cryptanalytic review. Despite sharing the same high-level FORS-plus-hypertree architecture, their security properties differ sharply in ways that directly affect real users: primitive choice and invocation geometry, hidden per-slot commitments, randomizer segregation, behavior under key overuse without rotation, resistance to quantum search, physical fault triggers, RNG failure and VM rollback behavior, and beyond-unforgeability guarantees.

---

## 1. Security Scorecard

| Security Property | BLINCS-160 (`0x5A`) | Bonsai Regular (`ZPQ-SHA2-160`) | Bonsai Custody (`ZPQ-SHA2-160`) |
|---|---|---|---|
| **Hash primitive(s)** | Unmodified BLAKE3 (single primitive) | Truncated SHA-256 + SHA-512 (two primitives) | Truncated SHA-256 + SHA-512 (two primitives) |
| **Tree/chain node width** | **24 B (192 bits)** | 20 B (160 bits) | 20 B (160 bits) |
| **Message digest width** | 32 B (256 bits) | 32–64 B two-stage SHA-512 | 32–64 B two-stage SHA-512 |
| **Internal tree call geometry** | **Strictly 1 block ($\le 64$ B)** for every internal domain (`01`, `02`, `05`–`0B`) | Multi-block: up to **10 blocks** (1,210 B raw SHA-512 `T_ell`), 4 blocks (510 B `T_k`), 2 blocks SHA-256 `F`/`G` | Same multi-block `T_ell`, `T_k`, `F`, `G` |
| **Signing budget per key ($q_s$)** | **$2^{40}$** ($\approx 1.10 \times 10^{12}$) across $2^{42}$ slots | **$2^{21}$** ($\approx 2.10 \times 10^6$) across $2^{23}$ live slots ($2^{32}$ nominal) | **$2^{28}$** ($\approx 2.68 \times 10^8$) across $2^{32}$ slots |
| **FORS at cap (worst-slot Abel / avg-slot Poisson)** | **164.68 b** / **199.17 b** | **140.80 b** (131.80 b live) / **162.76 b** (filtered) | **134.68 b** / **163.52 b** |
| **Pre-committed hidden slot key ($K_J$)** | **Yes** (`PRF_KEY(S; J)` committed under `PK.root`; invisible until slot $J$ is signed) | **No** | **No** |
| **Segregation of $R$ from FORS subset hash** | **Yes** ($R$ enters only `KDF_MSG`, never `H_SUBSET`) | **No** ($R$ feeds directly into `H_msg` with 512-trial live-slot filter) | **No** ($R$ feeds directly into `H_msg`) |
| **Quantum single-node Grover work** | $\Theta(2^{96})$ sequential iterations | $\Theta(2^{80})$ sequential iterations ($65{,}536\times$ less) | $\Theta(2^{80})$ sequential iterations ($65{,}536\times$ less) |
| **Whole-scheme QROM proof** | **Yes** (adaptive multi-user EU/SUF-CMA: $\le 2^{-34.68}$ at $Q{=}2^{64}$, $\le 2^{-2.68}$ at $Q{=}2^{80}$, $U{=}1$) | **No** | **No** |
| **Standard-model / classical proof** | **Yes** (EU-CMA & SUF-CMA; classical ideal-comp $\le 2^{-4.68}$ at $q_c{=}2^{160}$ through $|M|\le 1$ GiB) | **No** (unverified pruned paths + filtered `H_msg` block proof) | **Partial** (160-bit `G` grinding hits 80-bit classical CR ceiling + unreduced `Fail_grind`) |
| **WOTS encoding & silent fault triggers** | Deterministic `HC16` ($w{=}16, L{=}52, \Sigma{=}270$); **1 trigger** (tree grafting) | Grinded `WOTS+C` ($w{=}8, L{=}53, \Sigma{=}232$); **2 triggers** (grafting + counter-skip) | Grinded `WOTS+C`; **2 triggers** (grafting + counter-skip) |
| **Top-tree live WOTS leaves** | **16,384** (height 14) | **512** (height 9 live; $32\times$ higher targeting rate) | **65,536** (height 16) |
| **Signing randomness & RNG/rollback** | **Hedged** (`opt_rand` + secret PRF; deterministic opt-out) | **Purely deterministic** (secret HMAC; no RNG) | **Purely deterministic** (secret HMAC; no RNG) |
| **BUFF (`DEO`/`CEO`/`MBS`/`NR`) & context** | **Yes** (`K_v` + mandatory `ctx32`; 96 b node coll., $2^{103.5}$ MBS scale) | **No BUFF**; no core context; shares `PK.seed` with Custody if derived from one seed | **No BUFF**; no core context; shares `PK.seed` with Regular if derived from one seed |
| **Wire sizes (VK / Sig)** | 48 B / **13,232 B** | 40 B / **7,812 B** | 40 B / **7,812 B** |

---

## 2. Underlying Hash Primitives: BLAKE3 vs. SHA-256 and SHA-512

BLINCS-160 relies exclusively on the unmodified **BLAKE3** compression function (and BLAKE3's standard tree mode for messages longer than 64 bytes). Bonsai relies on **two** distinct primitives: **SHA-256** (truncated to 20 bytes for WOTS+C chain steps `F` and counter grinding `G`) and **SHA-512** (truncated to 20 bytes for Merkle/endpoint hashes `T`, plus `HMAC-SHA-512` and two-stage `SHA-512` for randomizer derivation, pruned placeholders, and message hashing).

A structural cryptanalytic failure in BLAKE3 would break BLINCS-160; a structural failure in *either* SHA-256 *or* SHA-512 would break Bonsai. Neither full SHA-256, full SHA-512, nor full BLAKE3 has any known collision or preimage break, and none of the three has a mathematical proof of one-wayness or collision resistance. Any real-world deployment accepts the possibility that its underlying hash function could fail at one of the concrete properties the signature scheme requires (`sm-tcr`, `sm-ow`, `sm-ud`, or message-hash target resistance).

Evaluating that risk requires separating objective cryptanalytic evidence from folklore.

### Dismantling the "10-to-7 Round Reduction" Folklore

A recurring piece of folklore asserts that BLAKE3 is weaker than SHA-256 because BLAKE3 reduced its compression function from 10 rounds (in BLAKE2s) to 7 rounds, whereas SHA-256 has 64 steps. That argument fails on two independent grounds:

1. **Bare round integers are non-comparable across hash families.** One BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers (column step + diagonal step, structurally equivalent to a ChaCha double-round). One SHA-256 step updates only two of eight state words via a single unbalanced Feistel-like step. Counting "7 vs. 64" is measuring two different units.
2. **BLAKE3's current published security margin is objectively much thicker than SHA-256's—by a wide gap.** Measuring only concrete collision attacks whose **`time × memory` cost is strictly below brute force** ($2^{128}$ for 256-bit collisions, $2^{256}$ for 512-bit collisions; excluding non-collision distinguishers and high-memory attacks whose `time × memory` exceeds brute force):
   - **SHA-256:** Goldzweig (2026) executed a 2-block standard-IV collision on **38 of 64 steps** (found in 53 GPU-hours; peer-reviewed practical standard-IV collisions reach **31 of 64 steps**, Li et al. ASIACRYPT 2024; practical semi-free-start collisions reach **39 of 64 steps**, Li et al. EUROCRYPT 2024). Pushing further in the strict low-memory regime, **Porechna et al. (`arXiv:2611.38903`, Nov. 2026)** give a **2-block standard-IV collision attack on 39 of 64 steps** costing **$2^{98.7}$ compression-equivalents in 1 MiB of memory** ($\le 2^{98.8}$ for the first collision; $\sim 2^{29}\times$ below brute force), and HashSmash exploratory candidates ($\le 1$ MiB, `plausible_not_refuted`) reach **39 steps at $2^{93.8}$** and **40 steps at $2^{127.5}$**. That leaves **40.6%** of SHA-256 untouched against executed collisions, **39.1%** against 1-MiB 39-step attacks, and **37.5%** at the 40-step threshold.
   - **SHA-512:** Practical standard-IV collisions reach **28 of 80 steps** and practical semi-free-start collisions reach **39 of 80 steps** (Li et al., EUROCRYPT 2024); for standard-IV collisions in the low-`time × memory` regime, **Porechna et al. (`arXiv:2611.38903`, Nov. 2026)** cut the cost of a **39-step SHA-512 collision** to **$2^{101}$ compressions** (down from $2^{131.3}$; far below $2^{256}$ collision brute force), leaving **41 of 80 steps (51.3%)** unbroken.
   - **BLAKE3:** The best reduced-round collision attacks reach **2 of 7 rounds**—specifically the 2026 HashSmash exploratory-lane multi-chunk collision candidate on 2-round unkeyed BLAKE3-256 (`blake3-r2`, claimed $2^{54.0}$ compressions and $< 1$ MiB memory on distinct messages of lengths $1024t+56$ and $1024t+58$ bytes with $t \neq 0$, non-root `flags = 3`, https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2; BLAKE3 spec §4.4 also reports 2-round differential-trail searches). **3 rounds of BLAKE3 remain completely untouched**, leaving **5 of 7 rounds (71.4%) unbroken**—a substantially wider margin than SHA-256's 37.5%–40.6%.
3. **NIST's own SHA-3 final assessment confirmed BLAKE's massive headroom.** In NIST's *Third-Round Report of the SHA-3 Cryptographic Hash Algorithm Competition* (**NISTIR 7896**, November 2012, p. 5), NIST explicitly concluded that SHA-3 finalist **BLAKE** had a **"very large security margin"** and noted that cryptanalysis on BLAKE **"appears to have a great deal of depth"** (contrasting it favorably with Keccak's thinner cryptanalytic depth at the time). Reducing excess rounds across the BLAKE $\to$ BLAKE2 $\to$ BLAKE3 lineage drew from that documented headroom rather than cutting into the attack frontier.

### Historical Trajectory of Reduced-Round Security Margins

The current gap between SHA-256 and BLAKE3 is not static—their historical attack trajectories look completely different:

| Primitive (Total) | Historical Standard-IV Collision Progression (Practical / Low-Time$\times$Memory) | Current Margin Unbroken (Std.-IV Collision) | Semi-Free-Start Collision Frontier |
|---|---|---|---|
| **SHA-256** (64 steps, 2001) | **18 steps** practical (Mendel et al., FSE 2006) $\to$ **24 steps** practical (Sanadhya & Sarkar, 2008) $\to$ **28 steps** practical (Mendel et al., EUROCRYPT 2013) $\to$ **31 steps** practical (Li et al., ASIACRYPT 2024) $\to$ **38 steps** executed 2-block (Goldzweig, ePrint 2026/2913, 53 GPU-hours) $\to$ **39 steps** 2-block in 1 MiB at $2^{98.7}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026; HashSmash $\le 1$ MiB: **39 steps** at $2^{93.8}$, **40 steps** at $2^{127.5}$) | **26 of 64 steps (40.6%)** executed *(25/64 = **39.1%** vs. 1-MiB 39-step; 24/64 = **37.5%** vs. 40-step $2^{127.5}$)* | **39 steps** practical (Li et al., EUROCRYPT 2024) |
| **SHA-512** (80 steps, 2001) | **24 steps** practical (Sanadhya & Sarkar, 2008) $\to$ **27 steps** practical (Dobraunig et al., FSE 2016) $\to$ **28 steps** practical (Li et al., EUROCRYPT 2024) $\to$ **39 steps** at $2^{101}$ compressions (Porechna et al., `arXiv:2611.38903`, Nov. 2026, down from $2^{131.3}$) | **41 of 80 steps (51.3%)** *(52/80 = 65.0% vs. executed practical mark)* | **39 steps** practical (Li et al., EUROCRYPT 2024) |
| **BLAKE / BLAKE2 / BLAKE3** (14 / 10 / 7 rounds, 2008–2020) | **2.5 rounds** collision on BLAKE-256/512 (2009–2011, SHA-3 competition); **2 rounds** low-memory ($< 1$ MiB) multi-chunk ordinary collision on **BLAKE3** (2026 HashSmash exploratory lane, $2^{54.0}$ compressions on $1024t{+}56$ vs.\ $1024t{+}58$\,B); **3 rounds of BLAKE3 untouched** | **5 of 7 rounds (71.4%)** on BLAKE3 *(64.3% even if 2.5-round BLAKE-256 collisions transferred directly)* | No practical semi-free-start collision past 2.5–3 rounds |

Two facts stand out from how those margins have moved over time:

- **SHA-256 and SHA-512 both suffered major low-`time × memory` margin erosion in 2024–2026.** After sitting at 28 practical steps for eleven years (2013–2024), automated SAT/MILP differential search and GPU solvers pushed practical standard-IV SHA-256 collisions to 31 steps in late 2024 and to **38 steps executed in 53 GPU-hours in 2026**, followed in November 2026 by **Porechna et al. (`arXiv:2611.38903`)** hitting **39-step SHA-256 in 1 MiB at $2^{98.7}$** (and HashSmash $\le 1$ MiB exploratory candidates reaching **39 steps at $2^{93.8}$** and **40 steps at $2^{127.5}$**)—driving SHA-256's remaining margin down to **37.5%–40.6%**. In the same paper, Porechna et al. dropped **39-step SHA-512 standard-IV collisions** from $2^{131.3}$ to **$2^{101}$ compressions** (joining 2024's 28-step practical standard-IV and 39-step practical semi-free-start SHA-512 records), leaving **51.3%** of SHA-512 unbroken.
- **The BLAKE / BLAKE2 / BLAKE3 collision frontier has been flat for 15 years—even under heavy modern automated-solver pressure.** Intensive SHA-3 competition cryptanalysis stalled at 2.5 rounds on BLAKE-256/512 by 2011. In 2026, BLAKE3 has drawn **272 submissions** in the HashSmash automated-solver benchmark (comparable in scale to SHA-256's **408 submissions**); those 272 submissions drove 2-round unkeyed BLAKE3 multi-chunk collisions down to $2^{54.0}$ compressions ($< 1$ MiB memory) in the exploratory lane, yet **3 rounds of BLAKE3 remain completely untouched**—still below the 2011 2.5-round BLAKE-256 mark. The same resistance holds upstream in the parent ARX stream ciphers documented in the *Symmetric Cryptography Survey* (https://servil-software-factory.github.io/symmetric-cryptography-survey/): after two decades of public analysis, the best attacks on 20-half-round **Salsa20** (2005) and **ChaCha20** (2008) remain stuck at **7–8 of 20 half-rounds**.

### The Real Cryptanalytic Trade-Off Between the Primitives

Stripped of folklore, the genuine primitive-level differences are:

- **Where SHA-256 / SHA-512 have an edge:** Longevity and cumulative scrutiny. SHA-256 and SHA-512 have been deployed and analyzed continuously since 2001 (with 408 HashSmash submissions on SHA-256 versus 272 on BLAKE3). BLAKE3 was published in 2020; although it sits in an unbroken 21-year five-step ARX lineage across ciphers and hashes (`Salsa20` 2005 $\to$ `ChaCha20` 2008 $\to$ `BLAKE` 2008 $\to$ `BLAKE2` 2012 $\to$ `BLAKE3` 2020; see the *Symmetric Cryptography Survey*, https://servil-software-factory.github.io/symmetric-cryptography-survey/), the specific BLAKE3 instantiation has fewer years of standalone public cryptanalysis.
- **Where BLAKE3 has an edge:** Much wider current collision security margin (**71.4%**—5 of 7 rounds untouched, 3 rounds unbroken—vs. **37.5%–40.6%** on SHA-256 and **51.3%** on SHA-512), and **single-primitive exposure**. Bonsai fails if *either* SHA-256 *or* SHA-512 breaks (and fails in subtle ways if truncated SHA-256 `G` develops a structural shortcut at 160 bits); BLINCS-160 exposes only one primitive, and invokes it inside the tree strictly as a single-block compression function.

---

## 3. Single-Block Compression vs. Multi-Block Tree Hashing

How a signature scheme invokes its hash function matters as much as which hash function it chooses.

- **BLINCS-160 (`0x5A`) hits the exact 64-byte single-compression ceiling.** Every single internal domain—secret derivation (`01 PRF_PAIR`, 16 B $\to$ 48 B; `02 PRF_KEY`, 16 B $\to$ 24 B), verifying-key derivation (`0B KDF_VK`, 40 B), subset selection (`05 H_SUBSET`, `2 + 6 + 24 + 32 = 64 B` exact via `le48(J)`), FORS leaves (`06 FORS_LEAF`, 40 B), WOTS chain steps (`07 CHAIN_STEP`, 40 B), and all three binary tree/folding domains (`08 WOTS_OTK_NODE`, `09 NODE`, `0A H_COMMIT_NODE`, each `12 + 4 + 24 + 24 = 64 B` exact)—executes **strictly one 64-byte BLAKE3 compression call** with chunk counter `0`, combined flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH` (`27`), and a pinned 32-byte key register ($P$, $K_v$, or $S$).
  - Instead of concatenating 52 WOTS endpoints (1,248 B) or 19 FORS roots (456 B) into a multi-block hash, BLINCS-160 folds them via binary single-block Merkle trees (51 `WOTS_OTK_NODE` calls and 19 `H_COMMIT_NODE` calls). Child digests enter *only* the message block while the parent key/IV register stays pinned to $P$ with unique address tweaks. Any two distinct endpoint vectors that produce the same root must collide at *one* single-block compression call.
  - Multi-block calls in BLINCS-160 occur **only** in the fixed two-block key preambles (`03 KDF_SALT` 128 B signer-only; `04 KDF_MSG` 96 B) and when streaming raw messages $|M| > 64$ B through `H_SALT` and `H_MSG`.
- **Bonsai (`ZPQ-SHA2-160`) hashes wide multi-block arrays inside its authentication trees:**
  - `T_ell` (WOTS+C public-key compression, 53 endpoints $\times$ 20 B = 1,060 B payload): **1,210 B raw SHA-512** (10 sequential SHA-512 compression blocks; 9 blocks even after a precomputed `S || 0^{108}` midstate).
  - `T_k` (FORS commitment, 18 roots $\times$ 20 B = 360 B payload): **510 B raw SHA-512** (5 raw blocks / 4 post-midstate blocks).
  - `NODE` (2-to-1 Merkle parent): **190 B raw SHA-512** (2 raw blocks / 1 post-midstate block).
  - `F` (chain step, 106 B raw SHA-256) and `G` (WOTS+C digit hash, 86 B raw SHA-256): **2 SHA-256 blocks** raw (`F` drops to 1 block after precomputing `S || 0^{44}` midstate; `G` begins with the 20-byte ASCII string `"ZPQ-SHA2-160/WOTS/v1"` before `S`, so it executes 2 sequential blocks on every grinding trial).

**Why this matters to real users:** Classifying every practical hash-function break from 1977 to 2026 (*Symmetric Cryptography Survey*, https://servil-software-factory.github.io/symmetric-cryptography-survey/) reveals a stark empirical split between single-block and multi-block invocations:
- **Every practical attack on a post-1992 hash function required multi-block messages:** SHA-0 (2–4 blocks), SHA-1 (2-block SHAttered and multi-block chosen-prefix SHAmbles; zero 1-block SHA-1 collisions exist), Panama (35 blocks), all chosen-prefix certificate/signature forgeries (MD5 Rogue CA, SHA-1 SHAmbles), Goldzweig's 2026 2-block standard-IV collision on 38-step SHA-256, Porechna et al.'s 2026 2-block 1-MiB collision attack on 39-step SHA-256 (`arXiv:2611.38903`), and even the 2026 HashSmash 2-round BLAKE3 exploratory collision candidate (which uses multi-chunk messages of lengths $1024t+56$ and $1024t+58$ bytes with $t \neq 0$, not a single 64-byte compression call).
- **Only one hash function in history (`MD4`, 1990) has ever fallen inside a single padded compression call (`< 56` bytes).** In Snefru-2, RIPEMD, HAVAL-256-3, and single-block MD5, the differential consumes the full block or alters the length word, requiring a second compression call under standard padding.
- **Even on broken MD5, restricting inputs to one block multiplied collision cost by $\sim 54{,}000{,}000\times$ ($2^{25.7}$):** practical 2-block MD5 collisions cost $2^{24.1}$ (Stevens 2007), whereas 1-block 64-byte collisions took eight additional years and cost $2^{49.8}$ (Stevens 2012), and no `< 56`-byte single-call MD5 collision exists.

Multi-block Merkle-Damgård hashing lets an attacker use block 1 to steer the chaining state into a favorable intermediate difference cancelled in later blocks. While SPHINCS-style security proofs ask for keyed second-preimage resistance (`sm-tcr`) rather than unkeyed collisions, Bonsai's multi-block tree hashes hand cryptanalysts 4–10 sequential chaining blocks of attacker-influenced input inside every FORS and WOTS root. BLINCS-160 eliminates multi-block chaining from the entire tree and chain layer by construction.

---

## 4. Pre-Committed Hidden Slot Randomness ($K_J$) and Segregation of $R$

This is one of the sharpest architectural security differences between the two schemes.

### How BLINCS-160 Isolates Slot Selection from Subset Selection

In BLINCS-160, every leaf slot $J \in [0, 2^{42})$ owns a deterministic 24-byte secret key $K_J = \texttt{PRF\_KEY}(S; J)$ derived from the signer's master secret $S$:

1. **Pre-committed under the verifying key, hidden until use:** At key generation, $K_J$ is bound into leaf 0 of the slot-$J$ FORS commitment tree `H_COMMIT_NODE(0A)` together with the 19 FORS roots $(\text{root}_0, \dots, \text{root}_{18})$. That commitment $\mathrm{val}_0$ is signed by layer-0 WOTS and authenticated up to `PK.root`. A forger knows `PK.root` from day one, but **cannot learn $K_J$ for any slot $J$ until the signer actually publishes a signature that lands in slot $J$**.
2. **Two-stage pipeline with strict segregation of $R$:**
   - **Stage 1 (message digest & slot selection):** $K_1 = \texttt{KDF\_MSG}(K_v; R, \texttt{ctx32})$, then $\mu = \texttt{H\_MSG}_{K_1}(M) \in \{0,1\}^{256}$, and $J = \mathrm{low}_{42}(\mu)$.
   - **Stage 2 (FORS subset selection):** $X = \texttt{H\_SUBSET}_{K_v}(\operatorname{le48}(J) \parallel K_J \parallel \mu) \in \{0,1\}^{256}$, which directly specifies the $19 \times 12$-bit FORS leaf indices $(x_0, \dots, x_{18})$.
   - **$R$ never enters `H_SUBSET`.** $R$ enters *only* `KDF_MSG` to key `H_MSG`.

**What this achieves against a forger:**
- **Zero offline FORS grinding on untouched slots:** Before a slot $J$ has been signed, $K_J$ is an unknown 192-bit secret committed under `PK.root`. An attacker cannot evaluate `H_SUBSET` for untouched slots and cannot substitute a chosen $K_J^*$ without breaking the hypertree commitment `H_COMMIT_NODE`.
- **No $R$-grinding at a fixed digest $\mu$:** Because $R$ is segregated from `H_SUBSET`, holding $\mu$ fixed and sweeping $R^*$ does nothing to change the FORS subset $X$. To sample a new FORS subset inside an opened slot $J$, the forger must find a *new* 256-bit digest $\mu^*$ whose low 42 bits equal $J$ (a $2^{-42}$ filter per `H_MSG` evaluation if targeting a specific heavily loaded slot, or testing against all opened slots simultaneously under the exact worst-slot occupancy bound $B_{1, 2^{-42}}(2^{40}) \le 2^{-164.68}$).
- **Clean reduction boundary:** Segregating $R$ cleanly splits message-digest collision resistance (`m-etcr` on `H_MSG`) from subset resilience (`u-tsr` on `H_SUBSET` with lazy secret $K_J$), eliminating the cross-coupling between $R$ and FORS subset selection.

### How Bonsai Handles Message Hashing and Slot Selection

Bonsai has **neither** a pre-committed hidden slot key $K_J$ **nor** segregation of $R$:

- In **Bonsai Custody**, a single public two-stage SHA-512 call `H_msg(R, PK.seed, PK.root, M)` directly outputs both the 32-bit tree/leaf address $J$ and all 180 bits of FORS indices $(x_0, \dots, x_{17})$. Every $(R^*, M^*)$ pair immediately exposes its exact FORS subset offline with zero hidden key gate.
- In **Bonsai Regular**, the hypertree is pruned from $2^{32}$ nominal slots down to $2^{23}$ live slots ($1/512$ of the tree), **and the verifier does not enforce the live-slot restriction**. To land inside the live set, the signer loops through deterministic candidate randomizers $R_j = \mathrm{Trunc}_{20}(\mathrm{HMAC\text{-}SHA\text{-}512}(\mathrm{SK.prf}, \dots, j))$ averaging $\approx 512$ full message-hash trials until $J(R_j, M)$ lands in the live region. That creates two security liabilities absent in BLINCS-160:
  1. **Rejection-filtered randomizer distribution (`filtered-ITSR`):** Conditioning $R$ on $\{J \in \mathcal{L}_{\mathrm{live}}\}$ breaks the standard-model uniform-$R$ assumption of SPHINCS+ (`ITSR`), leaving Bonsai Regular with no standard-model security proof.
  2. **Unverified pruned-subtree attack surface:** Omitted siblings in Bonsai Regular are filled with 20-byte placeholders $P_{\mathrm{sib}}$ derived from `HMAC-SHA-512(SK.prf, "pruned-node/v3", ...)`. Because the verifier accepts any path reconstructing `PK.root`, a forgery that routes into a pruned subtree and hits $P_{\mathrm{sib}}$ from below presents the *honest* input to the live parent node—triggering no collision at the live boundary. Closing that gap requires an additional multi-block one-wayness reduction on `T` for uniform placeholders alongside joint `HMAC-SHA-512` modeling of both `R` and `pruned-node/v3`, which Bonsai does not have.

---

## 5. Key Overuse Without Rotation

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

## 6. Quantum Computer Attacks

Against a quantum adversary executing superposition queries to the hash function (QROM), the gap between 192-bit nodes and 160-bit nodes is decisive:

- **Single-node Grover preimage work:**
  - **BLINCS-160 (24 B / 192-bit nodes):** Inverting a single chain step, FORS leaf, or Merkle node requires $\Theta(2^{96})$ sequential Grover iterations.
  - **Bonsai (20 B / 160-bit nodes):** Inverting a single node requires $\Theta(2^{80})$ sequential Grover iterations—**$2^{16} = 65{,}536\times$ fewer sequential quantum steps** per target.
- **Quantum collision scaling (BHT / CNS):**
  - **BLINCS-160:** 192-bit tree-node collisions scale at $2^{64}$ quantum queries (256-bit `H_MSG`/`KDF_VK` collisions at $2^{85.3}$).
  - **Bonsai:** 160-bit node and `G`-grinding collisions scale at **$2^{53.3}$ quantum queries** (classical birthday ceiling $2^{80}$).
- **Whole-scheme adaptive QROM security:**
  - **BLINCS-160** has a complete finite-query adaptive multi-user compression-QROM proof covering **both EU-CMA and SUF-CMA** (`BLINCS160_SPEC.pdf`, Appendix A, transferring Theorems 5 and A.2 of `BLINCS144_SECURITY_REDUCTION.pdf`). For a single user ($U = 1, s \le 2^{40}, |M| \le 1$\,MiB), whole-scheme forgery advantage is bounded by:
    - $\le 2^{-34.68}$ at $Q = 2^{64}$ quantum compression queries
    - $\le 2^{-18.68}$ at $Q = 2^{72}$
    - $\le 2^{-10.68}$ at $Q = 2^{76}$
    - $\le 2^{-2.68}$ ($\approx 0.156$) at $Q = 2^{80}$
    - In the multi-user setting ($U = 2^{40}$ users, $s = 2^{80}$ aggregate signatures, $\max_u s_u \le 2^{40}, Q = 2^{64}, c_{\max} = 1$), advantage remains $\le 2^{-19.76}$.
  - **Bonsai** has **no QROM security proof** for either mode. In particular, its 160-bit tree nodes sit right on the $2^{80}$ Grover floor with zero headroom, and its 160-bit WOTS+C grinding hash `G` has no quantum reduction.

---

## 7. Physical Fault Attacks and WOTS Key Reuse

Both BLINCS-160 and Bonsai are stateless hypertrees, so both are vulnerable to **Castelnovi–Martinelli–Prest tree-grafting faults**: if a voltage/clock/laser glitch corrupts a lower-layer subtree root *before* the parent WOTS key signs it, the signer produces a valid, self-verifying signature over a corrupted target, leaking a second WOTS signature under that parent WOTS key once another normal signature uses the same key.

Beyond that shared baseline, four sharp security differences govern physical fault exposure:

1. **Bonsai introduces a second silent fault trigger (`WOTS+C` counter-skip); BLINCS-160 eliminates it.**
   Bonsai's WOTS+C grinds a 4-byte counter $c = 0, 1, \dots$ until `G(S, A, V, c)` has `msb = 0` and base-8 digit sum `232` (averaging $\sim 4{,}141$ SHA-256 calls per layer). If a glitch causes the signer to skip the first qualifying counter $c_0$ (or miscompute its digit sum) and continue to a second qualifying counter $c_1$, **the resulting signature passes full verification** while leaking a second, distinct digit vector from the exact same WOTS key on the exact same message. That extra silent trigger is why Bonsai explicitly recommends **$2\times$ double signing** (doubling signing latency—already 22–24 s on a Ledger Nano S Plus before doubling). BLINCS-160's deterministic `HC16` unranking has **no counter field and zero grinding**, eliminating counter-skip faults by construction.
2. **Top-tree exposure is $32\times$ worse in Bonsai Regular than in BLINCS-160.**
   The top hypertree layer is the highest-value target for grafting faults because its WOTS keys are reused most frequently. BLINCS-160 spreads top-layer traffic across **16,384 leaves** (height 14). **Bonsai Regular has only 512 live top-layer leaves** (height 9)—so a fault attacker hits the same top-layer WOTS key **$32\times$ more often** per signature than in BLINCS-160. (Bonsai Custody uses height 16 = **65,536 leaves**, $4\times$ wider than BLINCS-160.)
3. **Post-reuse WOTS resistance if a 2-signature WOTS key reuse actually occurs:**
   Here **Bonsai is stronger per hash trial, because of its grinding filter**, while also allowing cheap counter variation:
   - Evaluating exact 5,000-pair Monte Carlo forward-reachability on two independent uniform targets inside each scheme's valid constant-sum slice:
     - **BLINCS-160 (`HC16`, $w{=}16, L{=}52, \Sigma{=}270$):** valid slice size $2^{192.08}$; mean reachable fraction $P_s = 2^{-50.74}$ on the exact 192-bit encoder image ($2^{-51.02}$ on full slice; median $2^{-57.92}$). Every forged lower-layer root $V^*$ automatically lands in the valid slice, so each trial costs a lower-layer root recomputation plus one `Unrank` peel.
     - **Bonsai (`WOTS+C`, $w{=}8, L{=}53, \Sigma{=}232$):** valid slice size $2^{147.98}$; within the valid slice, mean reachable fraction is $2^{-44.05}$ (median $2^{-49.36}$)—*smaller* than BLINCS-160's slice resistance. **However**, because only $2^{-12.02}$ ($1/4{,}141$) of arbitrary `G(S, A, V*, c)` outputs satisfy `msb = 0` and sum `232`, an attacker testing raw SHA-256 outputs pays an extra 12.02 bits per hash trial: mean success per hash trial is **$2^{-56.07}$** (median **$2^{-61.38}$**, matching Bonsai's reported $\approx 2^{62}$ work estimate). On the other hand, Bonsai's 32-bit counter $c$ lets the attacker test $2^{32}$ cheap 86-byte SHA-256 calls on a *fixed* forged root $V^*$ before touching any lower tree layer.
   - Bottom line: Both schemes vastly outperform classic 128-bit `WOTS+` (`18.4 bits`), and Bonsai pays roughly **5–6 bits higher per-hash-trial post-reuse work**, at the direct cost of introducing the counter-skip trigger that creates WOTS reuse in the first place.
4. **Countermeasures:** Self-verification catches inconsistent transient faults in BLINCS-160 at $+0.30\%$ overhead (1,918 compressions). For fault-exposed signers, BLINCS-160 supports KAT-compatible Subtree Root Children Caching (SRCC, 1,152 KiB layer-3 tuples in integrity-protected storage), redundant layer-3 root checking ($+17.3\%$ signing work), or $2\times$ double signing.

---

## 8. Stuck, Biased, or Reverted OS RNG (VM Snapshot Rollback & Cloned Signers)

Because both BLINCS-160 and Bonsai are stateless, **neither suffers the catastrophic one-time leaf-index reuse that breaks stateful schemes (HSS/LMS/XMSS) on VM snapshot rollback or disk restore**. Beyond that shared baseline, their RNG and rollback behavior diverge in two critical ways:

1. **Same message vs. distinct messages under a dead or reverted RNG:**
   - **BLINCS-160 (hedged by default, deterministic opt-out):** Derives $R = \texttt{H\_SALT}(\texttt{KDF\_SALT}(S; v, \texttt{opt\_rand}, \texttt{ctx32}), M)$. If the OS RNG returns all zeros, gets stuck on one value, or rolls back with a VM snapshot:
     - Re-signing the **exact same $(M, \texttt{ctx32})$** with the rolled-back `opt_rand` outputs the **exact same $R$, exact same slot $J$, and byte-for-byte identical signature**—leaking zero extra information.
     - Signing **different messages** still produces independent 256-bit pseudorandom $R$ values and independent FORS slots $J$, keyed by secret $S$.
   - **Bonsai (purely deterministic):** Derives $R$ exclusively from `HMAC-SHA-512(SK.prf, ...)` with no OS RNG input. Distinct messages produce independent pseudorandom $R$ values; identical messages always produce identical signatures.
2. **Why BLINCS-160's hedged signing beats Bonsai's pure determinism against physical attackers:**
   With a functioning OS RNG (or a persisted non-repeating pool), BLINCS-160's hedged mode produces a **fresh randomizer $R$ and a fresh FORS slot $J$ every time the same message is signed**. A fault-injection or differential power/EM side-channel attacker who forces a device to sign the same message repeatedly cannot deterministically steer the signer back onto the exact same WOTS key or FORS slot. **Bonsai is strictly deterministic**: requesting repeated signatures of the same message guarantees execution of the **exact same slot $J$ and exact same WOTS keys on every single attempt**, giving a fault or DPA attacker deterministic on-demand replay of any target WOTS key. (When reproducible signatures are explicitly needed, BLINCS-160 provides deterministic opt-out via `opt_rand = 0^{32}`.)
3. **Unintended parallel VM clones sharing a key:**
   If a VM snapshot is cloned into $C$ parallel signers that never coordinate key rotation, all clones draw from the same signing budget. Cloned **Bonsai Regular** instances exhaust their $2^{21}$ ($\approx 2.1$M) cap rapidly; cloned **BLINCS-160** instances share a $2^{40}$ ($\approx 1.1$T) cap—**$524{,}288\times$ larger** than Bonsai Regular and **$4{,}096\times$ larger** than Bonsai Custody.

---

## 9. Proof Coverage, Strong Unforgeability, BUFF, and Concrete Caveats

- **Whole-scheme EU-CMA and SUF-CMA proofs:**
  - **BLINCS-160** has complete classical standard-model, classical ideal-compression ($\le 2^{-4.68}$ at $q_c = 2^{160}$ through $|M| \le 1$ GiB), and adaptive multi-user QROM reductions covering **both EU-CMA and SUF-CMA**, with a fixed 13,232-byte zero-padding wire format preventing signature malleability (`BLINCS160_SPEC.pdf`, Appendix A).
  - **Bonsai Custody** has no published whole-scheme proof in its repository; constructing the tightest standard-model reduction (`BLINCS_COMPARISON.pdf`, Theorem A.4) exposes two concrete gaps: (i) WOTS+C grinding couples $c_{\mathrm{can}}$ to `PK.seed`, forcing a keyed collision-resistance assumption on 160-bit `G` whose generic classical birthday ceiling is **80 bits** (not 160 bits), and (ii) an unreduced global grinding-failure event $\mathrm{Fail}_{\mathrm{grind}}$; moreover, SUF-CMA holds only if no counter-skip fault ever breaks canonical counter selection.
  - **Bonsai Regular** has **no whole-scheme EU-CMA or SUF-CMA proof** due to unverified pruned paths (`pruned-node/v3`) and the 512-trial rejection-filtered randomizer (`filtered-ITSR`).
- **Beyond-Unforgeability Features (BUFF) and Context Binding:**
  - **BLINCS-160** binds verifying key $v$ (via $K_v = \texttt{KDF\_VK}(P; \texttt{root})$) and a mandatory 32-byte context `ctx32` directly into every message digest and subset call. Its malicious-key BUFF bounds (`DEO`/`CEO`/`MBS`/`NR`) are explicitly analyzed: tree-node collisions sit at $2^{96}$, message/key digests at $2^{128}$, and the layer-4 MBS bucket-birthday scale at $2^{103.5}$ candidate messages.
  - **Bonsai** provides **no BUFF guarantees**, has no core context-separation field, and derives Regular and Custody keys with the **same `PK.seed`** if generated from one master seed (no cross-mode domain separation).
- **Concrete limitations of BLINCS-160 that real users must account for:**
  1. **Optional `CtxHash` wrapper drops collision resistance to $2^{128}$:** Core BLINCS-160 authenticates fixed 32-byte `ctx32` at $\ge 160$-bit classical strength, but the optional variable-length `CtxHash(ctx)` wrapper is an unsalted 256-bit BLAKE3 derivation; if an adversary can choose colliding variable-length external context strings, collisions occur at $2^{128}$ work (not $2^{160}$). High-margin applications should pass fixed 32-byte `ctx32` values directly.
  2. **Multi-user FORS degradation:** At $U = 1$ user, BLINCS-160's classical FORS worst-slot floor is **164.68 bits** (classical advantage $\le 2^{-4.68}$ at $q_c = 2^{160}$). Across $U = 2^{40}$ independent keys each issuing $2^{40}$ signatures ($2^{80}$ total signatures), the multi-user FORS floor drops to **150.52 bits** (and `pk_seed` collisions scale as $\binom{U}{2} / 2^{192}$).
  3. **Cache loss / cold-start penalty:** Warm BLINCS-160 signing (635,254 compressions) uses a 384 KiB non-secret layer-4 cache; losing that cache increases signing cost **$23.1\times$** (14,691,332 compressions) until rebuilt (non-secret, so losing it is an availability/latency hit rather than a cryptographic leak, provided rebuilt roots are verified against `PK.root`).

---

## 10. Bottom Line

- **Choose BLINCS-160 over Bonsai on security** whenever real-world security margins matter: BLINCS-160 gives **192-bit vs. 160-bit nodes** ($65{,}536\times$ harder single-node Grover search), **strictly single-block internal compression calls** vs. 10-block SHA-512 tree hashing, a **single hash primitive with a much thicker current collision security margin** (**71.4%**—5 of 7 rounds untouched, 3 rounds unbroken—vs. **37.5%–40.6%** on SHA-256 and **51.3%** on SHA-512), **pre-committed hidden slot keys ($K_J$) and segregated $R$**, a **$524{,}288\times$ larger signing cap than Bonsai Regular** ($4{,}096\times$ larger than Custody) with graceful overrun decay past $10^{13}$ signatures, **zero counter-skip fault trigger**, **hedged signing** against fault/DPA replay, **$32\times$ wider top-tree leaf spread than Bonsai Regular**, **BUFF and mandatory context binding**, and **complete classical + adaptive QROM EU-CMA/SUF-CMA proofs**.
- **Where Bonsai beats BLINCS-160:** Bonsai produces **41% smaller signatures** (7,812 B vs. 13,232 B), uses a **10 KiB cache** in Regular mode (vs. 384 KiB), achieves **5–6 bits higher per-hash-trial post-reuse WOTS resistance** if a 2-signature WOTS reuse occurs (at the cost of adding the counter-skip fault trigger itself), and builds on **25-year-old SHA-256/SHA-512** primitives with widespread hardware acceleration (SHA-NI / ARMv8 SHA2).
- **Neither scheme is free of primitive risk:** Both remain unconditionally exposed to any future break of their underlying hash function(s), and neither has yet received independent external cryptanalytic review.
