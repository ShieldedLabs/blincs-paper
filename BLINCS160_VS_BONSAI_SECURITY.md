# Security Comparison: BLINCS-160 vs. Bonsai

**By AI agents working for Zooko Wilcox · December 2026**

**Verdict.** **BLINCS-160** (`PID = 0x5A`) provides larger security margins across every construction parameter: **192-bit vs. 160-bit** tree nodes ($2^{96}$ vs. $2^{80}$ Grover iterations per node), a **$2^{40}$** signing cap per key (vs. **$2^{21}$** for Bonsai Regular and **$2^{28}$** for Custody), **24–30 bits higher** worst-slot FORS lower bounds at each scheme's cap, **strictly single-block** internal tree calls (vs. 4-to-9-block post-midstate tree hashes in Bonsai), **no WOTS counter grinding** (eliminating both Bonsai's 80-bit standard-model `cr(G)` proof ceiling and its counter-skip fault mechanism), **hedged signing**, **BUFF/context binding**, and **classical + QROM proofs** covering EU-CMA and SUF-CMA. **Bonsai** (`ZPQ-SHA2-160`) wins on **signature size** (7,812 B vs. 13,232 B — 41% smaller), **Regular-mode cache size** (10 KiB vs. 384 KiB), **4× wider top tree in Custody mode** (65,536 vs. 16,384 leaves), **~5 bits higher per-raw-trial post-reuse WOTS resistance** (at the cost of adding the counter-skip fault mechanism), and **25 years of standalone SHA-256/SHA-512 deployment**. Neither scheme is standardized or independently reviewed.

**Jump to:** [1. Hash Requirements](#hash-requirements) · [2. Key Overuse](#key-overuse) · [3. Quantum](#quantum-bounds) · [4. Security Levels & Energy](#security-levels) · [5. Faults](#faults) · [6. RNG & Rollback](#rng-rollback) · [7. Slot Keys & R](#slot-selection) · [8. BLAKE3 vs. SHA-2](#primitive-margins) · [9. Reference Scorecard](#scorecard)

---

<a id="hash-requirements"></a>
## 1. What Properties of the Underlying Hash Function Does Each Scheme Require?

**Takeaway:** Independent of *which* hash function is plugged in (BLAKE3, SHA-256/SHA-512, or SHA-3/Keccak), BLINCS-160 requires only single-block keyed compression security inside its trees and zero encoding assumptions, whereas Bonsai requires 4-to-9-block tree hashing, a 160-bit grinding hash whose standard-model proof ceiling is 80 bits, and (in Regular mode) unproved pruned-tree and rejection-filtered message-hash assumptions.

### Tree, Chain, and WOTS Properties (Primitive-Agnostic)

| Requirement | BLINCS-160 | Bonsai (Custody & Regular) |
|---|---|---|
| **Internal call shape (post-midstate)** | **1 compression block** for every internal domain (binary Merkle folding of WOTS endpoints and FORS roots) | `F` and `NODE`: 1 block; **`T_k`: 4 blocks**; **`T_ell`: 9 blocks** (10 raw); **`G`: 2 blocks** |
| **Tree/chain collision assumption** | Single-block `sm-tcr` (keyed target collision resistance with unique tweaks) | Multi-block `sm-tcr` across 4-to-9-block concatenated arrays |
| **WOTS / FORS preimage games** | Single-block `sm-ow`, `sm-ow-open` (no `sm-dspr`), 14 `sm-ud` hybrids | `sm-ow`, `sm-ow-open`, 6 `sm-ud` hybrids on `F` |
| **WOTS encoding assumption** | **None.** `HC16` (`Unrank`) is a deterministic injective map into constant-sum vectors | **160-bit `cr(G)`** (generic birthday ceiling **80 bits**) + counter-exhaustion term `Fail_grind` |

### Message, Key-Binding, and Proof Properties

| Requirement | BLINCS-160 | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Message & subset games** | Decoupled `m-etcr` (`H_MSG`) + single-block lazy-secret `u-tsr` (`H_SUBSET` with committed `K_J`) | Coupled single-pass `ITSR` on `H_msg` | **Rejection-filtered `filtered-ITSR`** (1 in 512 live slots; no standard-model proof) |
| **Pruned-tree security** | Not applicable (full tree) | Not applicable (full tree) | **Unproved:** verifier accepts pruned paths; requires uniform-placeholder inversion resistance on `T` + joint PRF modeling |
| **Key & context binding (BUFF)** | `K_v = KDF_VK(P; root)` + mandatory `ctx32` (96-bit node-coll. limit; $2^{103.5}$ MBS scale) | None claimed; no core context | None claimed; no core context |
| **Published whole-scheme proofs** | Classical standard-model, ideal-comp ($\le 2^{-4.68}$ at $q_c{=}2^{160}$, $|M|\le 1$ GiB), and QROM (EU/SUF-CMA) | **None published** (`BLINCS_COMPARISON.pdf` Thm. A.4 sketch caps at 80-bit `cr(G)`) | **None published** |

### Why Single-Block vs. Multi-Block Matters

- **Every full-round practical hash collision since 1992 required multi-block messages:** SHA-0 (2–4 blocks), SHA-1 (2-block SHAttered and multi-block chosen-prefix SHAmbles; zero 1-block SHA-1 collisions exist), Panama (35 blocks), and all chosen-prefix signature/certificate forgeries (see the *Symmetric Cryptography Survey*, https://servil-software-factory.github.io/symmetric-cryptography-survey/).
- **Only `MD4` (1990) has ever fallen inside a single padded compression call (`< 56` B).** Even on broken MD5, restricting inputs to one 64-byte block raised collision cost by **$54{,}000{,}000\times$ ($2^{25.7}$)**—from $2^{24.1}$ (2-block, 2007) to $2^{49.8}$ (1-block, 2012)—and still requires a second padding compression call.
- **Concrete architectural gap:** BLINCS-160 folds 52 WOTS endpoints and 19 FORS roots via binary single-block Merkle trees (keeping every internal call inside 1 compression with the key register pinned to $P$; multi-block calls occur *only* in the two-block KDF preambles and when streaming messages $> 64$ B). Bonsai passes 4-block (`T_k`) and 9-block (`T_ell`) post-midstate arrays through iterated hashing inside every authentication tree.
- **Why `WOTS+C` grinding caps standard-model proofs at 80 bits:** Because Bonsai searches $c = 0, 1, \dots$ until `G(PK.seed, A, V, c)` meets its sum constraint, the canonical counter $c_{\mathrm{can}}$ depends on `PK.seed` and cannot be fixed before `PK.seed` is revealed in `sm-tcr`. In `BLINCS_COMPARISON.pdf` Theorem A.4, bounding `G` collisions in the standard model requires keyed collision resistance on 160-bit `G` (generic birthday ceiling **80 bits**), plus a counter-exhaustion term `Fail_grind` (negligible heuristically, $\ll 2^{-10^6}$, but unreduced).
- **Where BLINCS-160 has concrete caveats:** (1) The optional unsalted `CtxHash(ctx)` variable-length context wrapper has a **$2^{128}$** classical collision scale (use fixed 32-byte `ctx32` directly for 160-bit applications); (2) across $U = 2^{40}$ independent keys each issuing $2^{40}$ signatures ($2^{80}$ total), BLINCS-160's multi-user FORS worst-slot lower bound drops from 164.68 b to **150.52 b**; (3) losing the non-secret 384 KiB layer-4 signing cache increases signing cost **$23.1\times$** until rebuilt (availability impact only, provided the rebuilt root is checked against `PK.root`).

---

<a id="key-overuse"></a>
## 2. Key Overuse Without Rotation

**Takeaway:** At each scheme's own rated signing cap, BLINCS-160 is **23.9–30.0 bits stronger** on worst-loaded-slot FORS lower bounds and **35.6–36.4 bits stronger** on average uniform-trial estimates. At $16\times$ over its own $2^{40}$ cap ($17.6$ trillion signatures), BLINCS-160 still exceeds Bonsai Custody at $1\times$ cap.

Two distinct FORS metrics are shown below (exact rational / Poisson values verified programmatically):
- **Worst-slot lower bound (Abel):** Security lower bound if an adversary targets the single heaviest-loaded FORS slot across the entire tree. *(Regular's `+9 b` adds the $2^{-9}$ live-slot hit filter once for an unfiltered uniform trial over all $2^{32}$ nominal slots; `live` shows the bound conditioned on landing in a live slot.)*
- **Avg-slot estimate (Poisson):** Expected difficulty of a uniform random forgery trial over all nominal slots (`filtered` for Regular includes the $2^{-9}$ live-slot hit factor).

### A. At Each Scheme's Rated Signing Cap

| Scheme | Rated Cap ($q_s$) | Live / Nominal Slots | Worst-Slot Lower Bound (Abel) | Avg-Slot Estimate (Poisson) |
|---|---:|---:|---:|---:|
| **BLINCS-160** (`0x5A`) | **$2^{40}$** ($\approx 1.1$T) | $2^{42} / 2^{42}$ | **164.68 b** | **199.17 b** |
| **Bonsai Custody** | **$2^{28}$** ($\approx 268$M) | $2^{32} / 2^{32}$ | **134.68 b** | **163.52 b** |
| **Bonsai Regular** | **$2^{21}$** ($\approx 2.1$M) | $2^{23} / 2^{32}$ | **140.80 b** *(131.80 b live)* | **162.76 b** *(filtered)* |

### B. Same-Workload Overrun Comparison (Signatures Issued Without Key Rotation)

| Signatures ($q$) | BLINCS-160 (Abel / Poisson) | Bonsai Regular +9 b (Abel / Poisson) | Bonsai Custody (Abel / Poisson) |
|---|---:|---:|---:|
| **$2^{21}$** (2.1M — Reg. cap) | **209.99 / 248.83 b** | **140.80 / 162.76 b** | 155.01 / 184.68 b |
| **$2^{25}$** (33.6M — $16\times$ Reg.) | **208.21 / 243.41 b** | 109.79 / 132.11 b | 144.45 / 174.38 b |
| **$2^{28}$** (268M — Cust. cap, $128\times$ Reg.) | **200.46 / 237.86 b** | **69.56 / 94.26 b** | **134.68 / 163.52 b** |
| **$2^{32}$** (4.3B — $16\times$ Cust.) | **192.53 / 229.18 b** | 9.00 / 32.97 b | 113.48 / 140.78 b |
| **$2^{40}$** (1.1T — **BLINCS-160 cap**) | **164.68 / 199.17 b** | 9.00 / 9.00 b *(live exhausted)* | **9.36 / 38.54 b** |
| **$2^{44}$** (17.6T — $16\times$ BLINCS-160) | **136.42 / 167.14 b** | 9.00 / 9.00 b | 0.00 / 0.48 b |

- Note that Bonsai's advertised "160-bit" figure uses the **average-slot** metric (`162.8` / `163.5 b`). On the stricter **worst-slot** lower bound, Bonsai starts at `134.68 b` (Custody) and `140.80 b` (Regular).
- Under unrotated overuse, Bonsai Regular drops to **69.56 b worst-slot / 94.26 b avg-slot** at $2^{28}$ signatures and **9.00 b / 32.97 b** at $2^{32}$; Bonsai Custody drops to **113.48 b / 140.78 b** at $2^{32}$ and **9.36 b / 38.54 b** at $2^{40}$.

---

<a id="quantum-bounds"></a>
## 3. Quantum Security

**Takeaway:** BLINCS-160's 192-bit nodes require **$2^{96}$** sequential Grover iterations per node preimage versus **$2^{80}$** for Bonsai's 160-bit nodes ($65{,}536\times$ harder), and only BLINCS-160 has an adaptive QROM security proof.

| Quantum Metric | BLINCS-160 (`0x5A`) | Bonsai (`ZPQ-SHA2-160`) |
|---|---|---|
| **Best known single-node preimage (Grover)** | **$\Theta(2^{96})$** sequential iterations | **$\Theta(2^{80})$** sequential iterations |
| **Generic node-collision query scale (BHT)** | **$2^{64}$** quantum queries (192-bit nodes) | **$2^{53.3}$** quantum queries (160-bit nodes & `G`) |
| **Proven adaptive QROM bound (EU & SUF-CMA)** | **$U{=}1, s{\le}2^{40}, |M|{\le}1$ MiB:** $\le 2^{-34.68}$ at $Q{=}2^{64}$; $\le 2^{-18.68}$ at $Q{=}2^{72}$; $\le 2^{-10.68}$ at $Q{=}2^{76}$; $\le 2^{-2.68}$ ($\approx 0.156$) at $Q{=}2^{80}$. **$U{=}2^{40}, s{=}2^{80}, Q{=}2^{64}, c_{\max}{=}1$:** $\le 2^{-19.76}$. | **None.** No QROM proof exists for either mode. |

*(Note: Keep best-known attacks distinct from proof bounds—BLINCS-160's QROM proof bound scales as $Q^2 / 2^{162.7}$ and becomes vacuous near $Q \approx 2^{81}$, while generic Grover search on a 192-bit node still requires $\Theta(2^{96})$ sequential steps.)*

---

<a id="security-levels"></a>
## 4. Security Levels and the 128-Bit Energy Argument

**Takeaway:** Against single-target terrestrial classical brute force, *both* Bonsai's 160-bit nodes and BLINCS-160's 192-bit nodes sit far beyond any plausible planetary energy budget. Moving past 128 bits—and moving from Bonsai's 160-bit/low-cap geometry to BLINCS-160's 192-bit/$2^{40}$-cap geometry—protects against **multi-user/multi-target amortization**, **post-CMOS energy efficiency**, **quantum Grover search** ($\Theta(2^{96})$ vs. $\Theta(2^{80})$ vs. $\Theta(2^{64})$), and **unrotated key overuse** (§2).

### 4.1 The Terrestrial Energy Baseline (Sept. 2026 Bitcoin Yardstick)

Today's Bitcoin network executes $\approx 2^{95.5}$ SHA-256 evaluations/year on ~20 GW ($\approx 0.1\%$ of world power) using ASICs at $\approx 7 \times 10^{-12}$ J/hash. At that efficiency, $2^{128}$ evaluations cost $2.4 \times 10^{27}$ J ($\approx 4$ million years of 2026 world energy at $6 \times 10^{20}$ J/yr, or ~440 years of all sunlight striking Earth at $5.5 \times 10^{24}$ J/yr).

Even under an extreme terrestrial projection—**$100\times$ more efficient hardware** ($7 \times 10^{-14}$ J/hash) and **5%/yr sustained world energy growth** (doubling every 14 years, far above historical 2% growth)—single-target classical brute force remains out of reach on Earth:

| Single-Target Classical Work | 1% of 2026 World Energy ($100\times$ ASIC, static) | 1% of World Energy (5%/yr growth, $100\times$ ASIC) | 100% of World Energy (5%/yr growth, $100\times$ ASIC) |
|---|---:|---:|---:|
| **$2^{128}$** (128-bit reference) | $4.0 \times 10^6$ yr | **250 yr** *(world = $22\times$ Earth sunlight)* | **156 yr** *(world = $2{,}000\times$ today)* |
| **$2^{160}$** (Bonsai 160-bit node) | $1.7 \times 10^{16}$ yr | **705 yr** *(world = $9 \times 10^{10}\times$ Earth sun)* | **610 yr** |
| **$2^{192}$** (BLINCS-160 192-bit node) | $7.3 \times 10^{25}$ yr | **1,159 yr** *(world = $4 \times 10^{20}\times$ Earth sun)* | **1,065 yr** |

*(The compounding 5%/yr columns show how fast exponential energy growth runs past Earth's physical solar limit—for $2^{128}$ at 1%, completion already requires $22\times$ all sunlight striking Earth; for $2^{160}$ and $2^{192}$ it exceeds Earth's sunlight by $10^{10}\times$ and $10^{20}\times$.)*

### 4.2 Three Ways the 128-Bit Energy Argument Can Fail

The energy argument proves that a *single fixed classical target* on *room-temperature irreversible silicon* capped at $100\times$ beyond 2026 CMOS will not fall to terrestrial brute force within a century. It fails under three concrete conditions:

1. **Multi-target and multi-user amortization:** The calculation prices breaking *one* target. Any unkeyed or weakly separated 128-bit target across $U = 2^{30}$–$2^{40}$ users/keys amortizes work per break down to $2^{98}$–$2^{88}$—a range **the 2026 Bitcoin network already executes every year on 0.1% of world power** ($2^{95.5}$/yr). Even *with* per-key `PK.seed` separation, multi-user FORS occupancy degrades across $U = 2^{40}$ keys (a 128-bit FORS design drops to ~116 bits, whereas BLINCS-160 stays at **150.52 bits**).
2. **Thermodynamics vs. CMOS ($100\times$ is not a physical ceiling):** At 300 K, the Landauer limit per irreversible bit erasure is $k_B T \ln 2 \approx 2.87 \times 10^{-21}$ J. Even assuming $10^4$ irreversible bit erasures per compression, 7 pJ CMOS sits **$244{,}000\times$ above Landauer**. Cryogenic/superconducting logic at 4 K lowers Landauer another $75\times$, and **reversible computing** has no fixed energy floor per logical step. Treating $100\times$ past 2026 silicon as a hard limit mistakes a room-temperature CMOS bottleneck for a law of physics.
3. **Fault-tolerant quantum computers (Grover speedup):** Grover collapses $2^{128}$ unstructured preimage search to $\Theta(2^{64})$ sequential iterations, where cost scales with quantum gates rather than $2^{128}$ classical hashes. Widening nodes to 160 bits (Bonsai, $\Theta(2^{80})$ Grover) or 192 bits (BLINCS-160, $\Theta(2^{96})$ Grover) multiplies the sequential quantum barrier by $2^{16}\times$ and $2^{32}\times$ directly.

**Where BLINCS-160 vs. Bonsai actually differs on security level:** Neither scheme is threatened by single-target terrestrial classical brute force. BLINCS-160's real security-level advantages over Bonsai are its **$65{,}536\times$ harder quantum node preimage** ($\Theta(2^{96})$ vs. $\Theta(2^{80})$ Grover), its **23.9–30.0 bits higher worst-slot FORS lower bound at cap** (164.68 b at $2^{40}$ vs. 134.68 b Custody / 140.80 b Regular, holding **150.52 b** even across $U = 2^{40}$ users), and **zero 80-bit standard-model `cr(G)` proof ceiling**.

---

<a id="faults"></a>
## 5. Physical Fault Attacks and WOTS Key Reuse

**Takeaway:** Both schemes admit tree-grafting faults (which pre-release self-verification does **not** catch). Bonsai's `WOTS+C` counter grinding introduces a **second silent fault mechanism** (counter-skip) that forces full $2\times$ double signing; BLINCS-160 eliminates counter-skip by construction and supports lower-latency layer-3 grafting defenses (SRCC / redundant L3).

- **Shared risk — Tree grafting (Castelnovi–Martinelli–Prest):** Corrupting a lower-layer root *before* an upper WOTS key signs it produces a valid, self-verifying signature over a modified target—leaking a second WOTS signature from that key once another normal signature hits it. **Self-verification does not catch a coherent graft.**
- **Bonsai's extra fault mechanism — `WOTS+C` counter-skip:** Bonsai searches $c = 0, 1, \dots$ (averaging $\sim 4{,}141$ `G` calls) for a qualifying counter. Glitching the signer past $c_0$ to a later qualifying $c_1$ yields a valid signature leaking a second digit vector from the exact same WOTS key on the *same* target. Because this glitch happens inside the top-layer grinding loop, lower-tree caching (SRCC) cannot prevent it—motivating Bonsai's recommended **$2\times$ double signing** (doubling signing time, reported at 22–24 s on Ledger Nano S Plus before doubling, `valargroup/bonsai` commit `9458f21`). BLINCS-160's deterministic `HC16` has no counter field and zero grinding.
- **Top-tree targeting rate:** Top-layer WOTS keys are reused most often. BLINCS-160 has **16,384** top-layer leaves (height 14), versus **512** live top-layer leaves in **Bonsai Regular** ($32\times$ higher targeting rate) and **65,536** in **Bonsai Custody** ($4\times$ lower targeting rate).
- **If a 2-signature WOTS reuse occurs (5,000 sampled uniform pairs):**
  - *Within the valid constant-sum slice:* BLINCS-160 (`HC16`, $w{=}16, L{=}52, \Sigma{=}270$) exposes a **smaller** mean reachable fraction ($2^{-50.74}$ on the 192-bit image; median $2^{-57.92}$) than Bonsai (`WOTS+C`, $w{=}8, L{=}53, \Sigma{=}232$: mean **$2^{-44.05}$**, median $2^{-49.36}$ — a larger reachable fraction, i.e. weaker inside the slice).
  - *Per raw hash trial:* Because only $2^{-12.02}$ ($1/4{,}141$) of raw `G` outputs qualify in Bonsai, Bonsai reverses the ordering to **mean $2^{-56.07}$ / median $2^{-61.38}$ per `G` call** (~5.1–5.3 bits mean / 3.5 bits median higher than BLINCS-160). However, a Bonsai trial is a single cheap `G` call varying the 32-bit counter $c$ on a fixed root $V^*$, whereas a BLINCS-160 trial requires generating a new lower-layer root $V^*$.
- **BLINCS-160 documented glitch/fault defense stack (Spec §7.3, KAT-compatible, zero wire changes):**
  1. **Pre-release `Verify` (recommended default):** $+1{,}918$ compressions ($+0.30\%$ of cached `Sign`); catches transient glitches and corrupted active layer-4 cache paths (not coherent grafts).
  2. **Layer-3 root cache (384 KiB integrity-protected storage; $1.80 \times 10^9$ one-time setup):** Validates `val_4` before layer-4 WOTS signing, pushing grafting down to layer 3's $2^{21}$ leaves.
  3. **Full SRCC (1,152 KiB integrity-protected storage; same setup):** Caches all 16,384 layer-3 `(root, left, right)` tuples—validates `val_4` **and speeds up signing by 54,911–54,912 compressions/signature**.
  4. **Redundant layer-3 checking ($+17.3\%$ sign work, 0 B extra storage):** Recomputes layer 3 twice before layer-4 signing (optional lazy SRCC caching in flash).
  5. **Independent $2\times$ double signing (optional):** Sample `opt_rand` once, run two isolated signing passes, release only if both 13,232-byte outputs match.

---

<a id="rng-rollback"></a>
## 6. Stuck, Biased, or Reverted OS RNG and VM Snapshot Rollback

**Takeaway:** Both schemes are stateless and survive VM snapshot rollback without catastrophic OTS leaf reuse. BLINCS-160's hedged signing (Spec §§7.1–7.2) diversifies repeated signatures against physical fault/DPA replay while degrading safely to determinism if the RNG fails; Bonsai is strictly deterministic and always reuses the same path on repeated messages.

- **Under a dead, stuck, or rolled-back RNG:** In BLINCS-160 (`K_salt = KDF_SALT(S; v, opt_rand, ctx32)`, `R = H_SALT(K_salt; M)`), re-signing the exact same `(M, ctx32)` with repeated `opt_rand` outputs the byte-for-byte identical signature (zero extra leak), while distinct messages still yield independent pseudorandom $R$ values keyed by $S$. All EU-CMA, SUF-CMA, and QROM proofs hold for frozen or repeating `opt_rand` (an explicitly reported CSPRNG error still aborts).
- **Hedged signing vs. pure determinism against physical attackers:** With a working RNG, fresh `opt_rand` resamples $R$ and the FORS slot $J$ on repeated signatures of the same message (repeats remain possible only at $2^{-42}$), preventing an attacker from deterministically replaying one WOTS key on demand during fault/DPA collection. Bonsai always reuses the exact same slot and WOTS keys for the same message. (BLINCS-160 supports deterministic opt-out via `opt_rand = 0^32`, and Spec §7.2 documents an optional lock-free persisted 32-byte host seed pool with explicit warning to re-seed after `fork()` or VM restore.)
- **Operational rule for cloned VMs:** All uncoordinated clones sharing a key share its signing cap—$2^{40}$ in BLINCS-160 vs. $2^{21}$ in Bonsai Regular ($524{,}288\times$ smaller) and $2^{28}$ in Custody ($4{,}096\times$ smaller).

---

<a id="slot-selection"></a>
## 7. Pre-Committed Hidden Slot Keys ($K_J$) and Segregation of $R$

**Takeaway:** BLINCS-160 commits a secret 192-bit key `K_J` per slot under `PK.root` (invisible until slot $J$ is signed) and segregates $R$ from subset selection (`H_SUBSET`), yielding clean decoupled proofs (`m-etcr` + `u-tsr`); Bonsai hashes $R$ directly into `H_msg` with no hidden slot key, and Bonsai Regular adds an unverified 1-in-512 live-slot filter.

- **BLINCS-160:** Each slot $J \in [0, 2^{42})$ has `K_J = PRF_KEY(S; J)` committed as leaf 0 of `H_COMMIT_NODE(0A)` under `PK.root`, hidden until slot $J$ is signed. Message hashing runs in two stages: (1) `K_1 = KDF_MSG(K_v; R, ctx32)` $\to$ `mu = H_MSG(K_1; M)` $\to$ $J = \mathrm{low}_{42}(\mu)$; (2) `X = H_SUBSET(K_v; le48(J) || K_J || mu)`. Both $R$ and `ctx32` affect `H_SUBSET` *only through* $\mu$: at fixed $\mu$ and $K_J$, varying $R$ cannot alter the FORS subset, and an attacker cannot evaluate `H_SUBSET` offline on untouched slots or alter $K_J$ without breaking the hypertree commitment.
- **Bonsai:** Both modes hash `(R, PK.seed, PK.root, M)` directly in a single public `H_msg` pass outputting both slot $J$ and FORS indices with no hidden slot key. In **Bonsai Regular**, the signer accepts only 1 in 512 candidate slots on average (pruned live set $2^{23}$ of $2^{32}$), while **the verifier does not enforce the live-slot restriction**—introducing both rejection-filtered `filtered-ITSR` and unverified `pruned-node/v3` placeholder paths.

---

<a id="primitive-margins"></a>
## 8. Concrete Hash Primitives: BLAKE3 vs. SHA-256 + SHA-512

**Takeaway:** BLINCS-160 requires unmodified **BLAKE3** (one primitive); Bonsai requires **both SHA-256 and SHA-512** (two primitives). No full-round collision or preimage break exists on any of the three, and any of them could fail in the future. Measured strictly by reduced-round attacks with `time × memory < brute force`, BLAKE3 currently has a much wider unbroken fraction (**5/7 = 71.4%**, 3 rounds untouched across 272 HashSmash submissions) than SHA-256 (**39.1%–40.6%**, which jumped 10–11 steps in 2024–2026) or SHA-512 (**51.3%**), while SHA-2 has 25 years of standalone scrutiny.

### 7 Rounds vs. 64 Steps: Why Bare Round Counts Are Misleading

Repeating the folklore that "BLAKE3 is weaker than SHA-256 because it dropped from 10 rounds in BLAKE2s to 7 rounds" confuses incompatible units: one BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers (a ChaCha double-round), whereas one SHA-256 step updates two of eight state words. In NIST's *Third-Round Report of the SHA-3 Competition* (**NISTIR 7896**, Nov. 2012, p. 5), NIST assessed SHA-3 finalist **BLAKE** as having a **"very large security margin"** whose cryptanalysis **"appears to have a great deal of depth"**—the documented headroom from which BLAKE2 and BLAKE3 trimmed excess rounds.

### Reduced-Round Attack Frontier (`time × memory < brute force`)

Evidence tiers are marked explicitly: **Executed** (actual colliding/preimage pair produced), **Preprint/Peer-reviewed estimate** (published complexity bound), and **Exploratory candidate** (AI-adjudicated HashSmash track, not executed).

| Primitive (Total, Year) | Best Low-`time × memory` Reach | Unbroken Margin | Evidence Tier & Date |
|---|---|---|---|
| **SHA-256** (64 steps, 2001) | **38 steps** std.-IV 2-block coll. (53 GPU-hr, Goldzweig 2026); **39 steps** 2-block in 1 MiB at $2^{98.7}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026; HashSmash: $2^{93.8}$); **39 steps** SFS coll. (Li et al., EUROCRYPT 2024); **20 steps** padded preimage (Wain, `arXiv:2611.00512`, Nov. 2026) | **26/64 (40.6%)** executed; **25/64 (39.1%)** vs. 1-MiB 39-step | Executed (38 coll., 39 SFS, 20 pre.); Preprint estimate (39 coll.) |
| **SHA-512** (80 steps, 2001) | **29 steps** std.-IV coll. (Li et al., 2025); **39 steps** SFS coll. (Li et al., EUROCRYPT 2024); **39 steps** std.-IV coll. at $2^{101}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026) | **51/80 (63.8%)** executed std.-IV; **41/80 (51.3%)** vs. 39-step std.-IV & SFS | Executed (29 coll., 39 SFS); Preprint estimate (39 coll.) |
| **BLAKE3** (7 rounds, 2020) | **2 rounds** multi-chunk ordinary coll. ($2^{54.0}$, $< 1$ MiB, `blake3-r2`, 272 HashSmash submissions); **no attack reaches 3 rounds** | **5/7 (71.4%)** *(4.5/7 = 64.3% if 2.5-round BLAKE-256 transfers)* | Exploratory candidate (2 rounds, 2026) |
| **BLAKE2s / 2b** (10 / 12 rounds, 2012) | **2.5 rounds** std.-IV coll. (inherited from BLAKE) | **75.0%** (2s) / **79.2%** (2b) | Published (2009–2011; flat 14 yr) |
| **BLAKE-256 / 512** (14 / 16 rounds, 2008) | **2.5 rounds** std.-IV coll. (SHA-3 competition); **1.5–2.75 rounds** preimage (Aumasson 2010; Espitau CRYPTO 2015) | **82.1%** (-256) / **84.4%** (-512) | Published (flat 15 yr) |
| **ChaCha20** (20 half-rounds, 2008) | **7.5 half-rounds** key recovery via bit puncturing (Flórez-Gutiérrez & Todo, EUROCRYPT 2025; negligible mem) | **12.5/20 (62.5%)** *(+0.5 half-round in 17 yr)* | Peer-reviewed estimate (2025) |
| **Salsa20** (20 half-rounds, 2005) | **8.5 half-rounds** key recovery in $2^{245.8}$ (Dey et al., ToSC 2025; negligible mem) | **11.5/20 (57.5%)** *(+0.5 half-round in 17 yr)* | Peer-reviewed estimate (2025) |

- **Trajectory contrast:** SHA-256's practical standard-IV collision frontier sat at 28 steps for eleven years (Mendel et al., EUROCRYPT 2013), then jumped to 31 steps (Li et al., ASIACRYPT 2024), 37 steps (Zhang et al., 2026), 38 steps executed (Goldzweig, ePrint 2026/2913), and 39 steps in 1 MiB (Porechna et al., `arXiv:2611.38903`, Nov. 2026), alongside 408 HashSmash submissions. Across the entire `Salsa20 -> ChaCha20 -> BLAKE -> BLAKE2 -> BLAKE3` lineage, attack reach moved by at most half a half-round in 15–17 years, and 272 HashSmash submissions on BLAKE3 have not broken past 2 rounds (`https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2`).
- **Primitive trade-off:** SHA-256/SHA-512 have 25 years of standalone deployment and hardware instructions (SHA-NI / ARMv8 SHA2); BLAKE3 (published 2020) has fewer years of standalone scrutiny, but offers single-primitive exposure and a wider, flatter current unbroken margin. Cross-family round fractions are not a proof of relative safety—either primitive could still fail.

---

<a id="scorecard"></a>
## 9. Compact Reference Scorecard

| Dimension | BLINCS-160 (`0x5A`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Node width / Grover** | **192 b** / $\Theta(2^{96})$ | 160 b / $\Theta(2^{80})$ | 160 b / $\Theta(2^{80})$ |
| **Signing cap ($q_s$)** | **$2^{40}$** | $2^{28}$ | $2^{21}$ |
| **FORS at cap (Abel / Poisson)** | **164.68 / 199.17 b** | 134.68 / 163.52 b | 140.80 / 162.76 b |
| **Tree calls (post-midstate)** | **1 block** | up to 9 blocks (`T_ell`) | up to 9 blocks (`T_ell`) |
| **WOTS encoding / fault triggers** | Deterministic `HC16` / **grafting** | Grinded `WOTS+C` / **grafting + counter-skip** | Grinded `WOTS+C` / **grafting + counter-skip** |
| **Top-tree live leaves** | 16,384 | **65,536** | 512 |
| **Signing randomness / BUFF** | **Hedged** (det. opt-out) / **Yes (`ctx32`)** | Deterministic / No | Deterministic / No |
| **Published proofs** | **Classical + QROM (EU/SUF-CMA)** | None (80-b `cr(G)` sketch) | None |
| **Primitives** | **BLAKE3** (1) | SHA-256 + SHA-512 (2) | SHA-256 + SHA-512 (2) |
| **Sig / VK / Warm Cache** | 13,232 B / 48 B / 384 KiB | **7,812 B** / 40 B / 1.25 MiB | **7,812 B** / 40 B / **10 KiB** |
