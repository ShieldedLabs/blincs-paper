# Security Comparison: BLINCS-144 vs. Bonsai

**By AI agents working for Zooko Wilcox · December 2026**

**Verdict.** **BLINCS-144** (`BLINCS-BLAKE3-q40-160-hc16-7-7-7-7-14`, `PID = 0x59`) and **Bonsai** (`ZPQ-SHA2-160`, Regular and Custody modes) are direct apples-to-apples peers: **both use 20-byte (160-bit) tree nodes, 40-byte verifying keys, and $\Theta(2^{80})$ single-node Grover preimage scale.** *(For users wanting a full security tier higher—24-byte / 192-bit nodes and $\ge 160$-bit worst-slot classical proof floors—see `BLINCS160_SPEC.pdf`, `PID = 0x5A`.)*

At this shared 160-bit node width, **BLINCS-144** offers a **$2^{40}$** signing cap per key (vs. **$2^{21}$** for Bonsai Regular and **$2^{28}$** for Custody), higher worst-slot and average-slot FORS margins at cap, **strictly single-block** internal tree calls (vs. 4-to-9-block post-midstate tree hashes in Bonsai), **no WOTS counter grinding** (avoiding both Bonsai's 80-bit standard-model `cr(G)` proof ceiling and its counter-skip fault mechanism), **hedged signing**, **BUFF/context binding**, **lower hash-core $\mathbb{F}_2$-R1CS cost** (16.4M vs. 23.8M midstate), and **classical + QROM EU/SUF-CMA proofs**. **Bonsai** saves **1,900 bytes per signature** (7,812 B vs. 9,712 B — 19.6% smaller), offers cheaper modeled short-message Cortex-M33 verification (14.3 ms midstate vs. 22.0 ms) and a **10 KiB cache** in Regular mode (vs. 320 KiB), uses a **4× wider top tree** in Custody mode (65,536 vs. 16,384 leaves), avoids consuming fresh FORS slots on duplicate-message retries, and builds on **25 years of standalone SHA-256/SHA-512 deployment**. Neither scheme is standardized or independently reviewed.

**Jump to:** [1. Hash Requirements](#hash-requirements) · [2. Key Overuse](#key-overuse) · [3. Quantum](#quantum-bounds) · [4. Energy & Security Levels](#security-levels) · [5. Faults & Caches](#faults) · [6. RNG, DPA, & Operational Hazards](#operational) · [7. Slot Keys & R](#slot-selection) · [8. BLAKE3 vs. SHA-2](#primitive-margins) · [9. Reference Scorecard](#scorecard)

---

<a id="hash-requirements"></a>
## 1. What Properties of the Underlying Hash Function Does Each Scheme Require?

**Takeaway:** Independent of *which* hash function is plugged in (BLAKE3, SHA-256/SHA-512, or SHA-3/Keccak), BLINCS-144 needs only single-block keyed compression security inside its trees and zero encoding assumptions, whereas Bonsai requires 4-to-9-block tree hashing, a 160-bit grinding hash whose standard-model proof ceiling is 80 bits, and (in Regular mode) unproved pruned-tree and rejection-filtered message-hash assumptions.

### Tree, Chain, and WOTS Properties (Primitive-Agnostic)

| Requirement | BLINCS-144 (`0x59`) | Bonsai (Custody & Regular) |
|---|---|---|
| **Internal call shape (post-midstate)** | **1 compression block** for every internal domain (binary Merkle folding of 44 WOTS endpoints and 17 FORS roots) | `F` and `NODE`: 1 block; **`T_k`: 4 blocks**; **`T_ell`: 9 blocks** (10 raw); **`G`: 2 blocks** |
| **Tree/chain collision assumption** | Single-block `sm-tcr` (keyed target collision resistance with unique tweaks) | Multi-block `sm-tcr` across 4-to-9-block concatenated arrays |
| **WOTS / FORS preimage games** | Single-block `sm-ow`, `sm-ow-open` (no `sm-dspr`), 14 `sm-ud` hybrids | `sm-ow`, `sm-ow-open`, 6 `sm-ud` hybrids on `F` |
| **WOTS encoding assumption** | **None.** `HC16` (`Unrank`) is a deterministic injective map into constant-sum vectors | **160-bit `cr(G)`** (generic birthday ceiling **80 bits**) + counter-exhaustion term `Fail_grind` |

### Message, Key-Binding, and Proof Coverage

| Requirement | BLINCS-144 (`0x59`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Message & subset games** | Decoupled `m-etcr` (`H_MSG`) + single-block lazy-secret `u-tsr` (`H_SUBSET` with committed `K_J`) | Coupled single-pass `ITSR` on `H_msg` | **Rejection-filtered `filtered-ITSR`** (1 in 512 live slots; no standard-model proof) |
| **Pruned-tree security** | Full tree | Full tree | **Unproved:** verifier accepts pruned paths; needs uniform-placeholder inversion resistance on `T` + joint PRF modeling |
| **Key & context binding (BUFF)** | `K_v = KDF_VK(P; root)` + mandatory `ctx32` (80-bit node-coll. limit; $2^{87.5}$ MBS scale) | None claimed (`H_msg` binds PK; no core context) | None claimed (`H_msg` binds PK; no core context) |
| **Whole-scheme proofs** | Standard-model, ideal-comp ($\le 2^{-3.36}$ at $q_c{=}2^{144}$, $|M|\le 1$ MiB), and adaptive QROM (EU & SUF-CMA) | None supplied by Bonsai authors (`BLINCS_COMPARISON.pdf` Thm. A.4 sketch caps at 80-bit `cr(G)`) | None |

### Why These Construction Differences Matter

- **Single-block vs. multi-block tree calls:** Across 1977–2026 (*Symmetric Cryptography Survey*, https://servil-software-factory.github.io/symmetric-cryptography-survey/), **every full-round practical hash collision since 1992 required multi-block messages** (SHA-0, SHA-1 SHAttered & Shambles, Panama, chosen-prefix forgeries), and **only `MD4` (1990) ever fell inside a single padded compression call (`< 56` B)**. Even on broken MD5, 1-block collisions cost **$54{,}000{,}000\times$ ($2^{25.7}$) more** than 2-block collisions and still require a second padding call. BLINCS-144 keeps every internal domain inside one compression call (multi-block calls occur only in the two-block KDF preambles and when streaming raw messages $> 64$ B); Bonsai hashes 4-block (`T_k`) and 9-block (`T_ell`) post-midstate arrays inside every tree.
- **Why `WOTS+C` grinding hits an 80-bit standard-model ceiling:** Because Bonsai's canonical counter $c_{\mathrm{can}}$ is found by searching `G(PK.seed, A, V, c)` *after* `PK.seed` is fixed, it cannot be committed before `PK.seed` reveal in `sm-tcr`. In `BLINCS_COMPARISON.pdf` Theorem A.4, bounding `G` collisions in the standard model requires keyed collision resistance on 160-bit `G` (80-bit generic birthday ceiling), plus a global counter-exhaustion term `Fail_grind` ($\ll 2^{-10^6}$ heuristically, but unreduced). This is a reduction limit, not a demonstrated 80-bit forgery attack.
- **Concrete assumptions inside BLINCS-144's instantiation:** BLINCS-144 splits two 20-byte secrets from one 40-byte BLAKE3 root XOF output (`PRF_PAIR`), relies on derived 256-bit keys (`K_salt`, `K_1`) rather than serialized prefix tags to separate raw `H_SALT`/`H_MSG` from structured domains, and exposes a namespace hazard if callers mix raw `ctx32` with `CtxHash(ctx)` under one key (empty `CtxHash("") == 0^32`, and `CtxHash` has a $2^{128}$ classical / $2^{85.3}$ quantum collision scale).

---

<a id="key-overuse"></a>
## 2. Key Overuse Without Rotation

**Takeaway:** At each scheme's own rated cap, BLINCS-144 holds **6.6–12.7 bits higher** worst-slot FORS lower bounds and **16.7–17.4 bits higher** average uniform-trial estimates—at a **$4{,}096\times$ to $524{,}288\times$ larger signing budget** ($2^{40}$ vs. $2^{28}$ / $2^{21}$).

Two distinct FORS metrics are shown below (exact rational / Poisson values; these are FORS occupancy bounds/estimates, not concrete forgery times):
- **Worst-slot lower bound (Abel):** Lower bound against an adversary targeting the heaviest-loaded FORS slot across the tree. *(Regular's `+9 b` adds the $2^{-9}$ live-slot hit filter once for an unfiltered uniform trial over all $2^{32}$ nominal slots; `live` conditions on landing in a live slot.)*
- **Avg-slot estimate (Poisson):** Expected difficulty of an unfiltered uniform random trial over all nominal slots (`filtered` for Regular includes the $2^{-9}$ live-slot hit factor).

### A. At Each Scheme's Rated Signing Cap

| Scheme | Rated Cap ($q_s$) | Live / Nominal Slots | Worst-Slot Lower Bound (Abel) | Avg-Slot Estimate (Poisson) |
|---|---:|---:|---:|---:|
| **BLINCS-144** (`0x59`) | **$2^{40}$** ($\approx 1.1$T) | $2^{42} / 2^{42}$ | **147.36 b** | **180.20 b** |
| **Bonsai Custody** | **$2^{28}$** ($\approx 268$M) | $2^{32} / 2^{32}$ | **134.68 b** | **163.52 b** |
| **Bonsai Regular** | **$2^{21}$** ($\approx 2.1$M) | $2^{23} / 2^{32}$ | **140.80 b** *(131.80 b live)* | **162.76 b** *(filtered)* |

### B. Same-Workload Overrun Comparison (Signatures Issued Without Key Rotation)

| Signatures ($q$) | BLINCS-144 (Abel / Poisson) | Bonsai Regular +9 b (Abel / Poisson) | Bonsai Custody (Abel / Poisson) |
|---|---:|---:|---:|
| **$2^{21}$** (2.1M — Reg. cap) | **187.99 / 224.96 b** | **140.80 / 162.76 b** | 155.01 / 184.68 b |
| **$2^{25}$** (33.6M — $16\times$ Reg.) | **186.59 / 220.41 b** | 109.79 / 132.11 b | 144.45 / 174.38 b |
| **$2^{28}$** (268M — Cust. cap, $128\times$ Reg.) | **179.63 / 215.66 b** | **69.56 / 94.26 b** | **134.68 / 163.52 b** |
| **$2^{32}$** (4.3B — $16\times$ Cust.) | **172.51 / 207.58 b** | 9.00 / 32.97 b | 113.48 / 140.78 b |
| **$2^{40}$** (1.1T — **BLINCS-144 cap**) | **147.36 / 180.20 b** | 9.00 / 9.00 b *(live bound 0)* | **9.36 / 38.54 b** |
| **$2^{44}$** (17.6T — $16\times$ BLINCS-144) | **122.07 / 150.77 b** | 9.00 / 9.00 b | 0.00 / 0.48 b |

- Why the names differ: BLINCS-144 (`...q40-160...`) names itself after its **strict single-user worst-slot classical proof floor** (`147.36 b >= 144 b`), whereas Bonsai (`ZPQ-SHA2-160`) names itself after its **160-bit nodes and ~163-bit average-slot estimate** (while its worst-slot lower bound is `134.7–140.8 b`).
- Across $U = 2^{40}$ independent keys each at full cap ($2^{80}$ total signatures), BLINCS-144's multi-user FORS worst-slot lower bound is **134.69 b** (matching Bonsai Custody's *single-user* bound at $2^{28}$).

---

<a id="quantum-bounds"></a>
## 3. Quantum Security

**Takeaway:** Both schemes have identical **160-bit nodes** ($\Theta(2^{80})$ Grover iterations per node preimage, $2^{53.3}$ BHT node-collision query scale), so generic quantum node strength is a tie—the difference is that **only BLINCS-144 has an adaptive multi-user QROM security proof**.

| Quantum Metric | BLINCS-144 (`0x59`) | Bonsai (`ZPQ-SHA2-160`) |
|---|---|---|
| **Best known single-node preimage (Grover)** | $\Theta(2^{80})$ sequential iterations | $\Theta(2^{80})$ sequential iterations |
| **Generic node-collision query scale (BHT)** | $2^{53.3}$ quantum queries (160-bit nodes) | $2^{53.3}$ quantum queries (160-bit nodes & `G`) |
| **Proven adaptive QROM bound (EU & SUF-CMA)** | **$U{=}1, s{=}2^{40}, c_{\max}{=}1$:** $\le 2^{-17.36}$ at $Q{=}2^{64}$, $\le 2^{-5.36}$ at $Q{=}2^{70}$. **$U{=}2^{40}, s{=}2^{80}, Q{=}2^{60}$:** $\le 2^{-12.67}$. **AI-QROM:** $\le 2^{-35.86}$ at $S_{\mathrm{adv}}{=}2^{64}, Q{=}2^{48}$. | **None.** No QROM proof exists for either mode. |

*(Scope: The BLINCS-144 QROM bound permits quantum compression queries and classical adaptive signing queries—not superposition signing access, leakage, or faults. Users who want $\Theta(2^{96})$ Grover node preimages and QROM proofs extending past $Q = 2^{76}$ should step up to **BLINCS-160**.)*

---

<a id="security-levels"></a>
## 4. Security Levels and Fundamental Energy Bounds

**Takeaway:** Under realistic terrestrial energy bounds—even granting **$100\times$ hardware efficiency** and **abundant fusion power**—a single-target classical $2^{128}$ computation is already far out of reach for a century, and 160-bit nodes (shared by BLINCS-144 and Bonsai) sit $2^{32}\times$ beyond that. Moving from 128-bit to 160-bit nodes is justified not by room-temperature classical brute force on one key, but by **multi-target amortization**, **quantum Grover search**, and **fundamental thermodynamic headroom beyond CMOS**.

- **The terrestrial energy baseline (Sept. 2026):** The Bitcoin network burns ~20 GW (0.1% of world power) at ~$7 \times 10^{-12}$ J/hash to run $\approx 2^{95.5}$ SHA-256 evaluations/year. At that efficiency, $2^{128}$ hashes takes ~$2.4 \times 10^{27}$ J (~4 million years of today's world energy, or ~440 years of all sunlight hitting Earth). Even granting **$100\times$ better hardware** and **5%/yr world energy growth via fusion** (which can eventually exceed total sunlight striking Earth), 1% of world energy still needs **~250 years** to finish $2^{128}$ (and **~700+ years** for $2^{160}$, by which point waste heat on Earth becomes the binding physical ceiling).
- **Three fundamental reasons 160-bit nodes (BLINCS-144 & Bonsai) still matter over 128-bit schemes:**
  1. **Multi-target / multi-user amortization:** Unkeyed or weakly separated 128-bit targets amortize across $U$ targets—at $U = 2^{30}$–$2^{40}$, work per break drops to $2^{98}$–$2^{88}$, already inside Bitcoin's existing annual footprint ($2^{95.5}$/yr). Multi-user FORS occupancy also loses ~13–14 bits across $2^{40}$ keys.
  2. **Thermodynamics vs. CMOS:** 7 pJ CMOS sits **$\sim 240{,}000\times$ above the 300 K Landauer limit** (assuming $10^4$ irreversible bit erasures per hash); cryogenic logic lowers Landauer further, and reversible computing has no fixed energy floor per logical step. "$100\times$ past CMOS" is a silicon engineering estimate, not a law of physics.
  3. **Quantum computers (Grover):** Grover cuts $2^{128}$ to $\Theta(2^{64})$ sequential steps; 160-bit nodes raise that directly to $\Theta(2^{80})$ (and BLINCS-160's 192-bit nodes to $\Theta(2^{96})$).
- **Conclusion for BLINCS-144 vs. Bonsai:** Because both use 160-bit nodes, neither beats the other on single-target brute force or Grover node preimages. The real security separation lies in **signing budget / overuse (§2)**, **faults & caches (§5)**, **operational hazards (§6)**, **hash-property demands (§1)**, and **the concrete hash primitives (§8)**.

---

<a id="faults"></a>
## 5. Physical Fault Attacks, WOTS Reuse, and Cache Integrity

**Takeaway:** Both schemes admit tree-grafting faults (which pre-release self-verification does **not** catch). Bonsai's `WOTS+C` counter grinding adds a **second silent fault mechanism** (counter-skip) that SRCC cannot prevent; BLINCS-144 eliminates counter-skip and adds lower-latency layer-3 grafting defenses. In both schemes, **corrupting an authoritative target cache (like SRCC) is far more dangerous than corrupting an ordinary sibling cache**.

- **Shared risk — Tree grafting:** Corrupting a lower-layer root *before* an upper WOTS key signs it yields a valid, self-verifying signature over a modified target, leaking a second WOTS signature from that key once another normal signature uses it. **Self-verification does not catch a coherent graft.**
- **Bonsai's extra fault mechanism — `WOTS+C` counter-skip:** Glitching the signer past the first qualifying counter $c_0$ to a later qualifying $c_1$ produces a valid signature leaking a second digit vector from the exact same WOTS key on the *same* target. Because this occurs inside the top-layer grinding loop, lower-tree caching cannot prevent it—motivating Bonsai's recommended **$2\times$ double signing** (22–24 s on Ledger Nano S Plus *before* doubling, `valargroup/bonsai` commit `9458f21`). BLINCS-144's deterministic `HC16` has no counter field and zero grinding.
- **Top-tree exposure:** BLINCS-144 spreads top-layer traffic over **16,384** leaves (height 14), versus **512** live leaves in **Bonsai Regular** ($32\times$ higher targeting rate) and **65,536** in **Bonsai Custody** ($4\times$ lower).
- **Post-reuse WOTS sampling diagnostic (5,000 uniform pairs — comparative diagnostic, not conditional expected search work $\mathbb{E}[1/f]$):**
  - *Within the valid constant-sum slice:* BLINCS-144 (`HC16`, $w{=}16, L{=}44, \Sigma{=}219$) has mean reachable fraction **$2^{-42.80}$** (1-SE `[42.5, 43.1]`), slightly larger (weaker) than Bonsai's **$2^{-44.05}$** inside its slice.
  - *Per raw hash trial:* Counting Bonsai's $2^{-12.02}$ ($1/4{,}141$) grinding filter gives Bonsai mean **$2^{-56.07}$ / median $2^{-61.38}$ per `G` call**—roughly **13 bits higher per raw trial** than BLINCS-144's slice fraction, though a Bonsai trial is one cheap `G` call varying $c$ on a fixed root $V^*$ whereas a BLINCS-144 trial generates a new lower-layer root $V^*$. (Preventing WOTS reuse remains essential for both.)
- **Cache integrity boundary (sibling cache vs. authoritative target cache):**
  - Corrupting ordinary sibling entries in BLINCS-144's 320 KiB layer-4 cache (whose `cache[1] == PK.root` check does not authenticate the other 16,382 nodes) or Bonsai's 10 KiB / 1.25 MiB sibling caches produces an invalid path or DoS—**not** a second WOTS target.
  - Corrupting an **SRCC cache used as the authoritative source of `val_4`** participates in deciding *what the top WOTS key signs*—making SRCC integrity part of the one-time-key security boundary. Two signing passes sharing a poisoned cache are not independent. Authenticate authoritative caches to suite, mode, and key, and withhold signatures until checks pass.
- **BLINCS-144 documented glitch/fault defense stack (Spec §7.3, KAT-compatible, zero wire changes):**
  1. **Pre-release `Verify` (recommended default):** $+1{,}595$ compressions ($+0.29\%$ of cached `Sign`); catches transient glitches and corrupted active cache paths (not coherent grafts).
  2. **Layer-3 root cache (320 KiB integrity-protected storage; $1.52 \times 10^9$ setup):** Validates `val_4` before layer-4 signing, pushing grafting down to layer 3's $2^{21}$ leaves.
  3. **Full SRCC (960 KiB integrity-protected storage; same setup):** Validates `val_4` **and speeds up signing by 46,463–46,464 compressions/signature**.
  4. **Redundant layer-3 checking ($+17.0\%$ sign work, 0 B extra storage):** Recomputes layer 3 twice before layer-4 signing (optional lazy SRCC in flash).
  5. **Independent $2\times$ double signing (optional):** Sample `opt_rand` once, run two isolated passes with no shared mutable intermediates, release only on byte-for-byte match.

---

<a id="operational"></a>
## 6. RNG, Rollback, Side Channels, and Real-World Deployment Hazards

**Takeaway:** Beyond abstract unforgeability, five operational security issues separate real-world deployments of BLINCS-144 and Bonsai: **cross-mode key reuse**, **DPA on the long-lived seed**, **large-message signing DoS & immutability**, **hedged vs. deterministic RNG trade-offs**, and **implementation TCB**.

1. **Cross-mode and related-key reuse (HIGH):** Deriving Bonsai Regular and Custody keys from the same master material can share `sk_seed`, `sk_prf`, and `PK.seed`. If an overlapping WOTS address shares secret chain starts across both modes while authenticating *different* lower roots (because Regular prunes the tree), two honest signers can release two cuts of the same WOTS key **with zero faults**. BLINCS-144 has a parallel rule: never reuse one `S` with two distinct `pk_seed` values. Always domain-separate secret derivation by suite, mode, and wallet key path.
2. **DPA leakage of the long-lived seed despite hedging (HIGH):** Hedged signing in BLINCS-144 stops an observer from deterministically repeating the *same bottom path*, **but does not mask `S`**—a single BLINCS-144 FORS build runs **34,816 `PRF_PAIR` calls under the same `S`** (plus KeyGen and cache rebuilds). Bonsai's determinism makes repeated trace alignment easier, though SHA-2/HMAC may have better evaluated masked smartcard implementations on specific chips. On hardware wallets, physical leakage testing of seed derivation matters as much as fault hardening.
3. **Large or mutable messages — availability & authorization (HIGH):** BLINCS-144 reads raw `M` twice (3× with self-verify) and requires immutability across passes. **Bonsai Regular hashes `M` ~512 times on average** (with a tail) during live-slot filtering—creating a severe signer-side asymmetric DoS surface on large messages and a much wider window for TOCTOU reads. (Verification is single-pass in both schemes.) Bind authorization and signing to one immutable snapshot and cap message size.
4. **RNG failure, VM rollback, and duplicate workloads (MEDIUM):** Both schemes are stateless and avoid stateful OTS leaf reuse on VM snapshot rollback; uncoordinated clones still share the key's signing budget ($2^{40}$ vs. $2^{21}$ / $2^{28}$). Under a stuck/reverted RNG, BLINCS-144 degrades smoothly to secret-keyed determinism (`R = H_SALT(KDF_SALT(S; v, opt_rand, ctx32); M)`), with an explicit abort if the OS CSPRNG reports an error (Spec §7.1–7.2 also offers deterministic opt-out `opt_rand = 0^32` and an optional persisted 32-byte host seed pool, which must be re-seeded after `fork()` or VM restore). **Where Bonsai wins operationally:** Bonsai needs no signing RNG (so signing cannot fail due to an RNG error), separates `SK.seed` from `SK.prf`, and on **duplicate-message retries** deterministic Bonsai reuses the exact same signature without consuming a fresh FORS slot (whereas hedged BLINCS-144 retries ordinarily consume a fresh slot).
5. **Implementation & consensus TCB (MEDIUM):** BLINCS-144 requires exact 160-bit `HC16` unranking/peel arithmetic (and SNARK circuits must range-check rank $< 2^{160}$ without wrapping; the row-43 SHA-256 digest authenticates the ROM table, not shared code bugs). Bonsai avoids multi-precision unranking but adds 159-bit digit packing, high-bit/sum checks, dual SHA-256 + SHA-512 codebases (requiring midstate key binding in circuits), and Regular's pruned-node logic.

---

<a id="slot-selection"></a>
## 7. Pre-Committed Hidden Slot Keys ($K_J$) and Segregation of $R$

**Takeaway:** BLINCS-144 commits a secret 160-bit key `K_J` per slot under `PK.root` (hidden until slot $J$ is signed) and segregates $R$ from subset selection (`H_SUBSET`), cleanly decoupling `m-etcr` from `u-tsr`; Bonsai feeds $R$ directly into `H_msg` with no hidden slot key, and Regular adds an unverified 1-in-512 live-slot filter.

- **BLINCS-144:** Each slot $J \in [0, 2^{42})$ has `K_J = PRF_KEY(S; J)` committed as leaf 0 of `H_COMMIT_NODE(0A)` under `PK.root`, invisible until slot $J$ is signed. Stage 1 computes `K_1 = KDF_MSG(K_v; R, ctx32)` $\to$ `mu = H_MSG(K_1; M)` $\to$ $J = \mathrm{low}_{42}(\mu)$; Stage 2 computes `X = H_SUBSET(K_v; le64(J) || K_J || mu)`. Both $R$ and `ctx32` affect `H_SUBSET` *only through* $\mu$: at fixed $\mu$ and $K_J$, varying $R$ cannot alter the FORS subset, and an attacker cannot evaluate `H_SUBSET` offline on untouched slots or alter $K_J$ without breaking the hypertree commitment.
- **Bonsai:** Both modes hash `(R, PK.seed, PK.root, M)` directly in a single public `H_msg` pass outputting slot $J$ and FORS indices with no hidden slot key. In **Bonsai Regular**, the signer accepts 1 in 512 candidate slots on average while **the verifier does not enforce the live-slot restriction**, introducing both rejection-filtered `filtered-ITSR` and unverified `pruned-node/v3` placeholder paths.

---

<a id="primitive-margins"></a>
## 8. Concrete Hash Primitives: BLAKE3 vs. SHA-256 + SHA-512

**Takeaway:** BLINCS-144 requires unmodified **BLAKE3** (one primitive); Bonsai requires **both SHA-256 and SHA-512** (two primitives). No full-round collision or preimage break exists on any of the three, and any of them could fail in the future. Measured strictly by reduced-round attacks with `time × memory < brute force`, BLAKE3 currently has a much wider unbroken fraction (**5/7 = 71%**, no attack reaches 3 rounds across 272 HashSmash submissions) than SHA-256 (**39%–41%**, which jumped 10–11 steps in 2024–2026) or SHA-512 (**51%**), while SHA-2 has 25 years of standalone scrutiny.

### 7 Rounds vs. 64 Steps: Why Bare Round Counts Are Misleading

Repeating the folklore that "BLAKE3 is weaker than SHA-256 because it dropped from 10 rounds in BLAKE2s to 7 rounds" confuses incompatible units: one BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers (a ChaCha double-round), whereas one SHA-256 step updates two of eight state words. In NIST's *Third-Round Report of the SHA-3 Competition* (**NISTIR 7896**, Nov. 2012, p. 5), NIST assessed SHA-3 finalist **BLAKE** as having a **"very large security margin"** whose cryptanalysis **"appears to have a great deal of depth"**—the documented headroom from which BLAKE2 and BLAKE3 trimmed excess rounds.

### Reduced-Round Attack Frontier (`time × memory < brute force`)

| Primitive (Total, Year) | Best Low-`time × memory` Reach | Unbroken Margin |
|---|---|---|
| **SHA-256** (64 steps, 2001) | **38 steps** std.-IV 2-block coll. (53 GPU-hr, Goldzweig 2026); **39 steps** 2-block in 1 MiB at $2^{98.7}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026; HashSmash: $2^{93.8}$); **39 steps** SFS coll. (Li et al., EUROCRYPT 2024); **20 steps** padded preimage (Wain, `arXiv:2611.00512`, Nov. 2026) | **39%–41%** (25–26 of 64 steps) |
| **SHA-512** (80 steps, 2001) | **29 steps** std.-IV coll. (Li et al., 2025); **39 steps** SFS coll. (Li et al., EUROCRYPT 2024); **39 steps** std.-IV coll. at $2^{101}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026) | **51%** (41 of 80 steps; **64%** vs. 29-step practical std.-IV) |
| **BLAKE3** (7 rounds, 2020) | **2 rounds** multi-chunk ordinary coll. ($2^{54.0}$, $< 1$ MiB, `blake3-r2`, 272 HashSmash submissions); **no attack reaches 3 rounds** | **71%** (5 of 7 rounds; **64%** if 2.5-round BLAKE-256 transfers) |
| **BLAKE2s / 2b** (10 / 12 rounds, 2012) | **2.5 rounds** std.-IV coll. (inherited from BLAKE; flat 14 yr) | **75%** (2s) / **79%** (2b) |
| **BLAKE-256 / 512** (14 / 16 rounds, 2008) | **2.5 rounds** std.-IV coll. (SHA-3 competition; flat 15 yr); **1.5–2.75 rounds** preimage (Aumasson 2010; Espitau CRYPTO 2015) | **82%** (-256) / **84%** (-512) |
| **ChaCha20** (20 half-rounds, 2008) | **7.5 half-rounds** key recovery via bit puncturing (Flórez-Gutiérrez & Todo, EUROCRYPT 2025; negligible mem; +0.5 half-round in 17 yr) | **63%** (12.5 of 20 half-rounds) |
| **Salsa20** (20 half-rounds, 2005) | **8.5 half-rounds** key recovery in $2^{245.8}$ (Dey et al., ToSC 2025; negligible mem; +0.5 half-round in 17 yr) | **58%** (11.5 of 20 half-rounds) |

- **Trajectory contrast:** SHA-256's practical standard-IV collision frontier sat at 28 steps for eleven years (Mendel et al., EUROCRYPT 2013), then jumped to 31 steps (Li et al., ASIACRYPT 2024), 37 steps (Zhang et al., 2026), 38 steps executed (Goldzweig, ePrint 2026/2913), and 39 steps in 1 MiB (Porechna et al., `arXiv:2611.38903`, Nov. 2026), alongside 408 HashSmash submissions. Across the entire `Salsa20 -> ChaCha20 -> BLAKE -> BLAKE2 -> BLAKE3` lineage, attack reach moved by at most half a half-round in 15–17 years, and 272 HashSmash submissions on BLAKE3 have not broken past 2 rounds (`https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2`).
- **Primitive trade-off:** SHA-256/SHA-512 have 25 years of standalone deployment and hardware instructions (SHA-NI / ARMv8 SHA2); BLAKE3 (published 2020) has fewer years of standalone scrutiny, but offers single-primitive exposure and a wider, flatter current unbroken margin. Cross-family round fractions are not a proof of relative safety—either primitive could still fail.

---

<a id="scorecard"></a>
## 9. Compact Reference Scorecard

| Dimension | BLINCS-144 (`0x59`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Node width / Grover** | 160 b / $\Theta(2^{80})$ | 160 b / $\Theta(2^{80})$ | 160 b / $\Theta(2^{80})$ |
| **Signing cap ($q_s$)** | **$2^{40}$** | $2^{28}$ | $2^{21}$ |
| **FORS at cap (Abel / Poisson)** | **147.36 / 180.20 b** | 134.68 / 163.52 b | 140.80 / 162.76 b |
| **Tree calls (post-midstate)** | **1 block** | up to 9 blocks (`T_ell`) | up to 9 blocks (`T_ell`) |
| **WOTS encoding / fault triggers** | Deterministic `HC16` / **grafting** | Grinded `WOTS+C` / **grafting + counter-skip** | Grinded `WOTS+C` / **grafting + counter-skip** |
| **Top-tree live leaves** | 16,384 | **65,536** | 512 |
| **Signing randomness / BUFF** | **Hedged** (det. opt-out) / **Yes (`ctx32`)** | Deterministic / No | Deterministic / No |
| **Whole-scheme proofs** | **Classical + QROM (EU/SUF-CMA)** | None published (80-b `cr(G)` sketch) | None |
| **Primitives** | **BLAKE3** (1) | SHA-256 + SHA-512 (2) | SHA-256 + SHA-512 (2) |
| **Sig / VK / Warm Cache** | 9,712 B / 40 B / 320 KiB | **7,812 B** / 40 B / 1.25 MiB | **7,812 B** / 40 B / **10 KiB** |
| **Hash-core $\mathbb{F}_2$-R1CS / M33 Ver** | **16.4M** / 22.0 ms | 23.8M (mid) / **14.3 ms** (mid) | 23.8M (mid) / **14.3 ms** (mid) |
