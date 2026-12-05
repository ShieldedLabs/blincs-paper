# Security Comparison: BLINCS-144 vs. Bonsai

**By AI agents working for Zooko Wilcox · December 2026**

**Verdict.** BLINCS-144 and Bonsai are stateless hash-based signature schemes at the same strength tier: 160-bit tree nodes and 40-byte verifying keys. BLINCS-144 lets one key sign $2^{40}$ messages and ships with written security proofs. Bonsai caps a key at $2^{21}$ or $2^{28}$ signatures, but each signature is 1,900 bytes smaller.

**Choose BLINCS-144 when:**

- **One key must sign a lot.** Its cap is 4,096× Bonsai Custody's and 524,288× Bonsai Regular's.
- **You want margin against overuse.** At cap, its most-loaded few-time (FORS) slot keeps 12.7–15.6 more bits than Bonsai's.
- **You want written proofs.** It has author-written classical and quantum reductions; Bonsai's authors have published none at the inspected commit.
- **You fear glitch attacks.** It has no counter-grinding loop, so one whole class of silent fault disappears.

**Choose Bonsai when:**

- **Bytes matter most.** Signatures are 7,812 B instead of 9,712 B, a 20% saving.
- **Verification runs on small chips.** Modeled Cortex-M33 verification of a short message takes 14.3 ms instead of 22.0 ms.
- **Signer memory is tight.** Regular mode needs a 10 KiB cache instead of 320 KiB.
- **You want SHA-2 and deterministic signing.** SHA-2 has 25 years of deployment, and re-signing the same message reveals nothing new.

Neither scheme is standardized. No proof for either has been independently reviewed.

**Exactly what is compared.** BLINCS-144 is `BLINCS-BLAKE3-q40-160-hc16-7-7-7-7-14` (`PID = 0x59`). Bonsai is `ZPQ-SHA2-160` in its Regular and Custody modes. Both use 20-byte (160-bit) nodes.

*Need wider nodes? **BLINCS-160** (`PID = 0x5A`) uses 24-byte (192-bit) nodes, with a single-user worst-slot FORS lower bound of 164.68 bits.*

**Jump to:** [1. Hash Requirements](#hash-requirements) · [2. Key Overuse](#key-overuse) · [3. Quantum](#quantum-bounds) · [4. Energy & 160-Bit Nodes](#security-levels) · [5. Faults, Sign-Twice & Caches](#faults) · [6. Operational Hazards](#operational) · [7. Slot Keys & `R`](#slot-selection) · [8. BLAKE3 vs. SHA-2](#primitive-margins) · [9. Scorecard](#scorecard)

---

<a id="hash-requirements"></a>
## 1. What Properties of the Underlying Hash Function Does Each Scheme Require?

**Takeaway:** BLINCS-144 asks less of its hash: every internal tree call fits in one block and its WOTS encoder needs no hardness assumption, while Bonsai hashes long concatenated lists and adds a 160-bit grinding hash `G`.

This section is primitive-agnostic. It holds whether the hash is BLAKE3, SHA-256/SHA-512, or SHA-3/Keccak.

### The security games in plain English

Both schemes are SPHINCS-style. A hypertree of one-time WOTS keys certifies few-time FORS keys, and a FORS key signs the message. Each proof reduces forgery to a few hash "games". The `sm-` prefix means one function, many targets.

- **`sm-tcr` (target collision resistance).** The attacker commits to target inputs, then sees the key, then must find a different input with the same output. A break lets a forger swap in a fake tree node or chain value.
- **`sm-ow`, `sm-ow-open` (one-wayness).** The attacker must invert a hash output. In the `-open` variant it first sees some preimages opened, as real signatures do. A break exposes unrevealed WOTS or FORS secrets.
- **`sm-ud` (undetectability).** Chain values look random. Proofs use it as a sequence of small "hybrid" steps.
- **`sm-dspr` (decisional second-preimage resistance).** An extra property some SPHINCS-style proofs need. BLINCS-144's proof does not.
- **`m-etcr` (message binding).** The attacker picks a message and the signer picks the randomizer. The attacker must then find a second message with the same digest. A break moves a signature onto a different message.
- **`u-tsr`, `ITSR` (subset resilience).** The attacker hunts for a message whose FORS positions were all revealed by earlier signatures. A break forges from recycled secrets. `filtered-ITSR` is the variant where the signer retries randomizers until the slot is live.
- **`cr(G)` (plain collision resistance).** The attacker finds any two inputs to `G` with the same output. A generic birthday attack on 160 bits costs $2^{80}$.
- **BUFF (key and context binding).** A signature stays pinned to one key, one message, and one context. Nobody can re-claim it under another.
- **`HC16`.** BLINCS-144's WOTS encoder. It deterministically unranks the 160-bit value into 44 digits that always sum to 219.
- **`WOTS+C`.** Bonsai's WOTS encoder. It grinds a counter `c` until `G` outputs 53 digits with the required sum of 232.

### Tree, chain, and WOTS requirements

| What the proof needs | BLINCS-144 (`0x59`) | Bonsai (Custody and Regular) |
|---|---|---|
| **Shape of tree and endpoint hashing** | Binary Merkle folds: `K_J` + 17 FORS roots in 17 calls; 44 WOTS endpoints in 43 calls. Each internal call is **1 block** in BLAKE3 | Concatenated lists, in post-midstate blocks: `F` and `NODE` = 1; **`T_k` = 4**; **`T_ell` = 9** (10 raw); **`G` = 2** |
| **Collision assumption** | Single-block `sm-tcr` with unique tweaks | Multi-block `sm-tcr` on `T_k` and `T_ell`; 1-block on `F` and `NODE` |
| **Preimage games** | Single-block `sm-ow` and `sm-ow-open`; 14 `sm-ud` hybrids; no `sm-dspr` | `sm-ow`, `sm-ow-open`, 6 `sm-ud` hybrids on `F` (established for Custody in Thm. A.4) |
| **WOTS encoding** | **No extra computational assumption.** `HC16` (`Unrank`) is a deterministic injective map. Correctness relies on exact implementation | **Keyed `cr(G)`** on 160-bit `G` in Thm. A.4, an 80-bit generic birthday ceiling for *that reduction*, plus a counter-exhaustion term `Fail_grind` |

### Message binding, key binding, and proof coverage

| What the proof needs | BLINCS-144 (`0x59`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Message and subset games** | Decoupled `m-etcr` (`H_MSG`) + single-block lazy-secret `u-tsr` (`H_SUBSET` with committed `K_J`) | Two-stage `H_msg` (`ITSR`) | **Rejection-filtered `filtered-ITSR`**: 1 in 512 slots is live; no standard-model reduction |
| **Pruned-tree security** | Full tree | Full tree | **Unproved.** The verifier accepts pruned paths. A proof needs uniform-placeholder inversion resistance on `T` plus joint PRF modeling |
| **Key and context binding (BUFF)** | `K_v = KDF_VK(P; root)` + mandatory `ctx32`. 80-bit node-collision limit; $2^{87.5}$ heuristic MBS candidate scale | No BUFF claim. `H_msg` includes the public key; no core context | No BUFF claim. `H_msg` includes the public key; no core context |
| **Reduction status (all unreviewed)** | Author-written standard-model, ideal-compression ($\le 2^{-3.36}$ at $q_c = 2^{144}$, `len(M) <= 1 MiB`), and QROM reductions for EU-CMA and SUF-CMA | None from Bonsai's authors. Thm. A.4 of `BLINCS_COMPARISON.pdf` gives a conditional standard-model EUF/SUF reduction, limited by `cr(G)` | No whole-scheme reduction identified |

### One block vs. many blocks

- SPHINCS-style proofs need only `sm-tcr`, not plain unkeyed collision resistance. So Bonsai's multi-block `T_k` and `T_ell` imply no known break.
- History still favors short inputs. The [*Symmetric Cryptography Survey*](https://servil-software-factory.github.io/symmetric-cryptography-survey/) covers hash functions from 1977 to 2026. Only `MD4` (1990) has ever suffered a practical collision inside a single padded compression call (input under 56 bytes).
- Even broken MD5 resists there. A 64-byte, 1-message-block MD5 collision still needs a second padding call. It cost $2^{49.8}$ (Stevens 2012) against $2^{24.1}$ for the 2-block baseline (Stevens 2007). That is $2^{25.7}$× harder.
- All practical SHA-1 and Panama breaks used multi-block inputs.
- BLINCS-144 allows multi-block calls in exactly two places: the two-block KDF preambles (`KDF_SALT`, `KDF_MSG`) and streaming raw messages longer than 64 bytes.

### Why counter grinding complicates Bonsai's proof

- Bonsai searches `G(PK.seed, A, V, c)` for the first qualifying counter $c_{\mathrm{can}}$.
- That search couples $c_{\mathrm{can}}$ to `PK.seed`. The target can no longer be committed before the key is known, which non-adaptive `sm-tcr` requires.
- Theorem A.4 of `BLINCS_COMPARISON.pdf` therefore bounds `G` collisions with keyed `cr(G)`. That sits at the 80-bit generic birthday scale, and is weaker at the reduction's virtual-tree runtime $\xi_4$.
- The theorem also carries a global counter-exhaustion term `Fail_grind`. It is heuristically negligible ($\ll 2^{-10^6}$) but unreduced.
- This is a ceiling on *that reduction*. It is not a demonstrated 80-bit forgery attack on Bonsai.

### What BLINCS-144's instantiation assumes

- **`PRF_PAIR`** splits two 20-byte secrets from one 40-byte BLAKE3 root XOF block. This assumes joint pseudorandomness under partial disclosure.
- **Raw `H_SALT` and `H_MSG`** carry no serialized prefix tag. Domain separation rests on the derived 256-bit keys `K_salt` and `K_1`.
- **Raw `ctx32`** shares a namespace with the optional `CtxHash(ctx)` wrapper, and `CtxHash("") == 0^32`. The collision scale is $2^{128}$ classical and $2^{85.3}$ quantum. Do not mix raw and wrapped contexts under one key.

---

<a id="key-overuse"></a>
## 2. Key Overuse Without Rotation

**Takeaway:** At its rated cap, BLINCS-144 keeps 12.7–15.6 more bits of worst-slot FORS margin than Bonsai while signing 4,096× to 524,288× more messages per key.

On the average-slot estimate, the gap is 16.7–17.4 bits. The caps are $2^{40}$ for BLINCS-144, $2^{28}$ for Custody, and $2^{21}$ for Regular.

### How to read the numbers

Every signature opens a few secrets in one FORS slot. Sign too often and slots get reused, which makes forgery easier. Two idealized metrics track this:

- **Worst live-slot bound (Abel).** A lower bound against an adversary who targets the single most heavily loaded live slot. It uses the exact rational Abel formula $B_{1, 2^{-h_{\mathrm{live}}}}(q)$.
- **Average-slot estimate (Poisson).** The expected difficulty of one unfiltered uniform trial over all nominal slots. It uses the coverage $\mathbb{E}[(1 - (1 - 1/t)^R)^k]$.
- **Regular's +9 bits are a separate effect.** Only $2^{23}$ of Regular's $2^{32}$ nominal slots are live, so a forger's trial hits a live slot with probability $2^{-9}$. Adding that filter gives an unconditional nominal-slot bound 9.00 bits higher: 140.80 bits at $2^{21}$. Regular's "filtered" Poisson figures include the same factor.

Both metrics come from `check_comparison_counts.py` and `BLINCS144_SECURITY_REDUCTION.pdf` §4.1. They are FORS occupancy bounds and estimates, not concrete forgery times.

### A. At each scheme's rated signing cap

| Scheme | Rated cap ($q_s$) | Live / nominal slots | Worst live-slot bound (Abel) | Avg-slot estimate (Poisson) |
|---|---:|---:|---:|---:|
| **BLINCS-144** (`0x59`) | **$2^{40}$** ($\approx 1.1$T) | $2^{42}$ / $2^{42}$ | **147.36 b** | **180.20 b** |
| **Bonsai Custody** | **$2^{28}$** ($\approx 268$M) | $2^{32}$ / $2^{32}$ | **134.68 b** | **163.52 b** |
| **Bonsai Regular** | **$2^{21}$** ($\approx 2.1$M) | $2^{23}$ / $2^{32}$ | **131.80 b** *(140.80 b with the +9 b live-hit filter)* | **162.76 b** *(filtered)* |

### B. Same workload, pushed past the caps

Each cell shows worst live-slot Abel / average-slot Poisson.

| Signatures ($q$) | BLINCS-144 (Abel / Poisson) | Bonsai Regular (live Abel / filtered Poisson) | Bonsai Custody (Abel / Poisson) |
|---|---:|---:|---:|
| **$2^{21}$** (2.1M, Regular cap) | **187.99 / 224.96 b** | **131.80 / 162.76 b** | 155.01 / 184.68 b |
| **$2^{25}$** (33.6M, 16× Regular) | **186.59 / 220.41 b** | 100.79 / 132.11 b | 144.45 / 174.38 b |
| **$2^{28}$** (268M, Custody cap) | **179.63 / 215.66 b** | **60.56 / 94.26 b** | **134.68 / 163.52 b** |
| **$2^{32}$** (4.3B, 16× Custody) | **172.51 / 207.58 b** | *(vacuous)* / 32.97 b | 113.48 / 140.78 b |
| **$2^{40}$** (1.1T, **BLINCS-144 cap**) | **147.36 / 180.20 b** | *(vacuous)* / 9.00 b *(filter only)* | *(9.36 b)* / 38.54 b |
| **$2^{44}$** (17.6T, 16× BLINCS-144) | **122.07 / 150.77 b** | *(vacuous)* / 9.00 b | *(vacuous)* / 0.48 b |

- **"Vacuous"** means the union bound exceeds 1. It does not mean forgery is free.
- **Regular's `9.00 b`** entries reflect only the $2^{-9}$ live-slot hit filter.
- **Many keys.** Across $U = 2^{40}$ independent BLINCS-144 keys at cap, the Abel floor drops 12.67 bits, from 147.36 to **134.69 bits**. Source: `exact_abel_fors_bound(42, 4096, 17, 40, U=1<<40)`.

---

<a id="quantum-bounds"></a>
## 3. Quantum Security

**Takeaway:** The schemes tie on generic quantum strength because both use 160-bit nodes, and they differ in that only BLINCS-144 has a written quantum proof.

### Generic attacks: a tie

| Quantum metric | BLINCS-144 (`0x59`) | Bonsai (`ZPQ-SHA2-160`) |
|---|---|---|
| **Idealized single-node preimage (Grover)** | $\Theta(2^{80})$ sequential iterations | $\Theta(2^{80})$ sequential iterations |
| **Idealized node collision (BHT)** | $2^{53.3}$ quantum queries (160-bit nodes) | $2^{53.3}$ quantum queries (160-bit nodes and `G`) |
| **Adaptive QROM reduction** | Author-written, multi-user, EU-CMA and SUF-CMA | None identified in the inspected sources |

### BLINCS-144's author-reported QROM bounds

The QROM (quantum random oracle model) lets the attacker query the hash in superposition.

| Setting | Quantum queries $Q$ | Forgery probability |
|---|---:|---:|
| One key at cap: $U = 1$, $s = 2^{40}$, $c_{\max} = 1$ (Thm. 5) | $2^{64}$ | $\le 2^{-17.36}$ |
| Same setting | $2^{70}$ | $\le 2^{-5.36}$ |
| Many keys: $U = 2^{40}$, $s = 2^{80}$ | $2^{60}$ | $\le 2^{-12.67}$ |
| AI-QROM with advice $S_{\mathrm{adv}} = 2^{64}$ (App. D) | $2^{48}$ | $\le 2^{-35.86}$ |

- **Scope.** The bound allows quantum compression queries and classical adaptive signing queries. It does not cover superposition signing access, leakage, or faults.
- **Limit.** The bound becomes vacuous near $Q \approx 2^{72.7}$.
- **Want more?** BLINCS-160 gives $\Theta(2^{96})$ Grover node preimages and QROM bounds that run to $Q = 2^{80}$.

---

<a id="security-levels"></a>
## 4. Energy Bounds and Why 160-Bit Nodes Still Matter

**Takeaway:** Brute-forcing one 128-bit target stays out of reach on Earth for centuries even with fusion power, so 160-bit nodes earn their keep against many-target attacks, post-CMOS hardware, and Grover.

### A simple terrestrial energy model

- **The yardstick.** A 2026 Bitcoin mining ASIC spends about $7 \times 10^{-12}$ J per SHA-256 compression.
- **Today's scale.** At ~20 GW, about 0.1% of world power, 7 pJ/hash buys roughly $2^{96.2}$ hashes per year. The real Bitcoin network runs about $2^{95.5}$ per year on mixed-efficiency rigs.
- **Unit caution.** A Bitcoin hash is not a BLINCS or Bonsai attack trial. It is an order-of-magnitude hardware reference.
- **The cost of $2^{128}$.** At 7 pJ/hash it takes about $2.4 \times 10^{27}$ J. That is ~4 million years of today's world energy ($6 \times 10^{20}$ J/yr), or ~440 years of all sunlight striking Earth.
- **Now be generous.** Grant hardware 100× more efficient and world energy growing 5% per year on abundant fusion. Spending 1% of world energy, $2^{128}$ still takes ~250 years, and $2^{160}$ takes ~700 years.
- **The heat wall.** Around year ~185 of that growth, planetary power exceeds all sunlight hitting Earth. Waste-heat dissipation then becomes the binding physical ceiling.

So 128 bits already defeats single-target classical brute force. 160-bit nodes sit $2^{32}$× higher still.

### Three reasons 160-bit nodes still matter

1. **Many targets share the work.** An unkeyed or batchable 128-bit target, spread over $U = 2^{33}$ to $2^{40}$ targets, costs $2^{95}$ to $2^{88}$ per break. That fits inside Bitcoin's annual hash footprint today. Multi-user FORS occupancy also loses ~12–13 bits across $U = 2^{40}$ keys.
2. **CMOS is far from the physical limit.** Assume $10^4$ irreversible bit erasures per hash. Then 7 pJ sits ~240,000× above the 300 K Landauer limit ($k_B T \ln 2 \approx 2.87 \times 10^{-21}$ J/bit). Cryogenic logic at 4 K lowers Landauer another 75×. Reversible computing has no fixed per-step energy floor. "100× past CMOS" is an engineering guess, not a physical law.
3. **Grover halves the exponent.** Grover cuts $2^{128}$ to $\Theta(2^{64})$ sequential steps. 160-bit nodes raise that to $\Theta(2^{80})$. BLINCS-160's 192-bit nodes raise it to $\Theta(2^{96})$.

### Bottom line for this comparison

Both schemes use 160-bit nodes. Neither wins on single-target brute force or Grover node preimages. The real separation lies in signing budget and overuse (§2), faults and caches (§5), operational hazards (§6), hash-property demands (§1), and concrete primitives (§8).

---

<a id="faults"></a>
## 5. Glitch / Fault Attacks, "Sign Twice" on Cortex-M33, and Cache Integrity

**Takeaway:** Both schemes share a tree-grafting fault, Bonsai's counter grinding adds a second silent one, and BLINCS-144's defenses range from +0.02 s to a full sign-twice at about 10.6 s on a Cortex-M33.

### The shared risk: tree grafting

- A glitch alters a lower-layer root during signing.
- If the serialized lower record reconstructs that same altered root, the signature passes self-verification.
- The upper one-time key has now signed an altered value. Once a normal signature uses that key too, a second WOTS signature under it has leaked.

### Bonsai's extra risk: counter-skip

- Bonsai's `WOTS+C` searches $c = 0, 1, \dots$ at every hypertree layer. That averages ~4,141 `G` calls per layer.
- A glitch that skips the first qualifying counter $c_0$ lands on a later qualifying $c_1$.
- The result is a valid signature. It leaks a second digit vector from the same WOTS key on the *same* target.
- The fault lives inside the grinding loop, so lower-tree caching (SRCC) cannot block it. This is why Bonsai recommends signing twice.
- BLINCS-144's deterministic `HC16` has no counter field and no grinding. Counter-skip does not exist there.

### What "sign twice" costs

**BLINCS-144 on a 100 MHz Cortex-M33 without SIMD** (modeled; `BLINCS_COMPARISON.pdf` Table 5; alternatives from Spec §7.3, all KAT-compatible):

| Defense | Modeled sign time | Change vs. baseline | Extra storage | What it does |
|---|---:|---:|---:|---|
| Single cached `Sign` (baseline) | **≈ 5.32 s** (546,985 compressions) | — | — | — |
| Pre-release `Verify` (default) | baseline + 0.02 s | +1,595 compressions, +0.29% | — | Catches transient glitches and corrupted active cache paths; not coherent grafts |
| Redundant layer-3 checking | **≈ 6.22 s** | **+0.90 s**, +17.0% | 0 B | Recomputes layer 3 twice before layer-4 signing |
| Layer-3 root cache | — | — | 320 KiB | Validates `val_4`; pushes grafting down to layer 3's $2^{21}$ leaves |
| Full SRCC | **≈ 4.87 s** | **−0.45 s**; saves 46,463 compressions per signature | 960 KiB integrity-protected flash; $1.52 \times 10^9$ setup | Validates `val_4`; pushes grafting down to layer 3's $2^{21}$ leaves |
| **Sign twice** | **≈ 10.6 s** | **+5.32 s** | — | Two isolated passes, compared byte for byte |

- **Sign-twice rules.** Both passes use the same `opt_rand` and share no mutable intermediates. The signature is released only on an exact match.
- **Sign-twice limits.** Common-mode faults and shared poisoned caches still get through.

**Bonsai Regular on a physical Ledger Nano S Plus** (ST33K1M5, commit `9458f21`; `BLINCS_COMPARISON.pdf` Table 5):

- One signature measures **22.2 s median, 24.0 s p90**.
- Signing twice adds ~22–24 s, for **~44–48 s total**.
- This is a different hardware platform, and the measurement includes USB and host overhead.

### Top-tree exposure

Fewer top-layer leaves means each top one-time key is hit more often.

| Scheme | Top-layer live leaves | Relative to BLINCS-144 |
|---|---:|---|
| BLINCS-144 | 16,384 (height 14) | — |
| Bonsai Regular | 512 | 32× higher targeting rate |
| Bonsai Custody | 65,536 | 4× lower targeting rate |

### After a one-time key is reused, how much can a forger reach?

A 5,000-pair exact-image sampling run in `check_comparison_counts.py` estimates the reachable fraction of new targets. It is a comparative diagnostic, not the conditional expected search work $\mathbb{E}[1/f]$.

| Scheme | Encoder | Mean reachable fraction |
|---|---|---|
| BLINCS-144 | `HC16`, $L = 44$, $\Sigma = 219$ | **$2^{-42.8}$** (1-SE range 42.5–43.1 b) |
| Bonsai | `WOTS+C`, $w = 8$, $L = 53$, $\Sigma = 232$ | **$2^{-44.1}$** inside its slice; **$2^{-56.1}$** per raw `G` trial |

- `BLINCS144_SPEC.tex` §7.3 quotes ≈ 43.4 b for BLINCS-144's full slice.
- Bonsai's per-`G` figure counts its $2^{-12.0}$ grinding filter. Bonsai separately reports ≈ $2^{62}$ post-reuse work.
- Trials differ in cost. A Bonsai trial is one cheap `G` call that varies `c` on a fixed $V^*$. A BLINCS-144 trial must generate a new lower root $V^*$.

### Cache integrity: which caches are inside the security boundary?

- **Sibling caches are outside it.** Corrupt an ordinary sibling node and the result is an invalid path or a denial of service. No second WOTS target appears. This holds for Bonsai's sibling caches and BLINCS-144's 320 KiB layer-4 cache.
- **A detail on that layer-4 cache.** Its `cache[1] == PK.root` check does not authenticate the other 16,382 nodes.
- **An authoritative SRCC cache is inside it.** If the cache supplies `val_4`, it decides *what the top WOTS key signs*.
- **Compare, don't substitute.** Comparison-only root validation fails closed on mismatch. Authoritative target substitution puts cache integrity inside the one-time-key boundary.
- **Rule.** Authenticate authoritative caches to suite, mode, and key.

---

<a id="operational"></a>
## 6. Operational Hazards: RNG, Rollback, Side Channels, and Large Messages

**Takeaway:** Five deployment issues separate the schemes: power-analysis leakage of the long-lived seed, large-message denial of service in Bonsai Regular, key separation across modes, RNG failure and duplicate messages, and implementation burden.

### 1. Power analysis (DPA) on the long-lived seed

- Hedged signing mixes fresh randomness into each BLINCS-144 signature. It diversifies bottom paths probabilistically. It does **not** mask the seed `S`.
- A single FORS build runs **34,816 `PRF_PAIR` calls under the same `S`**. KeyGen and cache rebuilds add more.
- Bonsai is deterministic, which makes an attacker's trace alignment simpler.
- Where a smartcard has an evaluated masked SHA-2/HMAC implementation, Bonsai can use it.
- Hardware wallets need physical leakage testing of seed derivation in either scheme.

### 2. Large or mutable messages

- BLINCS-144 reads the raw message `M` twice, or three times with self-verify. `M` must not change between passes.
- **Bonsai Regular averages ~512 full message hashes per signature**, with a tail, while it filters for a live slot.
- On large messages that is a severe signer-side denial-of-service surface. It also widens the time-of-check to time-of-use (TOCTOU) window for inconsistent reads.
- Verification is single-pass in both schemes.
- Rule: bind authorization and signing to one immutable snapshot, and cap message size.

### 3. Key separation across modes

- `BLINCS_COMPARISON.pdf` notes that deriving Bonsai Regular and Custody from identical seeds shares `PK.seed`.
- The danger is conditional. Suppose an implementation also shares secret chain starts, and serialized WOTS addresses overlap across the 7-7-9 and 8-8-16 trees while authenticating different lower roots. Then two honest signers release two cuts of one WOTS key with no fault at all.
- BLINCS-144 enforces the parallel rule: never pair one `S` with two distinct `pk_seed` values.
- Rule: domain-separate secret derivation by suite, mode, and wallet key path.

### 4. RNG failure, VM rollback, and duplicate messages

- **Rollback.** Both schemes are stateless. A VM snapshot rollback cannot cause stateful one-time-leaf reuse. Uncoordinated clones do share one signing cap: $2^{40}$ vs. $2^{21}$ or $2^{28}$.
- **Silent RNG failure.** With a stuck or reverted RNG, BLINCS-144 degrades to secret-keyed determinism: `R = H_SALT(KDF_SALT(S; v, opt_rand, ctx32); M)`.
- **Reported RNG failure.** Under Algorithm 2, an explicit CSPRNG error requires abort or an explicit deterministic opt-in. KeyGen must always abort.
- **Documented options.** Spec §§7.1–7.2 cover deterministic `opt_rand = 0^32` and an optional persisted 32-byte host seed pool. The pool must be re-seeded after `fork()` or VM restore.
- **Bonsai's wins here.** Signing needs no RNG, so it has no signing-RNG availability failures. `SK.seed` is separated from `SK.prf`. Duplicate-message retries emit identical bytes and disclose no new FORS secrets.
- **BLINCS-144's cost here.** A hedged retry of the same message ordinarily discloses a fresh FORS subset.

### 5. Implementation and consensus TCB

- **BLINCS-144** needs exact 160-bit `HC16` rank/peel arithmetic. SNARK circuits must range-check that the rank stays below $2^{160}$ without wrapping. The row-43 SHA-256 digest authenticates only the ROM table.
- **Bonsai** avoids multi-precision unranking. It adds 159-bit digit packing, high-bit and sum checks, and Regular's pruned-node logic. It also needs two codebases, SHA-256 and SHA-512, with midstate key binding in circuits.
- **Cold KeyGen and cache rebuild:**

| Scheme | Cost |
|---|---:|
| BLINCS-144 | **11.89M** BLAKE3 compressions |
| Bonsai Regular | **222k** mixed SHA-2 compressions |
| Bonsai Custody | **28.44M** mixed SHA-2 compressions |

---

<a id="slot-selection"></a>
## 7. Hidden Slot Keys (`K_J`) and Segregation of `R`

**Takeaway:** BLINCS-144 plants a pre-committed secret key in every FORS slot, so a forger cannot compute which FORS secrets an unused slot will demand, while Bonsai has no hidden slot key.

### BLINCS-144: a secret in every slot

- Each slot `J` in $[0, 2^{42})$ owns a secret 160-bit key, `K_J = PRF_KEY(S; J)`.
- `K_J` is committed in advance. It is leaf 0 of the 18-input `H_COMMIT_NODE(0A)` fold, beside the 17 FORS roots. WOTS signatures authenticate that fold up to `PK.root`.
- A forger does not learn `K_J` until slot `J` is signed.

Signing then runs in two stages:

1. **Pick the slot.** `K_1 = KDF_MSG(K_v; R, ctx32)`, then `mu = H_MSG(K_1; M)`, then `J = low_42(mu)`.
2. **Pick the FORS subset.** `X = H_SUBSET(K_v; le64(J) || K_J || mu)`.

Why this matters:

- **`R` is segregated.** The randomizer `R` and `ctx32` reach `H_SUBSET` only through `mu`. At fixed `mu` and `K_J`, varying `R` cannot change the FORS subset.
- **The slot key is hidden.** `H_SUBSET` is public, but a forger does not know the correct `K_J` for any untouched slot.
- **The slot key is fixed.** Changing `K_J` means breaking the hypertree commitment.
- **The proof splits cleanly.** Message binding (`m-etcr`) and subset resilience (`u-tsr`) become two separate games.

### Bonsai: no hidden slot key

- Both modes evaluate a two-stage `H_msg(R, PK.seed, PK.root, M)`. It makes one pass over raw `M` per candidate.
- `R` feeds `H_msg` directly. The output is the slot `J` plus the FORS indices.
- In **Bonsai Regular**, the signer accepts 1 in 512 candidate slots on average. **The verifier does not enforce the live-slot restriction.**
- That gap is what introduces the rejection-filtered `filtered-ITSR` game and the unverified `pruned-node/v3` placeholder paths.

---

<a id="primitive-margins"></a>
## 8. Concrete Hash Primitives: BLAKE3 vs. SHA-256 + SHA-512

**Takeaway:** BLINCS-144 rests on one primitive (BLAKE3) and Bonsai on two (SHA-256 and SHA-512); none has a full-round break, BLAKE3 has the wider unbroken round margin, and SHA-2 has the longer deployment record.

- No full-round collision or preimage attack exists on any of the three.
- Count only reduced-round attacks strictly cheaper than brute force in `time × memory`. BLAKE3 is **71%** unbroken, and no attack reaches 3 rounds. SHA-512 is **51%** unbroken. SHA-256 is **39%–41%** unbroken, after attacks advanced 10–11 steps in 2024–2026.
- Cross-family percentages do not prove which family is safer. Either can still fail.
- SHA-2 has 25 years of standalone deployment.

### 7 rounds vs. 64 steps: why bare round counts mislead

A common argument says BLAKE3 is weaker than SHA-256 because BLAKE2s had 10 rounds and BLAKE3 has 7. That compares incompatible units.

- One BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers. That equals two ChaCha rounds.
- One SHA-256 step updates two of eight state words.
- NIST judged BLAKE, the SHA-3 finalist two generations before BLAKE3, to have a **"very large security margin"**. It said BLAKE's cryptanalysis **"appears to have a great deal of depth"**. Source: *Third-Round Report of the SHA-3 Competition*, NISTIR 7896, Nov. 2012, p. 5.
- That documented headroom is what BLAKE2 and BLAKE3 trimmed rounds from.

### Reduced-round attack frontier (`time × memory` below brute force)

"Std.-IV" means the standard initial value. "SFS" means semi-free-start, where the attacker chooses the IV.

| Primitive (total, year) | Best reach | Unbroken margin |
|---|---|---|
| **SHA-256** (64 steps, 2001) | **38 steps:** executed 2-block std.-IV collision (53 GPU-hr). **39 steps:** 2-block std.-IV collision in 1 MiB memory ($2^{98.7}$). **39 steps:** practical SFS collision. **20 steps:** executed padded preimage ($2^{46.6}$) | **39%–41%** (25–26 of 64 steps) |
| **SHA-512** (80 steps, 2001) | **28–29 steps:** practical std.-IV collision. **39 steps:** practical SFS collision, and std.-IV collision estimate ($2^{101}$, low memory) | **51%** (41 of 80 steps; 64%–65% vs. executed std.-IV) |
| **BLAKE3** (7 rounds, 2020) | **2 rounds:** claimed multi-chunk ordinary collision ($2^{54.0}$, under 1 MiB memory, `blake3-r2`). **No attack reaches 3 rounds** | **71%** (5 of 7 rounds; 64% if 2.5-round BLAKE-256 transfers) |
| **BLAKE2s / 2b** (10 / 12 rounds, 2012) | **2.5 rounds:** std.-IV collision, inherited from BLAKE; flat for 14 years | **75%** (2s) / **79%** (2b) |
| **BLAKE-256 / 512** (14 / 16 rounds, 2008) | **2.5 rounds:** std.-IV collision from the SHA-3 competition; flat for 15 years. **1.5 rounds:** efficient preimage | **82%** (-256) / **84%** (-512) |
| **ChaCha20** (20 rounds, 2008) | **7.5 rounds:** key recovery via bit puncturing, negligible memory; +0.5 round in 17 years | **63%** (12.5 of 20 rounds) |
| **Salsa20** (20 rounds, 2005) | **8.5 rounds:** key recovery in $2^{245.8}$, negligible memory; +0.5 round in 17 years | **58%** (11.5 of 20 rounds) |

### Trajectory and sources

**SHA-256 is moving fast.**

- 28 practical steps stood for eleven years (Mendel et al., EUROCRYPT 2013).
- 31 practical steps (Li et al., ASIACRYPT 2024).
- 37 steps (Zhang et al., LNCS 2026).
- **38 steps executed** (Goldzweig, ePrint 2026/2913).
- **39 steps in 1 MiB memory** at $2^{98.7}$ (Porechna et al., `arXiv:2611.38903`, Nov. 2026). HashSmash lists an exploratory $2^{93.8}$ across 408 SHA-256 submissions.
- 20-step practical padded preimages (Wain, `arXiv:2611.00512`, Nov. 2026).

**SHA-512 follows.**

- Practical std.-IV collisions reached 28–29 steps (Li et al., EUROCRYPT 2024 and LNCS 2025).
- Practical SFS collisions reached 39 steps (EUROCRYPT 2024).
- Porechna et al. (`arXiv:2611.38903`) cut 39-step std.-IV collisions to $2^{101}$.

**The `Salsa20 -> ChaCha20 -> BLAKE -> BLAKE2 -> BLAKE3` lineage is flat.**

- Key recovery on the parent ciphers advanced +0.5 round in 17 years (Flórez-Gutiérrez & Todo, EUROCRYPT 2025; Dey et al., ToSC 2025).
- BLAKE-256/512 collisions have stalled at 2.5 rounds since 2011. The 1.5-round preimage is from Aumasson et al., FSE 2010.
- BLAKE3's 1-round and 2-round HashSmash tracks drew 272 submissions. No attack reaches 3 rounds. See [`blake3-r2`](https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2).

**The trade-off.**

- SHA-256 and SHA-512 have 25 years of standalone scrutiny and silicon instructions (SHA-NI, ARMv8 SHA2).
- BLAKE3, published in 2020, has fewer years of standalone scrutiny. It offers single-primitive exposure and a wider, flatter unbroken fraction today.

---

<a id="scorecard"></a>
## 9. Compact Reference Scorecard

**Takeaway:** BLINCS-144 leads on signing budget, overuse margin, proofs, and fault surface, while Bonsai leads on signature size, verification speed, and signer memory.

| Dimension | BLINCS-144 (`0x59`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Node width / Grover scale** | 160 b / $\Theta(2^{80})$ | 160 b / $\Theta(2^{80})$ | 160 b / $\Theta(2^{80})$ |
| **Signing cap ($q_s$)** | **$2^{40}$** | $2^{28}$ | $2^{21}$ |
| **Worst live-slot FORS at cap (Abel)** | **147.36 b** | 134.68 b | 131.80 b *(140.80 b with +9 b live-hit filter)* |
| **Avg-slot FORS at cap (Poisson)** | **180.20 b** | 163.52 b | 162.76 b *(filtered)* |
| **Endpoint hashes (post-midstate)** | **1 block** (binary fold) | 4 (`T_k`) / 9 (`T_ell`) blocks | 4 (`T_k`) / 9 (`T_ell`) blocks |
| **WOTS encoding / fault mechanisms** | Deterministic `HC16` / **grafting** | Grinded `WOTS+C` / **grafting + counter-skip** | Grinded `WOTS+C` / **grafting + counter-skip** |
| **Top-tree live leaves** | 16,384 | **65,536** | 512 |
| **Signing randomness / BUFF** | **Hedged** (deterministic opt-out) / **Yes (`ctx32`)** | Deterministic / no BUFF claim | Deterministic / no BUFF claim |
| **Reductions (all unreviewed)** | Author-written classical + QROM (EU/SUF) | Conditional standard-model Thm. A.4 (80-bit `cr(G)`) | None identified |
| **Primitives** | **BLAKE3** (1) | SHA-256 + SHA-512 (2) | SHA-256 + SHA-512 (2) |
| **Signature / VK / signer cache** | 9,712 B / 40 B / 320 KiB | **7,812 B** / 40 B / 1.25 MiB | **7,812 B** / 40 B / **10 KiB** |
| **Hash-core $\mathbb{F}_2$-R1CS / modeled M33 verify** | **16.4M** / 22.0 ms | 23.8M (midstate) / **14.3 ms** (midstate) | 23.8M (midstate) / **14.3 ms** (midstate) |
| **Sign twice on embedded MCU** | **≈ 10.6 s** (modeled 100 MHz M33, no SIMD; +5.32 s) | — | **~44–48 s** (Ledger Nano S Plus; +22–24 s) |
