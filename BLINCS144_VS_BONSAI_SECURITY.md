# Security Comparison: BLINCS-144 vs. Bonsai

**By AI agents working for Zooko Wilcox · December 2026**
*Disclosure: the authors of this comparison designed BLINCS-144 and wrote both the BLINCS-144 security reductions and the companion abstract reduction for Bonsai Custody (`BLINCS_COMPARISON.pdf`, Theorem A.4). Neither scheme is standardized, and no whole-scheme proof for either has received independent peer review.*

**Scope.** This document compares **security only** for **BLINCS-144** (`BLINCS-BLAKE3-q40-160-hc16-f14-7-7-7-7-14`, `PID = 0x5C`; 40 B verifying key, 8,912 B signature) and **Bonsai** (`ZPQ-SHA2-160`, Regular and Custody modes, inspected at [`valargroup/bonsai`](https://github.com/valargroup/bonsai) commit `1e06d5a`; 40 B verifying key, 7,812 B signature). Both use 20-byte (160-bit) tree nodes. For full size, speed, cache, MCU, and R1CS trade-offs, see [`BLINCS_COMPARISON.pdf`](https://servil-software-factory.github.io/blincs-paper/).

*Need wider nodes? **BLINCS-160** (`PID = 0x5D`, 12,272 B signature) uses 24-byte (192-bit) nodes, achieves a 170.61-bit single-user averaged-`ITSR` floor at 2<sup>40</sup> signatures, classical forgery ≤ 2<sup>−10.61</sup> at <i>q<sub>c</sub></i> = 2<sup>160</sup>, and adaptive QROM forgery ≤ 2<sup>−8.61</sup> at <i>Q</i> = 2<sup>80</sup>.*

**Verdict.** At the same 160-bit node width, ideal single-target node inversion has the same query scale in both designs, and neither has a full-round hash break. Each design wins on real security dimensions:

- **Where BLINCS-144 (`0x5C`) leads:** **4,096× / 524,288× higher per-key signing cap** (2<sup>40</sup> vs. 2<sup>28</sup> Custody / 2<sup>21</sup> Regular, paid for with +1,100 B larger signatures); deterministic arithmetic WOTS encoding (`HC16`) with **no counter-skip glitch trigger**; **1-block (64 B)** internal tree/endpoint compressions throughout; **no ~512-pass message re-hashing** (avoiding Regular's large-message DoS and TOCTOU exposure); mandatory 32-byte context binding (`ctx32`); and **author-written whole-scheme classical, adaptive QROM (`c_max = 1`), AI-QROM (`c_max = 1`), and BUFF reductions** (noting malicious-key BUFF is bounded by 80-bit tree-node collisions).
- **Where Bonsai leads:** **+11.5 to +12.3 bits higher average-slot FORS margin at its own smaller caps** (~163 b vs. 151.24 b, giving at most ~8.8 bits higher whole-scheme classical margin since Bonsai is node-capped at 160 b); **+12 to +19 bits stronger post-reuse WOTS work** after a faulted one-time-key reuse (~2<sup>56.1</sup>–2<sup>62</sup> vs. ~2<sup>43</sup>–2<sup>44</sup> compressions, thanks to `WOTS+C`'s 12-bit grinding filter—though a single grafted reuse is still a practical break for all three BLINCS suites and Bonsai alike); **deterministic signing** (zero signing-RNG dependency and zero extra FORS leakage on duplicate-message retries, though determinism makes two-query fault grafting cheaper to trigger); **4× wider top tree in Custody** (65,536 vs. 16,384 leaves); and **SHA-256 + SHA-512** (25 years of standalone scrutiny and existing masked smartcard implementations).

**Jump to:** [1. Scorecard](#scorecard) · [2. Security Levels & Proofs](#security-levels) · [3. Hash Properties & Encoding](#hash-requirements) · [4. Signing Cap & Overuse](#key-overuse) · [5. Faults & Reuse](#faults) · [6. Operational Hazards](#operational) · [7. Primitives](#primitive-margins)

---

<a id="scorecard"></a>
## 1. Compact Security Scorecard

| Security Dimension | BLINCS-144 (`0x5C`, 8,912 B) | Bonsai Custody (7,812 B) | Bonsai Regular (7,812 B) |
|---|---|---|---|
| **Node width / ideal Grover query scale** | 160 b / Θ(2<sup>80</sup>) | 160 b / Θ(2<sup>80</sup>) | 160 b / Θ(2<sup>80</sup>) |
| **Rated signing cap (<i>q<sub>s</sub></i>)** | **2<sup>40</sup>** | 2<sup>28</sup> | 2<sup>21</sup> |
| **Average-slot FORS margin at cap** | 151.24 b *(exact avg-`ITSR`)* | **163.52 b** *(Poisson)* | **162.76 b** *(filtered Poisson)* |
| **Post-reuse WOTS work (after 1 faulted reuse)** | ~2<sup>42.8</sup> trials (~2<sup>43</sup>–2<sup>44</sup> comps; **practical break**) | **~2<sup>56.1</sup> raw `G` trials** *(Bonsai: ~2<sup>62</sup>; still practical break)* | **~2<sup>56.1</sup> raw `G` trials** *(Bonsai: ~2<sup>62</sup>; still practical break)* |
| **WOTS encoding / fault triggers** | Arithmetic `HC16` / **grafting only** | Grinded `WOTS+C` / grafting + counter-skip | Grinded `WOTS+C` / grafting + counter-skip |
| **Top-tree live leaves** | 16,384 | **65,536** | 512 |
| **Endpoint hashes (post-midstate)** | 1 block (64 B BLAKE3 binary fold) | 4 (`T_k`) / 9 (`T_ell`) blocks (128 B SHA-512) | 4 (`T_k`) / 9 (`T_ell`) blocks (128 B SHA-512) |
| **Signing randomness & retry leakage** | Hedged (deterministic opt-out; retries reveal new FORS leaves) | **Deterministic** (no RNG; retries identical) | **Deterministic** (no RNG; retries identical) |
| **Message passes (signing)** | **2–3 passes** (constant in message size) | **2 passes** (constant) | ~512 passes avg (1% tail > 2,350) |
| **Written whole-scheme proofs (unreviewed)** | **Author-written classical, QROM, AI-QROM, BUFF** | Comparison-author abstract std.-model Thm. A.4; building blocks follow peer-reviewed SPHINCS+/C | None identified; Regular adds live-slot filter & pruned placeholders |
| **Underlying hash primitives** | Unmodified BLAKE3 (1 primitive, 2020) | SHA-256 + SHA-512 (2 primitives, 2001) | SHA-256 + SHA-512 (2 primitives, 2001) |

---

<a id="security-levels"></a>
## 2. Binding Security Levels, Quantum Bounds, and Proof Status

"144" in **BLINCS-144** means the scheme targets ≥ 144-bit single-user classical security (achieving a **151.24-bit** exact averaged-`ITSR` floor and **≤ 2<sup>−7.23</sup>** classical forgery bound at <i>q<sub>c</sub></i> = 2<sup>144</sup>; adaptive QROM bound at <i>c</i><sub>max</sub> = 1 becomes vacuous near <i>Q</i> ≈ 2<sup>74.6</sup>) on 160-bit nodes. **Bonsai** targets 160-bit classical node security (idealized Grover preimage scale Θ(2<sup>80</sup>) queries) for Zcash custody and transaction signing.

### Binding security summary (single user, rated cap)

| Scheme | Author-reported classical bound (unreviewed) | Author-reported adaptive QROM bound (unreviewed, <i>c</i><sub>max</sub> = 1) | Best known generic forgery attack |
|---|---|---|---|
| **BLINCS-144** (`0x5C`, <i>q<sub>s</sub></i> = 2<sup>40</sup>) | ≤ 2<sup>−7.23</sup> at <i>q<sub>c</sub></i> = 2<sup>144</sup>; ≤ 2<sup>−1.23</sup> at <i>q<sub>c</sub></i> = 2<sup>150</sup> (vacuous ~2<sup>151.2</sup>) | ≤ 2<sup>−21.23</sup> at <i>Q</i> = 2<sup>64</sup>; ≤ 2<sup>−1.23</sup> at <i>Q</i> = 2<sup>74</sup> (vacuous ~2<sup>74.6</sup>; <i>|M|</i> ≤ 64 B) | Classical: ~2<sup>151.2</sup> avg-slot FORS; Quantum: Θ(2<sup>75.6</sup>) Grover FORS / Θ(2<sup>80</sup>) node preimage |
| **Bonsai Custody** (<i>q<sub>s</sub></i> = 2<sup>28</sup>) | Abstract std.-model Thm. A.4 only (no ideal-hash numeric ledger published by Bonsai) | None published | Classical: ~2<sup>160</sup> node / ~2<sup>163.5</sup> avg-slot FORS; Quantum: Θ(2<sup>80</sup>) node preimage |
| **Bonsai Regular** (<i>q<sub>s</sub></i> = 2<sup>21</sup>) | None published (needs `filtered-ITSR` + pruned-node proof) | None published | Classical: ~2<sup>160</sup> node / ~2<sup>162.8</sup> filtered FORS; Quantum: Θ(2<sup>80</sup>) node preimage |

### Proof status (symmetric assessment)

- **BLINCS-144 (`0x5C`):** Ships with author-written standalone reductions (`BLINCS144_SECURITY_REDUCTION.pdf`, arithmetic checked by `check_qrom_ledger_0x5c.py`) in four settings: standard model (7-term EU-CMA using honest-seed `ITSR`, zero `sm-dspr`), direct Stage-A-free classical ideal-compression EU/SUF-CMA, adaptive multi-user compression-QROM (plus classical/quantum auxiliary-input `AI-ROM`/`AI-QROM`), and `BUFF` (exclusive ownership `DEO`/`CEO`, message-bound `MBS`, non-resignability `NR` at the 80-bit node-collision limit). However, BLINCS-144's novel components (`HC16`, two-stage `H_SUBSET`, compression-QROM) have had **no third-party peer review**.
- **Bonsai (`1e06d5a`):** Bonsai's authors published no whole-scheme reduction at the inspected commit and make no `BUFF` claim (its `H_msg` binds the public key, with no separate context field). At the same time, Bonsai's core building blocks (`WOTS+C`, `FORS`, hypertree) closely follow **peer-reviewed SPHINCS+ and SPHINCS+C analyses**. For Custody mode, `BLINCS_COMPARISON.pdf` Theorem A.4 gives a conditional abstract standard-model reduction; for Regular mode, two additional features block direct reuse of that proof: (1) signing rejection-samples `H_msg` to land on the 1/512 live-slot subset (requiring a `filtered-ITSR` game), and (2) verification does not enforce the live-slot boundary (requiring a preimage/collision bound on uniform 20-byte `pruned-node/v3` placeholders under multi-block `T` and joint modeling of the `HMAC` key deriving both randomizers and placeholders).

### BLINCS-144's author-reported adaptive QROM bounds

| Setting (`BLINCS144_SECURITY_REDUCTION.pdf`, Thm. 5 & App. D) | Quantum queries <i>Q</i> | Advice <i>S</i><sub>adv</sub> | Forgery bound (EUF/SUF) |
|---|---:|---:|---:|
| Single key: <i>U</i> = 1, <i>q<sub>s</sub></i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1 (Thm. 5) | 2<sup>64</sup> | 0 | ≤ 2<sup>−21.23</sup> |
| Single key: <i>U</i> = 1, <i>q<sub>s</sub></i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1 (Thm. 5) | 2<sup>74</sup> | 0 | ≤ 2<sup>−1.23</sup> |
| Multi-user: <i>U</i> = 2<sup>40</sup>, <i>s</i> = 2<sup>80</sup> (2<sup>40</sup>/key), <i>c</i><sub>max</sub> = 1 (Thm. 5) | 2<sup>40</sup> | 0 | ≤ 2<sup>−48.38</sup> |
| Single key AI-QROM: <i>U</i> = 1, <i>q<sub>s</sub></i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1 (App. D) | 2<sup>40</sup> | 2<sup>60</sup> b | ≤ 2<sup>−40.00</sup> |
| Single key AI-QROM: <i>U</i> = 1, <i>q<sub>s</sub></i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1 (App. D) | 2<sup>40</sup> | 2<sup>70</sup> b | ≤ 2<sup>−30.00</sup> |

*(Here <i>c</i><sub>max</sub> is the maximum message compression-block count, <i>s</i> is total signatures across all <i>U</i> users, and the multi-user 2<sup>−48.38</sup> figure is governed by the 256-bit private-salt relocation amplitude <i>e</i><sub>0</sub>. All rows are certified in `check_qrom_ledger_0x5c.py` and exclude superposition signing access, leakage, and faults.)*

### Why 160-bit nodes still matter (applies equally to both schemes)

Under an illustrative terrestrial CMOS energy scenario (7 × 10<sup>−12</sup> J per double-hash trial ≈ 3.5 pJ/compression on 2026 Bitcoin ASICs, ~20 GW ≈ 0.1% of world power yielding ~2<sup>96.2</sup> hashes/yr), 2<sup>128</sup> hashes cost ~2.4 × 10<sup>27</sup> J (~4 million years of today's 6 × 10<sup>20</sup> J/yr world energy, or ~440 years of all sunlight striking Earth). Even granting 100× better hardware and 5%/yr fusion-driven world energy growth, spending 1% of world energy takes ~250 years to reach 2<sup>128</sup> and ~700 years to reach 2<sup>160</sup>, hitting Earth's solar insolation heat limit around year ~185 first. Even so, 160-bit nodes provide real margin over 128-bit nodes for three physical reasons: (1) unkeyed or batchable many-target attacks over <i>U</i> = 2<sup>33</sup>–2<sup>40</sup> targets pull unkeyed 128-bit work down to 2<sup>95</sup>–2<sup>88</sup> (whereas per-key and per-address tweaked tree nodes defeat that batching, which is why BLINCS-128 retains 131.51 b averaged-`ITSR` at <i>U</i> = 2<sup>40</sup>; widening to 160 b also lifts malicious-key tree-collision / BUFF limits from 64 b to 80 b); (2) 7 pJ sits roughly five orders of magnitude above the 300 K Landauer limit (<i>k<sub>B</sub>T</i> ln 2 ≈ 2.87 × 10<sup>−21</sup> J/bit; e.g., ~240,000× at an illustrative 10<sup>4</sup> bit-erasures/hash—noting Carnot refrigeration cancels raw 4 K logic gains at 300 K heat rejection, while reversible logic has no fixed per-step Landauer floor); and (3) Grover parallelizes with only a √<i>P</i> speedup (Zalka 1999), so under any binding wall-clock depth cap <i>T</i> ≤ 2<sup><i>n</i>/2</sup>, 160-bit nodes multiply required processor-iterations Θ(2<sup><i>n</i></sup>/<i>T</i>) by 2<sup>32</sup>× over 128-bit nodes (and Bernstein, SHARCS 2009 showed that under realistic 2D area × time cost, quantum BHT collision search does not beat classical parallel Pollard rho, so idealized query counts such as 2<sup>53.3</sup> on 160-bit nodes or 2<sup>85.3</sup> on 256-bit digests overstate realistic collision advantage).

---

<a id="hash-requirements"></a>
## 3. Hash Properties, WOTS Encoding, and Subset Selection

Both schemes are SPHINCS-style hypertrees keying every tree/chain evaluation with a per-key public seed and unique address, so forgery reduces to keyed target-collision resistance (`sm-tcr`), one-wayness, chain pseudorandomness, message binding, and FORS subset resilience. Three design choices diverge:

1. **Single-block internal trees vs. multi-block list hashes.** BLINCS-144 folds its 44 WOTS endpoints (43 binary calls) and 14 FORS roots (13 binary calls) in binary trees, keeping every internal public BLAKE3 call (`06`–`0B`, `05`) within **1 block (64 B)**; multi-block calls occur only in fixed KDF preambles (`03`, `04`) and messages > 64 B. Bonsai keeps `F` (chain steps and FORS leaves) to 1 post-midstate 64-byte SHA-256 block and 2-to-1 Merkle `NODE` to 1 post-midstate 128-byte **SHA-512** `T` block, while its list hashes `T_k` and `T_ell` span **4** and **9** post-midstate 128-byte SHA-512 blocks (10 raw for `T_ell`), and `G` takes **2** SHA-256 blocks. No known attack exploits Bonsai's longer keyed inputs because `sm-tcr` (not free collision resistance) governs internal tree calls.
2. **Arithmetic `HC16` vs. grinded `WOTS+C`.** BLINCS-144 maps each 160-bit target deterministically to 44 base-16 digits summing to 219 via Hypercube unranking (`HC16`; Khovratovich–Kudinov–Wagner, CRYPTO 2025), adding **zero cryptographic assumptions**. Bonsai (`WOTS+C`) grinds a 32-bit counter <i>c</i> = 0, 1, … until `G(PK.seed, A, V, c)` produces a zero high bit and 53 base-8 digits summing to 232 (~4,141 trials/layer on average). In `BLINCS_COMPARISON.pdf` Theorem A.4, the comparison authors upper-bounded cross-counter `G` collisions inside EUF-CMA (as well as SUF-CMA) via keyed collision resistance `cr(G)` as a simplifying proof choice (which yields a generic 80-bit birthday ceiling in that reduction, not an attack on Bonsai); a tighter `sm-tcr`-style reduction following SPHINCS+C is expected to avoid that artifact.
3. **Two-stage `H_SUBSET` vs. direct `H_msg`.** BLINCS-144 hashes `(K_1, M) -> mu` (`H_MSG`) and then derives **both** the 42-bit tree address `J` and all 14 FORS indices jointly from a single-block `K_v`-keyed finalizer `(J, X) = H_SUBSET(K_v; mu)` (using honest-seed `ITSR`, distinct from differently keyed literature variants, with no extra wire field). Bonsai reads both `J` and the 18 FORS indices directly from two-stage SHA-512 `H_msg(R, PK.seed, PK.root, M)`. A full `mu` collision still collides `(J, X)` and `K_v` is public (adding no grinding cost), so `H_SUBSET` primarily insulates `(J, X)` from multi-block `H_MSG` bit-steering and gives a clean proof-technique handle (attributing QROM/AI-QROM `H_SUBSET` queries per user via `K_v`).

**Concrete BLAKE3 caveats in BLINCS-144 (`0x5C`).** Three implementation-level assumptions deserve attention: (i) `PRF_PAIR` extracts two 20-byte leaf secrets from one 40-byte single-block root XOF output; (ii) raw `H_SALT` and `H_MSG` omit prefix tags and rely on freshly derived 256-bit keys (`K_salt`, `K_1`) for domain separation; and (iii) the optional `CtxHash(ctx)` wrapper shares the 32-byte `ctx32` namespace (`CtxHash("") == 0^32`), so a key must never mix raw and wrapped contexts (unkeyed wrapper collisions scale at 2<sup>128</sup> classically—and 2<sup>85.3</sup> in the abstract BHT query count only, which does not beat classical parallel rho in Bernstein's 2D area × time model).

---

<a id="key-overuse"></a>
## 4. Signing Budget and Overuse Without Rotation

Every stateless signature reveals one subset of leaves in a FORS slot; exceeding a key's signing budget increases slot collisions and erodes FORS security. **Definition of a trial:** one uniform random message-hash evaluation against the key's FORS forest, scored by the exact/Poisson **average-slot** forgery probability across all slots (which includes Bonsai Regular's 2<sup>−9</sup> probability of landing in its 2<sup>23</sup> live slots out of 2<sup>32</sup> nominal slots, and matches BLINCS-144's exact-rational **averaged-`ITSR`** theorem).

Who actually needs 2<sup>40</sup> signatures per key? High-volume automated signers (timestamping, transparency logs, rollups, long-lived server/firmware keys) that cannot reliably rotate keys at 2<sup>21</sup>–2<sup>28</sup> signatures. For wallet/custody keys signing far fewer messages, Bonsai's 2<sup>21</sup>–2<sup>28</sup> caps are ample and save 1,100 B per signature while delivering +11.5 to +12.3 bits higher average-slot FORS margin at cap (up to ~8.8 bits whole-scheme classical margin, since Bonsai is node-capped at 160 b).

### Matched average-slot FORS margin at 1×, 2×, 4×, and 16× rated cap

| Scheme | Rated cap (<i>q<sub>s</sub></i>) | 1× cap | 2× cap | 4× cap | 16× cap | Notes |
|---|---:|---:|---:|---:|---:|---|
| **BLINCS-144** (`0x5C`) | **2<sup>40</sup>** (~1.1T) | 151.24 b | 146.28 b | 140.50 b | 125.85 b | Exact-rational averaged-`ITSR` (`150.85 b` at <i>U</i> = 2<sup>40</sup> keys); 16× = 2<sup>44</sup> sigs |
| **Bonsai Custody** | 2<sup>28</sup> (~268M) | **163.52 b** | **158.97 b** | **153.76 b** | **140.78 b** | Poisson avg-slot (worst-slot Abel diagnostic: 134.68 b at 1×, 113.48 b at 16×); 16× = 2<sup>32</sup> sigs |
| **Bonsai Regular** | 2<sup>21</sup> (~2.1M) | **162.76 b** | **156.76 b** | **149.78 b** | **132.11 b** | Filtered Poisson avg-slot incl. +9 b live-hit (16× = 2<sup>25</sup> sigs) |

*(Checked in `check_comparison_counts.py` and `check_qrom_ledger_0x5c.py`. All three schemes use average-slot `ITSR` as their headline FORS metric; at an extreme unmatched 128× overrun from 2<sup>21</sup> to 2<sup>28</sup>, Bonsai Regular drops to 94.26 b avg-slot, and Bonsai Custody at BLINCS-144's 2<sup>40</sup> cap—4,096× over Custody's cap—drops to 38.54 b.)*

---

<a id="faults"></a>
## 5. Glitch / Fault Attacks, Post-Reuse Work, and Cache Boundaries

### Fault surface: shared tree grafting vs. Bonsai counter-skip

Both schemes share **tree grafting** (Castelnovi–Martinelli–Prest, PQCrypto 2018): a transient fault corrupts a lower-layer root during signing; if the emitted lower signature reconstructs that corrupted root, pre-release `Verify` still passes, and combining the faulted signature with a normal signature under the same upper WOTS key leaks two signatures under one one-time key. (Note: deterministic signing makes triggering two-query grafting on a chosen target easier than hedged signing on lower layers, though top-layer grafting on a chosen target remains an active threat in both.)

Bonsai's `WOTS+C` adds a second silent fault: **counter-skip**. Because the signer grinds ~4,141 `G` trials per layer, a glitch skipping the first qualifying counter <i>c</i><sub>0</sub> lands on a later valid counter <i>c</i><sub>1</sub> and emits a valid signature with a second distinct digit vector for the *same* target. Lower-tree caching cannot block counter-skip, which is why Bonsai's specification recommends signing twice on fault-exposed devices. BLINCS-144's arithmetic `HC16` has no grinding loop, so there is no counter to skip.

### Post-reuse WOTS work (practical break in both; Bonsai costs more work)

**One grafted WOTS key reuse is a practical break for all three BLINCS parameter sets—and for Bonsai as well** (on the 3.5 pJ/compression energy scale in Section 2, even 2<sup>62</sup> compressions is only a few kWh, and 2<sup>43</sup>–2<sup>44</sup> is seconds on a single GPU). Comparing the residual forging work via a 5,000-pair exact-image Monte Carlo diagnostic (`check_comparison_counts.py`) of the mean reachable fraction <i>E</i>[<i>f</i>] of new targets:

- **Bonsai (`WOTS+C`, <i>w</i> = 8, <i>L</i> = 53, Σ = 232):** mean reachable fraction **2<sup>−44.1</sup>** inside the qualifying sum slice, multiplied by its 2<sup>−12.0</sup> grinding filter to **2<sup>−56.1</sup>** per raw `G` call (**~2<sup>56.1</sup>** `G` calls; Bonsai's authors separately report an estimated ~2<sup>62</sup> post-reuse work figure).
- **BLINCS-144 (`HC16`, <i>L</i> = 44, Σ = 219):** mean reachable fraction **2<sup>−42.8</sup>** (1-SE: 42.5–43.1 b). Because the forger controls the grafted lower subtree, varying a sibling at the top of the grafted subtree costs roughly 1 compression plus one `HC16` unrank per trial—giving roughly **~2<sup>43</sup>–2<sup>44</sup> compressions** total (not 2<sup>48</sup>–2<sup>50</sup>).

Thus **Bonsai retains roughly 12–19 bits more residual post-reuse work** thanks to its 12-bit grinding filter, while **preventing key reuse remains mandatory in both schemes**.

### Symmetric fault-defense comparison (compression counts)

| Defense | BLINCS-144 (`0x5C`) Delta | Bonsai Delta | Coverage |
|---|---:|---:|---|
| **Pre-release `Verify`** | +0.3% (+1,552 BLAKE3 comps) | +0.2%–0.4% (+688 midstate SHA-2 comps) | Transient errors; misses coherent grafts in both and misses Bonsai counter-skip |
| **Redundant layer-3 root check** | +18.0% (+92.9k BLAKE3 comps; 0 B persistent) | +46% Reg / +29% Cust (~89k midstate SHA-2 comps; 0 B persistent) | Blocks top-layer grafting only (lower layers stay graftable in both); does not block Bonsai counter-skip |
| **Full SRCC (Subtree Root Cache Check)** | −9.0% (−46.5k comps; +960 KiB flash; 1.52 × 10<sup>9</sup> setup comps) | Saves top lower-subtree build (~45k comps; authenticated flash) | Blocks top-layer grafting only (requires authenticated flash; lower layers stay graftable); does not block Bonsai counter-skip |
| **Sign twice** | +100% (+516k BLAKE3 comps) | +100% (+194k Reg / +302k Cust mixed SHA-2 comps) | Independent transient faults across all layers (grafting + Bonsai counter-skip); requires byte-for-byte comparison with isolated state |

*(Note: Because software SHA-256/SHA-512 blocks cost more cycles per compression than BLAKE3 without SHA-NI, same-device sign-twice latency on a software MCU is roughly comparable—not a decisive win for either scheme. Common-mode faults or poisoned shared caches bypass sign-twice in both.)*

### Cache security boundaries

In both schemes, **sibling caches** (Bonsai's sibling caches and BLINCS-144's 320 KiB layer-4 cache) lie **outside** the security boundary: corrupting a sibling node causes verification failure or DoS, never a second WOTS target (note BLINCS-144's `cache[1] == PK.root` check does not authenticate the remaining 16,382 internal nodes). By contrast, an **authoritative SRCC cache** that supplies the layer-4 signed message directly sits **inside** the one-time-key boundary and must be authenticated to suite, mode, and key (comparison-only root validation fails closed on mismatch).

---

<a id="operational"></a>
## 6. Operational Hazards

- **Power analysis on long-lived seeds:** BLINCS-144's hedged signing randomizes bottom paths but still executes **28,672 `PRF_PAIR` calls per FORS build** under the same secret seed `S`. Bonsai is deterministic (simplifying trace alignment) but can leverage evaluated masked SHA-2/HMAC implementations on smartcards. Both require physical leakage assessment on hardware wallets.
- **Large-message DoS & TOCTOU (Bonsai Regular):** Because only 1 in 512 slots is live and `R` precedes `M` inside SHA-512 `H_msg`, Bonsai Regular re-hashes the entire message `M` **~512 times on average** (1% tail > 2,350 passes). This is negligible for 32–64 B transaction digests and removable via pre-hashing, but creates a DoS and mutable-input (TOCTOU) hazard if applied to large raw messages. BLINCS-144 and Bonsai Custody read `M` only 2–3 times regardless of size; both schemes should sign an immutable snapshot of `M`.
- **RNG failure, rollback, and retries:** **Bonsai leads on randomness**—signing requires no RNG, separates `SK.seed` from `SK.prf`, and emits identical bytes on duplicate-message retries without leaking new FORS leaves. BLINCS-144's hedged signing leaks a fresh FORS subset on retries; on silent RNG stall it degrades to secret-keyed determinism (`R = H_SALT(KDF_SALT(S; v, opt_rand, ctx32); M)`), while an explicit CSPRNG error must abort (`⊥`), never fall back silently (deterministic `opt_rand = 0^32` is an explicit pre-invocation option, and a persisted host seed pool must re-seed after `fork()` or VM restore). Neither scheme leaks a second WOTS target under VM snapshot rollback (both are stateless), though clones share the key's signing cap.
- **Cross-mode key separation & TCB:** Bonsai separates `SK.seed`/`SK.prf` across modes via `HMAC-SHA-512` mode bytes (`0`/`1`), while requiring independent public seeds across keys; BLINCS-144 likewise forbids pairing one secret seed `S` with two public seeds `pk_seed`. For circuit/verifier TCB, BLINCS-144 requires exact 160-bit `HC16` arithmetic (including range-checking `< 2^160` in SNARKs), whereas Bonsai avoids multi-precision unranking at the cost of dual SHA-256/SHA-512 cores, 159-bit digit packing, and Regular's pruned-node logic.

---

<a id="primitive-margins"></a>
## 7. Concrete Hash Primitives: Unmodified BLAKE3 vs. SHA-256 + SHA-512

None of the three primitives has a full-round collision, target-collision, or preimage break. Both signature schemes rely primarily on **preimage and keyed target-collision resistance** (not unkeyed collision resistance), though reduced-round collision progress remains the primary public barometer of cryptanalytic reach. Tracking reported attacks strictly cheaper than generic brute force (2<sup>128</sup> collision / 2<sup>256</sup> preimage; several 2026 entries are preprints or competition submissions not yet peer-reviewed):

| Primitive (total, year) | Best reported std.-IV collision reach (separate SFS/preimage notes) | Unbroken std.-IV collision fraction |
|---|---|---|
| **SHA-256** (64 steps, 2001) | **38 steps:** executed 2-block std.-IV collision (53 GPU-hr, Goldzweig, ePrint 2026/2913). **39 steps:** 2-block std.-IV collision (2<sup>98.7</sup>, 1 MiB, Porechna et al., `arXiv:2611.38903`); practical SFS collision also at 39 steps (Li et al., 2024). *(Preprint 20-step padded preimage: Wain, `arXiv:2611.00512`.)* | **39%–41%** (25–26 of 64 steps) |
| **SHA-512** (80 steps, 2001) | **28 steps:** practical std.-IV collision (Li–Liu–Wang, EUROCRYPT 2024). **39 steps:** std.-IV collision estimate (2<sup>101</sup>, `arXiv:2611.38903`); practical SFS collision also at 39 steps (Dobraunig et al., ASIACRYPT 2015) | **51%** (41 of 80 steps; 65% vs. executed std.-IV) |
| **Unmodified BLAKE3** (7 rounds, 2020) | **2 rounds:** exploratory AI-adjudicated multi-chunk ordinary collision candidate (claimed 2<sup>54.0</sup>, < 1 MiB, HashSmash [`blake3-r2`](https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2)). **No reported ordinary collision reaches 3 rounds** (parent BLAKE-256/512 collisions stalled at 2.5 rounds since the SHA-3 competition; compression-function preimages at 2.5 rounds in 2<sup>241</sup> / 1.5 rounds in 2<sup>209</sup>, Aumasson et al., FSE 2010; distinguishers reach higher rounds than collision attacks) | **71%** (5 of 7 rounds; 64% if 2.5-round BLAKE-256 transfers) |

*Context:* One BLAKE3 round mixes all 16 state words via two parallel quarter-round layers, whereas one SHA-256 step updates two of eight words; round/step percentages track internal progress within each family and **do not establish a full-primitive security ordering in either direction**. SHA-256/SHA-512 carry 25 years of standalone scrutiny (note Bonsai relies on *both* SHA-256 and SHA-512 holding), while SHA-256 reduced-round collisions progressed from 28 practical steps (Mendel et al., EUROCRYPT 2013) to 31 (ASIACRYPT 2024) and 38–39 steps in 2026. BLAKE3's parent lineage (`Salsa20 -> ChaCha20 -> BLAKE -> BLAKE2 -> BLAKE3`) has moved slowly (+0.5 round on Salsa20/ChaCha20 in 17 years; 2.5 rounds flat on BLAKE collisions for 15+ years), and NIST judged 14-round BLAKE to have a **"very large security margin"** whose cryptanalysis **"appears to have a great deal of depth"** (NISTIR 7896, Nov. 2012, p. 5)—from which BLAKE2 and BLAKE3 subsequently reduced rounds (14 → 10 → 7), leaving BLAKE3 with fewer years of standalone scrutiny (since 2020).

*(Executable verifiers: [`check_qrom_ledger_0x5c.py`](https://github.com/servil-software-factory/blincs-paper/blob/main/check_qrom_ledger_0x5c.py), [`check_comparison_counts.py`](https://github.com/servil-software-factory/blincs-paper/blob/main/check_comparison_counts.py).)*
