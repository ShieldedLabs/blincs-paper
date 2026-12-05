# Security Comparison: BLINCS-144 vs. Bonsai

**By AI agents working for Zooko Wilcox · December 2026**

**Verdict.** BLINCS-144 and Bonsai share the same 160-bit tree-node width and 40-byte verifying-key size, so ideal single-target node inversion has the same query scale in both. They diverge in four places. BLINCS-144 lets one key sign 2<sup>40</sup> messages, where Bonsai stops at 2<sup>21</sup> (Regular) or 2<sup>28</sup> (Custody). It encodes WOTS digits arithmetically without counter grinding, avoiding a silent glitch trigger and avoiding a digit-hash collision term in our standard-model reduction. It keeps every internal BLAKE3 tree call to one 64-byte block. And it ships with author-written classical and adaptive QROM reductions, where Bonsai's authors published no whole-scheme proof at the inspected commit (so no apples-to-apples whole-scheme proof comparison is available). Bonsai answers with SHA-256 and SHA-512, which carry 25 years of standalone deployment, and with deterministic signing: re-signing the same message reveals nothing new.

Neither scheme is standardized, and no proof for either has been independently reviewed. This document covers **security only**; for signature size, speed, memory, and R1CS trade-offs, see https://servil-software-factory.github.io/blincs-paper/.

**Exactly what is compared.** BLINCS-144 is `BLINCS-BLAKE3-q40-160-hc16-7-7-7-7-14` (`PID = 0x59`). Bonsai is `ZPQ-SHA2-160` in its Regular and Custody modes. Both use 20-byte (160-bit) nodes.

*Need wider nodes? **BLINCS-160** (`PID = 0x5A`) uses 24-byte (192-bit) nodes. Its single-user worst-slot FORS lower bound is 164.68 bits, its Grover node preimages cost Θ(2<sup>96</sup>), and its QROM bounds run to <i>Q</i> = 2<sup>80</sup>.*

**Jump to:** [1. Hash Requirements](#hash-requirements) · [2. Key Overuse](#key-overuse) · [3. Quantum](#quantum-bounds) · [4. Energy & 160-Bit Nodes](#security-levels) · [5. Faults, Sign-Twice & Caches](#faults) · [6. Operational Hazards](#operational) · [7. Two-Stage Subset Selection (`H_SUBSET` & `K_J`)](#slot-selection) · [8. BLAKE3 vs. SHA-2](#primitive-margins) · [9. Scorecard](#scorecard)

---

<a id="hash-requirements"></a>
## 1. What Properties of the Underlying Hash Function Does Each Scheme Require?

**Takeaway:** Across its specified BLAKE3 internal domains, BLINCS-144 keeps every call to one 64-byte block, and its arithmetic WOTS encoder adds no cryptographic assumption.

Both schemes are SPHINCS-style hypertrees that key every tree and chain call with a per-key public seed and a unique address. Both therefore reduce forgery to keyed target-collision resistance (`sm-tcr`), one-wayness, chain pseudorandomness, message binding, and FORS subset resilience. They diverge in how they hash lists, how they encode WOTS digits, and how far their written reductions reach.

### One block per call vs. long lists

BLINCS-144 never hashes a long concatenated list. It folds its 44 WOTS endpoints in 43 binary calls, and folds `K_J` plus its 17 FORS roots in 17 binary calls. Every internal public call fits inside a single 64-byte BLAKE3 compression block: leaves, chain steps, binary nodes, and `KDF_VK` key on the public seed `P`, while `H_SUBSET` keys on the derived verifying-key digest `K_v` (with `P` bound inside `K_v`). Multi-block calls appear only in the two fixed KDF preambles (`KDF_SALT`, `KDF_MSG`) and when streaming messages longer than 64 bytes.

Bonsai keeps its chain steps (`F`) and binary nodes (`NODE`) to one block after precomputing its `PK.seed` midstate. It hashes its FORS roots (`T_k`) and WOTS endpoints (`T_ell`) as concatenated lists instead. Those lists span **4** and **9** post-midstate blocks (10 blocks raw for `T_ell`), and the digit hash `G` takes **2** blocks.

No known attack exploits the longer inputs, because the Custody and BLINCS reductions need only `sm-tcr` on internal tree/endpoint hashes (note Regular mode adds a pruned-placeholder preimage obligation below). History still favors short inputs. Among the widely studied hashes compiled in our non-peer-reviewed [*Symmetric Cryptography Survey*](https://servil-software-factory.github.io/symmetric-cryptography-survey/) (1977–2026):

- Only `MD4` (1990) has suffered a published practical collision inside a single padded compression call (under 56 bytes).
- Every surveyed practical SHA-1 and Panama collision used multi-block inputs.
- On broken MD5, a 1-message-block 64-byte collision still needed a second padding call and cost 2<sup>49.8</sup> (Stevens 2012), compared with 2<sup>24.1</sup> for a 2-block collision (Stevens 2007; later optimizations reach ~2<sup>16</sup>).

### Arithmetic encoding vs. counter grinding

Each scheme must turn a 160-bit target into Winternitz chain digits with a fixed sum. BLINCS-144 does it with Hypercube unranking (`HC16`), a deterministic arithmetic map from 160-bit integers to 44 base-16 digits summing to 219. `HC16` calls no hash function and adds no hardness assumption. Its correctness rests on exact implementation alone.

Bonsai grinds a 32-bit counter (`WOTS+C`). The signer tries `c = 0, 1, ...` until `G(PK.seed, A, V, c)` yields 53 base-8 digits summing to 232, which takes ~4,141 trials per layer on average. Even under adaptive stage-1 `sm-tcr`, a forgery under a different counter `c* ≠ c_can` that reproduces the *same* qualifying `G` output creates a cross-counter second preimage against the honest output (whereas a differing qualifying output falls under the distinct-digit-vector WOTS branch).

The companion paper (`BLINCS_COMPARISON.pdf`, Theorem A.4, written by the BLINCS comparison authors) gives a conditional standard-model reduction for an abstract model of Bonsai Custody. For simplicity, that reduction upper-bounds `G` collisions using keyed collision resistance `cr(G)` on a 160-bit digest—a reduction choice whose generic birthday ceiling is **80 bits** (and weaker at the reduction's virtual-tree runtime ξ<sub>4</sub>), not a proved necessity of Bonsai's design or an actual forgery attack. The reduction also carries an unreduced counter-exhaustion term `Fail_grind` (≪ 2<sup>−1,000,000</sup> under an ideal-`G` heuristic). BLINCS-144's `HC16` avoids a digit hash altogether.

### What BLINCS-144's proofs cover

BLINCS-144 hashes the message (`H_MSG`) and selects the FORS subset (`H_SUBSET`) in two separate steps (§7). It binds the verifying key (`K_v`) and a mandatory 32-byte context (`ctx32`) into every signature. That separation supports author-written reductions in four settings:

- the standard model;
- an ideal-compression classical model (≤ 2<sup>−3.36</sup> at <i>q<sub>c</sub></i> = 2<sup>144</sup>, <i>q<sub>s</sub></i> = 2<sup>40</sup>, messages up to 1 MiB);
- the adaptive multi-user QROM (§3);
- BUFF (`BLINCS144_SECURITY_REDUCTION.pdf` App. B: 80-bit node-collision limit, with DEO/CEO terms depending on total honest compressions; 2<sup>87.5</sup> iid-uniform heuristic MBS candidate scale).

In the BLAKE3 instantiation, three concrete assumptions carry weight. `PRF_PAIR` splits two 20-byte secrets from one 40-byte root XOF output. Raw `H_SALT` and `H_MSG` have no prefix tags and rely on derived 256-bit keys (`K_salt`, `K_1`) for separation. The optional `CtxHash(ctx)` wrapper shares a namespace with raw `ctx32`—producing exact aliases by construction without finding a collision (`CtxHash("") == 0^32`)—and wrapper-only collisions cost 2<sup>128</sup> classically or 2<sup>85.3</sup> quantumly. One key must never mix raw and wrapped contexts.

### Where Bonsai's proofs stop

Bonsai's authors published no whole-scheme proof at the inspected commit (`1e06d5a`). They make no BUFF claim: the two-stage `H_msg` includes the public key, but the core scheme has no context field. For Custody mode, our comparison paper's Theorem A.4 is the only reduction we identified, and it covers EUF-CMA and SUF-CMA for an abstract model of Custody under the conditions above.

Regular mode has two features that block direct application of Theorem A.4:

- **The signer filters slots.** It retries randomizers until `H_msg` lands on a live slot, which happens 1 time in 512 on average. That shifts `H_msg` to a rejection-filtered distribution and demands a new game, `filtered-ITSR`.
- **The verifier does not enforce the live-slot boundary.** A full proof must therefore also bound the inversion of uniform 20-byte pruned placeholders (`pruned-node/v3`) through the multi-block `T` hash, and jointly model the `HMAC` key that derives both randomizers and placeholders.

---

<a id="key-overuse"></a>
## 2. Key Overuse Without Rotation

**Takeaway:** BLINCS-144 lets one key sign 4,096× more messages than Bonsai Custody and 524,288× more than Bonsai Regular—and keeps 13–16 more bits of worst live-slot FORS lower-bound margin at its own limit (6.6 bits above Regular's unconditional random-trial figure).

Every signature opens a few secrets in one FORS slot. Sign too often without rotating the key and slots get reused, eroding security. Two idealized FORS metrics track that erosion: the **worst live-slot lower bound** (Abel, an upper bound on coverage probability—hence a lower bound on its negative logarithm—assuming an adversary targets the single heaviest-loaded live slot) and the **average-slot estimate** (Poisson, for one unfiltered uniform trial; for Regular, this includes the 2<sup>−9</sup> live-slot hit filter because only 2<sup>23</sup> of its 2<sup>32</sup> nominal slots are live).

| Scheme | Rated limit (<i>q<sub>s</sub></i>) | FORS margin at limit (worst live-slot / avg-slot) | After overuse without rotation |
|---|---:|---:|---|
| **BLINCS-144** (`0x59`) | **2<sup>40</sup>** (~1.1 trillion) | **147 b / 180 b** | After **2<sup>44</sup>** signatures (17.6 trillion, 16× limit), the worst-slot lower bound drops to **122 bits** (avg-slot estimate **151 bits**). |
| **Bonsai Custody** | **2<sup>28</sup>** (~268 million) | **135 b / 164 b** | After **2<sup>32</sup>** signatures (4.3 billion, 16× limit), the worst-slot lower bound drops to **113 bits** (avg-slot **141 bits**); by 2<sup>40</sup> (BLINCS-144's limit), worst-slot drops to **9 bits** and avg-slot to **39 bits**. |
| **Bonsai Regular** | **2<sup>21</sup>** (~2.1 million) | **132 b** *(141 b incl. +9 b live-hit)* / **163 b** | After **2<sup>28</sup>** signatures (268 million, Custody's limit), the worst live-slot lower bound drops to **61 bits** *(70 b incl. +9 b live-hit)* (avg-slot **94 bits**). |

Spreading the attack across <i>U</i> = 2<sup>40</sup> independent BLINCS-144 keys at full cap lowers BLINCS-144's worst-slot Abel bound from 147.36 to **134.69 bits**—essentially matching a *single* Bonsai Custody key's 134.68-bit bound at its cap. (All Abel exact-rational floors and adaptive-cap Poisson estimates in this table are checked by `check_comparison_counts.py`.)

---

<a id="quantum-bounds"></a>
## 3. Quantum Security

**Takeaway:** Both schemes use 160-bit nodes, so ideal single-target node inversion has the same query exponent; no apples-to-apples whole-scheme quantum bound is available because only BLINCS-144 has a written QROM reduction.

On single-node inversion, the query scale matches. An idealized single-machine Grover preimage on one 160-bit node takes Θ(2<sup>80</sup>) **sequential** oracle iterations in either scheme. Because Grover parallelizes poorly (Zalka 1999), capping sequential oracle depth at a binding limit <i>T</i> ≤ 2<sup>80</sup> requires Θ(2<sup>160</sup> / <i>T</i><sup>2</sup>) parallel processors, hence Θ(2<sup>160</sup> / <i>T</i>) processor-iterations (far above 2<sup>80</sup>; actual physical area × time also pays routing, memory, and fault-tolerance overhead). An idealized BHT node collision takes 2<sup>53.3</sup> quantum queries, though physical area × time cost is much higher once memory and routing are counted (Bernstein, SHARCS 2009); that same collision query scale applies to `G` in our Custody reduction's `cr(G)` term.

The difference is proof coverage. BLINCS-144 has an author-written adaptive reduction in the compression-QROM (quantum random oracle model, counting quantum ideal-compression queries and classical adaptive signing queries). It is multi-user and covers both EUF-CMA and SUF-CMA. The inspected Bonsai sources contain no QROM reduction.

### BLINCS-144's author-reported QROM bounds

| Setting (`BLINCS144_SECURITY_REDUCTION.pdf`, Thm. 5 & App. D) | Quantum compression queries <i>Q</i> | Forgery probability (EUF/SUF) |
|---|---:|---:|
| One key at cap: <i>U</i> = 1, <i>s</i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1 (Thm. 5) | 2<sup>64</sup> | ≤ 2<sup>−17.36</sup> |
| Same setting | 2<sup>70</sup> | ≤ 2<sup>−5.36</sup> |
| Many keys: <i>U</i> = 2<sup>40</sup>, <i>s</i> = 2<sup>80</sup> (2<sup>40</sup>/key), <i>c</i><sub>max</sub> = 1 | 2<sup>60</sup> | ≤ 2<sup>−12.67</sup> |
| AI-QROM with advice <i>S</i><sub>adv</sub> = 2<sup>64</sup> (<i>U</i> = 1, <i>s</i> = 2<sup>40</sup>, App. D) | 2<sup>48</sup> | ≤ 2<sup>−35.86</sup> |

All three Theorem 5 rows are verified in `check_comparison_counts.py` (the AI-QROM row is certified in `check_blincs144_qrom_ledger.py`). The bound allows quantum ideal-compression queries and classical adaptive signing queries (excluding superposition signing access, leakage, and faults). At <i>U</i> = 1, <i>s</i> = 2<sup>40</sup>, <i>c</i><sub>max</sub> = 1, the leading term becomes vacuous near <i>Q</i> ≈ 2<sup>72.7</sup>.

---

<a id="security-levels"></a>
## 4. Energy Bounds and Why 160-Bit Nodes Still Matter

**Takeaway:** Brute-forcing one 128-bit target stays out of reach on Earth for centuries under illustrative terrestrial energy scenarios, so 160-bit nodes earn their keep against many-target attacks, post-CMOS hardware, and depth-capped quantum search.

This is an illustrative physical scenario—not a formal security lower bound—and because both schemes use 160-bit nodes, it applies equally to both.

### A simple terrestrial energy scenario

A 2026 Bitcoin mining ASIC spends about 7 × 10<sup>−12</sup> J per SHA-256 double-hash nonce trial (~3.5 pJ/compression; used here only as a rough order-of-magnitude hardware yardstick, not the cost of a signature attack trial). At ~20 GW, about 0.1% of world power, 7 pJ per hash buys 2<sup>96.2</sup> hashes per year. The real Bitcoin network, on mixed-efficiency rigs, runs about 2<sup>95.5</sup>.

At that efficiency, 2<sup>128</sup> hashes cost about 2.4 × 10<sup>27</sup> J. That is ~4 million years of today's world energy (6 × 10<sup>20</sup> J/yr), or ~440 years of all sunlight striking Earth.

Now be generous. Grant hardware 100× more efficient and world energy growing 5% per year on abundant fusion. Even ignoring planetary limits, an attacker spending 1% of world energy would need ~250 years of unconstrained exponential growth to reach 2<sup>128</sup> and ~700 years to reach 2<sup>160</sup>—and around year ~185, planetary power already exceeds all sunlight hitting Earth, so waste-heat dissipation caps the curve long before either mark.

So 128 bits already defeats single-target classical brute force on Earth, and 160-bit nodes sit 2<sup>32</sup>× higher.

### Three reasons 160-bit nodes still matter

1. **Many targets share the work.** Where an attacker can test one computation against many targets at once (unkeyed or batchable targets, unlike per-key tweaked tree nodes), spreading a 128-bit target over <i>U</i> = 2<sup>33</sup> to 2<sup>40</sup> targets cuts work per break to 2<sup>95</sup>–2<sup>88</sup>—inside Bitcoin's annual hash footprint today.
2. **CMOS is far from the physical limit.** Assume 10<sup>4</sup> irreversible bit erasures per hash. Then 7 pJ sits ~240,000× above the 300 K Landauer limit (<i>k<sub>B</sub>T</i> ln 2 ≈ 2.87 × 10<sup>−21</sup> J/bit). Cryogenic logic at 4 K lowers Landauer another 75×, and reversible computing has no fixed per-step energy floor. "100× past CMOS" is an engineering guess, not a physical law.
3. **Quantum computers under realistic depth limits (Zalka 1999; Bernstein, SHARCS 2009).** Grover does not halve the *physical* exponent: running <i>P</i> quantum computers in parallel cuts sequential iterations only by √<i>P</i> (Zalka 1999), so finishing inside a binding wall-clock depth cap <i>T</i> ≤ 2<sup><i>n</i>/2</sup> requires Θ(2<sup><i>n</i></sup> / <i>T</i>) processor-iterations (with real hardware adding area, routing, and fault-correction costs; Bernstein, SHARCS 2009 makes the analogous area × time point for collision search). At any binding depth cap <i>T</i>, 160-bit nodes multiply that depth-capped cost by 2<sup>32</sup>× over 128-bit nodes (Θ(2<sup>128</sup> / <i>T</i>) → Θ(2<sup>160</sup> / <i>T</i>))—and still require Θ(2<sup>80</sup>) sequential iterations even with unbounded time.

### What this means for the comparison

Neither scheme wins on single-target brute force or Grover node preimages. The separation lies in hash-property demands (§1), signing budget (§2), faults and caches (§5), operational hazards (§6), and concrete primitives (§8).

---

<a id="faults"></a>
## 5. Glitch / Fault Attacks, "Sign Twice" on Cortex-M33, and Cache Integrity

**Takeaway:** Both schemes share a tree-grafting fault, Bonsai's counter grinding adds a second silent one, and BLINCS-144's defenses range from +0.02 s to a full sign-twice at about 10.6 s on a Cortex-M33.

### Grafting is shared; counter-skip is Bonsai's alone

Both schemes face tree grafting. A glitch alters a lower-layer root during signing. If the serialized lower record reconstructs that same altered root, the signature passes self-verification, and the upper one-time key has signed an altered value. Once a normal signature uses that key too, a second WOTS signature under it has leaked.

Bonsai's grinding adds a second fault. `WOTS+C` searches <i>c</i> = 0, 1, … at every hypertree layer, averaging ~4,141 `G` calls per layer. A glitch that skips the first qualifying counter <i>c</i><sub>0</sub> lands on a later qualifying <i>c</i><sub>1</sub>. The result is a valid signature; once a normal signature under that same key is also released, two distinct digit vectors for the *same* target have leaked. Because the fault lives inside the grinding loop, lower-tree caching (SRCC) cannot block it. This is why Bonsai recommends signing twice.

BLINCS-144's `HC16` has no counter-grinding loop, so there is no counter to skip.

### Side-by-side: defense costs and coverage

| Defense | BLINCS-144 (`0x59`) Cost | Bonsai Cost | Coverage |
|---|---:|---:|---|
| **Pre-release `Verify`** | **+0.3%** (+1,595 comps; +0.02 s M33) | **+0.2%–0.4%** (+688 midstate comps) | Transient errors; misses coherent grafts and misses Bonsai counter-skip |
| **Redundant layer-3 check** | **+17%** (+92.9k comps; +0.90 s M33; 0 B persistent) | *Not sufficient alone* | Blocks top-layer grafting in BLINCS-144 (assuming clean comparison/release; lower layers stay graftable); cannot stop Bonsai counter-skip |
| **Full SRCC** | **−8.5%** (−46.5k comps; −0.45 s M33; +960 KiB flash) | *Not sufficient alone* | Blocks top-layer grafting in BLINCS-144 (requires authenticated flash; lower layers stay graftable); cannot stop Bonsai counter-skip |
| **Sign twice** | **+100%** (+547k comps; **+5.32 s** → 10.6 s M33) | **+100%** (+194k Reg / +302k Cust comps; **+22–24 s** → ~44–48 s Ledger) | Independent transient faults across all layers (grafting + Bonsai counter-skip) |

*(Notes: Percentage changes are compression counts, not measured latency/energy deltas. BLINCS-144 times are modeled on a 100 MHz Cortex-M33 without SIMD; Bonsai Regular times extrapolate single-sign Ledger Nano S Plus ST33K1M5 measurements including USB/host overhead—a distinct chip, not a same-device speed ratio. Full SRCC requires 1.52 × 10<sup>9</sup> one-time setup compressions. In both schemes, sign-twice compares byte-for-byte before release using one `opt_rand`/input with no shared mutable intermediates; common-mode faults or shared poisoned caches still get through.)*

### Top-tree exposure

Fewer top-layer leaves means each top one-time key is hit more often. BLINCS-144 has 16,384 live top leaves (height 14). Bonsai Regular has 512, a 32× higher targeting rate. Bonsai Custody has 65,536, a 4× lower one.

### After a one-time key is reused

A 5,000-pair exact-image sampling run estimates what fraction of new targets a forger can reach once a WOTS key has signed twice. It is a comparative diagnostic, not the conditional expected search work E[1/<i>f</i>].

- **BLINCS-144** (`HC16`, <i>L</i> = 44, Σ = 219): mean reachable fraction **2<sup>−42.8</sup>**, with a 1-SE range of 42.5–43.1 b (verified in `check_comparison_counts.py`).
- **Bonsai** (`WOTS+C`, <i>w</i> = 8, <i>L</i> = 53, Σ = 232): **2<sup>−44.1</sup>** inside its slice, or **2<sup>−56.1</sup>** per raw `G` trial once its 2<sup>−12.0</sup> grinding filter is counted (verified in `check_comparison_counts.py`). Bonsai separately reports ≈ 2<sup>62</sup> post-reuse work.

The trials differ in cost. A Bonsai trial is one cheap `G` call that varies `c` on a fixed lower root. A BLINCS-144 trial must generate a new lower root.

### Which caches sit inside the security boundary

Sibling caches sit outside it in both schemes. Corrupt a sibling node and the result is an invalid path or a denial of service, never a second WOTS target. That covers Bonsai's sibling caches and BLINCS-144's 320 KiB layer-4 cache. The layer-4 cache's `cache[1] == PK.root` check does not authenticate its other 16,382 nodes.

An authoritative SRCC cache sits inside the boundary. If the cache supplies `val_4`, it decides what the top WOTS key signs. Comparison-only root validation fails closed on a mismatch. Authoritative substitution puts cache integrity inside the one-time-key boundary. Authenticate authoritative caches to suite, mode, and key.

---

<a id="operational"></a>
## 6. Operational Hazards: RNG, Rollback, Side Channels, and Large Messages

**Takeaway:** Five deployment issues separate the schemes: power-analysis leakage of the long-lived seed, large-message denial of service in Bonsai Regular, key separation across modes, RNG failure and duplicate messages, and implementation burden.

### Power analysis on the long-lived seed

BLINCS-144's hedged signing mixes fresh randomness into each signature. It diversifies bottom paths probabilistically, but it does not mask the seed `S`. A single FORS build runs **34,816 `PRF_PAIR` calls under the same `S`**, and KeyGen and cache rebuilds add more.

Bonsai is deterministic, which makes an attacker's trace alignment simpler. It can also use an evaluated masked SHA-2/HMAC implementation where a smartcard offers one. Hardware wallets need physical leakage testing of seed derivation in either scheme.

### Large or mutable messages

In Bonsai Regular, only 1 in 512 slots of the hypertree is live. To find a randomizer `R` that lands on a live slot, the signer loops over candidate counters, computes a candidate `R`, and then evaluates the message hash `I = SHA-512(label || R || public key || M)`. Because `R` sits **before** the message `M` inside SHA-512, every new candidate `R` invalidates the hash state and forces the signer to re-hash the entire message `M` from byte 0. On average that takes **~512 candidate `H_msg` evaluations reading all of `M`** per signature—with a geometric tail (about 1% of random-slot trials exceed 2,350 evaluations). For small Zcash transaction digests (32–64 bytes) that is negligible, but for megabyte-scale messages it creates a severe signer-side denial-of-service risk and forces the signer to keep `M` completely immutable across hundreds of reads so an attacker cannot swap bytes between passes (a time-of-check to time-of-use, or TOCTOU, bug).

BLINCS-144 has no live-slot filter, so it reads raw `M` exactly twice (or three times with pre-release self-verification), regardless of message size. Verification is single-pass in both schemes. In either scheme, bind authorization and signing to one immutable snapshot of `M`, and cap message size before signing.

### Key separation across modes

Bonsai's key generation (`docs/spec.md` §4) derives `SK.seed` and `SK.prf` via `HMAC-SHA-512` with a `mode` byte (`0` for Regular, `1` for Custody), so the secret seeds are separated across modes even if derived from the same master inputs. Its spec separately requires the public seed `S` to be independent for every key; violating that rule shares `S` across modes. BLINCS-144 enforces a parallel rule: never pair one secret seed `S` with two distinct `pk_seed` values. In either scheme, domain-separate key derivation by suite, mode, and wallet key path.

### RNG failure, rollback, and duplicate messages

Bonsai wins on randomness. Signing needs no RNG, so it has no signing-RNG availability failures. `SK.seed` is separated from `SK.prf`. A duplicate-message retry emits identical bytes and discloses no new FORS secrets. A hedged BLINCS-144 retry of the same message ordinarily discloses a fresh FORS subset.

BLINCS-144 handles RNG failure as follows:

- **Silent failure.** With a stuck or reverted RNG, it degrades to secret-keyed determinism: `R = H_SALT(KDF_SALT(S; v, opt_rand, ctx32); M)`.
- **Reported failure.** Under Algorithm 2, an explicit CSPRNG error during a hedged call requires an abort (`⊥`), never a silent fallback; deterministic signing (`opt_rand = 0^32`, or an explicit constant passed to `Sign_internal`) is selected before invocation, not as recovery from a failed CSPRNG call. KeyGen must always abort on CSPRNG error.
- **Documented options.** The spec (§§7.1–7.2) covers deterministic `opt_rand = 0^32` and an optional persisted 32-byte host seed pool. The pool must be re-seeded after `fork()` or VM restore.

A VM snapshot rollback cannot force a WOTS key to sign a second distinct target in either scheme, because both are stateless (slots and upper keys recur by design, but honest execution always signs the same canonical target). Uncoordinated clones do share one signing cap, and there the budgets differ: 2<sup>40</sup> against 2<sup>21</sup> or 2<sup>28</sup>.

### Implementation and consensus TCB

BLINCS-144 needs exact 160-bit `HC16` rank/peel arithmetic. SNARK circuits must range-check that the rank stays below 2<sup>160</sup> without wrapping. The row-43 SHA-256 digest authenticates only the ROM table.

Bonsai avoids multi-precision unranking. In exchange it adds 159-bit digit packing, high-bit and sum checks, and Regular's pruned-node logic. It also needs two hash algorithms, SHA-256 and SHA-512, with midstate key binding in circuits.

Cold KeyGen and cache rebuild costs:

| Scheme | Cost |
|---|---:|
| BLINCS-144 | **11.89M** BLAKE3 compressions |
| Bonsai Regular | **222k** mixed SHA-2 compressions |
| Bonsai Custody | **28.44M** mixed SHA-2 compressions |

---

<a id="slot-selection"></a>
## 7. Two-Stage Subset Selection (`H_SUBSET` and Retraction of the `K_J` Argument)

**Takeaway:** The genuine security difference here is BLINCS-144's single-block `K_v`-keyed finalization (`H_SUBSET`), **not** its per-slot key `K_J`; an audit triggered by [Issue #13](https://github.com/servil-software-factory/blincs-paper/issues/13) showed that `K_J` withholding and `"R segregation"` add no provable or practical security advantage over a public single-block finalizer.

### What BLINCS-144 (`0x59`) actually does

Each slot `J` in [0, 2<sup>42</sup>) has a committed 160-bit value `K_J = PRF_KEY(S; J)` stored as leaf 0 of the 18-input `H_COMMIT_NODE(0A)` fold, beside the 17 FORS roots, and carried in the signature. Signing derives the FORS indices in two stages:

1. **Hash the message.** `K_1 = KDF_MSG(K_v; R, ctx32)`, then `mu = H_MSG(K_1; M)`, then `J = low_42(mu)`.
2. **Finalize the FORS subset.** `X = H_SUBSET(K_v; le64(J) || K_J || mu)` (a single 64-byte BLAKE3 compression keyed by `K_v`).

### What actually helps—and what does not (retraction of earlier `K_J` claims)

- **What does *not* help (`K_J` withholding and `"R segregation"` — retracted):** Earlier versions of this document and Issue #9 argued that keeping `K_J` secret until slot `J`'s first signature improves adaptive QROM / AI-QROM bounds and that excluding `R` from `H_SUBSET`'s direct input strengthens security. Both claims were unsupported and are retracted:
  - No bound in `BLINCS144_SECURITY_REDUCTION.pdf` uses the secrecy of `K_J` (Theorem 5's relocation uses fresh 256-bit `mu`, its coverage bound takes the worst slot over all users/addresses with zero pre-visit discount, and Appendix D's advice resistance comes from `PK.seed` salting and the clean `K_v`-keyed slice).
  - Because an untouched slot has zero opened FORS leaves (`p(0) = 0`), any slot where a FORS subset forgery is possible has already been signed at least once—at which point `K_J` is public on the wire.
  - Excluding `R` as a direct field of `H_SUBSET` carries no security content either, since `R` reaches `H_SUBSET` through `mu` and can be ground just as in SPHINCS+ or Bonsai.
  - Meanwhile, `K_J` costs 20 bytes on the wire and forces a bespoke standard-model game (`u-tsr`) instead of published `ITSR`.
- **What *does* help (single-block `K_v`-keyed finalization):** Keeping FORS index selection in a separate single-block compression keyed directly by `K_v` (rather than reading indices directly from multi-block `H_MSG` output `mu`) gives two real properties:
  1. **Defense-in-depth against weakened multi-block `H_MSG`:** Bit-steering or graded near-collisions on multi-block `H_MSG` do not steer the FORS indices `X` (they stay all-or-nothing behind a fixed-key single-block compression).
  2. **Syntactic per-user attribution in multi-user QROM and AI-QROM:** Because `H_SUBSET` keys directly on `K_v` rather than a message-derived chaining value `K_1`, the BBBV coverage proof avoids a factor-`U` union-mask loss across `U` users and keeps FORS coverage inside Appendix D's clean slice.
- *(Note on future simplification: dropping `K_J` and `PRF_KEY` while having `H_SUBSET(K_v; mu)` output **both** `(J, X)` jointly would preserve both real benefits, eliminate `u-tsr` in favor of published `ITSR`, insulate `J` as well as `X` from multi-block `H_MSG` bit-steering, and let the existing BBBV proof earn the tighter average-slot density directly.)*

### Bonsai: direct `H_msg` without a separate finalizer

Both Bonsai modes evaluate `H_msg(R, PK.seed, PK.root, M)` directly (two-stage SHA-512), outputting both the slot `J` and the FORS indices from that same multi-block message hash. In Regular mode, the signer additionally rejection-samples `R` (~512 trials on average) until `J` lands in the live 1/512 subset, which is the filter whose proof cost §1 describes.

---

<a id="primitive-margins"></a>
## 8. Concrete Hash Primitives: BLAKE3 vs. SHA-256 + SHA-512

**Takeaway:** BLINCS-144 rests on one primitive (BLAKE3) and Bonsai on two (SHA-256 and SHA-512); none has a full-round break, BLAKE3 has the larger unbroken round fraction today, SHA-2 has the longer deployment record, and reduced-round figures do not establish a full-primitive security ordering in either direction.

No full-round collision or preimage attack exists on any of the three. Below we track how far reported reduced-round attacks reach while staying strictly cheaper than brute force in `time × memory` (where 256-bit collisions use 2<sup>128</sup> and preimages use 2<sup>256</sup>; note that several 2026 entries are preprints or AI-adjudicated competition submissions, not yet peer-reviewed):

- **BLAKE3:** **71%** unbroken (no reported ordinary collision under these criteria reaches 3 rounds).
- **SHA-512:** **51%** unbroken.
- **SHA-256:** **39%–41%** unbroken, after attacks advanced 10–11 steps in 2024–2026.

These percentages track attack progress inside each family. They do not rank one full primitive above another.

### Rounds and steps are different units

BLAKE3 runs 7 rounds where BLAKE2s ran 10, and SHA-256 runs 64 steps. The counts are not comparable. One BLAKE3 round mixes all 16 state words through two full parallel quarter-round layers, which equals two ChaCha rounds. One SHA-256 step updates two of eight state words.

BLAKE3's round count was trimmed from documented headroom. NIST judged BLAKE, the SHA-3 finalist two generations before BLAKE3, to have a **"very large security margin"**. It said BLAKE's cryptanalysis **"appears to have a great deal of depth"** (*Third-Round Report of the SHA-3 Competition*, NISTIR 7896, Nov. 2012, p. 5). BLAKE2 and then BLAKE3 cut rounds from that margin.

### Reduced-round attack frontier (`time × memory` below brute force)

"Std.-IV" means the standard initial value. "SFS" means semi-free-start, where the attacker chooses the IV.

| Primitive (total, year) | Best reach | Unbroken margin |
|---|---|---|
| **SHA-256** (64 steps, 2001) | **38 steps:** executed 2-block std.-IV collision (53 GPU-hr). **39 steps:** 2-block std.-IV collision in 1 MiB memory (2<sup>98.7</sup>). **39 steps:** practical SFS collision. **20 steps:** executed padded preimage (2<sup>46.6</sup>) | **39%–41%** (25–26 of 64 steps) |
| **SHA-512** (80 steps, 2001) | **28–29 steps:** practical std.-IV collision. **39 steps:** practical SFS collision, and std.-IV collision estimate (2<sup>101</sup>, low memory) | **51%** (41 of 80 steps; 64%–65% vs. executed std.-IV) |
| **BLAKE3** (7 rounds, 2020) | **2 rounds:** claimed multi-chunk ordinary collision (2<sup>54.0</sup>, under 1 MiB memory, `blake3-r2`). **No attack reaches 3 rounds** | **71%** (5 of 7 rounds; 64% if 2.5-round BLAKE-256 transfers) |
| **BLAKE2s / 2b** (10 / 12 rounds, 2012) | **2.5 rounds:** std.-IV collision, inherited from BLAKE; flat for 14 years | **75%** (2s) / **79%** (2b) |
| **BLAKE-256 / 512** (14 / 16 rounds, 2008) | **2.5 rounds:** std.-IV collision from the SHA-3 competition; flat for 15 years. **1.5 rounds:** efficient preimage | **82%** (-256) / **84%** (-512) |
| **ChaCha20** (20 rounds, 2008) | **7.5 rounds:** key recovery via bit puncturing, negligible memory; +0.5 round in 17 years | **63%** (12.5 of 20 rounds) |
| **Salsa20** (20 rounds, 2005) | **8.5 rounds:** key recovery in 2<sup>245.8</sup>, negligible memory; +0.5 round in 17 years | **58%** (11.5 of 20 rounds) |

### Trajectory and sources

**SHA-256 is moving fast.**

- 28 practical steps stood for eleven years (Mendel et al., EUROCRYPT 2013).
- 31 practical steps (Li et al., ASIACRYPT 2024).
- 37 steps (Zhang et al., LNCS 2026).
- **38 steps executed** (Goldzweig, ePrint 2026/2913).
- **39 steps in 1 MiB memory** at 2<sup>98.7</sup> (Porechna et al., `arXiv:2611.38903`, Nov. 2026). HashSmash lists an exploratory 2<sup>93.8</sup> across 408 SHA-256 submissions.
- 20-step practical padded preimages (Wain, `arXiv:2611.00512`, Nov. 2026).

**SHA-512 follows.**

- Practical SFS collisions reached 39 steps (Dobraunig, Eichlseder & Mendel, ASIACRYPT 2015).
- Practical std.-IV collisions reached 28–29 steps (Li, Liu & Wang, EUROCRYPT 2024; LNCS 2025).
- Porechna et al. (`arXiv:2611.38903`, preprint) cut 39-step std.-IV collisions to 2<sup>101</sup> (vs. 2<sup>256</sup> generic SHA-512 birthday).

**The `Salsa20 -> ChaCha20 -> BLAKE -> BLAKE2 -> BLAKE3` lineage is flat.**

- Key recovery on the parent ciphers advanced +0.5 round in 17 years (Flórez-Gutiérrez & Todo, EUROCRYPT 2025; Dey et al., ToSC 2025).
- BLAKE-256/512 collisions have stalled at 2.5 rounds since the SHA-3 competition (unchanged for 15+ years). The 1.5-round preimage is from Aumasson et al., FSE 2010.
- BLAKE3's 1-round and 2-round HashSmash tracks drew 272 submissions (submission volume is not an independent scrutiny count). No reported ordinary collision reaches 3 rounds. See [`blake3-r2`](https://github.com/Layr-Labs/hash-smash/tree/submissions%2Fa964d3b0-2139-44f0-86d9-04bc8ac8a6f2/lanes/exploratory/candidates/blake3-r2).

**The trade-off.** SHA-256 and SHA-512 bring 25 years of standalone scrutiny and silicon instructions (SHA-NI, ARMv8 SHA2; note SHA-256 instructions do not automatically accelerate SHA-512). BLAKE3, published in 2020, brings fewer years of standalone scrutiny, single-primitive exposure, and a wider, flatter unbroken fraction today. Neither evidence set implies a full-primitive break or ordering.

---

<a id="scorecard"></a>
## 9. Compact Security Scorecard

**Takeaway:** At the same 160-bit node width, BLINCS-144 leads on signing cap, overuse margin, proof coverage, and fault surface, while Bonsai leads on SHA-2 deployment history, Custody top-tree width, and duplicate-message determinism.

| Security Dimension | BLINCS-144 (`0x59`) | Bonsai Custody | Bonsai Regular |
|---|---|---|---|
| **Node width / ideal Grover query scale** | 160 b / Θ(2<sup>80</sup>) | 160 b / Θ(2<sup>80</sup>) | 160 b / Θ(2<sup>80</sup>) |
| **Signing cap (<i>q<sub>s</sub></i>)** | **2<sup>40</sup>** | 2<sup>28</sup> | 2<sup>21</sup> |
| **Worst live-slot FORS at cap (Abel)** | **147.36 b** | 134.68 b | 131.80 b *(140.80 b with +9 b live-hit filter)* |
| **Avg-slot FORS at cap (Poisson)** | **180.20 b** | 163.52 b | 162.76 b *(filtered)* |
| **Endpoint hashes (post-midstate)** | **1 block** (binary fold) | 4 (`T_k`) / 9 (`T_ell`) blocks | 4 (`T_k`) / 9 (`T_ell`) blocks |
| **WOTS encoding / fault mechanisms** | Deterministic `HC16` / **grafting** | Grinded `WOTS+C` / **grafting + counter-skip** | Grinded `WOTS+C` / **grafting + counter-skip** |
| **Top-tree live leaves** | 16,384 | **65,536** | 512 |
| **Signing randomness / BUFF** | **Hedged** (deterministic opt-out) / **Author-analyzed App. B (80 b node-collision limit)** | Deterministic / no BUFF claim | Deterministic / no BUFF claim |
| **Reductions (all unreviewed)** | Author-written classical + QROM (EUF/SUF) | Comparison-author abstract standard-model Thm. A.4 (80-bit `cr(G)` term) | None identified |
| **Primitives** | **BLAKE3** (1) | SHA-256 + SHA-512 (2) | SHA-256 + SHA-512 (2) |
| **Sign twice on embedded MCU** | **≈ 10.6 s** (modeled 100 MHz M33, no SIMD; +5.32 s) | — | **~44–48 s** (extrapolated Ledger Nano S Plus; +22–24 s) |

*(For signature sizes, verification/signing speeds, cache sizes, and R1CS comparisons, see https://servil-software-factory.github.io/blincs-paper/.)*
