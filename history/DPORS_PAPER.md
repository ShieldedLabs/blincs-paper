# D-PORS-PURE: Unrouted Fixed-Length Stateless Hash-Based Signatures on BLAKE3

**Version:** 3.0-draft (pre-implementation design paper; three adversarial review rounds so far, the third returned "major revision" and its unresolved items are listed in §8)
**Budget:** $q_s \le 2^{40}$ signatures per key
**Primitive:** keyed BLAKE3 (`BLAKE3_KEYED_HASH`, 32-byte key); one call reads 64 output bytes

---

## Abstract

`D-PORS-PURE` is a stateless hash-based signature design with a fixed-length signature, no rejection loop, no counter grinding, and no proof of work. The signer picks a hypertree leaf $J$ at random instead of deriving it from the message under a global key, so there is no routing hash and the leaf-occupancy analysis is a balls-in-bins calculation that does not involve BLAKE3. Each leaf has its own 16-byte subset key $K_J$, derived from the secret seed and independent of the few-time tree's root; the leaf commits to both. Hypertree layers sign with a constant-sum Winternitz encoding (`WOTS-CS*`) that needs no checksum chains and no counter.

No step of the analysis uses collision resistance of BLAKE3. The scheme does rely on a subset-resilience assumption (`MT-r-TSR`, defined in §4.2) in addition to the usual tweaked preimage and second-preimage properties and a randomized target-collision property for the message hash.

The flagship suite `DPORS-42-S` has a 5,142-byte signature, a 32-byte verifying key, and a 32-byte secret seed. Signing costs 1,460,014 BLAKE3 compressions in the worst case including a mandatory self-verification; verifying costs at most 2,545. For one key at full budget, with a uniform leaf schedule and an ideal subset function, the probability that a single fresh subset trial is covered by previously opened values is at most $2^{-130.49}$.

**What this paper does not claim.** It does not contain a proved end-to-end security theorem for the scheme, and it gives no "bits of security" figure for the whole scheme. It contains (i) exact occupancy bounds, (ii) a search bound in a static experiment, (iii) a machine-checked classification of verifying forgeries into primitive-level events, and (iv) a description of reductions with their target counts. An adaptive proof, classical or quantum, is open. Nothing has been implemented; all timings are extrapolations from compression counts.

---

## Status of every claim

| Claim | Status | Evidence |
|---|---|---|
| `WOTS-CS*` parameters, minimality of $L$ and $V$, arithmetic widths, wire sizes, compression counts, multiproof ceiling on small trees | Checked by exact integer arithmetic | `verify_dpors_math.py` |
| Occupancy bounds $B_U$ for all listed $U$ and over-budget $q_s$; every printed value is a floor to 0.01 bit computed in integers and asserted | Checked by exact rational arithmetic | `verify_dpors_math.py` |
| Antichain property; constructive unranking with proved inverse; $2^{128} \le$ slice size for five bases; multiproof reducer ends at `[0]` and uses at most $A_{\max}$ siblings; Merkle, WOTS, and PORS divergence extractors; classification of a verifying forgery | Machine-checked (Lean 4.36.0, core library only, no `sorry`, no warnings, 33 axiom reports listing only `propext`, `Classical.choice`, `Quot.sound`) | `DporsPure.lean` |
| Reductions, simulators, target counts, static search lemma | On-paper arguments at the level of detail given in §4 | this paper |
| Adaptive classical or quantum security proof; BLAKE3 cryptanalysis | **Open, not claimed** | §4.6 |
| Any implementation, wall-clock time, RAM high-water mark, side-channel measurement | **Not done** | §7 |
| Over-budget attacker cost estimate (§5.4) | Rough floating-point estimate, not a bound | §5.4 |

---

## 1. Design

### 1.1 Mechanisms

1. **Unrouted leaf.** The signer derives a salt $R$ and a leaf index $J \in [0, 2^b)$ from its secret seed, optional fresh randomness, a context, and the message. The verifier reads $J$ from the signature. There is no public function mapping messages to leaves.
2. **Decoupled subset key.** $K_J = \mathsf{PRF\_KEY}(\mathsf{sk\_seed}, J)$ is 16 bytes, sent in the signature, and authenticated because the leaf signs $\mathsf{H\_COMMIT}(J, K_J, \mathsf{root_{PORS}})$. Because $K_J$ does not depend on the PORS tree, the signer knows the opened subset before building the tree and can build it in one pass.
3. **Total subset sampler.** The subset is $z = X \bmod \binom{N}{k}$ for a 512-bit value $X$, unranked into a sorted $k$-subset. There is no rejection. Each subset has probability at most $\lceil 2^{512}/C \rceil / 2^{512}$ with $C = \binom{N}{k}$; the relative excess is below $2^{-310}$.
4. **Fixed-length multiproof.** A sorted $k$-subset of a height-$H$ tree needs at most
   $A_{\max}(H,k) = k(H - \lceil \log_2 k\rceil) + (2^{\lceil \log_2 k\rceil} - k)$
   sibling hashes. The signature always carries $A_{\max}$ slots; unused slots must be zero and the verifier rejects otherwise.
5. **Constant-sum Winternitz (`WOTS-CS*`).** A 128-bit value is mapped to the element of that rank in the set $\{v \in [0,w)^L : \sum v_c = V\}$, with $V$ the smallest sum for which the set has at least $2^{128}$ elements. Two distinct vectors of equal sum cannot dominate each other, so no checksum is needed. The verifier walks exactly $V$ chain steps.
6. **Single secret, fixed context, message last.** One 32-byte `sk_seed` keys all secret calls; the calls are separated by a tag byte. The context is a fixed 32-byte string `ctx32`. In every call that takes the message, the message is the last field and starts on a 64-byte block boundary.
7. **Self-verification.** The signer verifies each signature before releasing it. §5.2 states exactly which faults this does and does not catch.

### 1.2 Keys

| Name | Size | Meaning |
|---|---:|---|
| `sk_seed` | 32 B | the only secret |
| `pk_seed` | 16 B (`vk32`) or 32 B (`-vk48`) | public random value fixed at key generation; separates this key's public hash calls from other keys' |
| `root` | 16 B | root of the top Merkle tree; commits to every leaf of the hypertree |
| `vk` | 32 B or 48 B | `pk_seed ‖ root` |
| `pk_key32` | 32 B, not stored | `pk_seed` in BLAKE3's key slot: `pk_seed ‖ 0^16` for `vk32`, `pk_seed` itself for `-vk48` |

### 1.3 Randomness

`opt_rand` is 32 bytes supplied by the caller. The specification places no requirement on its source. A caller with a process-local stateful generator (as in the Signet code base) may draw `opt_rand` from it, and may draw it before the message is known. A caller without a generator passes `0^32`; test vectors use this.

Because `opt_rand` is hashed together with `sk_seed`, `ctx32`, and the message, the consequences of a bad `opt_rand` are limited; §5.1 lists them.

---

## 2. Parameters and wire format

### 2.1 `WOTS-CS*` instances

| Name | $w$ | $L$ | wire | $V$ | signer sum $S$ | key-gen compressions | verify compressions |
|---|---:|---:|---:|---:|---:|---:|---:|
| `W64-CS*` | 64 | 23 | 368 B | 569 | 880 | 1,467 | 575 |
| `W80-CS*` | 80 | 22 | 352 B | 648 | 1,090 | 1,755 | 654 |
| `W128-CS*` | 128 | 20 | 320 B | 916 | 1,624 | 2,556 | 922 |
| `W160-CS*` | 160 | 19 | 304 B | 1,163 | 1,858 | 3,036 | 1,168 |
| `W1024-CS*` | 1024 | 14 | 224 B | 6,180 | 8,142 | 14,333 | 6,184 |

$L$ is the least length for which the middle slice has $2^{128}$ elements; $V$ is the least sum with that property for that $L$. Both are checked by the script. The Lean file proves $2^{128} \le$ slice size for all five rows inside the kernel.

### 2.2 Suites

All counts are for a 64-byte message. "Sign" is the worst case: it includes the self-verification at its own worst case (a multiproof using all $A_{\max}$ slots). A typical signature costs slightly fewer compressions.

| Suite | `pid` | $(b, H_p, k, A_{\max})$ | layers (height : base) | wire | signer cache | sign (worst) | verify (worst) | key generation |
|---|---:|---|---|---:|---:|---:|---:|---:|
| `DPORS-42-S` | `0x41` | (42, 17, 13, 172) | 8:64, 8:64, 8:64, 18:64 | 5,142 B | 4 MiB | 1,460,014 | 2,545 | 384,827,391 |
| `DPORS-42-C` | `0x42` | (42, 17, 13, 172) | 8:64, 7:160, 7:128, 20:80 | 5,014 B | 16 MiB | 1,425,946 | 3,564 | 1,841,299,455 |
| `DPORS-42-L` | `0x43` | (42, 17, 13, 172) | 8:64, 7:80, 7:80, 7:80, 13:1024 | 5,318 B | 128 KiB | 1,409,245 | 8,966 | 117,424,127 |
| `DPORS-42-MU` | `0x44` | (42, 17, 14, 184) | 8:64, 8:64, 8:64, 18:64 | 5,350 B | 4 MiB | 1,460,028 | 2,559 | 384,827,391 |
| `DPORS-48-16TSR` | `0x45` | (48, 17, 14, 184) | 8:64, 8:64, 7:64, 7:64, 18:80 | 5,798 B | 4 MiB | 1,461,184 | 3,219 | 460,324,863 |

`DPORS-42-S` is the proposed flagship. The others exist to show the trade-offs: `-C` trades cache and verification time for 128 bytes, `-L` shows a small cache, `-MU` adds one opened value for many-user deployments, `-48-16TSR` is a reference point with a larger leaf space. §6 recommends not carrying all five forward.

The subset-coverage bounds for these suites are in §4.4.

### 2.3 Signature layout

$$\mathsf{sig} = R\,(16) \,\|\, J\,(6,\ \text{little-endian}) \,\|\, K_J\,(16) \,\|\, \mathsf{pors\_sk}\,(16k) \,\|\, \mathsf{pors\_auth}\,(16 A_{\max}) \,\|\, \big(\mathsf{wots}_\ell\,(16 L_\ell) \,\|\, \mathsf{auth}_\ell\,(16 h_\ell)\big)_{\ell = 0}^{d-1}$$

For `DPORS-42-S`: $38 + 16(13 + 172) + 16\cdot 42 + 4 \cdot 368 = 5{,}142$ bytes.

**Leaf addressing.** Layer 0 uses the low $h_0$ bits of $J$ as the leaf within its tree and the remaining bits as the tree index; each higher layer repeats this on the remaining bits.

**Multiproof order.** `pors_sk[i]` belongs to the $i$-th smallest opened index. At each height from the leaves up, scan the current sorted list of node indices left to right. If a node has an even index and the next node is its right sibling, hash the pair and consume no sibling from `pors_auth`. Otherwise read the next 16 bytes of `pors_auth` as the sibling. Siblings therefore appear grouped by height, lowest height first, left to right within a height. The Lean file proves this reducer keeps the list sorted, ends at the single index 0, and consumes at most $A_{\max}$ siblings.

**Checks a verifier must make.** Exact length; $J < 2^b$; the sampled subset is strictly increasing and in range (true by construction of the sampler, but checked); the number $m$ of consumed siblings is at most $A_{\max}$; every byte of `pors_auth` after the $m$-th sibling is zero; the recomputed top root equals `vk.root`.

**`WOTS-CS*` conventions.** The 16-byte value being signed is read as a little-endian integer $x < 2^{128}$ and mapped to the vector of lexicographic rank $x$, most significant coordinate first. Chain $c$ starts at secret value $\mathsf{sk}_c$; the signer releases the value after $(w-1) - v_c$ steps; the verifier applies $v_c$ more steps, numbered $(w-1)-v_c, \dots, w-2$. Secret chain starts come in pairs from one `PRF_PAIR` call; when $L$ is odd the second half of the last pair is discarded.

---

## 3. Specification

### 3.1 Hash calls

Every call is `BLAKE3_KEYED_HASH(key, input)`. Outputs are truncated to 16 bytes unless stated. `pid` is the one-byte suite identifier; the second byte is a tag naming the call's role. Integers are little-endian.

| Tag | Name | Key | Input | Output | Who |
|---:|---|---|---|---|---|
| `0x01` | `PRF_PAIR` | `sk_seed` | `pid ‖ 01 ‖ layer(1) ‖ role(1) ‖ tree(8) ‖ leaf(4) ‖ pair(4) ‖ 0^12` | two 16-byte secrets | signer |
| `0x02` | `PORS_LEAF` | `pk_key32` | `pid ‖ 02 ‖ 0^2 ‖ J(8) ‖ idx(4) ‖ sk(16)` | 16 B | both |
| `0x03` | `CHAIN_STEP` | `pk_key32` | `pid ‖ 03 ‖ layer(1) ‖ chain(1) ‖ tree(8) ‖ leaf(4) ‖ step(2) ‖ 0^2 ‖ value(16)` | 16 B | both |
| `0x04` | `WOTS_OTK` | `pk_key32` | `pid ‖ 04 ‖ layer(1) ‖ 0 ‖ tree(8) ‖ leaf(4) ‖ tops(16L)` | 16 B | both |
| `0x05` | `NODE` | `pk_key32` | `pid ‖ 05 ‖ layer(1) ‖ height(1) ‖ tree(8) ‖ idx(4) ‖ left(16) ‖ right(16)` | 16 B | both |
| `0x06` | `KDF_SALT` | `sk_seed` | `pid ‖ 06 ‖ 0^14 ‖ pk_seed[0..15] ‖ ctx32(32)` then `opt_rand(32)` | `K_salt` (32 B) | signer |
| — | `H_SALT` | `K_salt` | `M` | `R(16) ‖ J_raw(6)` | signer |
| `0x09` | `KDF_MSG` | `pk_key32` | `pid ‖ 09 ‖ 0^14 ‖ R(16)` | `K_msg` (32 B) | both |
| `0x07` | `H_MSG` | `K_msg` | `pid ‖ 07 ‖ 0^2 ‖ J(8) ‖ root(16) ‖ 0^4 ‖ ctx32(32)` then `M` | $\mu$ (32 B) | both |
| `0x0B` | `PRF_KEY` | `sk_seed` | `pid ‖ 0B ‖ 0^22 ‖ J(8)` | $K_J$ (16 B) | signer |
| `0x0A` | `KDF_SUB` | `pk_key32` | `pid ‖ 0A ‖ 0^6 ‖ J(8) ‖ K_J(16)` | `K_sub` (32 B) | both |
| `0x08` | `H_SUBSET` | `K_sub` | `pid ‖ 08 ‖ 0^2 ‖ J(8) ‖ μ(32)` | 64 B | both |
| `0x0C` | `H_COMMIT` | `pk_key32` | `pid ‖ 0C ‖ 0^6 ‖ J(8) ‖ K_J(16) ‖ root_PORS(16)` | 16 B | both |

The PORS tree for leaf $J$ uses `NODE` with layer byte `0xFF` and `tree = J`.

Notes on this table:

- **Why `ctx32` appears in both `KDF_SALT` and `H_MSG`.** The verifier never runs `KDF_SALT` or `H_SALT`; it has no secret. `H_MSG` is the call that binds the context for the verifier. Including `ctx32` in `KDF_SALT` makes the salt and leaf differ across contexts even when `opt_rand` is constant.
- **Why the salt is derived in two calls.** Everything except the message goes into `KDF_SALT`, which is a complete hash call and can be finished before the message exists. `H_SALT` is then a keyed hash of the message alone. An earlier draft concatenated a static block, an `opt_rand` block, and the message in one call. That does not achieve the intended precomputation with the standard BLAKE3 incremental interface, which holds back the most recent full block until more input arrives (in case it is the last block), so the `opt_rand` block would be compressed only after the first message byte. The two-call form has the same total cost for a 64-byte message (three compressions) and leaves one compression after the message arrives.
- **Message alignment.** In `H_SALT` the message starts at offset 0; in `H_MSG` it starts at offset 64. An implementation can hash the caller's buffer in place.
- **Fixed context.** `ctx32` is exactly 32 bytes; unused means all zero. There is no length field and no length error. An application with a longer label must map it to 32 bytes itself; if it does so by hashing, distinctness of contexts then rests on that hash, which is outside this specification.
- **`H_SUBSET` output.** The 64 bytes are the first 64 bytes of BLAKE3's extended output, which come from a single compression. This uses the second half of that compression's output, which ordinary 32-byte BLAKE3 digests do not expose.
- **`H_SALT` has no tag bytes.** Its key `K_salt` is used for nothing else.
- **`pk_key32` for `vk32` is not a uniform 256-bit key**: its last 16 bytes are zero. `KDF_MSG` and `KDF_SUB` are keyed with a public value, so their outputs are not pseudorandom-function outputs in the usual secret-key sense. §4.2 states the assumption on the composed functions directly rather than deriving it.

**Compression counts** for a 64-byte message: `KDF_SALT` 2, `H_SALT` 1, `KDF_MSG` 1, `H_MSG` 2, `PRF_KEY` 1, `KDF_SUB` 1, `H_SUBSET` 1, `H_COMMIT` 1, `WOTS_OTK` $\lceil (L+1)/4 \rceil$, all others 1. Opening $k$ leaves with $m$ siblings costs $k$ `PORS_LEAF` and $k + m - 1$ `NODE` calls.

### 3.2 Subset sampler

Read the 64 output bytes of `H_SUBSET` as a little-endian integer $X$. Let $z = X \bmod \binom{N}{k}$. For $i = 0, \dots, k-1$, with $r = k-1-i$ and `start` initially 0: find the smallest $s \ge$ `start` such that $\binom{N-1-s}{r+1} < \binom{N-\text{start}}{r+1} - z$; subtract $\binom{N-\text{start}}{r+1} - \binom{N-s}{r+1}$ from $z$; output $s$; set `start` to $s+1$.

**Arithmetic width.** This is separate from the Winternitz unranking. Computing $\binom{2^{17}}{k}$ by the multiply-then-divide recurrence produces intermediates of 193 bits for $k = 13$ and 206 bits for $k = 14$, so 192 bits do not suffice for this recurrence and a 256-bit container does. The Winternitz inclusion–exclusion sums fit in 143 bits when positive and negative terms are accumulated separately (a single negative term can exceed the leading positive term, so a running unsigned difference is wrong).

**Cost.** One compression produces $X$, but the sampler also performs a 512-bit reduction and about $17k$ binomial evaluations in multiword arithmetic. That work is not counted in any compression figure in this paper and is unmeasured.

### 3.3 Signing

1. `K_salt ← KDF_SALT(sk_seed; pk_seed, ctx32, opt_rand)`. May be done before the message is available.
2. `(R, J_raw) ← H_SALT(K_salt; M)`; $J$ is the low $b$ bits of `J_raw`.
3. `K_msg ← KDF_MSG(pk_key32; R)`; $\mu \leftarrow$ `H_MSG(K_msg; J, root, ctx32, M)`.
4. $K_J \leftarrow$ `PRF_KEY(sk_seed; J)`; `K_sub ← KDF_SUB(pk_key32; J, K_J)`; $S \leftarrow$ sampler applied to `H_SUBSET(K_sub; J, μ)`.
5. Build the PORS tree of leaf $J$ in one pass over its $2^{H_p}$ leaves, recording the $k$ opened secrets and the required siblings; obtain `root_PORS`.
6. `c ← H_COMMIT(pk_key32; J, K_J, root_PORS)`.
7. Sign `c` up the hypertree: for each layer but the top, build that layer's Merkle tree of `WOTS-CS*` keys; for the top layer use the cached tree.
8. Run `Verify` on the result. Release the signature only if it accepts.

**Repeated inputs.** The same `(sk_seed, ctx32, opt_rand, M)` always yields the same signature.

**One-pass tree build.** The signer holds a stack of at most $H_p$ pending node hashes (272 bytes at 16 bytes each). This figure is only the stack. The signer also holds the subset, per-height output offsets (computed from the subset by running the index reducer of §2.3 before the pass), the output buffer, hash state, and the big-integer temporaries. Appending siblings in the order they are completed does not produce the wire order; they must be written to their height's segment. Each `PRF_PAIR` output half that is not opened is erased after it has been hashed into its leaf, not before.

### 3.4 Verification

Check length and $J < 2^b$. Recompute `K_msg`, $\mu$, `K_sub`, $S$. Hash the opened secrets with `PORS_LEAF`, run the multiproof reducer, check $m \le A_{\max}$ and the zero padding. Compute `H_COMMIT`. For each layer, unrank the current 16-byte value, complete the chains, hash the chain tops with `WOTS_OTK`, and climb the Merkle path. Accept if the result equals `vk.root`.

### 3.5 Diagram

```text
KEY GENERATION
  sk_seed ──PRF_PAIR──► top-layer WOTS-CS* keys ──► Merkle tree ──► root
  fresh public randomness ─────────────────────────────────────────► pk_seed
                                           vk = pk_seed ‖ root

SIGN            (★ = sent in the signature)

  before the message is known
  ┌──────────────────────────────────────────────────────────┐
  │ KDF_SALT   key: sk_seed                                  │
  │   pid ‖ 06 ‖ 0^14 ‖ pk_seed[0..15] ‖ ctx32 ‖ opt_rand    │──► K_salt
  └──────────────────────────────────────────────────────────┘
  after the message arrives
                       ┌───────────────────────────┐
        K_salt ──key──►│ H_SALT        input: M    │──► ★R , ★J
                       └───────────────────────────┘
                                                     R                J
                                                     │                │
                 ┌───────────────────────┐           │                │
  pk_key32 ─key─►│ KDF_MSG  pid‖09‖R     │◄──────────┘                │
                 └──────────┬────────────┘                            │
                          K_msg                                       │
                 ┌──────────▼─────────────────────────────┐           │
                 │ H_MSG   pid‖07‖J‖root‖ctx32 , then M   │◄──────────┤
                 └──────────┬─────────────────────────────┘           │
                            μ                                         │
                            │          ┌───────────────────────┐      │
                            │ sk_seed─►│ PRF_KEY  pid‖0B‖J     │◄─────┤
                            │          └──────────┬────────────┘      │
                            │                    ★K_J                 │
                            │          ┌──────────▼────────────┐      │
                            │pk_key32─►│ KDF_SUB  pid‖0A‖J‖K_J │◄─────┤
                            │          └──────────┬────────────┘      │
                            │                   K_sub                 │
                 ┌──────────▼─────────────────────▼───────┐           │
                 │ H_SUBSET  pid‖08‖J‖μ  → 64 bytes       │◄──────────┘
                 │ reduce mod C(N,k), unrank → subset S   │
                 └──────────┬─────────────────────────────┘
                            S
  sk_seed ──PRF_PAIR──► PORS tree of leaf J (one pass)
                            ├──► ★pors_sk (k values) , ★pors_auth (A_max slots, zero padded)
                            └──► root_PORS
                 ┌──────────────────────────────────────────┐
  pk_key32 ─key─►│ H_COMMIT  pid‖0C‖J‖K_J‖root_PORS         │──► c
                 └──────────────────────────────────────────┘
                 c ──► WOTS-CS* layer 0 ──► … ──► top layer ──► root
                         ★wots_ℓ , ★auth_ℓ for each layer
                 Verify(vk, ctx32, M, sig) must accept before release

VERIFY
  reads R, J, K_J, pors_sk, pors_auth, wots_ℓ, auth_ℓ
  KDF_MSG → H_MSG → KDF_SUB → H_SUBSET → multiproof → H_COMMIT → layers → compare with root
```

$K_J$ and the PORS secrets are fixed by `sk_seed` and their addresses, and are revealed only when leaf $J$ is used. The top root is computed from the top-layer Winternitz public keys alone; it is not a Merkle commitment over every $K_J$. A valid signature is what authenticates the leaf commitment under the root.

---

## 4. Security analysis

This section separates four things: assumptions (§4.1–4.2), what the Lean file establishes (§4.3), exact occupancy bounds (§4.4), and a search bound in a restricted experiment (§4.5). §4.6 lists what is missing for a theorem.

### 4.1 Assumptions

1. **PRF**: `BLAKE3_KEYED_HASH(sk_seed, ·)` is a pseudorandom function on the inputs used by `PRF_PAIR`, `KDF_SALT`, and `PRF_KEY` (distinct tags), and `BLAKE3_KEYED_HASH(K_salt, ·)` is a pseudorandom function for a uniform `K_salt`.
2. **Randomized target-collision resistance of the message hash.** The function is the composition $(R, J, \mathsf{root}, \mathsf{ctx32}, M) \mapsto$ `H_MSG(KDF_MSG(pk_key32, R); …)`. The adversary names $(\mathsf{ctx32}, M)$; the challenger then chooses $R$; the adversary wins by producing a different input tuple with the same 256-bit output. The assumption is made about this composed function for the actual `pk_key32`, not derived from properties of `KDF_MSG`.
3. **Tweaked preimage and second-preimage resistance** for `PORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK`, `NODE`, `H_COMMIT` with 128-bit outputs, in the multi-target form with distinct tweaks. Four distinct situations arise and are different properties:
   - an opened PORS secret is replaced by a different one with the same leaf hash: second preimage, original input known;
   - a never-opened PORS leaf is opened: preimage, input hidden;
   - a forged chain value below the released position reaches the honest top: preimage of a hidden-input chain step, or a second preimage where the forged path merges with the honest chain above the released position;
   - a different Merkle path or `WOTS_OTK` input reaches an honest node: second preimage.
4. **`MT-r-TSR`** for the subset function, defined next.

No assumption concerns collisions between adversary-chosen inputs.

**Relation to interleaved target-subset resilience (ITSR).** `MT-r-TSR` has no routing function and no adversarial influence over which few-time instance a message lands in. We do not have a reduction between the two notions in either direction and do not claim one is weaker.

### 4.2 The `MT-r-TSR` game

Setup. The challenger samples `pk_seed` and gives `pk_key32` to the adversary. The adversary registers one 16-byte value `root`. (In the reduction this is the real top root: the top tree is built from Winternitz public keys only and does not depend on any value those keys later sign, so the reduction can build it before any query. There is no circularity.)

Opening oracle, at most $q_s$ queries. On input $(\mathsf{ctx32}, M)$ the challenger samples $R$ uniformly from 16-byte strings and $J$ uniformly from $[0, 2^b)$. If $J$ has no key yet it samples a uniform 16-byte $K_J$ and stores it. It computes $\mu$ and $S$ exactly as the scheme does, using the registered `root`, the raw $K_J$, and `KDF_SUB`. It records $(J, \mu, S)$ and returns $(R, J, K_J, S)$. In the variant modelling constant `opt_rand`, a repeated $(\mathsf{ctx32}, M)$ returns the stored answer.

Win. The adversary outputs $(J^*, R^*, \mathsf{ctx32}^*, M^*)$ such that $J^*$ has been opened, the resulting $\mu^*$ differs from every recorded $\mu$ at $J^*$, and every element of the resulting subset $S^*$ lies in the union of recorded subsets at $J^*$.

Remarks.

- The key of the subset function is $\mathsf{KDF\_SUB}(\mathsf{pk\_key32}, J, K_J)$ for a uniform 128-bit $K_J$. This is not the same game as one with an independent uniform 256-bit key per leaf, and a result about that game would not transfer automatically.
- $R$ is chosen after the adversary commits to the message, so the adversary does not know a future honest input in advance. It may still have evaluated the function at that input by coincidence; bounding that is part of the missing adaptive argument (§4.6).
- $J$ is chosen by the challenger. A signer whose leaf choice the adversary can influence is outside this game; see §5.1.

**Reduction sketch for the subset case.** Replace `PRF_KEY`, `KDF_SALT`, and `H_SALT` by random functions; keep `PRF_PAIR` real. The simulator holds a real `sk_seed` for `PRF_PAIR` only, builds the top tree, registers its root, and answers each signing query by calling the opening oracle and then building the real PORS tree and hypertree path for the returned $J$, committing to the returned $K_J$. The signature distribution matches the hybrid's except on two events that must be charged: a repeated `(ctx32, opt_rand, M)` input, which the oracle must replay (with fresh uniform `opt_rand` a repeat among $q_s$ queries has probability at most $q_s^2/2^{257}$); and two distinct `KDF_SALT` inputs yielding the same `K_salt`, after which the same message would repeat $(R, J)$ in the scheme but not in the oracle (probability at most $\binom{n}{2}/2^{256}$ for $n$ distinct inputs). Using one master seed for several tagged calls and then keeping `PRF_PAIR` real under a local seed is an indistinguishability step that has to be argued (replace the whole master-keyed function by a random function, then reintroduce a pair-only function under an independent seed); the tag bytes alone do not give it. A forgery of the subset type (§4.3, case 5) is a win in the game. The simulator's work is one real signing per query: about $2^{60.5}$ compressions at $q_s = 2^{40}$ for `DPORS-42-S`. This is a sketch: the hybrid order and the replay bookkeeping are described, not proved.

### 4.3 What the Lean file establishes

`dpors_suf_cma_transcript_classification` takes a forged (message, signature) pair that satisfies the verification predicate, a list of honest signing records satisfying stated consistency conditions, and honest fixtures for the hypertree and the PORS trees. It concludes that at least one of the following holds:

1. the forged $\mu$ equals a recorded $\mu$ although the message, salt, or leaf differs;
2. a hypertree event: two different `NODE` inputs at one address with equal output; two different `WOTS_OTK` inputs with equal output; a chain element of the forged signature that differs from the honest chain value at its position yet reaches the honest chain top; or a chain element of the forged signature, at a real coordinate, that reaches the honest top from a position strictly below the signer's digit for *some* 128-bit value;
3. two different $(K_J, \mathsf{root_{PORS}})$ pairs with the same `H_COMMIT` output at $J$;
4. a PORS event: the forged signature contains the honest secret of a leaf index that no record at that leaf opened; or two different secrets with the same `PORS_LEAF` output; or a `NODE` event in the PORS tree;
5. the leaf was used before, $\mu$ is new, and the forged subset is covered by recorded subsets.

It covers both a new message and a new signature on a previously signed message.

Other proved facts: the constructive unranking `csUnrank` has length $L$, sum $V$, digits below $w$, and a left inverse `csRank` whenever the rank is below the slice size; the slice sizes of the five bases in §2.1 are at least $2^{128}$ (kernel computation, using a proved factorization of the count over a product base); hence the unranking interface assumed by the classification is satisfiable, and an instance is exhibited for the flagship parameters (`unrankSpec_dpors42s_inhabited`).

**Limits of the Lean result.** These matter for how much weight it can bear.

- It is a case analysis over one transcript. There is no security experiment, adversary, probability, or running time in the file.
- **The theorem's stated conclusion is currently too weak to mean what its name suggests.** The collision-type events (`NODE`, `WOTS_OTK`, `PORS_LEAF`) assert only that two different inputs with equal output exist. With 128-bit outputs that is true of every function by counting, so the disjunction is true whether or not there is a forgery. The backward-chain event quantifies over "some 128-bit value" instead of the value honestly signed at that address, so an honest signature satisfies it too. The proofs of the extractor lemmas do establish more: one input comes from the honest computation and the other from the forged signature, at the address being verified. That provenance is not carried into the final statement. Until it is, the Lean result should be read as "the divergence arguments are checked lemma by lemma", not as a checked classification. The unopened-leaf event (the forged signature contains the honest secret of a never-opened index) and the same-position chain event do take their witnesses from the forged signature.
- The transcript condition does not require each honest record to satisfy the full verification predicate.
- The honest fixtures (every in-range leaf's authentication path climbs to its tree root; every valid subset has a canonical honest opening) are hypotheses. The file does not construct a tree and prove them, so it does not prove that signing produces accepting signatures end to end.
- The fresh-leaf case is classified against the honest commitment for that leaf whether or not the leaf was ever used. A reduction must route an unused leaf to the Winternitz key that would sign it; that routing is not in the file.
- The message hash and subset function are single abstract functions; the two key-derivation calls, `ctx32`, byte encodings, and the sampler arithmetic are not modelled. The message is an abstract value standing for `(ctx32, M)`.
- The Lean unranking is defined by the digit recurrence. The script checks that the inclusion–exclusion formula an implementation would use agrees with that recurrence for every $(m, s)$ with $m \le L$, $s \le V$ for each base; that agreement is not proved in Lean.
- An axiom report shows which axioms a proof uses. It does not show that hypotheses are satisfiable or that the model matches the bytes. (Draft 2 passed the same report while one hypothesis was unsatisfiable.)

### 4.4 Occupancy (exact)

Let $U$ keys each make $q_s$ independent uniform leaf draws. Let $M_U$ be the largest number of draws landing on one leaf of one key. For any $r$,
$$\Pr[M_U \ge r] \le \tau_U(r) = U \cdot 2^b \binom{q_s}{r} 2^{-br},$$
a union bound over keys, leaves, and $r$-sets of draws; it needs no independence between leaves. A signer that stops early has a maximum load no larger than the full-budget one, so the bound covers adaptive stopping. With constant `opt_rand`, repeated inputs are not new draws.

After $r$ openings of a leaf at most $rk$ of its $N$ values are exposed, whatever the subsets were. A sampled subset lies inside a fixed set of $u$ values with probability at most
$$p(r) = \min\Big(1,\ \binom{\min(N, rk)}{k} \cdot \frac{\lceil 2^{512}/C\rceil}{2^{512}}\Big), \qquad C = \binom{N}{k}.$$
This holds for every leaf simultaneously, including one chosen by the adversary after seeing all signatures. Writing the expectation as a sum over thresholds,
$$\mathbb{E}[p(M_U)] \le B_U = \sum_{r=1}^{R} \big(p(r) - p(r-1)\big)\min(1, \tau_U(r)) + \big(1 - p(R)\big)\,\tau_U(R+1)$$
for any cutoff $R$. The script evaluates $B_U$ as an exact rational with $R$ chosen so that $\tau_U(R+1) < 2^{-220}$.

**Values of $\lfloor -100 \log_2 B_U \rfloor / 100$ at $q_s = 2^{40}$.** Each entry is asserted by the script as an exact inequality $B_U \le 2^{-x}$.

| Suite | $U = 1$ | $2^{10}$ | $2^{20}$ | $2^{30}$ | $2^{40}$ |
|---|---:|---:|---:|---:|---:|
| `DPORS-42-S`, `-C`, `-L` ($k = 13$) | 130.49 | 127.50 | 125.03 | 122.58 | 120.43 |
| `DPORS-42-MU` ($k = 14$) | 139.03 | 135.80 | 133.14 | 130.52 | 128.19 |
| `DPORS-48-16TSR` | 154.16 | 150.15 | 147.06 | 144.95 | 143.02 |

**One key, more signatures than the budget.**

| Suite | $q_s = 2^{40}$ | $2^{41}$ | $2^{42}$ | $2^{44}$ |
|---|---:|---:|---:|---:|
| `DPORS-42-S`, `-C`, `-L` | 130.49 | 126.78 | 122.28 | 110.56 |
| `DPORS-42-MU` | 139.03 | 135.03 | 130.18 | 117.57 |
| `DPORS-48-16TSR` | 154.16 | 152.94 | 149.99 | 143.84 |

For `DPORS-48-16TSR` and one key, the script also checks $\Pr[M_1 > 16] \le 2^{-129}$ and $p(16) \le 2^{-129}$.

**These numbers are not security levels.** $B_U$ bounds the chance that one fresh subset trial is covered. It says nothing about the 128-bit hash outputs elsewhere in the scheme.

### 4.5 A static search bound

Experiment. Sample every key's full schedule of leaves, keys $K_J$, and honest inputs; evaluate the honest subsets; give all of this to the adversary. Model the subset function on every input other than the honest ones as an independent random function. The adversary wins by finding a new input at a used leaf whose subset is covered.

Conditioned on the honest data, each new input is covered with probability at most $p(\text{load of its leaf}) \le p(M_U)$, independently of other new inputs. An adversary that evaluates $Q$ new inputs, counting the one it outputs, wins with probability at most $\min(1, Q \cdot B_U)$ after averaging over schedules.

For quantum queries to the random function, the standard bound for searching a function whose marked inputs each occur with probability at most $p$ gives a success probability of at most $\min(1, 8(Q+1)^2 p)$ for $Q$ queries (Hülsing, Rijneveld, Song 2016, Theorem 1). Applied conditionally and averaged, the bound is $\min(1, 8(Q+1)^2 B_U)$. Three cautions: the marked set here depends on the leaf named in the input, and we have not written out the lemma for that form; a query in this model is a query to an ideal function, not a BLAKE3 compression; and for `DPORS-42-S` the bound exceeds 1 near $Q = 2^{63.7}$, which is a statement about where this bound stops being informative and not an attack cost.

**Why this is not the signing game.** In the real game the adversary can evaluate the subset function before some signatures are issued, keep the results, and request more signatures at a leaf that is already open. The honest inputs are then fixed after adversarial evaluations. The static experiment does not model this.

One narrow adaptive fact is easy. Before a leaf is first used, its $K_J$ is uniform and unknown, and it enters the subset function through `KDF_SUB`. An adversary that makes $Q_{\text{pre}}$ guesses, each naming one key, one leaf, and one candidate 16-byte value, includes the real $K_J$ of the named leaf among its guesses with probability at most $Q_{\text{pre}}/2^{128}$, since each guess names one address. This covers guesses of the raw key through `KDF_SUB` only. It does not cover direct evaluations of `H_SUBSET` under guessed 32-byte keys, evaluations after a leaf is open, or anything about `H_MSG`.

### 4.6 What a full proof still needs

- An adaptive classical argument for the subset case. A plausible route: fix the schedule and the honest subset outputs in advance, then bound the adversary's chance of having already evaluated the function at an input that later becomes honest. The second step is the missing part.
- Precise multi-target games for each situation in §4.1 item 3, with who chooses inputs and when tweaks are registered, and reductions that supply the public top tree with its real distribution.
- The routing of forgeries at never-used leaves and never-built subtrees.
- A quantum treatment of every component, not only the subset search.

For orientation only. One `DPORS-42-S` key has $2^{42} + 2^{34} + 2^{26} + 2^{18} \approx 2^{42.01}$ Winternitz addresses, hence at most about $2^{42.01}$ distinct honest `WOTS_OTK` inputs and $2^{52.51}$ distinct honest chain-step inputs, however many signatures are made; and at most $q_s \cdot 2^{17} = 2^{57}$ PORS leaves are ever computed. A simulator that rebuilds the lower trees on every query performs about $2^{49.6}$ `WOTS_OTK` and $2^{60.1}$ chain-step evaluations at $q_s = 2^{40}$; those are evaluation counts with repetition (the script prints them as `T_OTK`, `T_CHAIN`), not numbers of distinct targets. In an ideal model where each trial names one address with one eligible target, the number of targets does not help a generic attacker; that is a statement about that model, not about BLAKE3. We give no combined advantage figure. Every node, chain value, and the verifying-key root is 128 bits, so no parameter choice in this paper can give more than what 128-bit preimage and second-preimage resistance give.

---

## 5. Behaviour under misuse, faults, and weakened primitives

This section records what the design is expected to retain when something goes wrong. Entries are reasoning from the specification under the stated assumptions; none has been tested, because nothing is implemented.

### 5.1 Misuse and operational failure

| Situation | Effect | What remains |
|---|---|---|
| `opt_rand` constant, all-zero, or repeating; different `(ctx32, M)` each time | `K_salt` repeats when `ctx32` also repeats and differs otherwise; either way `H_SALT` is a PRF of the message under it, so $(R, J)$ are fresh | Same analysis as the normal case, with repeated inputs not counted as new draws |
| `opt_rand` repeats and `(ctx32, M)` repeats | Byte-identical signature | Nothing new is revealed |
| A precomputed `K_salt` is used for two different messages | Two unrelated $(R, J)$ | Harmless; same as constant `opt_rand` |
| `opt_rand` chosen by an adversary who does not know `sk_seed` | The adversary can cause many different signatures on one message, each a new draw | Draws count against $q_s$; the adversary cannot steer $J$ |
| State rollback (VM snapshot) of the caller's generator | Reduces to repeated `opt_rand` | As above; there is no one-time state to reuse |
| More than $2^{40}$ signatures | Leaves fill up gradually | Smooth loss; §4.4 table and §5.4 |
| `sk_seed` disclosed | Total break | None |
| `opt_rand` disclosed or public, `sk_seed` secret | None: `K_salt` is a PRF output under `sk_seed` and stays unknown | Normal analysis |
| A derived `K_salt` disclosed **and** the signer keeps using that same `K_salt` (constant `opt_rand` and `ctx32`) | The adversary can compute $J$ for any message offline (about $2^{42}$ trials per message that hits a chosen leaf) and submit messages that all land on one leaf; about $N/k \approx 2^{13}$ such signatures expose most of that leaf's values | **Not covered by the analysis.** Treat `K_salt` as a secret and erase it after use. Disclosure of a `K_salt` that is never used again gives the adversary only the $(R, J)$ function of past signatures |
| Signer's leaf choice biased by other means | Outside the `MT-r-TSR` game | Not analysed |
| Many keys | Occupancy bound degrades with $U$ (§4.4); `vk32` keys share a 16-byte `pk_seed` space, and two keys draw the same `pk_seed` with probability at most $\binom{U}{2}/2^{128}$ | Use `-MU` and/or `-vk48` for large fleets |
| Application maps long context labels to `ctx32` by hashing | Context separation rests on that hash | Outside the specification |

### 5.2 Faults

Self-verification detects a signature that public verification would reject. It therefore catches a fault that corrupts a chain value, a Merkle node, or a commitment in a way that breaks consistency with `vk.root`.

It does **not** catch:

- a fault in $K_J$ before its first use: the wrong value flows into `KDF_SUB`, the signature, and the signed commitment consistently, and the result verifies;
- a fault in a part of the PORS tree off the opened paths that changes both a transmitted sibling and the committed root consistently;
- a fault in `KDF_SALT`/`H_SALT` that biases or repeats $J$;
- a fault common to signing and verification, or one that skips the final comparison.

The first two matter because the analysis assumes each Winternitz key signs one value. A leaf used once with a faulted commitment and once with the correct one has signed two values with the same key. Detecting such faults needs redundancy on the signing inputs (for example recomputing $K_J$ and the PORS root twice and comparing), which roughly doubles the PORS work and is not included in any cost figure here.

### 5.3 Weakened BLAKE3 properties

| Hypothetical weakness | Consequence |
|---|---|
| Collisions between adversary-chosen inputs are cheap (at 128 or 256 bits) | No step in §4 uses this property. The message hash is salted after the message is fixed, the subset function is keyed by a value hidden until the leaf is used, and tree hashes are attacked only as second preimages of honest values. We know of no forgery that follows from collisions alone; this is absence of a known path, not a proof |
| Related-key weakness between keys with a common prefix | `H_MSG` and `H_SUBSET` are keyed by outputs of `KDF_MSG` and `KDF_SUB`, not by values sharing a prefix with `pk_key32`. All of `PORS_LEAF`, `CHAIN_STEP`, `WOTS_OTK`, `NODE`, `H_COMMIT`, `KDF_MSG`, `KDF_SUB` use the same key `pk_key32` with different tags, which is ordinary domain separation, not related keys |
| The second 32 bytes of a compression's output are distinguishable or biased | Affects only `H_SUBSET` in the PORS suites. The FORS baseline of §6 uses a 32-byte output and is unaffected |
| 128-bit second-preimage or preimage resistance of the tweaked hash is below $2^{128}$ | Forgery cost drops accordingly; this is the ceiling for the whole scheme. $\mu$ is 256 bits and is not the weak point |
| Target-collision resistance of the salted message hash fails | If the second input has the same $R$, $J$, and root, the old signature is valid for it. A failure that changes $J$ or the root does not directly give a forgery |
| Subset resilience fails | Forgery at the used leaf where the game is won; unused leaves still hide $K_J$ |
| PRF property of the secret-keyed calls fails | Analysis does not apply; consequences depend on the failure |

### 5.4 Rough cost of an over-budget attack

This is an estimate in floating point with a typical (not worst-case) maximum load, for orientation. It is not a bound and is not checked by the script.

The attacker obtains $q_s$ signatures from `DPORS-42-S`, finds the most-used leaf (used about $r$ times), and evaluates the subset function on new inputs at that leaf until one is covered. Let $Q$ be the number of evaluations giving success probability $2^{-32}$.

| $q_s$ | typical $r$ | chance one trial is covered | $Q$ for $2^{-32}$ |
|---:|---:|---:|---:|
| $2^{40}$ | 9 | $2^{-133}$ | $2^{101}$ |
| $2^{44}$ | 25 | $2^{-113}$ | $2^{81}$ |
| $2^{46}$ | 52 | $2^{-99}$ | $2^{67}$ |
| $2^{48}$ | 129 | $2^{-82}$ | $2^{50}$ |
| $2^{52}$ | 1,256 | $2^{-39}$ | $2^{7}$ |
| $2^{56}$ | 17,000 | about $2^{-4}$ (the $rk$ ceiling reaches 1, but random subsets overlap: about 81% of values are exposed) | 1 |

If obtaining and storing one signature costs the attacker as much as $2^{c}$ local compressions, the cheapest mix is roughly:

| $c$ | signatures | local work | total (compressions) |
|---:|---:|---:|---:|
| 10 | $2^{48}$ | $2^{50}$ | $2^{58}$ |
| 20 | $2^{47}$ | $2^{59}$ | $2^{67}$ |
| 30 | $2^{45}$ | $2^{74}$ | $2^{76}$ |
| 40 | $2^{44}$ | $2^{81}$ | $2^{84}$ |

"Local work" counts subset-function evaluations, each a few compressions. For scale, producing one signature costs the signer about $2^{20.5}$ compressions, and $2^{47}$ signatures occupy about 0.72 exabytes (720 petabytes). The practical reading: exceeding the budget by a factor of a few costs a few bits of the subset margin; exceeding it by a factor of several hundred removes most of it. A deployment that can sign without limit should not rely on the $2^{40}$ analysis.

### 5.5 Timing

For a fixed message length, signing performs a fixed number of compressions up to the self-verification; their addresses and the non-hash arithmetic depend on derived data. Verification time depends on the number of siblings the multiproof uses and on multiword arithmetic whose operands are derived from the signature. For a released signature these values are public. For a signature that is computed and then withheld (a failed self-check), they are not, and timing could reveal something about it. Whether compiled code has secret-dependent branches or memory accesses can only be established on an implementation.

---

## 6. Comparison and a simpler alternative

### 6.1 Unrouted FORS baseline

Replace the single PORS tree by $k$ separate trees of $2^a$ leaves, opening one leaf per tree, with everything else unchanged. The indices are $k \cdot a$ bits cut from a 32-byte `H_SUBSET` output. The leaf commitment hashes $K_J$ and the $k$ roots (5 compressions).

After $r$ openings of a leaf, at most $\min(r, 2^a)$ values per tree are exposed, so a new trial is covered with probability at most $\min(1, r/2^a)^k$ at any leaf, including an adversarially selected one. (Draft 2 used the average over leaves, $(1 - (1 - 2^{-a})^r)^k$, which does not bound an adversary who picks the worst leaf. The values below use the pointwise bound.)

| Suite | trees | wire | sign | verify | $U=1$ | $U=2^{30}$ |
|---|---|---:|---:|---:|---:|---:|
| `UFORS-42-S` | $15 \times 2^{12}$ | 5,302 B | 1,285,926 | 2,547 (every signature) | 130.04 | 121.27 |
| `UFORS-42-MU` | $15 \times 2^{13}$ | 5,542 B | 1,439,541 | 2,562 (every signature) | 145.04 | 136.27 |
| `DPORS-42-S` | one tree, $k=13$ | 5,142 B | 1,460,014 | ≤ 2,545 | 130.49 | 122.58 |
| `DPORS-42-MU` | one tree, $k=14$ | 5,350 B | 1,460,028 | ≤ 2,559 | 139.03 | 130.52 |

`UFORS-42-S` costs 160 more bytes than `DPORS-42-S` and 174,088 fewer signing compressions (12%). It removes the 512-bit reduction, the 256-bit combinatorial unranking, the sampler bias term, the multiproof ordering rule, the variable sibling count, the zero-padding check, and the use of 64 output bytes. Its verification cost is the same for every signature.

This is the main open design decision. The PORS variant is smaller; the FORS variant is simpler to specify, analyse, and implement in constant time. We recommend prototyping `UFORS-42-S` and `DPORS-42-S` side by side and choosing on measured latency and code complexity, and dropping the other three PORS profiles unless a concrete need appears.

### 6.2 Other schemes

Timings in the first two rows are compression counts divided by a BLAKE3 throughput measured earlier in this project on one Apple M6 core (about 120,000–125,000 compressions per millisecond in bulk, 68.4 per microsecond in a verification-like workload). They exclude all non-hash arithmetic and assume chain hashing vectorizes as well as bulk hashing, which is unverified. The last two rows are measurements from earlier work in this project, not repeated for this paper.

| Scheme | budget | signature | sign | verify | beyond tweaked preimage/second-preimage and salted message hash |
|---|---:|---:|---|---|---|
| `DPORS-42-S` | $2^{40}$ | 5,142 B | ~11.7–12.2 ms (extrapolated) | ~37 µs (extrapolated, excludes unranking) | `MT-r-TSR` |
| `UFORS-42-S` | $2^{40}$ | 5,302 B | ~10.3–10.7 ms (extrapolated) | ~37 µs (extrapolated) | `MT-r-TSR` (FORS form) |
| BLINCS 0.7 | $2^{40}$ | 3,862 B | 4.53 ms median (measured earlier) | 49.6 µs (measured earlier) | ITSR with forced pruning; counter-grinding assumption |
| SLH-DSA-SHAKE-128s | $2^{64}$ | 7,856 B | ~285 ms (measured earlier) | 291 µs (measured earlier) | ITSR |

`D-PORS-PURE` is larger and slower to sign than BLINCS 0.7. What it offers in exchange is fewer mechanisms: no routing hash, no pruning, no counter search, no rejection. We have not shown that its assumptions are weaker (§4.1).

---

## 7. Artifacts and next steps

- `verify_dpors_math.py` (runs under `python3 -O`, no `assert`): all figures in §2, §3.2, §4.4, §6.1; agreement of the inclusion–exclusion count with the digit recurrence; exhaustive multiproof checks on trees of height 3–5. Round-trip tests of the unrankers are on a handful of values and are not proofs of bijectivity; the Lean file proves the inverse property for the recurrence-based unranker.
- `DporsPure.lean`: the statements listed in §4.3.

Before implementation:

1. Choose between the PORS and FORS few-time layers (§6.1).
2. Decide whether signing inputs get redundant computation against faults (§5.2).
3. Complete the byte-level specification: the `PRF_PAIR` role values and the exact (layer, role, tree, leaf, pair) map for PORS and Winternitz secrets, output-half order, and Merkle height convention; for the FORS variant its own `pid`, per-tree addressing, bit order of the index extraction, and root ordering in the commitment.
4. Fix byte-level test vectors, including adjacent opened leaves, a multiproof using all $A_{\max}$ slots, the largest $J$, and non-zero padding that must be rejected.

After that: a constant-time implementation with measured latency and memory; a verifier for a small microcontroller; the adaptive proof of §4.6.

---

## 8. Open findings from the third review

The third review (`REVIEW_DPORS_R3_ASTRA_DJB.md`) judged the Round-2 fatal items resolved or resolved by withdrawal, and raised new ones. Status after this revision:

| Finding | Status |
|---|---|
| Backward-chain predicate satisfied at a non-existent coordinate | Fixed (coordinate bounded). |
| Backward-chain predicate not tied to the honestly signed value; collision predicates true of every function | **Open.** Stated in §4.3 and in the Lean source. Needs the extractor conclusions to carry the honest side and the verification address into the final statement. |
| `opt_rand` disclosure conflated with `K_salt` disclosure | Fixed (§5.1). |
| Salt hybrid ignores colliding derived keys; single-seed hybrid step unargued | Charged and described (§4.2); still a sketch. |
| Repeated evaluations reported as distinct targets | Fixed (§4.6). |
| Multi-user static bound: effective-key aliasing between users not modelled; quantum lemma not stated for leaf-dependent marked sets | **Open** (§4.5 cautions). |
| `PRF_PAIR` address map and FORS encoding not normative | **Open** (§7 item 3). |
| Storage figure off by 1000×; saturated ceiling reported as typical coverage | Fixed (§5.4). |

No review round found a forgery or a flaw in the scheme's parameters, sizes, or compression counts. The unresolved items concern what the formal statement says and how the remaining proof obligations are specified.
