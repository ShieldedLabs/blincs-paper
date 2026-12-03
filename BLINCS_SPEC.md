# BLINCS Specification (`BLINCS-BLAKE3-q40-7-7-7-7-14`, `PID = 0x56`)

This document specifies the parameters, keyed BLAKE3 domains, tree geometry, Winternitz encoding, algorithms, wire format, exact compression counts, and known-answer serialization vectors for the stateless hash-based signature suite `BLINCS-BLAKE3-q40-7-7-7-7-14` (`PID = 0x56`). Sections 1–5 are normative; Section 6 gives non-binding implementation recommendations for hedged signing and signer randomness.

---

## 1. Parameters and Byte Conventions

| Parameter | Value |
|---|---|
| Suite identifier | `BLINCS-BLAKE3-q40-7-7-7-7-14` |
| Protocol identifier byte (`PID`) | `0x56` |
| Maximum signing budget $q_s$ | $2^{40}$ signatures per key pair |
| Public node, chain state, forest secret, subset key width ($n$) | 16 bytes (128 bits) |
| Secret seed $S$, verifying key $v$, salt $R$, `opt_rand`, context `ctx32`, digest $\mu$ width ($\kappa$) | 32 bytes (256 bits) |
| Public seed `pk_seed`, public root `root` | 16 bytes each |
| Verifying key $v$ | `pk_seed` $\parallel$ `root` (32 bytes) |
| Public compression key $P$ | `pk_seed` $\parallel 0^{16}$ (32 bytes) |
| Bottom address width ($h$) | 42 bits ($J \in [0, 2^{42})$) |
| FORS forest | $k = 15$ binary trees of height $a = 12$ ($t = 4{,}096$ leaves per tree) |
| Hypertree layers ($d = 5$), bottom to top | Heights $(h_0, h_1, h_2, h_3, h_4) = (7, 7, 7, 7, 14)$ |
| Winternitz base ($w$), chains ($\mathrm{len}$), max steps | $w = 64$, $\mathrm{len} = 24$ ($\mathrm{len}_1 = 22$, $\mathrm{len}_2 = 2$), $w - 1 = 63$ |
| Fixed signature length | 5,760 bytes (5.625 KiB) |
| Optional layer-4 internal-node signing cache | 16,383 nodes (262,128 bytes) |

**Notation.** All multi-byte integers are unsigned little-endian. Write $\parallel$ for byte concatenation, $0^m$ for $m$ zero bytes, and $\operatorname{le}k(x)$ for the fixed-width $k$-bit little-endian encoding of $x$. Write $H_K(I)$ for keyed BLAKE3 on byte string $I$ under 32-byte key $K$; a 16-byte output is the **first** 16 bytes of the 32-byte digest. Hexadecimal tags are single bytes.

**Application context (`ctx32`).** Signing and verification take a fixed 32-byte context string `ctx32` alongside the message $M$ (supply $0^{32}$ when no context is used). Callers requiring FIPS 204/205–style variable-length contexts (0–255 bytes) map the raw context bytes to `ctx32` externally via a fixed domain-separated 32-byte hash (for example, `BLAKE3_derive_key("BLINCS-ctx32-v1", ctx)`).

---

## 2. Keyed BLAKE3 Domains

Define the 12-byte structured prefix
\[
D(t, a, b, i) = \mathtt{56} \parallel t \parallel a \parallel b \parallel \operatorname{le64}(i),
\]
where $\mathtt{56}$, $t$, $a$, and $b$ are 1-byte fields. Let $L, R'$ denote ordered 16-byte children and $s', z$ denote 16-byte values.

| Key (32 B) | Tag & Domain | Input layout | Input B | Output B | Comps |
|---|---|---|---:|---:|---:|
| $S$ | `01 PRF_PAIR` | $D(\mathtt{01}, \ell, \mathrm{role}, i) \parallel \operatorname{le32}(\mathrm{pair})$ | 16 | 32 | 1 |
| $S$ | `02 PRF_KEY` | $D(\mathtt{02}, 0, 0, J) \parallel 0^4$ | 16 | 16 | 1 |
| $S$ | `03 KDF_SALT` | $\mathtt{56\,03} \parallel 0^{30} \parallel v \parallel \mathrm{opt\_rand} \parallel \mathrm{ctx32}$ | 128 | 32 | 2 |
| $K_{\mathrm{salt}}$ | `H_SALT` (raw) | raw message $M$ | $|M|$ | 32 | $c(|M|)$ |
| $v$ | `04 KDF_MSG` | $\mathtt{56\,04} \parallel 0^{30} \parallel R \parallel \mathrm{ctx32}$ | 96 | 32 | 2 |
| $v$ | `05 H_SUBSET` | $\mathtt{56\,05} \parallel 0^2 \parallel \operatorname{le64}(J) \parallel K_J \parallel \mu$ | 60 | 32 | 1 |
| $K_1$ | `H_MSG` (raw) | raw message $M$ | $|M|$ | 32 | $c(|M|)$ |
| $P$ | `06 FORS_LEAF` | $D(\mathtt{06}, 0, 0, J) \parallel \operatorname{le32}(g) \parallel s'$ | 32 | 16 | 1 |
| $P$ | `07 CHAIN_STEP` | $D(\mathtt{07}, \ell, c, i) \parallel \operatorname{le32}(p) \parallel z$ | 32 | 16 | 1 |
| $P$ | `08 WOTS_OTK_NODE` | $D(\mathtt{08}, \ell, h, i) \parallel \operatorname{le32}(u) \parallel L \parallel R'$ | 48 | 16 | 1 |
| $P$ | `09 NODE` | $D(\mathtt{09}, \ell, h, \mathrm{tree}) \parallel \operatorname{le32}(u) \parallel L \parallel R'$ | 48 | 16 | 1 |
| $P$ | `0A H_COMMIT_NODE` | $D(\mathtt{0A}, 0, h, J) \parallel \operatorname{le32}(u) \parallel L \parallel R'$ | 48 | 16 | 1 |

The two raw-message domains (`H_SALT` and `H_MSG`) carry no serialized prefix tag and hash $M$ directly from byte 0. For any $m$-byte message, the BLAKE3 compression count is
\[
c(m) = \begin{cases} 1, & m = 0, \\ \lceil m / 64 \rceil + \lceil m / 1024 \rceil - 1, & m > 0. \end{cases}
\]
All five public 128-bit domains (`06`–`0A`) fit within one 64-byte BLAKE3 block (32 or 48 bytes) and execute one compression with chunk counter `0` and flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH` (`27`). `PRF_PAIR`, `PRF_KEY`, and `H_SUBSET` likewise execute one compression; `KDF_SALT` (128 bytes) and `KDF_MSG` (96 bytes) each execute two sequential compressions inside a single chunk (`CHUNK_START | KEYED_HASH` $= 17$ on bytes `[0, 64)`, followed by `CHUNK_END | ROOT | KEYED_HASH` $= 26$ on the second block).

**Secret pair extraction.** `PRF_PAIR` outputs 32 bytes: bytes `[0, 16)` give the even-indexed 16-byte secret, and bytes `[16, 32)` give the odd-indexed 16-byte secret.
- For FORS leaf $g \in [0, 61{,}440)$ at bottom address $J$: $(\ell, \mathrm{role}, i, \mathrm{pair}) = (\mathtt{FF}, 0, J, \lfloor g / 2 \rfloor)$.
- For Winternitz chain $c \in [0, 24)$ at layer $\ell \in [0, 5)$ and global layer key index $i$: $(\ell, \mathrm{role}, i, \mathrm{pair}) = (\ell, 1, i, \lfloor c / 2 \rfloor)$.

---

## 3. Forest, Commitment, Hypertree, and Winternitz Encoding

### 3.1 Message Digestion, Bottom Address, and FORS Forest

1. **Bottom address $J$:** Decode the first 8 bytes of $\mu = H_{K_1}(M)$ as an unsigned little-endian 64-bit integer and take the low 42 bits: $J = \operatorname{le64decode}(\mu[0:8]) \bmod 2^{42}$.
2. **Subset indices:** Compute $X = \text{\texttt{H\_SUBSET}}(v; J, K_J, \mu)$ (32 bytes). Number the bits of $X$ from 0, least-significant bit first within each byte. For $r = 0, \dots, 14$, bits $12r, \dots, 12r + 11$ (in increasing significance) form the 12-bit leaf index $x_r \in [0, 4096)$ in tree $r$; the remaining 76 bits of $X$ are unused.
3. **FORS trees:** The global leaf index for tree $r$ and local index $x_r$ is $g = 4096r + x_r$. Hash the leaf secret $s'$ via `FORS_LEAF` (layer byte `00`, `tree` $= J$, index $= g$). Climb child heights $h = 0, \dots, 11$ using `NODE` with layer byte `FF`, `tree` $= J$, and parent index $u = g \gg (h + 1)$. At height $h$, path bit $(g \gg h) \bmod 2 = 0$ places the running value as left child $L$ and the sibling as right child $R'$; path bit $1$ reverses their order.
4. **FORS commitment:** Form the 16-element leaf array $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{14})$ and fold it via a 4-level complete binary tree of 15 calls to `H_COMMIT_NODE` (layer byte `00`, child height $h \in \{0, 1, 2, 3\}$, `tree` $= J$, parent index $u \in [0, 2^{3 - h})$). The resulting 16-byte root $\mathrm{val}_0$ is the layer-0 Winternitz target.

### 3.2 Base-64 Winternitz Encoding and Endpoint Fold

Given a 16-byte target $y = (y[0], \dots, y[15])$, interpret $y$ as a little-endian 128-bit integer $Y = \sum_{j=0}^{15} y[j]\, 2^{8j}$ and compute 24 base-64 digits $(v_0, \dots, v_{23})$:
\[
v_c = \lfloor Y / 2^{6c} \rfloor \bmod 64 \quad (0 \le c < 22), \qquad
s = \sum_{c=0}^{21} (63 - v_c) \in [60, 1386], \qquad
v_{22} = s \bmod 64, \qquad v_{23} = \lfloor s / 64 \rfloor \in [0, 21].
\]
Note $v_{21} \in \{0, 1, 2, 3\}$. Chain $c \in [0, 24)$ has states $z_0, \dots, z_{63}$, where $z_0$ comes from `PRF_PAIR` and $z_{p+1} = \text{\texttt{CHAIN\_STEP}}(P; \ell, c, i, p, z_p)$ for $p = 0, \dots, 62$. Signing releases $z_{63 - v_c}$; verification executes $v_c$ steps from position $63 - v_c$ to $z_{63}$. The total verifier step sum $V = \sum_{c=0}^{23} v_c = 1386 - 63\lfloor s / 64 \rfloor$ satisfies
\[
\min V = 63, \qquad \mathbb{E}[V] = \frac{90{,}279}{128} = 705.3046875 \text{ (uniform } y\text{)}, \qquad \max V = 1{,}386.
\]

The 24 endpoints $z_{63}$ are folded into a 16-byte Winternitz public key using 23 calls to `WOTS_OTK_NODE` by adjacent ordered pairs, with child height $h$ starting at 0 and parent index $u$ within each level:
\[
24 \xrightarrow[12\text{ calls}]{h=0} 12 \xrightarrow[6\text{ calls}]{h=1} 6 \xrightarrow[3\text{ calls}]{h=2} 3 \xrightarrow[1\text{ call + promote}]{h=3} 2 \xrightarrow[1\text{ call}]{h=4} 1.
\]
At child height $h = 3$, pair nodes 0 and 1 (yielding parent $(3, 0)$) and promote node 2 unchanged as the right child of the final pair at $h = 4, u = 0$ (no hash call is applied to the promoted singleton).

### 3.3 Five-Layer Hypertree Addressing

At layer $\ell \in \{0, 1, 2, 3, 4\}$ with cumulative shift $s_\ell = \sum_{j < \ell} h_j$ ($s_0 = 0, s_1 = 7, s_2 = 14, s_3 = 21, s_4 = 28$):
- Global layer key index: $i = J \gg s_\ell$. Used directly in `PRF_PAIR`, `CHAIN_STEP`, and `WOTS_OTK_NODE`.
- Subtree identifier: $\mathrm{tree} = i \gg h_\ell$ ($\mathrm{tree} = 0$ at layer 4).
- Local leaf index within subtree: $k_\ell = i \bmod 2^{h_\ell}$.
- Hypertree Merkle climb: for child height $h = 0, \dots, h_\ell - 1$, invoke `NODE` with layer $\ell$, child height $h$, `tree`, and parent index $u = k_\ell \gg (h + 1)$, ordering left/right children by path bit $(k_\ell \gg h) \bmod 2$.

---

## 4. Algorithms, Wire Format, and Exact Compression Counts

### 4.1 Key Generation, Signing, and Verification

- **`KeyGen()`:** Sample independent uniform $S \in \{0,1\}^{256}$ and `pk_seed` $\in \{0,1\}^{128}$. Set $P = \text{\texttt{pk\_seed}} \parallel 0^{16}$. Compute all $2^{14} = 16{,}384$ layer-4 Winternitz public keys (per leaf: 12 `PRF_PAIR`, 1,512 `CHAIN_STEP`, 23 `WOTS_OTK_NODE` $= 1{,}547$ compressions) and fold the height-14 Merkle tree (16,383 `NODE`) to obtain `root`. Output $v = \text{\texttt{pk\_seed}} \parallel \text{\texttt{root}}$ and retain $(S, v)$ plus the optional 16,383-node internal Merkle cache (262,128 bytes).
- **`Sign(S, v, cache?, ctx32, M, opt_rand)`:**
  1. Compute $K_{\mathrm{salt}} = \text{\texttt{KDF\_SALT}}(S; v, \mathrm{opt\_rand}, \mathrm{ctx32})$ and $R = \text{\texttt{H\_SALT}}(K_{\mathrm{salt}}; M)$.
  2. Compute $K_1 = \text{\texttt{KDF\_MSG}}(v; R, \mathrm{ctx32})$, $\mu = \text{\texttt{H\_MSG}}(K_1; M)$, $J = \operatorname{low}_{42}(\mu)$, $K_J = \text{\texttt{PRF\_KEY}}(S; J)$, and $X = \text{\texttt{H\_SUBSET}}(v; J, K_J, \mu)$.
  3. Build the 15 FORS trees at $J$, emit each selected leaf secret and its 12 siblings, and compute $\mathrm{val}_0$ via `H_COMMIT_NODE`.
  4. For $\ell = 0, 1, 2, 3$: build the height-7 subtree at $(\ell, \mathrm{tree})$, emit the active leaf's 24 states $z_{63 - v_c}$ followed by its 7 siblings, and set $\mathrm{val}_{\ell + 1}$ to the subtree root.
  5. At layer 4: compute the active leaf's 24 states $z_{63 - v_c}$, compute the height-0 sibling leaf (if not cached), read the remaining 13 siblings from the 262,128-byte internal-node cache, and emit the 608-byte layer-4 record (for recommended pre-release self-verification, see Section 6.3).
- **`Verify(v, ctx32, M, sig)`:**
  1. Reject unless $|\mathrm{sig}| = 5{,}760$.
  2. Read $R = \mathrm{sig}[0:32)$ and $K_J = \mathrm{sig}[32:48)$. Derive $K_1 = \text{\texttt{KDF\_MSG}}(v; R, \mathrm{ctx32})$, stream raw $M$ once from byte 0 to compute $\mu = \text{\texttt{H\_MSG}}(K_1; M)$, extract $J = \operatorname{low}_{42}(\mu)$, and compute $X = \text{\texttt{H\_SUBSET}}(v; J, K_J, \mu)$.
  3. Stream the 15 FORS records (`[48, 3168)`) to recover $\mathrm{root}_0, \dots, \mathrm{root}_{14}$ and fold $(K_J, \mathrm{root}_0, \dots, \mathrm{root}_{14})$ into $\mathrm{val}_0$.
  4. Stream hypertree layers $\ell = 0, \dots, 4$ (`[3168, 5760)`): encode $\mathrm{val}_\ell$ into $(v_0, \dots, v_{23})$, advance each chain $c$ by $v_c$ steps from position $63 - v_c$, fold the 24 endpoints via `WOTS_OTK_NODE`, and climb $h_\ell$ `NODE` steps to obtain $\mathrm{val}_{\ell + 1}$.
  5. Accept if and only if $\mathrm{val}_5 = v[16:32)$.

### 4.2 Exact Wire Layout (5,760 Bytes, Zero Padding Bits)

| Half-open byte interval | Length (B) | Contents |
|---|---:|---|
| `[0, 32)` | 32 | Salt $R$ |
| `[32, 48)` | 16 | Subset key $K_J$ |
| `[48, 3168)` | 3,120 | 15 FORS records in tree order $r = 0..14$, each 208 B: leaf secret (16 B) $\parallel$ 12 siblings bottom-to-top (192 B) |
| `[3168, 5152)` | 1,984 | Layers $\ell = 0..3$, each 496 B: 24 Winternitz states $z_{63-v_c}$ (384 B) $\parallel$ 7 siblings bottom-to-top (112 B) |
| `[5152, 5760)` | 608 | Layer 4: 24 Winternitz states $z_{63-v_c}$ (384 B) $\parallel$ 14 siblings bottom-to-top (224 B) |

### 4.3 Exact BLAKE3 Compression Counts

| Operation | Exact formula ($c_M = c(|M|)$) | Min / mean / max (0 or 64 B) | Mean (1 KiB / 4 KiB) |
|---|---|---:|---:|
| `KeyGen` | $16{,}384 \cdot 1{,}547 + 16{,}383$ | $25{,}362{,}431$ (exact) | $25{,}362{,}431$ |
| `Sign` (256 KiB cache) | $949{,}249 + 2 c_M - V_4$ | $947{,}865$ / $948{,}545.7$ / $949{,}188$ | $948{,}575.7$ / $948{,}677.7$ |
| `Sign` (cache + self-verify) | $949{,}619 + 3 c_M + \sum_{\ell=0}^3 V_\ell$ | $949{,}874$ / $952{,}443.2$ / $955{,}166$ | $952{,}488.2$ / $952{,}641.2$ |
| `Verify` | $370 + c_M + \sum_{\ell=0}^4 V_\ell$ | $686$ / $3{,}897.5$ / $7{,}301$ | $3{,}912.5$ / $3{,}963.5$ |

*(Breakdown of cached `Sign`: preamble $= 6 + 2 c_M$; FORS build + commitment $= 153{,}600$; four lower height-7 subtrees $= 4 \times 198{,}143 = 792{,}572$; layer-4 active chains ($1{,}524 - V_4$) + height-0 sibling ($1{,}547$). Adding recommended pre-release `Verify` cancels $V_4$ cleanly.)*

---

## 5. Known-Answer Serialization Vectors

The thirteen vectors below specify the exact **input bytes** passed to keyed BLAKE3 for each domain. Juxtapose hexadecimal groups in order (ignoring spaces). Define `A = 00 01 ... 0f` (16 B), `B = 10 11 ... 1f` (16 B), `V = A B` (32 B), `O = 20 21 ... 3f` (32 B), `C = 40 41 ... 5f` (32 B), and `Z(m)` $= m$ zero bytes. Set $v = \mathtt{V}$, `opt_rand` $= R = \mathtt{O}$, `ctx32` $= \mathtt{C}$, $K_J = \mathtt{A}$, $\mu = \mathtt{V}$, $M = \mathtt{00\,80\,ff}$, $J = \mathtt{0x12345}$ (`j = 45 23 01 00 00 00 00 00`), FORS leaf $g = 4096\cdot 2 + 5 = \mathtt{0x2005}$, and layer-1 global key index $i = J \gg 7 = \mathtt{0x246}$ (`i = 46 02 00 00 00 00 00 00`).

| # | Domain & test case | Expected input bytes |
|---:|---|---|
| 1 | `PRF_PAIR`, FORS $g = \mathtt{0x2005}$ (odd half) | `56 01 ff 00 j 02 10 00 00` |
| 2 | `PRF_PAIR`, Winternitz $\ell = 1$, chain 5 (odd half) | `56 01 01 01 i 02 00 00 00` |
| 3 | `PRF_KEY`, $J = \mathtt{0x12345}$ | `56 02 00 00 j 00 00 00 00` |
| 4 | `KDF_SALT` (128 B, 2 compressions) | `56 03 Z(30) V O C` |
| 5 | `H_SALT`, key $K_{\mathrm{salt}}$ | `00 80 ff` |
| 6 | `KDF_MSG` (96 B, 2 compressions) | `56 04 Z(30) O C` |
| 7 | `H_SUBSET` (60 B) | `56 05 00 00 j A V` |
| 8 | `H_MSG`, key $K_1$ | `00 80 ff` |
| 9 | `FORS_LEAF`, secret `A` (32 B) | `56 06 00 00 j 05 20 00 00 A` |
| 10 | `CHAIN_STEP`, $\ell = 1$, chain 5, position 9 (32 B) | `56 07 01 05 i 09 00 00 00 A` |
| 11 | `WOTS_OTK_NODE`, $\ell = 1$, final pair $h=4, u=0$ (48 B) | `56 08 01 04 i 00 00 00 00 A B` |
| 12 | `NODE`, FORS child height $h = 2$, $g \gg 3 = \mathtt{0x400}$ (48 B) | `56 09 ff 02 j 00 04 00 00 A B` |
| 13 | `H_COMMIT_NODE`, child height $h = 1$, parent $u = 2$ (48 B) | `56 0a 00 01 j 02 00 00 00 A B` |

In case 11, node 2 at child height $h = 3$ (`B`) is promoted unchanged into the right child of the $h = 4, u = 0$ call with no intervening hash.

**Winternitz boundary digit vectors:**
- Target $y = 0^{16}$: 22 zero message digits, $s = 1386$, checksum digits $(v_{22}, v_{23}) = (42, 21)$.
- Target $y = \mathtt{ff}^{16}$: 21 digits of 63, $v_{21} = 3$, $s = 60$, checksum digits $(v_{22}, v_{23}) = (60, 0)$.

---

## 6. Informative Recommendations (Non-Normative)

This section is **non-normative**. Verification inspects only the 5,760-byte wire signature and cannot observe how the signer chose `opt_rand`, generated random bytes, or checked outputs prior to release; conformant signers are not required to adopt these measures. Within this section, general defaults are labeled **SHOULD** (recommended) and specialized, deployment-specific options are labeled **MAY** (optional).

### 6.1 Hedged Signing vs. Deterministic Signing (`opt_rand`)

In `Sign` (Section 4.1), the per-signature salt is derived as
\[
K_{\mathrm{salt}} = \text{\texttt{KDF\_SALT}}(S;\, v,\, \mathrm{opt\_rand},\, \mathrm{ctx32}),
\qquad
R = \text{\texttt{H\_SALT}}(K_{\mathrm{salt}};\, M).
\]
This construction supports both **hedged** and **deterministic** signing without any wire-format or verifier change:

- **Hedged signing (recommended, SHOULD):** Signers SHOULD supply a fresh, unpredictable 32-byte `opt_rand` on every invocation of `Sign` (for example, drawn from the fresh-RNG generator in Section 6.2 or directly from the platform CSPRNG).
  - *When the RNG is healthy:* Every signature—including repeated signatures over the same `(ctx32, M)`—receives a fresh independent 256-bit salt $R$, diversifying the FORS address $J$, subset $X$, and Winternitz cuts across calls. This mitigates differential side-channel and fault-injection attacks that rely on re-executing identical signing traces on a chosen message, and prevents linking repeated signatures of the same message by identical $R$.
  - *When the RNG fails, repeats, or is biased:* Because `opt_rand` is combined with the secret seed $S$, verifying key $v$, `ctx32`, and raw message $M$ via `KDF_SALT` and `H_SALT`, signing degrades smoothly to secret-keyed deterministic randomization. All provable EU-CMA, SUF-CMA, and adaptive QROM bounds in `BLINCS_SECURITY_REDUCTION` hold unconditionally for arbitrary public-history-chosen, frozen, or repeating `opt_rand`.
  - *Budget note:* Under hedged signing, signing the same `(ctx32, M)` multiple times produces distinct randomizers $R$ and consumes distinct slots of the $q_s \le 2^{40}$ per-key budget.
- **Deterministic signing (`opt_rand` $= 0^{32}$, permitted opt-out):** Pass `opt_rand` $= 0^{32}$ (or a fixed application-defined 32-byte constant). Legitimate reasons to select deterministic signing include reproducible known-answer tests, deterministic build/audit pipelines, hardware enclaves or constrained devices without a trusted entropy source, and protocols that require canonical deduplication when signing the same `(ctx32, M)` repeatedly. Deterministic mode retains full provable unforgeability while foregoing fresh-trace diversification against repeated-message fault or side-channel attacks.

### 6.2 Recommended Fresh-RNG Construction (Signet-Style Persisted Pool)

On general-purpose hosts with private local storage (such as Linux and macOS), relying solely on bare OS randomness can remain vulnerable to early-boot entropy weakness or repeated VM/container boot states. As a non-binding host-level default for generating per-signature `opt_rand` (and key-generation entropy), implementors may adopt the lock-free persisted-pool construction used in **Signet**:

1. **Private 32-byte state file:** Provision a dedicated regular file storing exactly 32 bytes with owner-only permissions (`0600` on Unix) inside a private directory writable only by the signing user or administrator.
   - *Initial provisioning (`create`):* Fail if the target path already exists (never overwriting an existing state file). Sample 32 bytes from the OS CSPRNG (`getrandom(2)` on Linux, `getentropy` on macOS), read the 32-bit little-endian process ID `pid` and local monotonic clock bytes `clock`, compute
     \[
     \mathrm{pool} = \text{\texttt{BLAKE3\_derive\_key}}(C_{\mathrm{mix}},\; \mathtt{00} \parallel \mathrm{os\_rand} \parallel \operatorname{le32}(\mathrm{pid}) \parallel \mathrm{clock}),
     \]
     derive $\mathrm{next\_seed} = \text{\texttt{BLAKE3\_derive\_key}}(C_{\mathrm{next}},\, \mathrm{pool})$, write $\mathrm{next\_seed}$ to a `0600` sibling temporary file, call `fsync`, publish atomically via no-replace `hard_link`, unlink the staging path, and `fsync` the parent directory.
2. **Lock-free startup rotation (`initialize`):** Reject missing paths, symlinks, non-regular files, files with group or world permission bits (`mode & 0o077 != 0`), and files whose byte length is not exactly 32. Read the 32-byte `prior` seed, collect fresh `os_rand` (32 B), `pid` (4 B), and `clock`, and compute
   \[
   \mathrm{pool} = \text{\texttt{BLAKE3\_derive\_key}}(C_{\mathrm{mix}},\; \mathtt{20} \parallel \mathrm{prior} \parallel \mathrm{os\_rand} \parallel \operatorname{le32}(\mathrm{pid}) \parallel \mathrm{clock}),
   \]
   then expand $\mathrm{pool}$ under three distinct `BLAKE3_derive_key` context strings ($C_{\mathrm{next}}$, $C_{\mathrm{run}}$, $C_{\mathrm{keygen}}$, each distinct from $C_{\mathrm{mix}}$) into three independent 32-byte values:
   - $\mathrm{next\_seed}$: staged in a `0600` sibling temporary file and atomically published over the state file via POSIX `rename` (no file locks, no blocking, no torn reads; forward-secret on disk because $\mathrm{next\_seed}$ does not reveal `run_key` or `keygen_key`; on crash before rename, the intact prior seed is re-mixed with fresh OS entropy on the next startup).
   - `run_key` and `keygen_key`: retained in memory alongside a 64-bit atomic draw counter `ctr` initialized to `0`.
3. **Zero-syscall per-call draws:** After initialization, draw each fresh 32-byte `opt_rand` purely in memory by atomically incrementing `ctr` (halting rather than wrapping on `u64` overflow) and computing
   \[
   \mathrm{opt\_rand} = H_{\mathrm{run\_key}}\bigl(\operatorname{le64}(\mathrm{ctr})\bigr).
   \]
   Once initialized, draw domain-separated 32-byte key-generation randomness for $(S, \text{\texttt{pk\_seed}})$ in `KeyGen` directly via $H_{\mathrm{keygen\_key}}(\operatorname{le64}(\mathrm{ctr}))$.
4. **Process cloning (`fork`) and VM snapshots:** Never reuse an inherited live `(run_key, keygen_key, ctr)` handle across `fork()` or after restoring a live VM snapshot, because cloned processes would produce identical counter outputs. Re-initialize from the state file with fresh unshared OS entropy in each child process (after `exec()` in multithreaded POSIX processes) or after snapshot restore.
5. **Environments without writable local storage:** In read-only containers/serverless functions, hardware security modules, embedded `no_std` targets, or WASM environments where a local state file is impractical or undesirable, draw fresh 32-byte `opt_rand` directly from the platform CSPRNG or hardware TRNG, accept an explicit caller-supplied 32-byte randomness parameter, or use deterministic mode (`opt_rand` $= 0^{32}$) as appropriate to the deployment's threat model.

### 6.3 Pre-Release Self-Verification and Optional Fault Hardening

- **Pre-release `Verify` (recommended, SHOULD):** Signers SHOULD execute `Verify(v, ctx32, M, sig)` on the serialized 5,760-byte signature buffer before releasing it, aborting without emitting bytes if verification fails. Self-verification adds roughly 3,898 compressions ($\approx 0.4\%$ of cached `Sign`) and catches transient computation errors, memory corruption, or a corrupted layer-4 cache before invalid bytes leave the signer. Note that pre-release `Verify` does *not* catch coherent grafting-tree faults injected during FORS or layers 0–3, because a faulted subtree still signs consistently under the uncorrupted layers above it.
- **Independent double signing (optional, MAY):** In specialized deployments where physical hardware fault injection (such as voltage or clock glitching or laser fault injection) is explicitly within the threat model, signers MAY optionally sample `opt_rand` once, run two independent signing passes over the stable message with no shared mutable intermediates or unverified cache, and release the signature only if both 5,760-byte outputs match identically (at $2\times$ signing cost). This is strictly optional (MAY) rather than a general recommendation (SHOULD); most general-purpose software signers cannot know whether their host is fault-exposed and need not incur the complexity or $2\times$ latency penalty.
