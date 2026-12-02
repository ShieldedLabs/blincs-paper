# BLINCS: Single-block tree hashes for a $2^{40}$-use stateless signature

## Abstract

BLINCS signs at most $2^{40}$ times per key. A signature occupies 5,760 bytes. Verification uses a 32-byte public key and reads the message once, starting at byte zero. Each public 128-bit tree or chain result comes from one addressed BLAKE3 compression. In particular, BLINCS folds 24 Winternitz endpoints with 23 separately addressed calls.

We classify accepting fresh-message verification traces and bound forgery probability in the single-key adaptive classical random-oracle model. The proof covers recovery of a chain state at a Winternitz key never used for signing. It also covers subset queries made *before* the signatures that make their answers useful. At the full signing budget, even granting the busiest bottom address, the average marked fraction for one fresh uniform subset trial is at most $2^{-130.04}$. The larger query-dependent term in the forgery bound is $3h/2^{128}$ for $h$ direct whole-hash oracle queries. For concrete keyed BLAKE3 we identify the witnesses extractable from a public verification trace and the information needed to score them.

Key generation costs 25.36 million compressions. Model-mean verification of a 64-byte message costs about 3,897 compressions.

## 1. The choice

Suppose a verifier hashes two children and obtains the root in the public key. What has it checked? Either it used the ordered pair used at key generation, or it evaluated a different ordered pair that gives the same root. A collision between two other pairs answers neither question. This is the usual Merkle authentication argument. The design choice is how far down the signature to apply it.

Consider a Winternitz key with 24 chain endpoints of 16 bytes each. One can hash their concatenation. There is then **one** honest vector, 384 bytes long, at the address of the key. BLINCS instead hashes adjacent pairs. Each call contains a 16-byte address and two 16-byte children. The address identifies the key, the height, and the pair at that height. After 23 calls one node remains. The price is 23 public targets instead of one. The gain is that every target has a short description and every call fits in one BLAKE3 block.

A **tweak** is a domain and its address, excluding the payload. Each public short-output tweak has one honest payload. Following the verifier backwards through the 23 calls therefore poses the same question 23 times: did this call use the honest payload at this tweak?

At the bottom of the signature the question changes. A signer opens one forest leaf in each of fifteen trees. Two signatures at the same **bottom address** $J$ can open different forest leaves. What matters to a forger is not just how often a randomly selected bottom address was used. It is what can be done with the openings at a bottom address worth choosing. Our classical bound grants the busiest one.

The signer faces a third question. Verification can establish that a Winternitz key authenticated a lower root. It cannot establish that an honest signing computation would have produced that root. Section 3 concerns what follows from acceptance. Section 6 concerns what a device should release.

The closest primitive comparison is experimental SLH-DSA-B-128s: 7,856 signature bytes at a budget of $2^{64}$ signatures per key. BLINCS spends more calls on endpoint folding, uses longer chains, and accepts a budget smaller by a factor of $2^{24}$. Its signature saves 2,096 bytes.

## 2. One signature from bottom to top

The signer has a 32-byte secret seed $S$. The public key $v$ consists of a 16-byte public seed followed by a 16-byte Merkle root. The root authenticates the top tree of a five-layer hypertree. The public compression key $P$ is the public seed followed by sixteen zero bytes.

Here is the path of one signature:

```text
S, v, opt_rand ──► salt key ──hash M──► R
                                    v, R ──► message key ──hash M──► μ ──► J
                                                              J, K_J, μ ──► 15 indices
                      K_J, 15 opened forest roots ──► commitment
                         commitment ──Winternitz + path──► layer-0 root
                       layer-0 root ──Winternitz + path──► layer-1 root
                                                   ... ──► public root
```

Take, for example, the three message bytes `00 80 ff`. The signer derives $K_{\rm salt}$ from $S$, $v$, and the 32-byte `opt_rand` value, then hashes those three raw bytes under $K_{\rm salt}$ to obtain $R$. It derives $K_1$ by `KDF_MSG` at $(v,R)$ and hashes the same three raw bytes under $K_1$ to obtain $\mu$. The verifier starts with the transmitted $R$; it makes only the second pass over the message.

The low 42 bits of the little-endian digest give $J$. To follow the address arithmetic, suppose $J=\mathtt{0x12345}$. The signer derives a 16-byte subset key $K_J$ from $S$ and $J$. `H_SUBSET` at $(J,K_J,\mu)$ selects fifteen 12-bit indices $x_t$. If $x_2=5$, the selected **forest leaf** in tree 2 is $g=4096\cdot2+5=\mathtt{0x2005}$. The signer supplies its secret and twelve siblings. The verifier hashes the secret and climbs to the root of tree 2. It does the same for the other fourteen trees.

The next tree has sixteen ordered children at its bottom level:
\[
(K_J,\mathrm{root}_0,\ldots,\mathrm{root}_{14}).
\]
Fifteen binary calls produce the commitment. Why put $K_J$ there? The verifier reads this key from the signature and uses it to select forest leaves. Authenticating only the fifteen roots would not force the verifier to use the honest key. Authenticating all sixteen children does.

The commitment is the first Winternitz target. At layer $\ell$, the **Winternitz key** is $(\ell,i)$, where $i$ is $J$ shifted right by the sum of the preceding layer heights. For the example, the layer-1 key index is $\mathtt{0x246}$. The layer heights, bottom first, are $[7,7,7,7,14]$.

Each key has 24 base-64 chains. A target determines 22 message digits and two checksum digits $v_c$. For digit $v_c$ the signer supplies state $z_{63-v_c}$; the verifier takes $v_c$ steps to $z_{63}$. The verifier folds the 24 endpoints, follows the authentication path, and uses the resulting root as the target for the next layer. The last path must reach the root in $v$.

The signature, in order, consists of the salt, the subset key, the forest openings, four short-path layers, and one long-path layer:
\[
32+16+3{,}120+1{,}984+608=5{,}760\text{ bytes}.
\]
Neither $J$ nor any target digit is sent. Appendix A specifies the bytes, including the thirteen serialization vectors.

## 3. Read verification backwards

Fix the seeds and the functions. They determine a finite honest computation, including the parts never requested by signing. The **canonical target** of $(0,i)$ is the honest forest commitment there. At every higher Winternitz key it is the honest root of the child subtree. Write $x_{\rm can}$ for this target and $p_{\rm cut}=63-v_c(x_{\rm can})$ for its chain-$c$ cut.

A **trace merge** means that the verification trace contains a call at tweak $t$ on a payload different from the honest payload at $t$, with the honest output at $t$. Equality of outputs at different tweaks is irrelevant.

**Theorem 1 (fresh-message trace classification).** If verification accepts on a message $M^*$ distinct from every signed message, at least one of the following holds:

| Constructor | Witness |
|---|---|
| `msgTarget` | The forged digest equals a signed digest. |
| `hypertree` | The trace contains a merge in a hypertree `NODE`, `WOTS_OTK_NODE`, or `CHAIN_STEP` call; or, for a verified target $x_S\ne x_{\rm can}$, a supplied chain start is the honest state at $p_S=63-v_c(x_S)<p_{\rm cut}$. |
| `commit` | The trace contains an `H_COMMIT_NODE` merge. |
| `forsTree` | The trace contains a forest `NODE` or `FORS_LEAF` merge. |
| `unopenedSecret` | The transmitted subset key is honest and at least one supplied forest secret is the honest secret at a selected forest leaf never opened by signing. |
| `subsetCover` | The digest is fresh, the transmitted subset key is honest, and every selected forest leaf has been opened by signing at $J^*$. |

**Proof.** Start at the root in the public key. At an honest output either the ordered payload is honest or the trace contains a merge. Descending a Merkle path without a merge forces the Winternitz public value to be honest. Descending its 23-call fold without a merge forces all 24 endpoints to be honest. Promotion of an unpaired child preserves equality without a call.

Suppose the verifier reached those endpoints from a changed target. Distinct valid digit strings are incomparable: increasing message digits and decreasing none strictly decreases the checksum integer, so at least one checksum digit must decrease. Interchanging the targets gives the other direction. Thus some verified digit exceeds the corresponding canonical digit.

For example, suppose the canonical digit on that chain is 18 and the verified digit is 21. The canonical cut is 45; the signature supplies a start at 42. Walk backwards from the honest endpoint at 63. Either a different state stepped to an honest next state, giving a trace merge, or the supplied state is the honest $z_{42}$. This works even if $(\ell,i)$ **never signed**: the child root or forest commitment still fixes digit 18. The proof compares the start with a canonical computation, not with a previous signature.

If the target did not change, the verified target is the honest root needed to continue the descent. Iteration through the five layers forces the honest commitment unless `hypertree` occurred. Descent through the commitment forces the honest $K_{J^*}$ and all fifteen honest roots unless `commit` occurred. Descent through the forest paths and terminal secret hashes forces the fifteen honest secrets unless `forsTree` occurred. A new opening gives `unopenedSecret`. With only old openings, an old digest gives `msgTarget` and a fresh digest gives `subsetCover`. ∎

**Mechanized statement and boundary.** The reported Lean 4.36.0 classification theorem is `ufors_fresh_message_classification`: for the abstract verifier, valid honest fixtures, acceptance, and freshness with respect to the signing records imply the six-way classification above. For the honest-computation interpretation, use the hypertree and forest constructed from secrets by `honestHtOfSecrets` and `honestForsOfSecrets`. Path consistency alone is not a construction of one global honest payload per tweak. The development also treats honest completeness, checksum incomparability, folds, chains, climbs, and address separation. The model uses abstract oracles, represents `Hash32` by `Nat`, abstracts derivation and raw message hashing in `hMsg`, and puts subset length and range in `VerifySpec`. The public compression key, verifying key, and root are separate parameters. Header injectivity is not a parser-refinement theorem. Neither BLAKE3 nor the probability bounds below are verified by this classification.

## 4. Price the alternatives in the classical ROM

Use one random function on a 256-bit key and an arbitrary byte string, returning 256 bits. Short calls take the first 128 bits. Give the adversary one verifying key, at most $n\le2^{40}$ adaptive signing queries, and at most $h$ direct classical whole-hash oracle queries, including oracle-dependent preprocessing. The adversary may select `opt_rand` from public history, freeze it, or repeat it. It has no secret-dependent side information from the signer. Its output wins if verification accepts on a message never submitted for signing.

**Theorem 2 (single-key adaptive classical ROM).** Let $C_{128}=7{,}297$. Then
\[
\operatorname{Adv}^{\rm EUF\text{-}CMA}
\le (h+1)B_{1,2^{-42}}
+\frac{3h+C_{128}+135}{2^{128}}
+\frac{6nh+4h+3n^2+6n+5}{2^{256}},
\]
capped at one. Here $B_{1,2^{-42}}$ is the average upper bound on the marked fraction when granted the busiest bottom address, at signing budget $n$, as derived below.

A direct query hashes one whole string, however long. A signer query buys a signature, not a unit of adversary computation. At the full budget the signing service itself performs roughly $2^{60}$ model-mean cached signing compressions on 64-byte messages. The oracle does not expose a BLAKE3 compression-state interface.

**Addressed calls (Lemmas 1 and 2).** First separate the secret, salt, derivation, message, subset, and public-tree interfaces; Appendix B couples them back to one oracle. Construct the honest public graph in topological order. At tweak $t$ form its honest payload $a_t$ without consulting the table at $t$. Give it an independent uniform short label $y_t$. Answer at $a_t$ with $y_t$ and elsewhere with an independent background function. This is the random-function law, since each tweak has one honest entry.

For the merge bound alone, reveal the honest fixture. A trial is the first direct or final-verifier evaluation at an off-honest payload at its specified tweak. It hits the specified honest label with probability $2^{-128}$. The 23 fold calls are 23 different tweaks; one direct query tests its answer against one label. Internal honest computations use the honest entries. The final verifier makes at most
\[
15(1+12)+15+5\cdot23+42+\sum_{\ell=0}^4V_\ell
=367+\sum_{\ell=0}^4V_\ell\le C_{128}
\]
short calls, where $V_\ell$ is the sum of the 24 digits at layer $\ell$. The total merge charge is $(h+C_{128})/2^{128}$.

**Hidden starts (Lemma 3).** Now keep the fixture hidden. Sample each forest secret and its leaf label independently. In a comparison game answer external calls at an unopened forest leaf from background; silently flag an exact guess of its secret. On opening, publish the secret and install its honest entry. Before the first correct guess this changes no earlier answer. Each direct test specifies one forest leaf, and the signature supplies fifteen final candidates. The unopened-secret charge is $(h+15)/2^{128}$.

For a Winternitz chain, first obtain its canonical target from below. Sample the strict prefix $z_0,\ldots,z_{p_{\rm cut}-1}$ and the cut anchor $z_{p_{\rm cut}}$ independently. Construct the suffix, endpoints, folds, and higher roots from the anchor upwards. The honest prefix maps $z_p$ to $z_{p+1}$ at the step-$p$ tweak. These assignments have the correct law at the distinct position tweaks. Answer external strict-prefix calls from background; silently flag a test on the designated $z_p$. Signing exposes anchors and authentication material, not strict prefixes. Higher cuts depend on lower roots built without the omitted prefix strings.

A direct trial specifies a key, a chain, **and a position**. A final-verifier walk first touching an honest strict prefix either starts there or gets there by a merge. The second alternative has already been counted. The earlier-start charge without merges is $(h+5\cdot24)/2^{128}$, at used and unused keys together. Both hidden-state arguments bound silent flags in the comparison game. They do not condition the hidden value on all previous guesses being wrong.

**Novel slots (Lemma 4).** Before interaction draw $n$ independent pairs $(\widetilde\mu_k,\widetilde X_k)$ of independent uniform 256-bit strings. Each digest fixes a bottom address; each subset string fixes fifteen indices. For each bottom address and tree form an envelope of openings from **all** $n$ slots, including unused ones.

Repeating `(opt_rand, message)` consumes no slot. On a novel pair, obtain a fresh salt output $R$, derive the message key $d$, and program the next slot's digest at $(d,M)$ and subset string at $(\widetilde J,K_{\widetilde J},\widetilde\mu)$. Stop on the freshness conflicts listed in Appendix B. Up to the first conflict these are fresh inputs assigned fresh uniform outputs. It is the original padded table, not the signing records conditioned on successful programming, that has independent slots.

Fix this table for the background-trial argument. A fresh forged digest requiring `subsetCover` needs an unprogrammed subset input. At the first background evaluation of such an input the fifteen indices are independent uniform indices. They must all land in the envelope at the queried bottom address. This necessity holds even if the query preceded the pertinent signature, or preceded the message query that eventually made its digest reachable. There are at most $h+1$ first background subset evaluations. Similarly, a fresh forged *message* gives a nonprogrammed message input; among at most $h+1$ first background message evaluations, each hits the padded set of digests with probability at most $n/2^{256}$.

**Price of granting the busiest bottom address.** Consider up to $n$ novel draws per key for $U$ independent keys. Suppose each draw, conditional on preceding history, hits any specified bottom address with probability at most $\alpha$. Let $M_U$ be the maximum novel load over all keys and bottom addresses. A load of $r$ opens at most $\min(r,4096)$ indices per tree. Set
\[
p(r)=\left(\frac{\min(r,4096)}{4096}\right)^{15}.
\]
For $r$ specified slots at one key and address, iterated conditioning bounds the probability of hits in all $r$ by $\alpha^r$. Consequently
\[
\Pr[M_U\ge r]\le \min\left\{1,U2^{42}\binom nr\alpha^r\right\}.
\]
Write $p(M_U)$ as the sum of the increments of $p$ times the indicators of these tail events. Substitution gives the rational upper bound $B_{U,\alpha}$ on $\mathbb E p(M_U)$ in Appendix C. There is no independence assumption on loads at different addresses. Exact binomial tails could tighten the union bound: under the conditional premise the load of one specified address is stochastically dominated by $\mathrm{Bin}(n,\alpha)$.

Three fractions answer three different questions:

* **Fixed transcript.** At bottom address $j$ the marked fraction for one fresh uniform subset trial is exactly $\prod_{t=0}^{14}(|C_t(j)|/4096)$, where $C_t(j)$ is the opened set. Ten distinct openings in each tree and eleven distinct openings in each tree give different fractions.
* **Granted bottom address.** For one fresh background subset trial, the marked fraction anywhere is bounded by $p(M_U)$ for this padded table. Average **after** taking the maximum. At $U=1$, $n=2^{40}$, $\alpha=2^{-42}$ the denominator of the certified average bound is about $2^{130}$ per trial. Appendix C gives the hundredths floor. Multiplying by $h+1$ accounts for all background subset trials, without charging separately for query order.
* **Independently routed trial.** With independent uniform signing draws and an independently uniform fresh address and selection, the average covered fraction instead is
  \[
  \mathbb E_{L\sim\mathrm{Bin}(n,2^{-42})}
  \left[\left(1-(1-1/4096)^L\right)^{15}\right].
  \]
  Conditional on $L$, the trees receive independent index draws. This experiment neither grants the busiest bottom address nor models adaptive message and salt selection.

Summing the trace-event bounds and the programming and coupling charges in Appendix B proves Theorem 2. No interleaved target subset resilience assumption enters this calculation.

**Example.** With $n=2^{40}$ signatures and $h=2^{64}$ direct whole-hash queries, the leading probability upper bound is approximately $(3+2^{-2.04})2^{-64}\approx2^{-62.30}$. The fixed 128-bit numerator is $7{,}432$ and the 256-bit terms are negligible at these budgets. The subset certificate is not the exponent of the forgery bound.

## 5. What must hold for keyed BLAKE3

**Theorem 3 (Extraction of concrete property witnesses).** First replace the secret tagged function by a random function on its serialized inputs, preserving repeats, pairing, and truncation. Then replace raw salt hashing by a real-or-random collection indexed by salt identity. In the real collection, distinct identities receive uniform keys and equal actual keys implement the same concrete function. In the ideal collection, distinct identities have independent random functions. Repeated `opt_rand` uses the same identity in both branches.

In the last hybrid, keep public derivation, raw message hashing, subset selection, and the entire public graph concrete. Give the adversary the verifying key, public algorithms, and an adaptive signing interface. The challenger keeps the signing records and can compute the honest fixture. Define five success tests in that experiment:

| Game | Submission and test |
|---|---|
| `M-eTCR` | Submit $(R,M)$ with $M$ fresh. Derive the actual message key and digest. Win if the digest equals a signed digest. |
| `SM-TCR-list` | Submit at most 7,297 pairs (public tweak, payload). Win if some pair at a valid honest tweak in `06`–`0A` differs from its honest payload and gives its honest short output. |
| `WOTS-PRE-list` | Submit at most 120 tuples $(\ell,i,c,p,z)$. Win if some valid tuple has $p$ strictly below the canonical cut and $z$ equal to the honest state there. No prior use of $(\ell,i)$ is required. |
| `FORS-PRE-list` | Submit at most fifteen tuples $(J,g,s)$. Win if some valid tuple gives the honest secret of a forest leaf never opened by signing. |
| `U-TSR_reachable` | Submit $(R,M,K)$ with $M$ fresh. Derive the actual $\mu$ and $J$. Win if $\mu$ is fresh, $K$ is the honest $K_J$, and the resulting subset selects only opened forest leaves at $J$. |

Malformed entries cannot win. None of the tests requires an accepting signature. With advantages at the resources of the corresponding simulations,
\[
\begin{aligned}
\operatorname{Adv}^{\rm EUF\text{-}CMA}\le{}&
\operatorname{Adv}^{\rm PRF}_{S}
+\operatorname{Adv}^{\rm PRF}_{\rm salt\ collection}
+\operatorname{Adv}^{\rm M\text{-}eTCR}
+\operatorname{Adv}^{\rm SM\text{-}TCR\text{-}list}\\
&+\operatorname{Adv}^{\rm WOTS\text{-}PRE\text{-}list}
+\operatorname{Adv}^{\rm FORS\text{-}PRE\text{-}list}
+\operatorname{Adv}^{\rm U\text{-}TSR}_{\rm reachable}.
\end{aligned}
\]

**Proof.** In each of the first two hops simulate key generation and signing with the challenge interface and score fresh-message forgery success. Only raw salt hashing needs the salt identity's hash function. This gives the two hybrid differences.

In the last hybrid run public verification on the forgery. Report its salt and message, its short-call trace, its addressed chain starts, its addressed forest secrets, or its salt, message, and subset key, according to the game. Theorem 1 puts a winning submission in at least one game. The three list coefficients are **one because the challenger scores the list**. The verifier knows the calls it made; it need not know which entry is a witness. Selecting one entry uniformly from a padded list for a single-witness game can cost factors of 7,297, 120, and 15, respectively. ∎

**Reusable part: a distinct-tweak graph.** Fix a public key, a topological order, distinct tweaks assigned by the graph builder, and injective payload constructors (fixed-width ordered concatenation in BLINCS) that bind every source value and checked child. Compute each label by the public function on its tweak and constructed payload. Specify a disclosure interface: it may return selected sources, labels, and paths as functions of the graph and public requests. Give the adversary the public key and that interface, not the hidden graph. Score a bounded list of tweak-payload pairs against that *same graph*. For any authenticated descent starting at an honest label, a differing checked child implies a winning list entry: because the payload constructor binds each child injectively, equality of payloads forces equality of every checked child, so we take the first call on the descent whose ordered payload differs. Identity edges, such as singleton promotion, preserve equality. This statement applies unchanged to the 24-endpoint fold. It says how to extract a list; estimating advantage requires the graph's actual input distribution and disclosures.

Two other interfaces matter. A position-tweaked chain has a target-dependent cut, a public endpoint, and an optional disclosure of the cut anchor; its prefix test asks for an exact state strictly before the cut. BLINCS also discloses authentication material and signatures at related keys, and sets higher cuts using lower roots. A hedged router takes message and randomness, produces a salt and digest, and opens partitioned subsets at the derived address. Its coverage test asks for a reachable fresh pair; BLINCS additionally discloses $K_J$ at a visited address and authenticates the commitment above the openings. Dropping these surrounding disclosures requires a simulation argument.

| Comparison with SPHINCS+ proof games | Common question | Distribution that must be preserved |
|---|---|---|
| DM-SPR / SM-TCR-type tweakable-hash games | Can a different payload reproduce a target at its tweak? | BLINCS honest payloads include predecessor outputs under the same public primitive. The graph and disclosure schedule, target-selection time, and list scoring matter. |
| Preimage properties for hidden chain or forest material | Can an adversary name an unreleased value? | The chain position, canonical cut, previously released anchors, and correlated path labels belong to the experiment. |
| ITSR and related message/subset games | Can a new selection reuse old openings? | `U-TSR_reachable` includes the actual salt-derived message key, digest, bottom address, transmitted subset key, and adaptive opening history. |

The SPHINCS+ proof and its corrected treatment specify primitive and structured subset games; FIPS 205 specifies algorithms. We have no embedding that turns an independently sampled target challenge into the BLINCS graph with its required distribution and timing. In particular, reachable coverage is a BLINCS obligation, not a measured property of BLAKE3.

**Resources.** Counts below are for one simulation or scoring procedure, not multiplied into a probability. A challenger supplying a signing oracle bears its simulation cost.

| Task | Work and storage |
|---|---|
| Set up one key | 25,362,431 compression-equivalents in the concrete computation, including $16{,}384\cdot12$ secret pair derivations. The optional top cache occupies 262,128 bytes. |
| Simulate $n$ signatures | One forest alone uses 30,720 `PRF_PAIR` calls per novel construction. Four complete lower subtrees add $4\cdot128\cdot12$ pair calls. Section 7 gives full cached costs including the top work, message reads, and self-check; challenge-interface calls replace the corresponding concrete operations in a hybrid. |
| Maintain the experiment | Memoize random functions at inputs used. Index signed digests and opened forest leaves; at most $n$ signing records and $15n$ opening records suffice in addition to function tables and message-freshness records. |
| Extract lists | One public verification. At most 7,297 short-call records of at most 48 input bytes each, 120 addressed starts, and fifteen addressed secrets. Lists can be collected separately. |
| Score graph candidates | For each candidate, fetch or reconstruct its honest payload and label. A full top subtree costs at most key-generation work; a full lower subtree costs 198,143 compressions; a full forest and commitment cost 153,600 after deriving $K_J$. Shared subcomputations can be cached. |
| Score prefix or forest candidates | Compute the canonical target for an addressed chain from the forest or lower subtree, derive its secret pair and advance to $p$. An addressed forest secret needs one pair derivation and an opening-record lookup. |
| Score digest or coverage | Derive the message key and hash the submitted message. Test digest membership; for coverage also derive/check $K_J$, evaluate the subset call, and test fifteen memberships. |

**What breaks and what survives.**

| Degradation | Consequence |
|---|---|
| Secret tagged PRF | Seed recovery permits signing. A PRF distinguisher alone invalidates a hybrid estimate, not necessarily a signature. |
| Salt hedge | Predictable routing can invalidate load control. Fixed `opt_rand` is not fixed public $R$: the specified computation still uses a secret and the message. |
| Message derivation or hashing | A *reachable* signed-digest match defeats digest freshness. There is no independent-challenge premise or unkeyed prehash here. |
| Public short calls | An addressed honest-output merge defeats the corresponding descent step. A collision between two nonhonest payloads does not; one local merge need not produce a forgery. |
| Hidden chain or forest material | An exact earlier state crosses that chain's cut. An exact unopened secret opens that forest leaf. The other chains or selections remain constrained. |
| Subset selection or routing | Reachable coverage removes the need for a new opening. Changing $R$ can change $\mu$ but gives no reroll at fixed $(J,K_J,\mu)$. Routing outside the conditional $\alpha$ premise loses that occupancy certificate. |
| Commitment binding | Omitting $K_J$ from an authenticated opening would remove the inference that the submitted key is honest. Secrecy of a previously opened $K_J$ is unnecessary. |

**Primitive choice.** BLAKE3 has native 256-bit keyed mode: with the public seed in the key input, a 16-byte address and two 16-byte children fit in one compression. Independent calls batch well in software. Nothing in this argument orders the addressed second-preimage resistance of seven-round BLAKE3, SHA-256, and Keccak.

The cryptanalytic questions in the literature differ. Li, Liu, and Wang report a 38-step SHA-256 collision attack and a 39-step differential characteristic. The November 2026 report attributed to Porechna et al. describes a heuristic two-block collision attack on 39 of 64 SHA-256 steps, estimated at about $2^{98.7}$ compression-equivalents with 1 MiB of memory, without a full-scale run. Song, Liao, and Guo study classical collisions for round-reduced Keccak, reaching five rounds for the cited SHA3-256 result. HashSmash lists exploratory collision targets at one and two of seven BLAKE3 rounds; a target is not an executed attack. Reduced-round compression-function distinguishers and preimage studies in the BLAKE2/BLAKE3 family, including work around three to four rounds, concern different interfaces again. None of these results prices a known-public-key, fixed-flag, truncated-output BLINCS target. The standardized primitives also bring independent scrutiny not supplied by a signature proof.

**Boundary.** Appendix D treats quantum subset search after independent classical preprocessing. Adaptive QROM EUF-CMA and multi-user EUF-CMA remain open. For example, at $U=2^{40}$ independent keys the expected number of equal public-seed pairs is $\binom U2/2^{128}\approx2^{-49}$. Equality gives a shared public tree key, not automatically a forgery. A fleet occupancy calculation does not analyze that shared key.

## 6. What a signer must protect

**Working set.** A signer hashes 61,440 forest secrets per signature. Of these, 61,425 do not appear in that signature. Strict Winternitz prefixes, unopened subset keys, $S$, and the ephemeral $K_{\rm salt}$ also require protection. Compute all forest leaves and all Winternitz public values in the four lower subtrees, retaining the selected openings and anchors. Uniform construction counts remove one source of variation; they do not make secret-dependent loads, skipped steps, or temporary copies constant-time. Use constant-time secret processing. Erase $K_{\rm salt}$ immediately after computing $R$ and account explicitly for stack, register, and SIMD temporaries.

**Message contract.** Salt hashing, message hashing, and verification before release must read the same stable bytes. Pin, copy, or otherwise protect the input across all three reads. The verifier needs only one read. Acceptance authenticates the bytes read, not later contents of mutable storage.

**Hedge and lifetime.** Always perform the secret salt-key derivation and raw salt hash. Supply exactly 32 bytes of `opt_rand`; an interface offering a no-randomness option can supply 32 zero bytes, not an omitted field. Fixed randomness repeats the signature on the same message. It neither removes the secret hedge nor repairs weak key generation. Track total uses across replicas, restored devices, backups, and VM snapshots; stateless address selection cannot enforce a fleet-wide counter. Set a rotation threshold well below $2^{40}$ and retire the key before exceeding the budget.

**Validity versus canonicality.** Verify the complete candidate before release; release nothing on failure. Changing a passed root while leaving inconsistent lower material produces a nonverifying candidate. A coherent noncanonical subtree is different: its lower material verifies to its own root. A signer authenticating that root can produce a valid signature while violating the one-canonical-target invariant at the next Winternitz key. Verification does not check canonicality or the secret computation of $R$.

This grafting surface includes the forest commitment and layers 0–3. Their share of model-mean cached signing compressions on a 64-byte message is $(153{,}600+792{,}572)/952{,}441.2=99.34\%$: a fraction of **work**, not fault risk. A changed forest commitment changes the layer-0 target. Subtree roots from layers 0, 1, 2, and 3 have scopes of $2^7,2^{14},2^{21},2^{28}$ bottom addresses, respectively. The largest covers $1/16{,}384$ of the address space. Scope counts descendants, not forgeries.

**Active-fault contract.** Sample `opt_rand` once. Sign the same protected message twice under the same trusted key and parameters with that same `opt_rand`. Recompute intermediates independently; use trusted cache contents or validate them independently. Verify before release, compare **all** signature bytes with a glitch-hardened comparison, and protect the release decision itself. Release nothing on mismatch. Shared randomness makes honest results comparable. A shared corrupted intermediate defeats the comparison. Verification alone costs about 0.4% of normal signing work; independent double signing costs approximately twice normal signing and relies on failures not being correlated across the checks.

## 7. Cost and alternatives

**Bytes.** The verifying key is 32 bytes. The signature is 5,760 bytes (5.625 KiB). A top cache stores 16,383 internal nodes, 262,128 bytes; verification does not use it.

**Intrinsic work.** Let $c_M$ be the whole-hash compression count of Appendix A for $|M|$ bytes. Let $s$ be the Winternitz checksum integer. The digit sum is
\[
V=1386-63\lfloor s/64\rfloor.
\]
For a uniform 128-bit target the first 21 message digits are independent uniform base-64 digits and the last is uniform on $\{0,1,2,3\}$. The checksum residue modulo 64 is uniform. Thus $\mathbb E\lfloor s/64\rfloor=(\mathbb E s-31.5)/64$, giving
\[
\min V=63,\qquad \mathbb E V=90{,}279/128=705.3046875,\qquad \max V=1386.
\]
Key generation takes $16{,}384(12+1512+23)+16{,}383=25{,}362{,}431$ compressions. The terms in parentheses are pair derivations, chain steps, and folds.

| Operation | Exact compressions | Min / model mean / max, 0 or 64 B | Model mean, 1 KiB / 4 KiB |
|---|---|---:|---:|
| Cached Sign, including verification | $949{,}617+3c_M+\sum_{\ell=0}^3 V_\ell$ | 949,872 / 952,441.2 / 955,164 | 952,486.2 / 952,639.2 |
| Verify | $369+c_M+\sum_{\ell=0}^4 V_\ell$ | 685 / 3,896.5 / 7,300 | 3,911.5 / 3,962.5 |

The forest and its commitment cost 153,600. Each lower subtree costs $128(12+1512+23)+127$. The top internal-node cache omits the sibling Winternitz public value at the bottom of the path; the signer must compute it. The selected top key's signing prefixes and the self-check's verification suffixes together form complete chains, explaining the absence of $V_4$ in cached Sign.

SLH-DSA-B-128s uses *addressed*, unkeyed BLAKE3. Its 80-byte binary hash costs two compressions, its 608-byte endpoint hash ten, and its 272-byte forest hash five. Its reported intrinsic costs are about 293,000 compressions for key generation, 1.99 million for top-cached signing, and 2,423 for verification. BLINCS pays roughly $1.6$ times the verifier compressions at its lower lifetime budget. Both verify in one pass; the SLH variant hashes a 48-byte prefix before the message.

**Reported same-host times.** Apple M6, one thread, 64-byte message; these are reported implementation measurements, not a matched SIMD experiment or independently reproduced timings. The BLINCS implementation is unaudited.

| Implementation | KeyGen | Sign | Verify |
|---|---:|---:|---:|
| BLINCS, SIMD Rust, top-cached signer | 166.6 ms | 6.71 ms | 48.0 µs |
| BLINCS, portable scalar C verifier | — | — | 174.8 µs |
| SLH-DSA-B-128s, scalar RustCrypto | 15.50 ms | 118.6 ms | 123.9 µs |
| SLH-DSA-B-128f, scalar Rust | 0.237 ms | 5.65 ms | 349.3 µs |
| SLH-DSA-SHA2-128s, OpenSSL 4.1.0, ARMv8-SHA2 | 7.11 ms | 54.91 ms | 57.98 µs |
| SLH-DSA-SHAKE-128s, OpenSSL 4.1.0 | 37.92 ms | 285.0 ms | 291.5 µs |

Reported SIMD BLINCS P99 was 6.74 ms for signing and 52.8 µs for verification; minimum verification time was 41.2 µs. Reported 12-thread key generation took 34.9 ms. The scalar BLINCS vector used 4,087 compressions; proportional scaling to the model mean gives an *estimate* of about 167 µs. Cache policy, batching, primitive acceleration, self-check policy, and lifetime budget belong in any construction-level comparison.

A pre-final **5,752-byte** verifier used 2.37–2.95 million retired Thumb-2 instructions in Cortex-M33 QEMU emulation on 0–4,096-byte messages. Reported stack use was 1,064–1,120 bytes for one chunk and 2,080 bytes for multiple chunks, with 10.5–11.2 KiB of code. These are emulated instruction counts for a different wire format. Reproducing a timing requires the hardware identifier, source revisions, toolchain, build flags, cache and self-check configuration, commands, and measurement logs.

**Matched-budget sponge sketches.** Count fixed-width `key32 || input` and sponge padding, not KMAC. At $2^{64}$ uses the address has 66 bits and `le96` replaces `le64`: subset and ordered-node inputs occupy 64 and 52 bytes before the 32-byte key prefix. Fixed public calls fit one SHAKE128 rate block (168 bytes) or SHAKE256/Keccak-256 rate block (136 bytes). FIPS 205's SHAKE-128s parameter set uses SHAKE256. All sketches retain 32-byte salts.

| Sketch and budget | Heights; forest | Signature | Cached lower+forest permutations | Floor of $-\log_2 B$ per fresh granted-address subset trial |
|---|---|---:|---:|---:|
| SHAKE128, $2^{64}$, base 16 | $[9^6,12]$; $16\times2^{12}$ | 8,352 B | 1,939,450 | 130.93 |
| SHAKE128, $2^{64}$, base 64 | $[7^6,10,14]$; $16\times2^{12}$ | 7,504 B | 2,937,849 | 130.93 |
| SHAKE128, $2^{64}$, base 64 | $[9^6,12]$; $16\times2^{12}$ | 7,120 B | 4,919,290 | 130.93 |
| Keccak-256, $2^{32}$, base 64 | $[7^3,14]$; $16\times2^{11}$ | 5,216 B | 676,349 | 130.58 |

Exponents in height lists denote repetition. The last sketch uses 35 address bits and about 3,159 model-mean verification permutations. The base-16 sketch is close to the cited 1.91 million cached lower+forest permutations for SLH-DSA-SHAKE-128s. These are operation counts for sketches, not timings or suite variants.

**Design alternatives and ablations.**

| Change | What it buys; what must be reanalyzed |
|---|---|
| Remove $K_J$ from selection **and** commitment | Removes a derivation and a wire field. A simpler baseline takes 42 address bits and 180 disjoint selection bits directly from $\mu$, removing the subset call too. The current suite separates routing from a further addressed selection keyed by a value not published until use. The split-digest baseline concentrates both tasks in digest quality; the present proof does not compare their concrete security. |
| One secret salt subkey per signing key | Hash fixed-width `opt_rand` followed by $M$ under a domain-separated subkey. This replaces the per-identity collection with one secret-key interface, at the price of a prefix and, if cached, a longer-lived secret. Verification need not change. |
| Shorten public $R$ to 16 bytes | Saves 16 bytes. For $2^{40}$ novel uniform draws the salt-repeat birthday charge changes from about $2^{-177}$ at 32 bytes to $2^{-49}$ at 16 bytes. This is a proof cost; a repeated salt alone is not a forgery. |
| Widen public values to 192 bits | An ordered node still fits: $16+2\cdot24=64$ bytes. A 256-bit node would occupy 80 bytes. Widening changes key derivation, paired secrets, digit encoding, and wire layout. It does not by itself improve subset coverage, which would become a limiting term. |
| Require $2^{64}$ uses instead of $2^{40}$ | The same address space no longer gives the stated occupancy bound. Widen the address and reprice the forest and hypertree; the sponge sketches illustrate the wire/work exchange at a matched budget. |

BLINCS is a research choice for a workload that values 2,096 fewer signature bytes, can enforce the lower lifetime budget, and can afford expensive key generation and longer verifier walks. A deployment that needs a standardized hash-based signature, an audited implementation, or an established adaptive quantum security argument should not substitute BLINCS on the strength of a classical bound or a batching benchmark.

## Appendix A. Normative specification and known-answer serialization vectors (`PID = 0x55`)

| Parameter | Value |
|---|---|
| Suite | `BLINCS-BLAKE3-q40-7-7-7-7-14` |
| Protocol byte | `55` hexadecimal |
| Signing budget; bottom address | $q_s\le2^{40}$; 42 bits |
| Forest | 15 trees, height 12 |
| Hypertree | Heights 7, 7, 7, 7, 14 bottom to top |
| Winternitz | Base 64, 24 chains, 63 steps per full chain |
| Public node, chain state, forest secret, subset key | 16 bytes each |
| $S$, `pk_seed` | Independent uniform 32 bytes and 16 bytes |
| $v$, $P$ | `pk_seed || root`, `pk_seed ||` sixteen zero bytes |
| $R$, `opt_rand` | 32 bytes each |
| Optional top cache | 16,383 internal nodes, 262,128 bytes |

Use keyed BLAKE3 with a 32-byte key. Short output consists of the **first** 16 output bytes. Hexadecimal tags denote single bytes. Write $0^m$ for $m$ zero bytes and $\operatorname{le}k$ for a fixed width of $k$ **bits**, little-endian. Define
\[
D(t,a,b,i)=\mathtt{55}\mathbin\|t\mathbin\|a\mathbin\|b\mathbin\|\operatorname{le64}(i).
\]
The first four fields are one byte each. In the table, $L,R'$ are ordered 16-byte children, $z,s'$ are 16-byte strings, and concatenation is in displayed order.

| Key | Domain | Input | Input B | Output B |
|---|---|---|---:|---:|
| $S$ | `01 PRF_PAIR` | $D(\mathtt{01},\ell,\mathrm{role},i)\|\operatorname{le32}(\mathrm{pair})$ | 16 | 32 |
| $S$ | `02 PRF_KEY` | $D(\mathtt{02},0,0,J)\|0^4$ | 16 | 16 |
| $S$ | `03 KDF_SALT` | $\mathtt{55\,03}\|0^{30}\|v\|\mathrm{opt\_rand}$ | 96 | 32 |
| $K_{\rm salt}$ | `H_SALT` | raw $M$ | $|M|$ | 32 |
| $v$ | `04 KDF_MSG` | $\mathtt{55\,04}\|0^6\|R$ | 40 | 32 |
| $v$ | `05 H_SUBSET` | $\mathtt{55\,05}\|0^2\|\operatorname{le64}(J)\|K_J\|\mu$ | 60 | 32 |
| $K_1$ | `H_MSG` | raw $M$ | $|M|$ | 32 |
| $P$ | `06 FORS_LEAF` | $D(\mathtt{06},0,0,J)\|\operatorname{le32}(g)\|s'$ | 32 | 16 |
| $P$ | `07 CHAIN_STEP` | $D(\mathtt{07},\ell,c,i)\|\operatorname{le32}(p)\|z$ | 32 | 16 |
| $P$ | `08 WOTS_OTK_NODE` | $D(\mathtt{08},\ell,h,i)\|\operatorname{le32}(u)\|L\|R'$ | 48 | 16 |
| $P$ | `09 NODE` | $D(\mathtt{09},\ell,h,\mathrm{tree})\|\operatorname{le32}(u)\|L\|R'$ | 48 | 16 |
| $P$ | `0A H_COMMIT_NODE` | $D(\mathtt{0A},0,h,J)\|\operatorname{le32}(u)\|L\|R'$ | 48 | 16 |

The two raw domains have no serialized tag. The intrinsic compression count is
\[
c(m)=
\begin{cases}
1,&m=0,\\
\lceil m/64\rceil+\lceil m/1024\rceil-1,&m>0.
\end{cases}
\]
All public short calls use counter zero and flags `CHUNK_START | CHUNK_END | ROOT | KEYED_HASH` (27). `KDF_MSG` and `H_SUBSET` also take one compression. `KDF_SALT` takes **two**.

**Secret sources.** `PRF_PAIR` returns the even secret in bytes $[0,16)$ and the odd secret in $[16,32)$. Use $(\ell,\mathrm{role},i,\mathrm{pair})=(\mathtt{FF},0,J,\lfloor g/2\rfloor)$ for a forest leaf and $(\ell,1,i,\lfloor c/2\rfloor)$ for a Winternitz chain. The latter $i$ is the global key index at that layer. `PRF_KEY` places the eight bytes of $J$ immediately after `55 02 00 00`, followed by four zero bytes.

**Forest and commitment.** Decode the first eight bytes of $\mu$ little-endian and reduce modulo $2^{42}$ to obtain $J$. Number subset output bits from zero, least significant first in each byte. Bits $12t,\ldots,12t+11$ in increasing significance give $x_t$ for $0\le t<15$; set $g=4096t+x_t$. Hash the secret with `FORS_LEAF`. At child height $h=0,\ldots,11$ use `NODE` with layer `FF`, tree $J$, and parent index $g\mathbin{\gg}(h+1)$. Path bit zero means the running value is the left child. Build a complete binary tree on $(K_J,\mathrm{root}_0,\ldots,\mathrm{root}_{14})$ with `H_COMMIT_NODE`, child height beginning at zero and parent index within its level.

**Winternitz and hypertree.** For a 16-byte target $y$ set
\[
Y=\sum_{j=0}^{15}y[j]2^{8j},\quad
v_c=\lfloor Y/2^{6c}\rfloor\bmod64\quad(0\le c<22),\quad
s=\sum_{c=0}^{21}(63-v_c).
\]
Here $v_{21}\le3$ and $60\le s\le1386$. Set $v_{22}=s\bmod64$ and $v_{23}=\lfloor s/64\rfloor$. `CHAIN_STEP` at $p$ takes $z_p$ to $z_{p+1}$. Release $z_{63-v_c}$.

Let $i=J\mathbin{\gg}\sum_{d<\ell}h_d$. Use $i$ unchanged for secret generation, steps, and folds. Fold adjacent ordered pairs with child height starting at zero and parent index within the level:
\[
24\to12\to6\to3\to2\to1.
\]
At height 3 promote the singleton unchanged. The low $h_\ell$ bits of $i$ give the local path index $k$; the remaining bits give the tree identifier. For `NODE` use the layer, child height $h$, tree identifier, and parent index $k\mathbin{\gg}(h+1)$. Supply siblings bottom to top, ordering children by the path bit.

**Algorithms and wire format.** Key generation computes all Winternitz public values in the layer-4 tree and its Merkle root. Signing derives $K_{\rm salt}$, $R$, $K_1$, $\mu$, $J$, $K_J$, and the indices in that order; constructs the forest openings and commitment; then authenticates the commitment and successive roots through layers 0–4. Verify the complete candidate before release. Verification rejects lengths other than 5,760 bytes, derives $K_1$ using the transmitted $R$, hashes raw $M$ from byte zero, computes $J$ and the subset using the transmitted $K_J$, and reconstructs the commitment and five roots. Accept exactly when the last root equals $v[16:32]$.

| Half-open byte interval | Contents |
|---|---|
| $[0,32)$ | $R$ |
| $[32,48)$ | $K_J$ |
| $[48,3168)$ | Fifteen records in tree order, each secret then twelve siblings |
| $[3168,5152)$ | Layers 0–3 in order, each 24 states in chain order then seven siblings |
| $[5152,5760)$ | Layer 4, 24 states then fourteen siblings |

There are no padding bits, optional fields, or transmitted digit strings.

**Thirteen serialization answers.** These are expected *hash input bytes*, not answers from a compression implementation. In the table, juxtapose the groups exactly. `A = 00 01 ... 0f`, `B = 10 11 ... 1f`, `V = A B`, `O = 20 21 ... 3f`; `Z(n)` is $n$ zero bytes. Set $v=\mathtt V$, `opt_rand` and $R$ to `O`, $K_J=\mathtt A$, $\mu=\mathtt V$, and $M=\mathtt{00\,80\,ff}$ in the respective independent tests. The literal byte groups are `j = 45 23 01 00 00 00 00 00` and `i = 46 02 00 00 00 00 00 00`. As an arithmetic cross-check independent of a pack routine, $\mathtt{0x12345}\gg7=\mathtt{0x246}$, $\mathtt{0x2005}\gg1=\mathtt{0x1002}$ and $\mathtt{0x2005}\gg3=\mathtt{0x400}$.

| # | Case | Expected bytes |
|---:|---|---|
| 1 | `PRF_PAIR`, forest $g=\mathtt{0x2005}$ | `55 01 ff 00 j 02 10 00 00` |
| 2 | `PRF_PAIR`, Winternitz layer 1, chain 5 | `55 01 01 01 i 02 00 00 00` |
| 3 | `PRF_KEY` | `55 02 00 00 j 00 00 00 00` |
| 4 | `KDF_SALT` | `55 03 Z(30) V O` |
| 5 | `H_SALT`, key $K_{\rm salt}$ | `00 80 ff` |
| 6 | `KDF_MSG` | `55 04 Z(6) O` |
| 7 | `H_SUBSET` | `55 05 00 00 j A V` |
| 8 | `H_MSG`, key $K_1$ | `00 80 ff` |
| 9 | `FORS_LEAF`, secret `A` | `55 06 00 00 j 05 20 00 00 A` |
| 10 | `CHAIN_STEP`, chain 5, position 9 | `55 07 01 05 i 09 00 00 00 A` |
| 11 | `WOTS_OTK_NODE`, final pair | `55 08 01 04 i 00 00 00 00 A B` |
| 12 | `NODE`, forest child height 2 | `55 09 ff 02 j 00 04 00 00 A B` |
| 13 | `H_COMMIT_NODE`, child height 1, parent 2 | `55 0a 00 01 j 02 00 00 00 A B` |

In case 11 the promoted third value from height 3 is `B` itself, with no intervening call. For target $0^{16}$ the 22 message digits are zero and the checksum digits are $(42,21)$. For sixteen `ff` bytes the digits are 21 copies of 63, then 3, then checksum digits $(60,0)$.

An implementation test should capture the actual key and bytes at the hash interface, compare against literals, and count the named cases that ran. Checks must survive optimized execution. These serialization answers do not replace cross-implementation tests of a fixed-seed full signature or tests on both sides of the 64-byte block and 1,024-byte chunk boundaries.

## Appendix B. Classical ROM dispatcher and complete 256-bit ledger

Use lazy tables: a read at a new input samples uniformly, and a repeat returns the stored result. Keep separate internal tables for secret tags, salt functions by identity, public derivation, public subset, and public tree calls. Use **one** raw message table indexed by actual `(key, bytes)`. Store a consistent independent high half for any short public result requested in full.

The following is game pseudocode. `stop` marks a charged conflict in a coupling or programming comparison. `flag` records a silent hidden-state test in a *separate* comparison and does not stop or affect the answer. Ordinary internal reads in the typed game do not run the external dispatcher.

```text
direct(K, I):                         # count exactly one of h
    record K among direct keys
    if K == S or K is a current hidden salt key: stop in coupling
    if K == v and I parses as 04(R):
        record R among direct derivation inputs
        return derive(R)
    if K == v and I parses as 05(J, A, mu):
        record mu among direct subset digests
        return subset[J, A, mu]
    if K == P and I parses as a public 06..0A call (t, a):
        return full_public_answer(t, a, external=true)
    record K among external raw-message keys
    return raw[K, I]

derive(R):                            # internal, external, or final verifier
    if R is new:
        d = fresh256()
        if d in {S, v, P} or d is a current salt key: stop in coupling
        derivation[R] = d
    return derivation[R]

salt_identity(o):                     # internal only, o = opt_rand
    if o is new:
        a = secret_tagged_03(v, o)
        if a in {S, v, P}, earlier salt keys, direct keys,
           or keys already returned by derive: stop in coupling
        salt_key[o] = a
    return o

internal_sign(o, M):
    if (o, M) is a replay: return previous signature
    id = salt_identity(o)
    R = salt_by_identity[id, M]
    d = derive(R)
    mu = raw[d, M]
    J = low42(mu)
    A = first16(secret_tagged_02(J))
    X = subset[J, A, mu]
    build openings, commitment, and hypertree using secret_tagged_01
        and honest public calls; self-verify using internal calls
    record digest and openings; return signature

final_verify(signature, M):
    parse or reject
    d = derive(transmitted R)
    mu = raw[d, M]
    X = subset[low42(mu), transmitted subset key, mu]
    run public verification and compare the root
```

Parsing uses Appendix A, including keys, constants, widths, and lengths, with an **exact-byte parser**: noncanonical encodings or out-of-range field bits are rejected as unrecognized rather than masked into canonical queries. Unrecognized inputs receive consistent background answers. Distinct public tags cannot parse as one another, even if $v=P$. Secret tagged values are not returned via a secret oracle. In the typed comparison $S$ is independent of the fixture; also charge $S\in\{v,P\}$ at setup. Compare a salt key and a derived message key when the **later** one is created, including keys created after earlier direct guesses. Repeated derivations returning the same actual message key deliberately share `raw`. In the absence of the charged equalities every entry can be filled from a single keyed random oracle.

For the padded-slot comparison replace the novel-pair portion through `X` by:

```text
id = salt_identity(o)
R = salt_by_identity[id, M]
if R repeats a novel salt or is an earlier direct derivation input: stop
d = derive(R)
if d is an earlier external raw-message key or earlier honest message key: stop
(mu, X) = next hidden padded slot
if mu is an earlier direct subset digest or earlier used slot digest: stop
J = low42(mu)
A = first16(secret_tagged_02(J))
raw[d, M] = mu
subset[J, A, mu] = X
```

For the merge comparison use the full honest fixture and independent background at each different payload. For the hidden-forest comparison use background at an unopened forest leaf and `flag` a direct test on its designated secret; install its honest entry on opening. For the hidden-chain comparison use background at external strict-prefix positions and `flag` a direct test on the designated state at that position. Keep real honest internal computation in both comparisons. Score final supplied secrets and starts as in §4. These are three different interfaces for three bounds, not a game that both reveals and hides the fixture.

Let $b=\binom n2$. The following numerators all have denominator $2^{256}$.

| Charge | Numerator |
|---|---:|
| Secret seed equals $v$ or $P$ | $2$ |
| Direct key guesses seed or a hidden salt key, including advance guesses | $(n+1)h$ |
| New salt identity's key equals seed, a public key, or an earlier distinct salt key | $3n+b$ |
| An evaluated message key equals seed, a public key, or a salt key, tested in either creation order | $(h+n+1)(n+3)$ |
| Novel salt output repeats an earlier novel salt output | $b$ |
| Novel salt output is an earlier direct derivation input | $nh$ |
| Fresh honest message key hits an earlier external message-role key or honest message key | $nh+b$ |
| Slot digest hits an earlier external subset-query digest or used slot digest | $nh+b$ |
| First background message evaluation hits a padded digest, final evaluation included | $(h+1)n$ |

Rows 1–4 charge coupling: $2nh+4h+\tfrac32n^2+\tfrac{13}{2}n+5$. Rows 5–8 charge programming once: $3nh+3b$. Row 9 charges the message-target trials. Their sum is $6nh+4h+3n^2+6n+5$. The independence used is that of fresh keys, unconditioned padded slots, and background answers in their respective comparisons. Summing the ledger is arithmetic; it is not the justification for those game hops.

## Appendix C. Exact rational occupancy certificate

For $p(r)=(\min(r,4096)/4096)^{15}$ write $\Delta p(r)=p(r)-p(r-1)$ and $a_r=U2^{42}\binom nr\alpha^r$. Expanding the expectation by levels gives
\[
\mathbb E p(M_U)=\sum_{r=1}^{4096}\Delta p(r)\Pr[M_U\ge r].
\]
For $r>c$ use $\Pr[M_U\ge c+1]\le a_{c+1}$; the remaining increments sum to $1-p(c)$. Thus
\[
B_{U,\alpha}=
\sum_{r=1}^{c}\Delta p(r)\min(1,a_r)
+(1-p(c))a_{c+1}
\quad\text{satisfies}\quad
\mathbb E p(M_U)\le B_{U,\alpha}.
\]
The untrimmed final term is intentional. One may take $c=4096$ with zero remainder. For the reported certificate, start at $a_0=U2^{42}$ and multiply successively by $(n-r+1)\alpha/r$ to obtain $a_r$. Stop at the first $r$ with **unclipped** $a_r<2^{-220}$ and take $c=r-1$. The flagship row gives $c=43$.

All quantities are rational. For positive $B=N/D$, the adjacent-hundredths test
\[
B^{100}2^m\le1<B^{100}2^{m+1}
\]
is the integer comparison $2^mN^{100}\le D^{100}<2^{m+1}N^{100}$. It certifies $\lfloor100(-\log_2 B)\rfloor=m$ without floating-point logarithms.

| Keys $U$ | Draws $n$ per key | Conditional per-address ceiling $\alpha$ | Certified hundredths floor of $-\log_2 B$ per fresh granted-address subset trial |
|---:|---:|---:|---:|
| 1 | $2^{40}$ | $2^{-42}$ | **130.04** |
| $2^{10}$ | $2^{40}$ | $2^{-42}$ | 126.72 |
| $2^{20}$ | $2^{40}$ | $2^{-42}$ | 123.98 |
| $2^{30}$ | $2^{40}$ | $2^{-42}$ | 121.27 |
| $2^{40}$ | $2^{40}$ | $2^{-42}$ | 118.85 |
| 1 | $2^{40}$ | $1.01\cdot2^{-42}$ | 130.03 |
| 1 | $2^{40}$ | $1.10\cdot2^{-42}$ | 129.83 |
| 1 | $2^{41}$ | $2^{-42}$ | 125.93 |
| 1 | $2^{42}$ | $2^{-42}$ | 120.91 |
| 1 | $2^{44}$ | $2^{-42}$ | 107.71 |

The number certified is the logarithm of a specified **upper bound on an average**, not the exact average and not a ceiling for each transcript. In particular the $U=2^{40}$ row permits $2^{80}$ signing draws overall. It supplies a denominator for an occupancy bound, not a fleet forgery work factor.

## Appendix D. Quantum search after independent classical preprocessing

**Proposition 4 (static subset search).** Generate the honest records classically under the conditional routing premise, independently of the unprogrammed background subset oracle. Give the adversary the classical transcript and $Q$ superposition queries to the XOR oracle for 180 background output bits. Conditional on the transcript it has no prior side information correlated with that background. Programmed inputs, if queryable, are identical in both hybrids and excluded from scoring. Then
\[
\Pr[\mathrm{static\ subset\ win}]\le
\min\{1,(2Q+1)^2B_{U,\alpha}\}.
\]

**Proof.** Fix the transcript. For a fresh input $x$ at key and bottom address $(u,j)$, mark the outputs in $\prod_t C_t(u,j)$. Their density $p_x$ is at most $p_*=p(M_U)$ **for this transcript**. If $p_*=1$ the bound conditional on the transcript is trivial.

Otherwise sample independent bits $b_x$ with $\Pr[b_x=1]=p_x$. Independently sample $G(x)$ uniformly from unmarked outputs. For $b_x=0$ set $H(x)=G(x)$; for $b_x=1$ sample $H(x)$ uniformly from marked outputs. An empty marked set never requires a marked draw. The resulting $H$ has the random-function law on fresh inputs, and $G$ is independent of the marked locations.

Purify the computation. Telescope the final-state difference over the $Q$ queries, using the baseline $G$ computation before the changed call. If $w_x$ is the squared query amplitude at $x$, the squared norm change at that call is at most $4\sum_x w_x b_x$: the XOR unitaries agree off the marked locations. Given the transcript and $G$, the weights are independent of the bits. The expected squared change is therefore at most $4p_*$. Unitary invariance and Cauchy–Schwarz on the sum of changes give
\[
\mathbb E\bigl\|\,|\psi_Q^H\rangle-|\psi_Q^G\rangle\,\bigr\|^2
\le4Q^2p_*.
\]
The baseline output, scored against the same bits, succeeds with probability at most $p_*$. Project both final states onto successful outputs for those bits. The triangle inequality in root-mean-square norm bounds the square root of conditional success by $\sqrt{p_*}+2Q\sqrt{p_*}$. Square first. **Then** average over transcripts using $\mathbb E p_*\le B_{U,\alpha}$. ∎

At $n=2^{40}$ draws per key and $\alpha=2^{-42}$, the certificate reaches the unit-probability scale for **$2Q+1$** at about $2^{65.02}$ for one key and $2^{59.425}$ for $2^{40}$ keys. These are query scales for an independent-background subset game. Grover search asks for an input attaining a specified target or marked set; BHT collision finding asks for two inputs with equal outputs. A free collision between nonhonest payloads does not satisfy the trace-merge test. Neither task turns this static lemma into a bound for transcripts chosen after quantum background queries.

## References

- J. O'Connor, J.-P. Aumasson, S. Neves, and Z. Wilcox-O'Hearn. [*BLAKE3: One Function, Fast Everywhere*](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf). Specification.
- Li, Liu, and Wang. [*New Records in Collision Attacks on SHA-2*](https://doi.org/10.1007/978-3-031-58716-0_6). EUROCRYPT 2024.
- Porechna et al. [*Free State Words, Claws and Lists: A Collision Attack on 39-Step SHA-256 in One MiB*](https://arxiv.org/abs/2611.38903). Cited preprint, November 2026.
- Song, Liao, and Guo. [*Non-full Sbox Linearization: Applications to Collision Attacks on Round-Reduced Keccak*](https://doi.org/10.1007/978-3-319-63715-0_15). CRYPTO 2017.
- [HashSmash](https://hashsma.sh). Reduced-round collision challenge targets.
- Deegan, Pruden, Aumasson, and Wilcox-O'Hearn. [*SLH-DSA-B: Creating a BLAKE3 Variant of SLH-DSA*](https://www.conor.computer/blog/creating-a-blake3-variant-to-slh-dsa). 2025.
- Bernstein et al. [*SPHINCS: Practical Stateless Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-46800-5_15). EUROCRYPT 2015.
- Hülsing, Rijneveld, and Song. [*Mitigating Multi-target Attacks in Hash-Based Signatures*](https://doi.org/10.1007/978-3-662-49384-7_15). PKC 2016.
- Bernstein et al. [*The SPHINCS+ Signature Framework*](https://doi.org/10.1145/3319535.3363229). CCS 2019.
- Hülsing and Kudinov. [*Recovering the Tight Security Proof of SPHINCS+*](https://doi.org/10.1007/978-3-031-22972-5_1). ASIACRYPT 2022.
- Castelnovi, Martinelli, and Prest. [*Grafting Trees: A Fault Attack Against the SPHINCS Framework*](https://doi.org/10.1007/978-3-319-79063-3_8). PQCrypto 2018.
- Bellare and Rogaway. [*The Security of Triple Encryption and a Framework for Code-Based Game-Playing Proofs*](https://doi.org/10.1007/11761679_25). EUROCRYPT 2006.
- Bennett, Bernstein, Brassard, and Vazirani. [*Strengths and Weaknesses of Quantum Computing*](https://doi.org/10.1137/S0097539796300933). SIAM Journal on Computing, 1997.
- Grover. [*A Fast Quantum Mechanical Algorithm for Database Search*](https://doi.org/10.1145/237814.237866). STOC 1996.
- Brassard, Høyer, and Tapp. [*Quantum Cryptanalysis of Hash and Claw-Free Functions*](https://arxiv.org/abs/quant-ph/9705002). 1997.
- NIST. [FIPS 205: *Stateless Hash-Based Digital Signature Standard*](https://doi.org/10.6028/NIST.FIPS.205). 2024.
