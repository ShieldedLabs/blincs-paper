/-!
# BLINCS-128 (`PID = 0x62`) Normative Parameters & Domain Disjointness

Formalizes Table 1 and Table 2 of `BLINCS_SPEC.tex` and Construction 1 /
Proposition 2 (domain bit-packing disjointness and within-domain injectivity)
of `BLINCS_SECURITY_REDUCTION.tex`.

Zero `sorry`, zero custom axioms.
-/

namespace Blincs128

/-! ## Normative `0x62` Constants (`BLINCS_SPEC.tex`, Table 1) -/

def PID : Nat := 0x62
def nBytes : Nat := 16          -- 128-bit tree nodes
def pkSeedBytes : Nat := 24     -- 192-bit public seed (carried in sig, bound via vk = K_V)
def kappaBytes : Nat := 32      -- 256-bit keys and message digests
def htHeight : Nat := 28        -- total hypertree height H = 7 + 7 + 14
def h0 : Nat := 7
def h1 : Nat := 7
def h2 : Nat := 14
def forsK : Nat := 16           -- FORS trees
def forsA : Nat := 11           -- FORS tree height (2^11 = 2,048 leaves)
def forsGrind : Nat := 8        -- 8-bit FORS grinding
def wotsW : Nat := 4            -- base-4 Winternitz
def wotsL : Nat := 64           -- 64 chains
def wotsSigma : Nat := 72       -- exact constant verifier-step sum
def maxSigs : Nat := 10^9       -- signing budget q_s <= 10^9

/-! ## Exact Wire Format Size (`BLINCS_SPEC.tex`, §4.1 Table 3) -/

def wireHeaderBytes : Nat := 32 + pkSeedBytes + 4 + 3 * 4 + 4 * nBytes  -- R + pk_seed + ctr_f + 3*ctr_w + 4*ckpt = 136
def wireForsLeavesBytes : Nat := forsK * nBytes                          -- 16 * 16 = 256
def wireWotsBytes : Nat := 3 * wotsL * nBytes                            -- 3 * 64 * 16 = 3072
def wireSiblingsBytes : Nat := (forsK * forsA + htHeight) * nBytes       -- (176 + 28) * 16 = 3264
def sigBytes : Nat :=
  wireHeaderBytes + wireForsLeavesBytes + wireWotsBytes + wireSiblingsBytes

theorem sigBytes_eq : sigBytes = 6728 := by decide
theorem htHeight_eq : h0 + h1 + h2 = htHeight := by decide

/-! ## 64-Bit Counter-Tweak Packing (`BLINCS_SPEC.tex`, Table 2)

Every structured domain places `dom ∈ {1..13}` in bits `[57:54]` with bits
`[63:58] = 0`, so `t < 2^58` and `64 * t < 2^64`.
-/

/-- Extract the 4-bit domain tag in bits `[57:54]`. -/
def domTag (t : Nat) : Nat := (t / 2^54) % 16

/-- Pack a domain tag `dom` (4 bits) with a 54-bit payload `pay < 2^54`. -/
def packDom (dom pay : Nat) : Nat := dom * 2^54 + pay

theorem packDom_lt_2_58 {dom pay : Nat} (hd : dom < 16) (hp : pay < 2^54) :
    packDom dom pay < 2^58 := by
  unfold packDom
  omega

theorem packDom_byte_offset_lt_2_64 {dom pay : Nat} (hd : dom < 16) (hp : pay < 2^54) :
    64 * packDom dom pay < 2^64 := by
  have h := packDom_lt_2_58 hd hp
  omega

theorem domTag_packDom {dom pay : Nat} (hd : dom < 16) (hp : pay < 2^54) :
    domTag (packDom dom pay) = dom := by
  unfold domTag packDom
  have hdiv : (dom * 2^54 + pay) / 2^54 = dom := by omega
  rw [hdiv]
  exact Nat.mod_eq_of_lt hd

theorem packDom_disjoint {d1 d2 p1 p2 : Nat}
    (hd1 : d1 < 16) (hd2 : d2 < 16) (hp1 : p1 < 2^54) (hp2 : p2 < 2^54)
    (hne : d1 ≠ d2) :
    packDom d1 p1 ≠ packDom d2 p2 := by
  intro heq
  have h1 := domTag_packDom hd1 hp1
  have h2 := domTag_packDom hd2 hp2
  rw [heq] at h1
  exact hne (h1.symm.trans h2)

theorem raw_chunk_disjoint_from_structured {c dom pay : Nat}
    (hc : c < 2^54) (hd : 1 ≤ dom) (hd16 : dom < 16) (hp : pay < 2^54) :
    c ≠ packDom dom pay := by
  have h1 : domTag c = 0 := by unfold domTag; omega
  have h2 := domTag_packDom hd16 hp
  intro heq
  rw [heq] at h1
  omega

/-! ## Exact Counter Constructors for All 13 Structured Domains (`0x1`–`0xD`) -/

def t_KV : Nat := packDom 0x1 (PID * 2^46)
def t_K1 : Nat := packDom 0x2 (PID * 2^46)
def t_H_SUBSET (ctrF : Nat) : Nat := packDom 0x3 (PID * 2^46 + ctrF)
def t_FORS_PRF (j quad : Nat) : Nat := packDom 0x4 (PID * 2^46 + j * 2^13 + quad)
def t_FORS_LEAF (j g : Nat) : Nat := packDom 0x5 (j * 2^15 + g)
def t_FORS_NODE (j h u : Nat) : Nat := packDom 0x6 (j * 2^18 + h * 2^14 + u)
def t_H_COMMIT (j lvl q : Nat) : Nat := packDom 0x7 (j * 2^4 + lvl * 2^2 + q)
def t_WOTS_PRF (l gi quad : Nat) : Nat := packDom 0x8 (PID * 2^46 + l * 2^32 + gi * 2^4 + quad)
def t_WOTS_CHAIN (l gi c step : Nat) : Nat := packDom 0x9 (l * 2^36 + gi * 2^8 + c * 2^2 + step)
def t_WOTS_OTK (l gi lvl q : Nat) : Nat := packDom 0xA (l * 2^34 + gi * 2^6 + lvl * 2^4 + q)
def t_HT_NODE (l tree h u : Nat) : Nat := packDom 0xB (l * 2^38 + tree * 2^17 + h * 2^13 + u)
def t_H_WOTS (l gi ctrW : Nat) : Nat := packDom 0xC (l * 2^49 + gi * 2^21 + ctrW)
def t_KDF_SALT : Nat := packDom 0xD (PID * 2^46)

/-! ## Bounds (`payload < 2^54` and `t < 2^58`) for Every Legal Domain Tuple -/

theorem t_KV_lt : t_KV < 2^58 := by unfold t_KV packDom PID; omega
theorem t_K1_lt : t_K1 < 2^58 := by unfold t_K1 packDom PID; omega
theorem t_KDF_SALT_lt : t_KDF_SALT < 2^58 := by unfold t_KDF_SALT packDom PID; omega

theorem t_H_SUBSET_lt {ctrF : Nat} (h : ctrF < 2^32) : t_H_SUBSET ctrF < 2^58 := by
  unfold t_H_SUBSET packDom PID; omega

theorem t_FORS_PRF_lt {j quad : Nat} (hj : j < 2^28) (hq : quad < 8192) :
    t_FORS_PRF j quad < 2^58 := by
  unfold t_FORS_PRF packDom PID; omega

theorem t_FORS_LEAF_lt {j g : Nat} (hj : j < 2^28) (hg : g < 32768) :
    t_FORS_LEAF j g < 2^58 := by
  unfold t_FORS_LEAF packDom; omega

theorem t_FORS_NODE_lt {j h u : Nat} (hj : j < 2^28) (hh : h ≤ 11) (hu : u < 16384) :
    t_FORS_NODE j h u < 2^58 := by
  unfold t_FORS_NODE packDom; omega

theorem t_H_COMMIT_lt {j lvl q : Nat} (hj : j < 2^28) (hl : lvl < 2) (hq : q < 4) :
    t_H_COMMIT j lvl q < 2^58 := by
  unfold t_H_COMMIT packDom; omega

theorem t_WOTS_PRF_lt {l gi quad : Nat} (hl : l < 3) (hgi : gi < 2^28) (hq : quad < 16) :
    t_WOTS_PRF l gi quad < 2^58 := by
  unfold t_WOTS_PRF packDom PID; omega

theorem t_WOTS_CHAIN_lt {l gi c step : Nat}
    (hl : l < 3) (hgi : gi < 2^28) (hc : c < 64) (hs : step < 3) :
    t_WOTS_CHAIN l gi c step < 2^58 := by
  unfold t_WOTS_CHAIN packDom; omega

theorem t_WOTS_OTK_lt {l gi lvl q : Nat}
    (hl : l < 3) (hgi : gi < 2^28) (hlv : lvl < 3) (hq : q < 16) :
    t_WOTS_OTK l gi lvl q < 2^58 := by
  unfold t_WOTS_OTK packDom; omega

theorem t_HT_NODE_lt {l tree h u : Nat}
    (hl : l < 3) (htr : tree < 2^21) (hh : h ≤ 14) (hu : u < 2^13) :
    t_HT_NODE l tree h u < 2^58 := by
  unfold t_HT_NODE packDom; omega

theorem t_H_WOTS_lt {l gi ctrW : Nat}
    (hl : l < 3) (hgi : gi < 2^28) (hc : ctrW < 2^21) :
    t_H_WOTS l gi ctrW < 2^58 := by
  unfold t_H_WOTS packDom; omega

/-! ## Within-Domain Injectivity (Zero Bitfield Overlap, Proposition 2) -/

theorem t_H_SUBSET_inj {c1 c2 : Nat} (heq : t_H_SUBSET c1 = t_H_SUBSET c2) : c1 = c2 := by
  unfold t_H_SUBSET packDom PID at heq; omega

theorem t_FORS_PRF_inj {j1 q1 j2 q2 : Nat}
    (hq1 : q1 < 8192) (hq2 : q2 < 8192)
    (heq : t_FORS_PRF j1 q1 = t_FORS_PRF j2 q2) : j1 = j2 ∧ q1 = q2 := by
  unfold t_FORS_PRF packDom PID at heq; omega

theorem t_FORS_LEAF_inj {j1 g1 j2 g2 : Nat}
    (hg1 : g1 < 32768) (hg2 : g2 < 32768)
    (heq : t_FORS_LEAF j1 g1 = t_FORS_LEAF j2 g2) : j1 = j2 ∧ g1 = g2 := by
  unfold t_FORS_LEAF packDom at heq; omega

theorem t_FORS_NODE_inj {j1 h1 u1 j2 h2 u2 : Nat}
    (hh1 : h1 < 16) (hh2 : h2 < 16) (hu1 : u1 < 16384) (hu2 : u2 < 16384)
    (heq : t_FORS_NODE j1 h1 u1 = t_FORS_NODE j2 h2 u2) :
    j1 = j2 ∧ h1 = h2 ∧ u1 = u2 := by
  unfold t_FORS_NODE packDom at heq; omega

theorem t_H_COMMIT_inj {j1 l1 q1 j2 l2 q2 : Nat}
    (hl1 : l1 < 4) (hl2 : l2 < 4) (hq1 : q1 < 4) (hq2 : q2 < 4)
    (heq : t_H_COMMIT j1 l1 q1 = t_H_COMMIT j2 l2 q2) :
    j1 = j2 ∧ l1 = l2 ∧ q1 = q2 := by
  unfold t_H_COMMIT packDom at heq; omega

theorem t_WOTS_PRF_inj {l1 gi1 q1 l2 gi2 q2 : Nat}
    (hgi1 : gi1 < 2^28) (hgi2 : gi2 < 2^28) (hq1 : q1 < 16) (hq2 : q2 < 16)
    (heq : t_WOTS_PRF l1 gi1 q1 = t_WOTS_PRF l2 gi2 q2) :
    l1 = l2 ∧ gi1 = gi2 ∧ q1 = q2 := by
  unfold t_WOTS_PRF packDom PID at heq; omega

theorem t_WOTS_CHAIN_inj {l1 gi1 c1 s1 l2 gi2 c2 s2 : Nat}
    (hgi1 : gi1 < 2^28) (hgi2 : gi2 < 2^28) (hc1 : c1 < 64) (hc2 : c2 < 64)
    (hs1 : s1 < 4) (hs2 : s2 < 4)
    (heq : t_WOTS_CHAIN l1 gi1 c1 s1 = t_WOTS_CHAIN l2 gi2 c2 s2) :
    l1 = l2 ∧ gi1 = gi2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold t_WOTS_CHAIN packDom at heq; omega

theorem t_WOTS_OTK_inj {l1 gi1 lv1 q1 l2 gi2 lv2 q2 : Nat}
    (hgi1 : gi1 < 2^28) (hgi2 : gi2 < 2^28) (hlv1 : lv1 < 4) (hlv2 : lv2 < 4)
    (hq1 : q1 < 16) (hq2 : q2 < 16)
    (heq : t_WOTS_OTK l1 gi1 lv1 q1 = t_WOTS_OTK l2 gi2 lv2 q2) :
    l1 = l2 ∧ gi1 = gi2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold t_WOTS_OTK packDom at heq; omega

theorem t_HT_NODE_inj {l1 tr1 h1 u1 l2 tr2 h2 u2 : Nat}
    (htr1 : tr1 < 2^21) (htr2 : tr2 < 2^21) (hh1 : h1 < 16) (hh2 : h2 < 16)
    (hu1 : u1 < 2^13) (hu2 : u2 < 2^13)
    (heq : t_HT_NODE l1 tr1 h1 u1 = t_HT_NODE l2 tr2 h2 u2) :
    l1 = l2 ∧ tr1 = tr2 ∧ h1 = h2 ∧ u1 = u2 := by
  unfold t_HT_NODE packDom at heq; omega

theorem t_H_WOTS_inj {l1 gi1 c1 l2 gi2 c2 : Nat}
    (hgi1 : gi1 < 2^28) (hgi2 : gi2 < 2^28) (hc1 : c1 < 2^21) (hc2 : c2 < 2^21)
    (heq : t_H_WOTS l1 gi1 c1 = t_H_WOTS l2 gi2 c2) :
    l1 = l2 ∧ gi1 = gi2 ∧ c1 = c2 := by
  unfold t_H_WOTS packDom at heq; omega

end Blincs128
