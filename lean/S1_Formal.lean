/-
  BLINCS-128 (SLINCS-128[BLAKE3], rev 2026-12-10-r2) Core Formal Proofs (Lean 4)
  Proves:
    1. Constant-sum / Fixed-type Multinomial WOTS-MT strict antichain theorem
    2. Combinatorial Number System (sum C(p_j, j+1)) strict rank bound & injectivity
    3. Exact 128-bit bit-slice capacity for S1 [57, 35, 24, 12]
    4. Exact 58-bit counter-tweak injectivity, range bounds, and raw-chunk disjointness
       across all 12 structured domains (incl. 32-byte Dual PRF on 0x4 and 0x8)
    5. Layer-2 heap-slot range & injectivity
    6. Exact wire size (6,656 B), Verify (560), KeyGen (5,079,039), and cached Sign (240,832)
-/

namespace SlincsV2S1

-- =========================================================================
-- 1. General Constant-Sum / WOTS-MT Strict Antichain Theorem
-- =========================================================================

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_lt_of_le_and_lt :
    ∀ {u v : List Nat} (hlen : u.length = v.length),
      (∀ i (hi : i < u.length), u[i]'hi ≤ v[i]'(hlen ▸ hi)) →
      (∃ i, ∃ hi : i < u.length, u[i]'hi < v[i]'(hlen ▸ hi)) →
      listSum u < listSum v
  | [], [], _, _, ⟨_, hi, _⟩ => by cases hi
  | x :: xs, y :: ys, hlen, hle, ⟨0, _, hlt⟩ => by
      have hxy : x < y := hlt
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hle_tail : ∀ i (hi : i < xs.length), xs[i]'hi ≤ ys[i]'(hlen' ▸ hi) :=
        fun i hi => hle (i + 1) (by simp; omega)
      have hsum_le : ∀ {a b : List Nat} (hb : a.length = b.length),
          (∀ i (hi : i < a.length), a[i]'hi ≤ b[i]'(hb ▸ hi)) → listSum a ≤ listSum b := by
        intro a
        induction a with
        | nil => intro b hb _; cases b with | nil => exact Nat.le_refl 0 | cons _ _ => simp at hb
        | cons a0 as ih =>
          intro b hb hleb
          cases b with
          | nil => simp at hb
          | cons b0 bs =>
            have h0 : a0 ≤ b0 := hleb 0 (by simp)
            have hb' : as.length = bs.length := by simpa using hb
            have ht : listSum as ≤ listSum bs :=
              ih hb' (fun i hi => hleb (i + 1) (by simp; omega))
            simp [listSum]; omega
      have htail : listSum xs ≤ listSum ys := hsum_le hlen' hle_tail
      simp [listSum]; omega
  | x :: xs, y :: ys, hlen, hle, ⟨i + 1, hi, hlt⟩ => by
      have h0 : x ≤ y := hle 0 (by simp)
      have hlen' : xs.length = ys.length := by simpa using hlen
      have htail : listSum xs < listSum ys :=
        listSum_lt_of_le_and_lt hlen'
          (fun j hj => hle (j + 1) (by simp; omega))
          ⟨i, by simp at hi; omega, hlt⟩
      simp [listSum]; omega

theorem list_eq_of_getElem_eq :
    ∀ {u v : List Nat} (hlen : u.length = v.length),
      (∀ i (hi : i < u.length), u[i]'hi = v[i]'(hlen ▸ hi)) → u = v
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
      have h0 : x = y := heq 0 (by simp)
      have hlen' : xs.length = ys.length := by simpa using hlen
      have ht : xs = ys := list_eq_of_getElem_eq hlen'
        (fun i hi => heq (i + 1) (by simp; omega))
      rw [h0, ht]

/-- Strict WOTS-MT antichain: any two distinct vectors with equal sum have
    some coordinate where the first is strictly smaller than the second. -/
theorem wots_mt_antichain
    {u v : List Nat}
    (hlen : u.length = v.length)
    (hsum : listSum u = listSum v)
    (hne : u ≠ v) :
    ∃ i, ∃ hi : i < u.length, u[i]'hi < v[i]'(hlen ▸ hi) := by
  by_cases hdom : ∀ i (hi : i < u.length), v[i]'(hlen ▸ hi) ≤ u[i]'hi
  · have hneq_ex : ∃ i, ∃ hi : i < u.length, u[i]'hi ≠ v[i]'(hlen ▸ hi) := by
      suffices ∀ (a b : List Nat) (h : a.length = b.length), a ≠ b →
          ∃ i, ∃ hi : i < a.length, a[i]'hi ≠ b[i]'(h ▸ hi) from this u v hlen hne
      intro a
      induction a with
      | nil => intro b h hne'; cases b with | nil => exact (hne' rfl).elim | cons _ _ => simp at h
      | cons a0 as ih =>
        intro b h hne'
        cases b with
        | nil => simp at h
        | cons b0 bs =>
          by_cases hab : a0 = b0
          · have hts : as ≠ bs := fun h' => hne' (by rw [hab, h'])
            have h' : as.length = bs.length := by simpa using h
            obtain ⟨j, hj, hne_j⟩ := ih bs h' hts
            exact ⟨j + 1, by simp; omega, hne_j⟩
          · exact ⟨0, by simp, hab⟩
    obtain ⟨i, hi, hne_i⟩ := hneq_ex
    have hlt_i : v[i]'(hlen ▸ hi) < u[i]'hi := by
      have := hdom i hi; omega
    have hsum_lt : listSum v < listSum u :=
      listSum_lt_of_le_and_lt hlen.symm
        (fun j hj => hdom j (hlen.symm ▸ hj))
        ⟨i, hlen ▸ hi, hlt_i⟩
    omega
  · suffices ∀ (a b : List Nat) (h : a.length = b.length),
        ¬ (∀ i (hi : i < a.length), b[i]'(h ▸ hi) ≤ a[i]'hi) →
        ∃ i, ∃ hi : i < a.length, a[i]'hi < b[i]'(h ▸ hi) from this u v hlen hdom
    intro a
    induction a with
    | nil => intro b h hnd; cases b with | nil => exact (hnd (fun _ hi => by cases hi)).elim | cons _ _ => simp at h
    | cons a0 as ih =>
      intro b h hnd
      cases b with
      | nil => simp at h
      | cons b0 bs =>
        by_cases h0 : b0 ≤ a0
        · have h' : as.length = bs.length := by simpa using h
          have hnd_tail : ¬ (∀ j (hj : j < as.length), bs[j]'(h' ▸ hj) ≤ as[j]'hj) := by
            intro hall; apply hnd; intro i hi
            cases i with
            | zero => exact h0
            | succ j => exact hall j (by simp at hi; omega)
          obtain ⟨j, hj, hlt_j⟩ := ih bs h' hnd_tail
          exact ⟨j + 1, by simp; omega, hlt_j⟩
        · exact ⟨0, by simp, by simp; omega⟩

-- =========================================================================
-- 2. Combinatorial Number System (sum C(p_j, j+1)) Strict Injectivity
--    (Normative encoding of Algorithm 1: WOTS_MT_Unrank)
-- =========================================================================

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_mono_left : ∀ {a b k : Nat}, a ≤ b → choose a k ≤ choose b k := by
  intro a b k hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k' =>
      have : choose m (k' + 1) ≤ choose (m + 1) (k' + 1) := by simp [choose]
      exact Nat.le_trans ih this

/-- Strictly decreasing list bounded above by `bound` (reversed sorted picks `p_{k-1} > ... > p_0`). -/
inductive StrictDesc : Nat → List Nat → Prop
  | nil {b : Nat} : StrictDesc b []
  | cons {b x : Nat} {xs : List Nat} : x < b → StrictDesc x xs → StrictDesc b (x :: xs)

def cnsRankDesc : List Nat → Nat
  | [] => 0
  | x :: xs => choose x (xs.length + 1) + cnsRankDesc xs

theorem cnsRankDesc_lt_choose :
    ∀ {b : Nat} {xs : List Nat}, StrictDesc b xs → cnsRankDesc xs < choose b xs.length
  | b, [], .nil => by simp [cnsRankDesc, choose]
  | b, x :: xs, .cons hxb hdesc => by
      have ih := cnsRankDesc_lt_choose hdesc
      have hstep : choose x (xs.length + 1) + choose x xs.length = choose (x + 1) (xs.length + 1) := by
        simp [choose]; omega
      have hmono : choose (x + 1) (xs.length + 1) ≤ choose b (xs.length + 1) :=
        choose_mono_left (by omega)
      simp [cnsRankDesc]
      omega

/-- Strict injectivity of the Combinatorial Number System sum C(p_j, j+1). -/
theorem cnsRankDesc_injective :
    ∀ {b1 b2 : Nat} {xs ys : List Nat},
      StrictDesc b1 xs → StrictDesc b2 ys →
      xs.length = ys.length →
      cnsRankDesc xs = cnsRankDesc ys →
      xs = ys
  | _, _, [], [], _, _, _, _ => rfl
  | _, _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | _, _, [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, _, x :: xs, y :: ys, .cons _ hdx, .cons _ hdy, hlen, heq => by
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hxy : x = y := by
        by_cases hlt : x < y
        · have hx := cnsRankDesc_lt_choose (.cons hlt hdx)
          simp [cnsRankDesc, hlen'] at hx heq
          omega
        · by_cases hgt : y < x
          · have hy := cnsRankDesc_lt_choose (.cons hgt hdy)
            simp [cnsRankDesc, hlen'] at hy heq
            omega
          · omega
      subst hxy
      have htail : cnsRankDesc xs = cnsRankDesc ys := by
        simp [cnsRankDesc, hlen'] at heq; omega
      have hxs : xs = ys := cnsRankDesc_injective hdx hdy hlen' htail
      rw [hxs]

-- =========================================================================
-- 3. Exact 128-Bit Capacity & Bucket-Sum Certificates for S1 & Byte-Aligned
-- =========================================================================

theorem s1_slice_capacities :
    (2^57 < choose 64 23) ∧ (2^35 < choose 41 14) ∧
    (2^24 < choose 27 12) ∧ (2^12 < choose 15 9) ∧
    (57 + 35 + 24 + 12 = 128) ∧
    (23 + 14 + 12 + 9 + 6 = 64) ∧
    (0 * 23 + 1 * 14 + 2 * 12 + 3 * 9 + 4 * 6 = 89) := by
  decide

theorem word64_slice_capacities :
    (2^52 < choose 64 19) ∧ (2^40 < choose 45 18) ∧
    (2^24 < choose 27 12) ∧ (2^12 < choose 15 9) ∧
    (52 + 12 = 64) ∧ (40 + 24 = 64) ∧
    (19 + 18 + 12 + 9 + 6 = 64) ∧
    (0 * 19 + 1 * 18 + 2 * 12 + 3 * 9 + 4 * 6 = 93) := by
  decide

theorem byte_slice_capacities :
    (2^56 < choose 64 23) ∧ (2^32 < choose 41 12) ∧
    (2^24 < choose 29 10) ∧ (2^16 < choose 19 11) ∧
    (56 + 32 + 24 + 16 = 128) ∧
    (23 + 12 + 10 + 11 + 8 = 64) ∧
    (0 * 23 + 1 * 12 + 2 * 10 + 3 * 11 + 4 * 8 = 97) := by
  decide

-- =========================================================================
-- 4. 58-Bit Counter-Tweak Injectivity, Payload Bounds, & Pairwise Disjointness
--    Across ALL 12 Structured Domains (0x1..0xC) + Raw B3Keyed Chunk Counters
-- =========================================================================

def tSimple (dom : Nat) : Nat := dom * 2^54
def tKMsg : Nat := tSimple 0x1
def tHMsgFin : Nat := tSimple 0x2
def tKdfSalt : Nat := tSimple 0x3
def tSkPrf : Nat := tSimple 0xC

def payForsPrf (htIdx treeI pair : Nat) : Nat := htIdx * 2^14 + treeI * 2^10 + pair
def payForsLeaf (htIdx treeI leafI : Nat) : Nat := htIdx * 2^15 + treeI * 2^11 + leafI
def payForsNode (htIdx treeI h nodeI : Nat) : Nat := htIdx * 2^19 + treeI * 2^15 + h * 2^11 + nodeI
def payForsQuad (htIdx lvl grp : Nat) : Nat := htIdx * 2^4 + lvl * 2^2 + grp
def payWotsPrf (layer treeI leafI pair : Nat) : Nat := layer * 2^41 + treeI * 2^19 + leafI * 2^5 + pair
def payWotsCh (layer treeI leafI chainI step : Nat) : Nat :=
  layer * 2^44 + treeI * 2^22 + leafI * 2^8 + chainI * 2^2 + step
def payWotsQuad (layer treeI leafI lvl grp : Nat) : Nat :=
  layer * 2^42 + treeI * 2^20 + leafI * 2^6 + lvl * 2^4 + grp
def payHtNode (layer treeI h nodeI : Nat) : Nat :=
  layer * 2^40 + treeI * 2^18 + h * 2^14 + nodeI

def tForsPrf (htIdx treeI pair : Nat) : Nat := 0x4 * 2^54 + payForsPrf htIdx treeI pair
def tForsLeaf (htIdx treeI leafI : Nat) : Nat := 0x5 * 2^54 + payForsLeaf htIdx treeI leafI
def tForsNode (htIdx treeI h nodeI : Nat) : Nat := 0x6 * 2^54 + payForsNode htIdx treeI h nodeI
def tForsQuad (htIdx lvl grp : Nat) : Nat := 0x7 * 2^54 + payForsQuad htIdx lvl grp
def tWotsPrf (layer treeI leafI pair : Nat) : Nat := 0x8 * 2^54 + payWotsPrf layer treeI leafI pair
def tWotsCh (layer treeI leafI chainI step : Nat) : Nat := 0x9 * 2^54 + payWotsCh layer treeI leafI chainI step
def tWotsQuad (layer treeI leafI lvl grp : Nat) : Nat := 0xA * 2^54 + payWotsQuad layer treeI leafI lvl grp
def tHtNode (layer treeI h nodeI : Nat) : Nat := 0xB * 2^54 + payHtNode layer treeI h nodeI

theorem all_payloads_lt_2_54
    (htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW : Nat)
    (hht : htIdx < 2^30) (htf : treeF < 16) (hlf : leafF < 2048) (hhf : hF < 16) (hnf : nodeF < 2048)
    (hpf : pairF < 1024) (hlvf : lvlF < 4) (hgf : grpF < 4)
    (hl : layer < 3) (hth : treeH < 2^22) (hlh : leafH < 2^14) (hch : chainH < 64) (hst : stepH < 4)
    (hlvw : lvlW < 4) (hgw : grpW < 16) (hhh : hH < 16) (hnh : nodeH < 2^14) (hpw : pairW < 32) :
    payForsPrf htIdx treeF pairF < 2^54 ∧
    payForsLeaf htIdx treeF leafF < 2^54 ∧
    payForsNode htIdx treeF hF nodeF < 2^54 ∧
    payForsQuad htIdx lvlF grpF < 2^54 ∧
    payWotsPrf layer treeH leafH pairW < 2^54 ∧
    payWotsCh layer treeH leafH chainH stepH < 2^54 ∧
    payWotsQuad layer treeH leafH lvlW grpW < 2^54 ∧
    payHtNode layer treeH hH nodeH < 2^54 := by
  unfold payForsPrf payForsLeaf payForsNode payForsQuad payWotsPrf payWotsCh payWotsQuad payHtNode
  omega

theorem all_12_domains_range
    (htIdx treeF leafF hF nodeF pairF lvlF grpF layer treeH leafH chainH stepH lvlW grpW hH nodeH pairW : Nat)
    (hht : htIdx < 2^30) (htf : treeF < 16) (hlf : leafF < 2048) (hhf : hF < 16) (hnf : nodeF < 2048)
    (hpf : pairF < 1024) (hlvf : lvlF < 4) (hgf : grpF < 4)
    (hl : layer < 3) (hth : treeH < 2^22) (hlh : leafH < 2^14) (hch : chainH < 64) (hst : stepH < 4)
    (hlvw : lvlW < 4) (hgw : grpW < 16) (hhh : hH < 16) (hnh : nodeH < 2^14) (hpw : pairW < 32) :
    (2^54 ≤ tKMsg ∧ tKMsg < 2^58) ∧
    (2^54 ≤ tHMsgFin ∧ tHMsgFin < 2^58) ∧
    (2^54 ≤ tKdfSalt ∧ tKdfSalt < 2^58) ∧
    (2^54 ≤ tForsPrf htIdx treeF pairF ∧ tForsPrf htIdx treeF pairF < 2^58) ∧
    (2^54 ≤ tForsLeaf htIdx treeF leafF ∧ tForsLeaf htIdx treeF leafF < 2^58) ∧
    (2^54 ≤ tForsNode htIdx treeF hF nodeF ∧ tForsNode htIdx treeF hF nodeF < 2^58) ∧
    (2^54 ≤ tForsQuad htIdx lvlF grpF ∧ tForsQuad htIdx lvlF grpF < 2^58) ∧
    (2^54 ≤ tWotsPrf layer treeH leafH pairW ∧ tWotsPrf layer treeH leafH pairW < 2^58) ∧
    (2^54 ≤ tWotsCh layer treeH leafH chainH stepH ∧ tWotsCh layer treeH leafH chainH stepH < 2^58) ∧
    (2^54 ≤ tWotsQuad layer treeH leafH lvlW grpW ∧ tWotsQuad layer treeH leafH lvlW grpW < 2^58) ∧
    (2^54 ≤ tHtNode layer treeH hH nodeH ∧ tHtNode layer treeH hH nodeH < 2^58) ∧
    (2^54 ≤ tSkPrf ∧ tSkPrf < 2^58) := by
  unfold tKMsg tHMsgFin tKdfSalt tSkPrf tSimple
  unfold tForsPrf tForsLeaf tForsNode tForsQuad tWotsPrf tWotsCh tWotsQuad tHtNode
  unfold payForsPrf payForsLeaf payForsNode payForsQuad payWotsPrf payWotsCh payWotsQuad payHtNode
  omega

theorem tForsPrf_injective
    {ht1 t1 p1 ht2 t2 p2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hp1 : p1 < 1024)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hp2 : p2 < 1024)
    (heq : tForsPrf ht1 t1 p1 = tForsPrf ht2 t2 p2) :
    ht1 = ht2 ∧ t1 = t2 ∧ p1 = p2 := by
  unfold tForsPrf payForsPrf at heq; omega

theorem tForsLeaf_injective
    {ht1 t1 g1 ht2 t2 g2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hg1 : g1 < 2048)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hg2 : g2 < 2048)
    (heq : tForsLeaf ht1 t1 g1 = tForsLeaf ht2 t2 g2) :
    ht1 = ht2 ∧ t1 = t2 ∧ g1 = g2 := by
  unfold tForsLeaf payForsLeaf at heq; omega

theorem tForsNode_injective
    {ht1 t1 h1 n1 ht2 t2 h2 n2 : Nat}
    (_hht1 : ht1 < 2^30) (htf1 : t1 < 16) (hh1 : h1 < 16) (hn1 : n1 < 2048)
    (_hht2 : ht2 < 2^30) (htf2 : t2 < 16) (hh2 : h2 < 16) (hn2 : n2 < 2048)
    (heq : tForsNode ht1 t1 h1 n1 = tForsNode ht2 t2 h2 n2) :
    ht1 = ht2 ∧ t1 = t2 ∧ h1 = h2 ∧ n1 = n2 := by
  unfold tForsNode payForsNode at heq; omega

theorem tForsQuad_injective
    {ht1 lv1 q1 ht2 lv2 q2 : Nat}
    (_hht1 : ht1 < 2^30) (hlv1 : lv1 < 4) (hq1 : q1 < 4)
    (_hht2 : ht2 < 2^30) (hlv2 : lv2 < 4) (hq2 : q2 < 4)
    (heq : tForsQuad ht1 lv1 q1 = tForsQuad ht2 lv2 q2) :
    ht1 = ht2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold tForsQuad payForsQuad at heq; omega

theorem tWotsPrf_injective
    {l1 t1 f1 p1 l2 t2 f2 p2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hp1 : p1 < 32)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hp2 : p2 < 32)
    (heq : tWotsPrf l1 t1 f1 p1 = tWotsPrf l2 t2 f2 p2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ p1 = p2 := by
  unfold tWotsPrf payWotsPrf at heq; omega

theorem tWotsCh_injective
    {l1 t1 f1 c1 s1 l2 t2 f2 c2 s2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hc1 : c1 < 64) (hs1 : s1 < 4)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hc2 : c2 < 64) (hs2 : s2 < 4)
    (heq : tWotsCh l1 t1 f1 c1 s1 = tWotsCh l2 t2 f2 c2 s2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ c1 = c2 ∧ s1 = s2 := by
  unfold tWotsCh payWotsCh at heq; omega

theorem tWotsQuad_injective
    {l1 t1 f1 lv1 q1 l2 t2 f2 lv2 q2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hf1 : f1 < 2^14) (hlv1 : lv1 < 4) (hq1 : q1 < 16)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hf2 : f2 < 2^14) (hlv2 : lv2 < 4) (hq2 : q2 < 16)
    (heq : tWotsQuad l1 t1 f1 lv1 q1 = tWotsQuad l2 t2 f2 lv2 q2) :
    l1 = l2 ∧ t1 = t2 ∧ f1 = f2 ∧ lv1 = lv2 ∧ q1 = q2 := by
  unfold tWotsQuad payWotsQuad at heq; omega

theorem tHtNode_injective
    {l1 t1 h1 n1 l2 t2 h2 n2 : Nat}
    (_hl1 : l1 < 3) (ht1 : t1 < 2^22) (hh1 : h1 < 16) (hn1 : n1 < 2^14)
    (_hl2 : l2 < 3) (ht2 : t2 < 2^22) (hh2 : h2 < 16) (hn2 : n2 < 2^14)
    (heq : tHtNode l1 t1 h1 n1 = tHtNode l2 t2 h2 n2) :
    l1 = l2 ∧ t1 = t2 ∧ h1 = h2 ∧ n1 = n2 := by
  unfold tHtNode payHtNode at heq; omega

theorem addr_disjoint_by_domain
    {d1 d2 pay1 pay2 : Nat}
    (hp1 : pay1 < 2^54) (hp2 : pay2 < 2^54) (hne : d1 ≠ d2) :
    d1 * 2^54 + pay1 ≠ d2 * 2^54 + pay2 := by
  omega

/-- Every structured domain counter (`dom >= 1`) is disjoint from every raw
    `B3Keyed` chunk counter `c < 2^54` (which carries `dom = 0`). -/
theorem structured_disjoint_from_raw_chunk
    {dom pay chunk : Nat} (hdom : 1 ≤ dom) (hpay : pay < 2^54) (hchunk : chunk < 2^54) :
    dom * 2^54 + pay ≠ chunk := by
  omega

-- =========================================================================
-- 5. Layer-2 Cache Heap-Slot Injectivity & Range
-- =========================================================================

def topHeapSlot (h u : Nat) : Nat := 2^(14 - h) + u

theorem topHeapSlot_range {h u : Nat} (hh : h ≤ 14) (hu : u < 2^(14 - h)) :
    1 ≤ topHeapSlot h u ∧ topHeapSlot h u ≤ 32767 := by
  unfold topHeapSlot
  have hpow : 2^(14 - h) ≤ 16384 := by
    have : 14 - h ≤ 14 := by omega
    exact Nat.pow_le_pow_right (by omega) this
  have hpos : 1 ≤ 2^(14 - h) := Nat.one_le_pow _ _ (by omega)
  omega

theorem topHeapSlot_injective {h1 u1 h2 u2 : Nat}
    (hh1 : h1 ≤ 14) (hu1 : u1 < 2^(14 - h1))
    (hh2 : h2 ≤ 14) (hu2 : u2 < 2^(14 - h2))
    (heq : topHeapSlot h1 u1 = topHeapSlot h2 u2) :
    h1 = h2 ∧ u1 = u2 := by
  unfold topHeapSlot at heq
  have hle_eq : 14 - h1 = 14 - h2 := by
    cases Nat.lt_trichotomy (14 - h1) (14 - h2) with
    | inl hlt =>
      have hstep : 2^(14 - h1 + 1) ≤ 2^(14 - h2) := Nat.pow_le_pow_right (by omega) hlt
      have h2 : 2^(14 - h1 + 1) = 2 * 2^(14 - h1) := by rw [Nat.pow_succ]; omega
      omega
    | inr hge =>
      cases hge with
      | inl heq' => exact heq'
      | inr hgt =>
        have hstep : 2^(14 - h2 + 1) ≤ 2^(14 - h1) := Nat.pow_le_pow_right (by omega) hgt
        have h2 : 2^(14 - h2 + 1) = 2 * 2^(14 - h2) := by rw [Nat.pow_succ]; omega
        omega
  have hh : h1 = h2 := by omega
  subst hh
  exact ⟨rfl, by omega⟩

-- =========================================================================
-- 6. Exact Wire Size, Verify Count, KeyGen Count, Sign Count, and QuadFold Trees
-- =========================================================================

theorem s1_exact_architecture :
    -- Wire signature = R(32) + FORS(16 * 12 * 16) + 3 * WOTS(64 * 16) + HT(30 * 16)
    (32 + 16 * 12 * 16 + 3 * 64 * 16 + 30 * 16 = 6656) ∧
    -- Verify calls (|M| <= 64 B) = H_msg(3) + FORS(16*12 + 5) + 3*WOTS(89 + 21) + HT(30)
    (3 + (16 * 12 + 5) + 3 * (89 + 21) + 30 = 560) ∧
    -- Exact perfect 4-ary QuadFold trees: 64 -> 16 -> 4 -> 1 (21) and 16 -> 4 -> 1 (5)
    (16 + 4 + 1 = 21) ∧ (4 + 1 = 5) ∧
    -- KeyGen calls with 32 B Dual PRF: 2^14 * (32 + 4*64 + 21) + (2^14 - 1)
    (16384 * (32 + 256 + 21) + 16383 = 5079039) ∧
    -- 512 KiB Full-Cache Sign calls (|M| <= 64 B): Salt(3) + H_msg(3) + FORS(81909) + 2*L(79359) + L2_wots(199)
    (3 + 3 + (16 * (1024 + 2048 + 2047) + 5) + 2 * (256 * 309 + 255) + (32 + 167) = 240832) := by
  decide

end SlincsV2S1
