import Blincs128.Params
import Blincs128.WotsC

/-!
# Deterministic Classification of Forgery Traces (Lemma 1, §3.1)

Formalizes Lemma 1 of `BLINCS_SECURITY_REDUCTION.tex`:
Every valid EUF-CMA forgery `(M*, sig*)` deterministically triggers at least one
of the six cut events (walking backward from `PK.root` through hypertree layers
`ℓ = 2, 1, 0` into the FORS forest):
1. `htNodeCollision`   (`sm-tcr` on `0xB HT_NODE`)
2. `wotsOtkCollision`  (`sm-tcr` on `0xA WOTS_OTK`)
3. `wotsDigestCollision` (`S-TCR(+C)` on `0xC H_WOTS`)
4. `wotsChainBreak`    (`sm-ow` / `sm-tcr` on `0x9 WOTS_CHAIN`, using `wotsC_requires_inversion`)
5. `forsTreeCollision` (`sm-tcr` on `0x6 FORS_NODE` or `0x7 H_COMMIT`)
6. `forsLeafOrItsr`    (`sm-ow-open` on `0x5 FORS_LEAF` or honest-seed `ITSR` coverage)

Zero `sorry`, zero custom axioms.
-/

namespace Blincs128

section AbstractPrimitives

variable {Node : Type}

/-- Abstract binary Merkle path evaluation: fold `(isRight, sibling)` pairs upward
from `leaf` using merge function `H`. -/
def evalMerkle (H : Node → Node → Node) (leaf : Node) : List (Bool × Node) → Node
  | [] => leaf
  | (isRight, sib) :: rest =>
      let parent := if isRight then H sib leaf else H leaf sib
      evalMerkle H parent rest

/-- A collision on the binary merge function `H`: distinct child pairs mapping
to the same parent. -/
def HasPairCollision (H : Node → Node → Node) : Prop :=
  ∃ a1 b1 a2 b2 : Node, (a1 ≠ a2 ∨ b1 ≠ b2) ∧ H a1 b1 = H a2 b2

/-- **Merkle Cut Lemma:** If two Merkle evaluations with the same authentication
directions (same leaf index) produce the same root, then either their leaves are
equal OR `H` has a concrete pair collision (`sm-tcr`). -/
theorem merkle_same_root_imp_eq_or_coll
    (H : Node → Node → Node) :
    ∀ (p1 p2 : List (Bool × Node)) (leaf1 leaf2 : Node),
      p1.map Prod.fst = p2.map Prod.fst →
      evalMerkle H leaf1 p1 = evalMerkle H leaf2 p2 →
      leaf1 = leaf2 ∨ HasPairCollision H
  | [], [], leaf1, leaf2, _, hroot => Or.inl hroot
  | [], _ :: _, _, _, hdir, _ => by simp at hdir
  | _ :: _, [], _, _, hdir, _ => by simp at hdir
  | (d1, s1) :: r1, (d2, s2) :: r2, leaf1, leaf2, hdir, hroot => by
      simp only [List.map_cons, List.cons.injEq] at hdir
      rcases hdir with ⟨hd, hr⟩
      subst hd
      simp only [evalMerkle] at hroot
      have ih := merkle_same_root_imp_eq_or_coll H r1 r2
        (if d1 then H s1 leaf1 else H leaf1 s1)
        (if d1 then H s2 leaf2 else H leaf2 s2) hr hroot
      rcases ih with hpar | hcoll
      · by_cases hleaf : leaf1 = leaf2
        · exact Or.inl hleaf
        · refine Or.inr ?_
          cases d1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hpar
            exact ⟨leaf1, s1, leaf2, s2, Or.inl hleaf, hpar⟩
          · simp only [↓reduceIte] at hpar
            exact ⟨s1, leaf1, s2, leaf2, Or.inr hleaf, hpar⟩
      · exact Or.inr hcoll

/-- Iterated WOTS chain advancement: apply `stepFn (start + i)` for `i = 0 .. count - 1`. -/
def advanceChain (stepFn : Nat → Node → Node) (start : Nat) : Nat → Node → Node
  | 0, x => x
  | k + 1, x => advanceChain stepFn (start + 1) k (stepFn start x)

/-- Splitting `advanceChain` across `k1 + k2` steps. -/
theorem advanceChain_add (stepFn : Nat → Node → Node) (start : Nat) :
    ∀ (k1 k2 : Nat) (x : Node),
      advanceChain stepFn start (k1 + k2) x =
      advanceChain stepFn (start + k1) k2 (advanceChain stepFn start k1 x)
  | 0, k2, x => by simp [advanceChain]
  | k1 + 1, k2, x => by
      have h1 : k1 + 1 + k2 = (k1 + k2) + 1 := by omega
      rw [h1]
      simp only [advanceChain]
      rw [advanceChain_add stepFn (start + 1) k1 k2 (stepFn start x)]
      have h2 : start + 1 + k1 = start + (k1 + 1) := by omega
      rw [h2]

/-- A WOTS chain preimage/inversion event: given an honest chain value `y` at step
`s_honest`, the adversary exhibits a forged value `x` at an earlier step
`s_forg < s_honest` whose forward image reaches the same chain endpoint `pk`. -/
def HasWotsChainInversion (stepFn : Fin 64 → Nat → Node → Node)
    (pkHonest : Fin 64 → Node) (uHonest vForg : WotsDigits) (sigForg : Fin 64 → Node) : Prop :=
  ∃ c : Fin 64,
    3 - (vForg c).val < 3 - (uHonest c).val ∧
    advanceChain (stepFn c) (3 - (vForg c).val) (vForg c).val (sigForg c) = pkHonest c

/-- **WOTS+C Layer Cut Lemma (Lemma 1 core):**
Suppose at a single WOTS+C key `(ℓ, gi)`, an honest signing call authenticated
target `valH` with valid digits `uH ∈ S_{64,4,72}` and endpoint vector `pkH`,
and a forged signature authenticates target `valF` with valid digits `vF ∈ S_{64,4,72}`,
signature vector `sigF`, and endpoint vector `pkF`, such that both fold to the
same WOTS leaf `otk pkF = otk pkH`. Then at least one of the following holds:
1. `valF = valH` (same target authenticated at this layer — walk descends to layer `ℓ - 1`),
2. `otk` collision (`pkF ≠ pkH` with `otk pkF = otk pkH`, i.e. `sm-tcr` on `0xA WOTS_OTK`),
3. `hWots` collision (`valF ≠ valH` with `vF = uH`, i.e. `S-TCR(+C)` on `0xC H_WOTS`), or
4. `WOTS_CHAIN` inversion (`∃ c`, `3 - vF c < 3 - uH c` and `sigF c` advances to `pkH c`). -/
theorem wots_layer_cut
    (stepFn : Fin 64 → Nat → Node → Node)
    (otk : (Fin 64 → Node) → Node)
    (valH valF : Node)
    (uH vF : WotsDigits)
    (huH : InSlice72 uH) (hvF : InSlice72 vF)
    (pkH pkF sigF : Fin 64 → Node)
    (hVerF : ∀ c : Fin 64, advanceChain (stepFn c) (3 - (vF c).val) (vF c).val (sigF c) = pkF c)
    (hOtkEq : otk pkF = otk pkH) :
    valF = valH ∨
    (pkF ≠ pkH ∧ otk pkF = otk pkH) ∨
    (valF ≠ valH ∧ vF = uH) ∨
    HasWotsChainInversion stepFn pkH uH vF sigF := by
  by_cases hval : valF = valH
  · exact Or.inl hval
  · by_cases hpk : pkF = pkH
    · by_cases hdig : vF = uH
      · exact Or.inr (Or.inr (Or.inl ⟨hval, hdig⟩))
      · refine Or.inr (Or.inr (Or.inr ?_))
        rcases wotsC_requires_inversion huH hvF (Ne.symm hdig) with ⟨c, _, hstep⟩
        refine ⟨c, hstep, ?_⟩
        rw [hVerF c, hpk]
    · exact Or.inr (Or.inl ⟨hpk, hOtkEq⟩)

/-- **FORS Forest Cut Lemma:**
If two FORS commitments `commit rootsF = commit rootsH` agree, then either
`commit` has a collision (`sm-tcr` on `0x7 H_COMMIT`), OR every tree `m : Fin 16`
has `rootsF m = rootsH m`. In the latter case, if at some tree `m` the forged
leaf index `xF m` was NOT honestly opened (`¬ opened m (xF m)`), then either
`0x6 FORS_NODE` has a Merkle collision or the adversary inverted `0x5 FORS_LEAF`
at an unopened leaf (`sm-ow-open`). Otherwise all 16 leaves `(m, xF m)` were
honestly opened (`ITSR` event). -/
theorem fors_forest_cut
    (H_fors : Node → Node → Node)
    (commit : (Fin 16 → Node) → Node)
    (rootsF rootsH : Fin 16 → Node)
    (hCommitEq : commit rootsF = commit rootsH)
    (xF : Fin 16 → Nat)
    (opened : Fin 16 → Nat → Prop)
    (leafF leafH : Fin 16 → Node)
    (pathF pathH : Fin 16 → List (Bool × Node))
    (hSameIdx : ∀ m, (pathF m).map Prod.fst = (pathH m).map Prod.fst)
    (hVerF : ∀ m, evalMerkle H_fors (leafF m) (pathF m) = rootsF m)
    (hVerH : ∀ m, evalMerkle H_fors (leafH m) (pathH m) = rootsH m) :
    (rootsF ≠ rootsH ∧ commit rootsF = commit rootsH) ∨
    HasPairCollision H_fors ∨
    (∃ m : Fin 16, ¬ opened m (xF m) ∧ leafF m = leafH m) ∨
    (∀ m : Fin 16, opened m (xF m)) := by
  by_cases hroots : rootsF = rootsH
  · by_cases hall : ∀ m : Fin 16, opened m (xF m)
    · exact Or.inr (Or.inr (Or.inr hall))
    · have hex : ∃ m : Fin 16, ¬ opened m (xF m) := Classical.not_forall.mp hall
      rcases hex with ⟨m, hnotopen⟩
      have hrootm : evalMerkle H_fors (leafF m) (pathF m) =
                    evalMerkle H_fors (leafH m) (pathH m) := by
        rw [hVerF m, hVerH m, hroots]
      rcases merkle_same_root_imp_eq_or_coll H_fors (pathF m) (pathH m) (leafF m) (leafH m)
        (hSameIdx m) hrootm with hleafEq | hcoll
      · exact Or.inr (Or.inr (Or.inl ⟨m, hnotopen, hleafEq⟩))
      · exact Or.inr (Or.inl hcoll)
  · exact Or.inl ⟨hroots, hCommitEq⟩

/-- **Three-Layer Hypertree Cut Theorem (Lemma 1, §3.1):**
Composing `merkle_same_root_imp_eq_or_coll` and `wots_layer_cut` across all
three hypertree layers (`ℓ = 2, 1, 0`): if a forged signature verifies against
the honest `PK.root`, then EITHER one of the three hypertree layers exhibits a
concrete primitive break (`HT_NODE` collision, `WOTS_OTK` collision, `H_WOTS`
digest collision, or `WOTS_CHAIN` inversion), OR the forged FORS commitment
`val0F` equals the honest FORS commitment `val0H` at the forged address `J*`
(handing off to `fors_forest_cut`). -/
theorem hypertree_3layer_cut
    (H_ht : Node → Node → Node)
    (stepFn : Fin 3 → Fin 64 → Nat → Node → Node)
    (otk : Fin 3 → (Fin 64 → Node) → Node)
    -- Layer 2, 1, 0 targets, WOTS digits, endpoints, signatures, Merkle paths
    (valH valF : Fin 3 → Node)
    (uH vF : Fin 3 → WotsDigits)
    (huH : ∀ l, InSlice72 (uH l)) (hvF : ∀ l, InSlice72 (vF l))
    (pkH pkF sigF : Fin 3 → Fin 64 → Node)
    (hVerWots : ∀ l c, advanceChain (stepFn l c) (3 - (vF l c).val) (vF l c).val (sigF l c) = pkF l c)
    (pathH pathF : Fin 3 → List (Bool × Node))
    (hSameDir : ∀ l, (pathF l).map Prod.fst = (pathH l).map Prod.fst)
    -- Layer chaining: layer 0 root = val[1], layer 1 root = val[2], layer 2 root = PK.root
    (pkRoot : Node)
    (hRoot2F : evalMerkle H_ht (otk 2 (pkF 2)) (pathF 2) = pkRoot)
    (hRoot2H : evalMerkle H_ht (otk 2 (pkH 2)) (pathH 2) = pkRoot)
    (hRoot1F : evalMerkle H_ht (otk 1 (pkF 1)) (pathF 1) = valF 2)
    (hRoot1H : evalMerkle H_ht (otk 1 (pkH 1)) (pathH 1) = valH 2)
    (hRoot0F : evalMerkle H_ht (otk 0 (pkF 0)) (pathF 0) = valF 1)
    (hRoot0H : evalMerkle H_ht (otk 0 (pkH 0)) (pathH 0) = valH 1) :
    HasPairCollision H_ht ∨
    (∃ l : Fin 3, pkF l ≠ pkH l ∧ otk l (pkF l) = otk l (pkH l)) ∨
    (∃ l : Fin 3, valF l ≠ valH l ∧ vF l = uH l) ∨
    (∃ l : Fin 3, HasWotsChainInversion (stepFn l) (pkH l) (uH l) (vF l) (sigF l)) ∨
    valF 0 = valH 0 := by
  -- Step 1: Layer 2 Merkle check
  have hm2 := merkle_same_root_imp_eq_or_coll H_ht (pathF 2) (pathH 2)
    (otk 2 (pkF 2)) (otk 2 (pkH 2)) (hSameDir 2) (hRoot2F.trans hRoot2H.symm)
  rcases hm2 with hleaf2 | hcoll
  · -- Layer 2 WOTS cut
    rcases wots_layer_cut (stepFn 2) (otk 2) (valH 2) (valF 2) (uH 2) (vF 2)
      (huH 2) (hvF 2) (pkH 2) (pkF 2) (sigF 2) (hVerWots 2) hleaf2
      with hval2 | hotk2 | hdig2 | hinv2
    · -- Step 2: Layer 1 Merkle check
      have hm1 := merkle_same_root_imp_eq_or_coll H_ht (pathF 1) (pathH 1)
        (otk 1 (pkF 1)) (otk 1 (pkH 1)) (hSameDir 1)
        (hRoot1F.trans (hval2.trans hRoot1H.symm))
      rcases hm1 with hleaf1 | hcoll
      · -- Layer 1 WOTS cut
        rcases wots_layer_cut (stepFn 1) (otk 1) (valH 1) (valF 1) (uH 1) (vF 1)
          (huH 1) (hvF 1) (pkH 1) (pkF 1) (sigF 1) (hVerWots 1) hleaf1
          with hval1 | hotk1 | hdig1 | hinv1
        · -- Step 3: Layer 0 Merkle check
          have hm0 := merkle_same_root_imp_eq_or_coll H_ht (pathF 0) (pathH 0)
            (otk 0 (pkF 0)) (otk 0 (pkH 0)) (hSameDir 0)
            (hRoot0F.trans (hval1.trans hRoot0H.symm))
          rcases hm0 with hleaf0 | hcoll
          · -- Layer 0 WOTS cut
            rcases wots_layer_cut (stepFn 0) (otk 0) (valH 0) (valF 0) (uH 0) (vF 0)
              (huH 0) (hvF 0) (pkH 0) (pkF 0) (sigF 0) (hVerWots 0) hleaf0
              with hval0 | hotk0 | hdig0 | hinv0
            · exact Or.inr (Or.inr (Or.inr (Or.inr hval0)))
            · exact Or.inr (Or.inl ⟨0, hotk0⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨0, hdig0⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, hinv0⟩)))
          · exact Or.inl hcoll
        · exact Or.inr (Or.inl ⟨1, hotk1⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨1, hdig1⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, hinv1⟩)))
      · exact Or.inl hcoll
    · exact Or.inr (Or.inl ⟨2, hotk2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨2, hdig2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, hinv2⟩)))
  · exact Or.inl hcoll

/-! ## Tweaked Arbitrary-Index BLINCS-128 (`PID = 0x63`) Reduction (Full Lemma 1)

Strengthens the untweaked equal-index lemmas above to the **full tweaked,
arbitrary-index BLINCS-128 (`0x63`) verification pipeline**:
- Every binary Merkle merge carries its exact `Params.lean` 58-bit tweak
  (`t_HT_NODE` / `t_FORS_NODE`).
- The forged leaf index `idxF` is completely arbitrary (NO `idxF = idxH`
  assumption): we compare the forged authentication path directly against the
  full honest tweaked binary tree `honestTweakedTree`.
- At each hypertree layer `ℓ ∈ {2, 1, 0}`, handles **both** previously-used
  WOTS+C keys (`wotsC_requires_inversion`) and never-used WOTS+C keys
  (`wotsC_exists_pos_digit`, forcing a `WOTS_CHAIN` one-wayness break `sm-ow`).
- Starts at `vk = K_V(P, honestTopRoot)` with arbitrary forged `P*` (`vkColl`).
-/

/-- Honest binary Merkle tree over a tweaked compression function `H : Nat → Node → Node → Node`,
defined inductively upward from `honestLeaf : Nat → Node` with tweak schedule `tweakFn h pos`. -/
def honestTweakedTree (H : Nat → Node → Node → Node) (tweakFn : Nat → Nat → Nat)
    (honestLeaf : Nat → Node) : Nat → Nat → Node
  | 0, pos => honestLeaf pos
  | h + 1, pos =>
      H (tweakFn (h + 1) pos)
        (honestTweakedTree H tweakFn honestLeaf h (2 * pos))
        (honestTweakedTree H tweakFn honestLeaf h (2 * pos + 1))

/-- Tweaked Merkle path evaluation from starting height `h` and node index `idx`. -/
def evalTweakedMerkle (H : Nat → Node → Node → Node) (tweakFn : Nat → Nat → Nat)
    (h : Nat) (idx : Nat) (cur : Node) : List Node → Node
  | [] => cur
  | sib :: rest =>
      let parentPos := idx / 2
      let parent :=
        if idx % 2 == 1 then
          H (tweakFn (h + 1) parentPos) sib cur
        else
          H (tweakFn (h + 1) parentPos) cur sib
      evalTweakedMerkle H tweakFn (h + 1) parentPos parent rest

/-- A **tweak-specific second preimage** (`sm-tcr`) against an honest node of
`honestTweakedTree`: at a concrete `(h, pos)` with tweak `tweakFn (h + 1) pos`,
two distinct child pairs map to the exact honest parent output. -/
def HasTweakedTreeSecondPreimage (H : Nat → Node → Node → Node)
    (tweakFn : Nat → Nat → Nat) (honestLeaf : Nat → Node) (maxDepth : Nat) : Prop :=
  ∃ (h pos : Nat) (L R : Node),
    h < maxDepth ∧
    let hL := honestTweakedTree H tweakFn honestLeaf h (2 * pos)
    let hR := honestTweakedTree H tweakFn honestLeaf h (2 * pos + 1)
    (L ≠ hL ∨ R ≠ hR) ∧
    H (tweakFn (h + 1) pos) L R = H (tweakFn (h + 1) pos) hL hR

/-- **Arbitrary-Index Tweaked Merkle Cut Lemma:**
For ANY height `h`, ANY forged index `idx`, ANY forged node `cur`, and ANY
sibling list `sibs`, matching the honest node at `(h + sibs.length, idx / 2^sibs.length)`
forces EITHER `cur = honestTweakedTree ... h idx` OR a tweak-specific second preimage. -/
theorem tweakedMerkle_vs_honestTree_aux
    (H : Nat → Node → Node → Node) (tweakFn : Nat → Nat → Nat)
    (honestLeaf : Nat → Node) :
    ∀ (sibs : List Node) (h idx : Nat) (cur : Node),
      evalTweakedMerkle H tweakFn h idx cur sibs =
        honestTweakedTree H tweakFn honestLeaf (h + sibs.length) (idx / 2 ^ sibs.length) →
      cur = honestTweakedTree H tweakFn honestLeaf h idx ∨
      HasTweakedTreeSecondPreimage H tweakFn honestLeaf (h + sibs.length)
  | [], h, idx, cur, hEq => by
      simp only [evalTweakedMerkle, List.length_nil, Nat.add_zero, Nat.pow_zero, Nat.div_one] at hEq
      exact Or.inl hEq
  | sib :: rest, h, idx, cur, hEq => by
      simp only [evalTweakedMerkle, List.length_cons] at hEq
      have hlen : h + (rest.length + 1) = (h + 1) + rest.length := by omega
      have hdiv : idx / 2 ^ (rest.length + 1) = (idx / 2) / 2 ^ rest.length := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      rw [hlen, hdiv] at hEq
      let parentPos := idx / 2
      let parent :=
        if idx % 2 == 1 then
          H (tweakFn (h + 1) parentPos) sib cur
        else
          H (tweakFn (h + 1) parentPos) cur sib
      have ih := tweakedMerkle_vs_honestTree_aux H tweakFn honestLeaf rest (h + 1) parentPos parent hEq
      rcases ih with hParEq | hColl
      · by_cases hCur : cur = honestTweakedTree H tweakFn honestLeaf h idx
        · exact Or.inl hCur
        · refine Or.inr ?_
          have hlt : h < h + (rest.length + 1) := by omega
          by_cases hOdd : idx % 2 = 1
          · have hIdxEq : idx = 2 * parentPos + 1 := by omega
            have hBool : (idx % 2 == 1) = true := by simp [hOdd]
            simp only [parent, hBool, ↓reduceIte, honestTweakedTree] at hParEq
            refine ⟨h, parentPos, sib, cur, hlt, Or.inr ?_, hParEq⟩
            rw [← hIdxEq]; exact hCur
          · have hIdxEq : idx = 2 * parentPos := by omega
            have hBool : (idx % 2 == 1) = false := by simp [hOdd]
            simp only [parent, hBool, Bool.false_eq_true, ↓reduceIte, honestTweakedTree] at hParEq
            refine ⟨h, parentPos, cur, sib, hlt, Or.inl ?_, hParEq⟩
            rw [← hIdxEq]; exact hCur
      · rw [← hlen] at hColl
        exact Or.inr hColl

/-- Top-level specialization at `h = 0` for any forged leaf index `idx < 2^depth`. -/
theorem tweakedMerkle_vs_honestTree
    (H : Nat → Node → Node → Node) (tweakFn : Nat → Nat → Nat)
    (honestLeaf : Nat → Node) (depth idx : Nat) (leaf : Node) (sibs : List Node)
    (hLen : sibs.length = depth) (hIdx : idx < 2 ^ depth)
    (hRoot : evalTweakedMerkle H tweakFn 0 idx leaf sibs =
             honestTweakedTree H tweakFn honestLeaf depth 0) :
    leaf = honestLeaf idx ∨
    HasTweakedTreeSecondPreimage H tweakFn honestLeaf depth := by
  have hDiv0 : idx / 2 ^ depth = 0 := Nat.div_eq_of_lt hIdx
  have hArg : evalTweakedMerkle H tweakFn 0 idx leaf sibs =
      honestTweakedTree H tweakFn honestLeaf (0 + sibs.length) (idx / 2 ^ sibs.length) := by
    rw [Nat.zero_add, hLen, hDiv0]; exact hRoot
  have hRes := tweakedMerkle_vs_honestTree_aux H tweakFn honestLeaf sibs 0 idx leaf hArg
  rw [Nat.zero_add, hLen] at hRes
  exact hRes

/-- Every `v ∈ S_{64,4,72}` has `∑ v = 72 > 0`, so at least one chain has `v c > 0`. -/
theorem wotsC_exists_pos_digit {v : WotsDigits} (hv : InSlice72 v) :
    ∃ c : Fin 64, 0 < (v c).val :=
  Classical.byContradiction fun hAllZero => by
    have hZero : ∀ c : Fin 64, (v c).val ≤ 0 := fun c => by
      have hnot : ¬ (0 < (v c).val) := fun h => hAllZero ⟨c, h⟩; omega
    have hLe : digitSum v ≤ finSum (n := 64) (fun _ => 0) := finSum_le_finSum hZero
    have hZ : finSum (n := 64) (fun _ => 0) = 0 := by decide
    have h72 : digitSum v = 72 := hv
    omega

/-- WOTS chain endpoint inversion (`sm-ow`) on a never-used WOTS+C key. -/
def HasUnusedWotsChainInversion (stepFn : Fin 64 → Nat → Node → Node)
    (pkH : Fin 64 → Node) (vF : WotsDigits) (sigF : Fin 64 → Node) : Prop :=
  ∃ c : Fin 64,
    0 < (vF c).val ∧
    advanceChain (stepFn c) (3 - (vF c).val) (vF c).val (sigF c) = pkH c

/-- Unified WOTS+C layer cut handling **both** used keys and never-used keys. -/
theorem wots_layer_cut_general
    (stepFn : Fin 64 → Nat → Node → Node)
    (otk : (Fin 64 → Node) → Node)
    (used : Prop) (valH valF : Node) (uH vF : WotsDigits)
    (huH : used → InSlice72 uH) (hvF : InSlice72 vF)
    (pkH pkF sigF : Fin 64 → Node)
    (hVerF : ∀ c : Fin 64, advanceChain (stepFn c) (3 - (vF c).val) (vF c).val (sigF c) = pkF c)
    (hOtkEq : otk pkF = otk pkH) :
    (used ∧ valF = valH) ∨
    (pkF ≠ pkH ∧ otk pkF = otk pkH) ∨
    (used ∧ valF ≠ valH ∧ vF = uH) ∨
    (used ∧ HasWotsChainInversion stepFn pkH uH vF sigF) ∨
    (¬ used ∧ HasUnusedWotsChainInversion stepFn pkH vF sigF) := by
  by_cases hUsed : used
  · rcases wots_layer_cut stepFn otk valH valF uH vF (huH hUsed) hvF pkH pkF sigF hVerF hOtkEq
      with hval | hotk | hdig | hinv
    · exact Or.inl ⟨hUsed, hval⟩
    · exact Or.inr (Or.inl hotk)
    · exact Or.inr (Or.inr (Or.inl ⟨hUsed, hdig⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hUsed, hinv⟩)))
  · by_cases hpk : pkF = pkH
    · rcases wotsC_exists_pos_digit hvF with ⟨c, hcPos⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hUsed, c, hcPos, ?_⟩)))
      rw [hVerF c, hpk]
    · exact Or.inr (Or.inl ⟨hpk, hOtkEq⟩)

/-- Explicit 7-way classification of concrete BLAKE3 compression violations (or
full 16-leaf FORS coverage `ITSR`) forced by any valid BLINCS-128 (`0x63`) forgery. -/
inductive Blincs0x63Break {Seed Vk : Type}
    (KV : Seed → Node → Vk)
    (H_node : Seed → Nat → Node → Node → Node)
    (wotsStep : Seed → Nat → Node → Node)
    (wotsOtk : Seed → Nat → (Fin 64 → Node) → Node)
    (forsCommit : Seed → Nat → (Fin 16 → Node) → Node)
    (P P_F : Seed) (J_F : Nat)
    (honestLeaf2 honestLeaf1 honestLeaf0 : Nat → Node)
    (honestPk2 honestPk1 honestPk0 : Fin 64 → Node)
    (honestRoot2 honestRoot1 honestRoot0 : Node)
    (honestForsLeaf : Fin 16 → Nat → Node) (honestForsRoot : Fin 16 → Node)
    (used2 used1 used0 : Prop) (uH2 uH1 uH0 vF2 vF1 vF0 : WotsDigits)
    (sigF2 sigF1 sigF0 pkF2 pkF1 pkF0 : Fin 64 → Node)
    (valF0 valF1 valF2 root2F : Node)
    (x_F : Fin 16 → Nat) (leafF_fors forsRootsF : Fin 16 → Node)
    (opened : Fin 16 → Nat → Prop) : Prop
  | kvSecondPreimage :
      (P_F ≠ P ∨ root2F ≠ honestRoot2) → KV P_F root2F = KV P honestRoot2 →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | htNodeSecondPreimage :
      (HasTweakedTreeSecondPreimage (H_node P) (fun h u => t_HT_NODE 2 0 h u) honestLeaf2 16 ∨
       HasTweakedTreeSecondPreimage (H_node P) (fun h u => t_HT_NODE 1 (J_F / 2^15) h u) honestLeaf1 8 ∨
       HasTweakedTreeSecondPreimage (H_node P) (fun h u => t_HT_NODE 0 (J_F / 2^7) h u) honestLeaf0 7) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | wotsOtkSecondPreimage :
      ((pkF2 ≠ honestPk2 ∧ wotsOtk P (t_WOTS_OTK 2 (J_F / 2^15) 0 0) pkF2 = wotsOtk P (t_WOTS_OTK 2 (J_F / 2^15) 0 0) honestPk2) ∨
       (pkF1 ≠ honestPk1 ∧ wotsOtk P (t_WOTS_OTK 1 (J_F / 2^7) 0 0) pkF1 = wotsOtk P (t_WOTS_OTK 1 (J_F / 2^7) 0 0) honestPk1) ∨
       (pkF0 ≠ honestPk0 ∧ wotsOtk P (t_WOTS_OTK 0 J_F 0 0) pkF0 = wotsOtk P (t_WOTS_OTK 0 J_F 0 0) honestPk0)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | hWotsTargetCollision :
      ((used2 ∧ valF2 ≠ honestRoot1 ∧ vF2 = uH2) ∨
       (used1 ∧ valF1 ≠ honestRoot0 ∧ vF1 = uH1) ∨
       (used0 ∧ valF0 ≠ forsCommit P (t_H_COMMIT J_F 0 0) honestForsRoot ∧ vF0 = uH0)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | wotsChainBreak :
      ((used2 ∧ HasWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 2 (J_F / 2^15) c.val s) x) honestPk2 uH2 vF2 sigF2) ∨
       (¬ used2 ∧ HasUnusedWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 2 (J_F / 2^15) c.val s) x) honestPk2 vF2 sigF2) ∨
       (used1 ∧ HasWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 1 (J_F / 2^7) c.val s) x) honestPk1 uH1 vF1 sigF1) ∨
       (¬ used1 ∧ HasUnusedWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 1 (J_F / 2^7) c.val s) x) honestPk1 vF1 sigF1) ∨
       (used0 ∧ HasWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 0 J_F c.val s) x) honestPk0 uH0 vF0 sigF0) ∨
       (¬ used0 ∧ HasUnusedWotsChainInversion (fun c s x => wotsStep P (t_WOTS_CHAIN 0 J_F c.val s) x) honestPk0 vF0 sigF0)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | forsTreeOrCommitSecondPreimage :
      ((forsRootsF ≠ honestForsRoot ∧ forsCommit P (t_H_COMMIT J_F 0 0) forsRootsF = forsCommit P (t_H_COMMIT J_F 0 0) honestForsRoot) ∨
       (∃ m : Fin 16, HasTweakedTreeSecondPreimage (H_node P) (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u)) (honestForsLeaf m) 10)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | forsUnopenedLeafInversion :
      (∃ m : Fin 16, ¬ opened m (x_F m) ∧ leafF_fors m = honestForsLeaf m (x_F m)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened
  | forsAllLeavesOpenedITSR :
      (∀ m : Fin 16, opened m (x_F m)) →
      Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
        honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
        honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
        used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
        valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened

/-- **End-to-End Structural Reduction (Full Tweaked Arbitrary-Index Lemma 1):**
For ANY honest BLINCS-128 (`0x63`) key and ANY forged signature `(P_F, J_F, x_F, ...)`
passing verification against `vk = KV P honestRoot2` (at ANY `P_F`, ANY `J_F < 2^31`,
and ANY `x_F m < 2^10`), at least one concrete BLAKE3 compression violation
(`0x1 K_V`, `0xB HT_NODE`, `0xA WOTS_OTK`, `0xC H_WOTS`, `0x9 WOTS_CHAIN`,
`0x7 H_COMMIT`, `0x6 FORS_NODE`, `0x5 FORS_LEAF`) or full 16-leaf FORS coverage
(`ITSR`) MUST occur. -/
theorem blincs0x63_forgery_forces_blake3_break_or_itsr
    {Seed Vk : Type}
    (KV : Seed → Node → Vk)
    (H_node : Seed → Nat → Node → Node → Node)
    (wotsStep : Seed → Nat → Node → Node)
    (wotsOtk : Seed → Nat → (Fin 64 → Node) → Node)
    (forsCommit : Seed → Nat → (Fin 16 → Node) → Node)
    (P P_F : Seed) (J_F : Nat) (hJ : J_F < 2^31)
    (honestLeaf2 honestLeaf1 honestLeaf0 : Nat → Node)
    (honestPk2 honestPk1 honestPk0 : Fin 64 → Node)
    (hLeaf2Def : honestLeaf2 (J_F / 2^15) = wotsOtk P (t_WOTS_OTK 2 (J_F / 2^15) 0 0) honestPk2)
    (hLeaf1Def : honestLeaf1 ((J_F / 2^7) % 2^8) = wotsOtk P (t_WOTS_OTK 1 (J_F / 2^7) 0 0) honestPk1)
    (hLeaf0Def : honestLeaf0 (J_F % 2^7) = wotsOtk P (t_WOTS_OTK 0 J_F 0 0) honestPk0)
    (honestForsLeaf : Fin 16 → Nat → Node)
    (honestForsRoot : Fin 16 → Node)
    (hHonestForsRoot : ∀ m : Fin 16,
      honestForsRoot m =
        honestTweakedTree (H_node P) (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u))
          (honestForsLeaf m) 10 0)
    (used2 used1 used0 : Prop)
    (uH2 uH1 uH0 : WotsDigits)
    (huH2 : used2 → InSlice72 uH2) (huH1 : used1 → InSlice72 uH1) (huH0 : used0 → InSlice72 uH0)
    (honestRoot2 honestRoot1 honestRoot0 : Node)
    (hHonestRoot2 : honestRoot2 =
      honestTweakedTree (H_node P) (fun h u => t_HT_NODE 2 0 h u) honestLeaf2 16 0)
    (hHonestRoot1 : honestRoot1 =
      honestTweakedTree (H_node P) (fun h u => t_HT_NODE 1 (J_F / 2^15) h u) honestLeaf1 8 0)
    (hHonestRoot0 : honestRoot0 =
      honestTweakedTree (H_node P) (fun h u => t_HT_NODE 0 (J_F / 2^7) h u) honestLeaf0 7 0)
    (x_F : Fin 16 → Nat) (hx_F : ∀ m, x_F m < 2^10)
    (leafF_fors : Fin 16 → Node)
    (sibsF_fors : Fin 16 → List Node) (hLenFors : ∀ m, (sibsF_fors m).length = 10)
    (vF2 vF1 vF0 : WotsDigits)
    (hvF2 : InSlice72 vF2) (hvF1 : InSlice72 vF1) (hvF0 : InSlice72 vF0)
    (sigF2 sigF1 sigF0 pkF2 pkF1 pkF0 : Fin 64 → Node)
    (sibsF2 sibsF1 sibsF0 : List Node)
    (hLen2 : sibsF2.length = 16) (hLen1 : sibsF1.length = 8) (hLen0 : sibsF0.length = 7)
    (hVerWots2 : ∀ c : Fin 64,
      advanceChain (fun s x => wotsStep P_F (t_WOTS_CHAIN 2 (J_F / 2^15) c.val s) x)
        (3 - (vF2 c).val) (vF2 c).val (sigF2 c) = pkF2 c)
    (hVerWots1 : ∀ c : Fin 64,
      advanceChain (fun s x => wotsStep P_F (t_WOTS_CHAIN 1 (J_F / 2^7) c.val s) x)
        (3 - (vF1 c).val) (vF1 c).val (sigF1 c) = pkF1 c)
    (hVerWots0 : ∀ c : Fin 64,
      advanceChain (fun s x => wotsStep P_F (t_WOTS_CHAIN 0 J_F c.val s) x)
        (3 - (vF0 c).val) (vF0 c).val (sigF0 c) = pkF0 c)
    (forsRootsF : Fin 16 → Node)
    (hVerForsTree : ∀ m : Fin 16,
      evalTweakedMerkle (H_node P_F) (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u))
        0 (x_F m) (leafF_fors m) (sibsF_fors m) = forsRootsF m)
    (valF0 valF1 valF2 root2F : Node)
    (hValF0 : valF0 = forsCommit P_F (t_H_COMMIT J_F 0 0) forsRootsF)
    (hValF1 : valF1 =
      evalTweakedMerkle (H_node P_F) (fun h u => t_HT_NODE 0 (J_F / 2^7) h u)
        0 (J_F % 2^7) (wotsOtk P_F (t_WOTS_OTK 0 J_F 0 0) pkF0) sibsF0)
    (hValF2 : valF2 =
      evalTweakedMerkle (H_node P_F) (fun h u => t_HT_NODE 1 (J_F / 2^15) h u)
        0 ((J_F / 2^7) % 2^8) (wotsOtk P_F (t_WOTS_OTK 1 (J_F / 2^7) 0 0) pkF1) sibsF1)
    (hRoot2F : root2F =
      evalTweakedMerkle (H_node P_F) (fun h u => t_HT_NODE 2 0 h u)
        0 (J_F / 2^15) (wotsOtk P_F (t_WOTS_OTK 2 (J_F / 2^15) 0 0) pkF2) sibsF2)
    (hVkCheck : KV P_F root2F = KV P honestRoot2)
    (opened : Fin 16 → Nat → Prop) :
    Blincs0x63Break KV H_node wotsStep wotsOtk forsCommit P P_F J_F
      honestLeaf2 honestLeaf1 honestLeaf0 honestPk2 honestPk1 honestPk0
      honestRoot2 honestRoot1 honestRoot0 honestForsLeaf honestForsRoot
      used2 used1 used0 uH2 uH1 uH0 vF2 vF1 vF0 sigF2 sigF1 sigF0 pkF2 pkF1 pkF0
      valF0 valF1 valF2 root2F x_F leafF_fors forsRootsF opened := by
  by_cases hPR : P_F = P ∧ root2F = honestRoot2
  · rcases hPR with ⟨rfl, hR2Eq⟩
    have hIdx2 : J_F / 2^15 < 2^16 := by omega
    rcases tweakedMerkle_vs_honestTree (H_node P_F) (fun h u => t_HT_NODE 2 0 h u)
      honestLeaf2 16 (J_F / 2^15) (wotsOtk P_F (t_WOTS_OTK 2 (J_F / 2^15) 0 0) pkF2) sibsF2
      hLen2 hIdx2 (by rw [← hRoot2F, hR2Eq, hHonestRoot2]) with hOtk2Eq | hColl2
    · rw [hLeaf2Def] at hOtk2Eq
      rcases wots_layer_cut_general
        (fun c s x => wotsStep P_F (t_WOTS_CHAIN 2 (J_F / 2^15) c.val s) x)
        (wotsOtk P_F (t_WOTS_OTK 2 (J_F / 2^15) 0 0))
        used2 honestRoot1 valF2 uH2 vF2 huH2 hvF2 honestPk2 pkF2 sigF2 hVerWots2 hOtk2Eq
        with ⟨_, hVal2Eq⟩ | hOtk2Coll | hDig2 | hInv2 | hUn2
      · have hIdx1 : (J_F / 2^7) % 2^8 < 2^8 := Nat.mod_lt _ (by decide)
        rcases tweakedMerkle_vs_honestTree (H_node P_F) (fun h u => t_HT_NODE 1 (J_F / 2^15) h u)
          honestLeaf1 8 ((J_F / 2^7) % 2^8) (wotsOtk P_F (t_WOTS_OTK 1 (J_F / 2^7) 0 0) pkF1) sibsF1
          hLen1 hIdx1 (by rw [← hValF2, hVal2Eq, hHonestRoot1]) with hOtk1Eq | hColl1
        · rw [hLeaf1Def] at hOtk1Eq
          rcases wots_layer_cut_general
            (fun c s x => wotsStep P_F (t_WOTS_CHAIN 1 (J_F / 2^7) c.val s) x)
            (wotsOtk P_F (t_WOTS_OTK 1 (J_F / 2^7) 0 0))
            used1 honestRoot0 valF1 uH1 vF1 huH1 hvF1 honestPk1 pkF1 sigF1 hVerWots1 hOtk1Eq
            with ⟨_, hVal1Eq⟩ | hOtk1Coll | hDig1 | hInv1 | hUn1
          · have hIdx0 : J_F % 2^7 < 2^7 := Nat.mod_lt _ (by decide)
            rcases tweakedMerkle_vs_honestTree (H_node P_F) (fun h u => t_HT_NODE 0 (J_F / 2^7) h u)
              honestLeaf0 7 (J_F % 2^7) (wotsOtk P_F (t_WOTS_OTK 0 J_F 0 0) pkF0) sibsF0
              hLen0 hIdx0 (by rw [← hValF1, hVal1Eq, hHonestRoot0]) with hOtk0Eq | hColl0
            · rw [hLeaf0Def] at hOtk0Eq
              rcases wots_layer_cut_general
                (fun c s x => wotsStep P_F (t_WOTS_CHAIN 0 J_F c.val s) x)
                (wotsOtk P_F (t_WOTS_OTK 0 J_F 0 0))
                used0 (forsCommit P_F (t_H_COMMIT J_F 0 0) honestForsRoot) valF0 uH0 vF0
                huH0 hvF0 honestPk0 pkF0 sigF0 hVerWots0 hOtk0Eq
                with ⟨_, hVal0Eq⟩ | hOtk0Coll | hDig0 | hInv0 | hUn0
              · rw [hValF0] at hVal0Eq
                by_cases hRootsEq : forsRootsF = honestForsRoot
                · by_cases hAllOpen : ∀ m : Fin 16, opened m (x_F m)
                  · exact Blincs0x63Break.forsAllLeavesOpenedITSR hAllOpen
                  · rcases Classical.not_forall.mp hAllOpen with ⟨m, hNotOpen⟩
                    have hRm : evalTweakedMerkle (H_node P_F)
                        (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u))
                        0 (x_F m) (leafF_fors m) (sibsF_fors m) =
                        honestTweakedTree (H_node P_F)
                          (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u))
                          (honestForsLeaf m) 10 0 := by
                      rw [hVerForsTree m, hRootsEq, ← hHonestForsRoot m]
                    rcases tweakedMerkle_vs_honestTree (H_node P_F)
                        (fun h u => t_FORS_NODE J_F h (m.val * (2 ^ (10 - h)) + u))
                        (honestForsLeaf m) 10 (x_F m) (leafF_fors m) (sibsF_fors m)
                        (hLenFors m) (hx_F m) hRm with hLeafEq | hForsColl
                    · exact Blincs0x63Break.forsUnopenedLeafInversion ⟨m, hNotOpen, hLeafEq⟩
                    · exact Blincs0x63Break.forsTreeOrCommitSecondPreimage (Or.inr ⟨m, hForsColl⟩)
                · exact Blincs0x63Break.forsTreeOrCommitSecondPreimage (Or.inl ⟨hRootsEq, hVal0Eq⟩)
              · exact Blincs0x63Break.wotsOtkSecondPreimage (Or.inr (Or.inr hOtk0Coll))
              · exact Blincs0x63Break.hWotsTargetCollision (Or.inr (Or.inr hDig0))
              · exact Blincs0x63Break.wotsChainBreak (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hInv0)))))
              · exact Blincs0x63Break.wotsChainBreak (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hUn0)))))
            · exact Blincs0x63Break.htNodeSecondPreimage (Or.inr (Or.inr hColl0))
          · exact Blincs0x63Break.wotsOtkSecondPreimage (Or.inr (Or.inl hOtk1Coll))
          · exact Blincs0x63Break.hWotsTargetCollision (Or.inr (Or.inl hDig1))
          · exact Blincs0x63Break.wotsChainBreak (Or.inr (Or.inr (Or.inl hInv1)))
          · exact Blincs0x63Break.wotsChainBreak (Or.inr (Or.inr (Or.inr (Or.inl hUn1))))
        · exact Blincs0x63Break.htNodeSecondPreimage (Or.inr (Or.inl hColl1))
      · exact Blincs0x63Break.wotsOtkSecondPreimage (Or.inl hOtk2Coll)
      · exact Blincs0x63Break.hWotsTargetCollision (Or.inl hDig2)
      · exact Blincs0x63Break.wotsChainBreak (Or.inl hInv2)
      · exact Blincs0x63Break.wotsChainBreak (Or.inr (Or.inl hUn2))
    · exact Blincs0x63Break.htNodeSecondPreimage (Or.inl hColl2)
  · refine Blincs0x63Break.kvSecondPreimage ?_ hVkCheck
    by_cases hP : P_F = P
    · exact Or.inr (fun hR => hPR ⟨hP, hR⟩)
    · exact Or.inl hP

end AbstractPrimitives

end Blincs128
