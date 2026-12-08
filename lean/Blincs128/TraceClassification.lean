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
target `valH` with valid digits `uH ∈ S_{64,4,68}` and endpoint vector `pkH`,
and a forged signature authenticates target `valF` with valid digits `vF ∈ S_{64,4,68}`,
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
    (huH : InSlice68 uH) (hvF : InSlice68 vF)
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
    (huH : ∀ l, InSlice68 (uH l)) (hvF : ∀ l, InSlice68 (vF l))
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

end AbstractPrimitives

end Blincs128
