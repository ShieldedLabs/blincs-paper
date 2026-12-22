import HaxRangeFill
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

theorem expand_get (xs : List Input) (i : Nat) (h : i < xs.length*2) :
    (expandPairs xs)[i]? =
      some (if i%2 = 0 then first16 (xs[i / 2]'(by omega)) else second16 (xs[i / 2]'(by omega))) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    change (first16 x :: second16 x :: expandPairs xs)[i]? = _
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ,List.getElem?_cons_succ,ih i (by simp at h;omega)]
        simp only [show i.succ.succ / 2 = (i/2).succ by omega,
          show i.succ.succ % 2 = i%2 by omega,List.getElem_cons_succ]

theorem block_get (k : Seed) (t n i : Nat) (hi : i < n*2) :
    ∃ y, (expandPairs (pairBlocks k t n))[i]? = some y ∧
      nodeOf y = Capped.lane i (short k [] (t+i/2)) := by
  rw [expand_get _ _ (by rw [pair_len];exact hi)]
  refine ⟨_,rfl,?_⟩
  simp only [pairBlocks,List.getElem_ofFn,apply_ite nodeOf,first_half,second_half,Capped.lane]

def AllNodes (v : Slice ShortBlock) (count : Nat) (f : Nat → Node) : Prop :=
  v.val.length = count ∧ ∀ i, i < count → ∃ y, v.val[i]? = some y ∧ nodeOf y = f i

theorem fill_lanes (sk : SecretKey) (t : U64) (out : Slice ShortBlock)
    (n : Nat) (even : out.val.length = n*2) (fit : n*32 ≤ Usize.max) (h : t.val+n ≤ 2^64)
    (f : Nat → Node) (same : ∀ i, i < n*2 →
      Capped.lane i (short (bytesOf sk.sk_seed) [] (t.val+i/2)) = f i) :
    ∃ v, sk.fill_dual_prf t out = ok v ∧ sk.fill_dual_prf_core t out = ok v ∧
      AllNodes v (n*2) f := by
  obtain ⟨v,a,b,e⟩ := fill_dual_prf_correct sk t out n even fit h
  refine ⟨v,a,b,by rw [e,expand_len,pair_len],?_⟩
  intro i hi
  rw [e,← same i hi]
  exact block_get _ _ _ _ hi

end Blincs.Direct
#print axioms Blincs.Direct.expand_get
#print axioms Blincs.Direct.block_get
#print axioms Blincs.Direct.fill_lanes
