import HaxCaptureDigits
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

abbrev SharedIt (X : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter X)
abbrev sharedNext (X : Type) :=
  core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT X)

variable {X : Type}
def unvisited (e : SharedIt X) := (show Slice X from e.iter).val
def sharedIt (s : Slice X) : SharedIt X := ⟨s,0#usize⟩

theorem shared_done (it : SharedIt X) (h : unvisited it = []) :
    ∃ u, sharedNext X it = ok (none,u) := by
  have z : Slice.len it.iter = 0#usize := by
    apply UScalar.eq_of_val_eq
    change (unvisited it).length = 0;rw [h];rfl
  simp only [sharedNext,
    core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len,z,bind_ok,Aeneas.Std.uncurry,↓reduceIte,core.option.Option.None]
  exact ⟨_,rfl⟩

theorem shared_more (it : SharedIt X) (x : X) (xs : List X)
    (h : unvisited it = x::xs) (lim : it.count.val+1 < 2^32) :
    ∃ u, sharedNext X it = ok (some (it.count,x),u) ∧
      unvisited u = xs ∧ u.count.val = it.count.val+1 := by
  have idx : (0#usize).val < (show Slice X from it.iter).val.length := by
    change 0 < (unvisited it).length;rw [h];simp
  have ne : Slice.len it.iter ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt idx)
  have hd : (show Slice X from it.iter).val.get ⟨_,idx⟩ = x := by
    change (unvisited it)[0]'idx = _;simp [h]
  have sm : it.count.val+(1#usize).val < 2^32 := lim
  simp only [sharedNext,
    core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next,
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len,ne,ite_false,rust_primitives.sequence.seq_remove,
    dite_eq_left idx,Aeneas.Std.uncurry,bind_ok,plus _ _ sm,core.option.Option.Some]
  erw [hd]
  refine ⟨_,rfl,?_,usval _ sm⟩
  unfold unvisited
  dsimp only
  erw [Slice.from_val]
  change (unvisited it).take 0 ++ (unvisited it).drop 1 = _
  simp [h]

end Blincs.Direct
#print axioms Blincs.Direct.shared_done
#print axioms Blincs.Direct.shared_more
