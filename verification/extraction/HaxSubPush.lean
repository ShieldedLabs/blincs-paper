import HaxSubJob
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}

noncomputable def subAddr (H : Usize) : AddrFn (Usize × U8 × U32) :=
  stream_subtree_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64 H

theorem sub_ctr (u : SubJob H) :
    CounterFor u.a (bindCounter (subAddr H) (u.base,u.l,u.t)) H (2^H.val) := by
  intro h i _ hh hi
  have := u.room
  have := u.bound
  have hu : (u.base.val >>> h.val)+i.val < 2^14 := by
    have := Nat.shiftRight_le u.base.val h.val
    have := u.room
    omega
  have e := (ht_address u.l u.t u.base.val h.val i.val
    (Nat.lt_trans u.hl (by decide)) u.ht (by omega) hu).1
  let b := us (u.base.val >>> h.val)
  have v : b.val = u.base.val >>> h.val := shift_value _ _
  have ad : b + i = ok (us ((u.base.val >>> h.val)+i.val)) := by
    rw [plus _ _ (by omega),v]
  have w := usval ((u.base.val >>> h.val)+i.val) (by omega)
  simp only [bindCounter,subAddr,stream_subtree_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64,
    stream_subtree_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64.call,
    Aeneas.Std.uncurry,shift_index u.base h (by omega),bind_ok]
  erw [ad,bind_ok,n8 h (by omega),bind_ok,core.result.Result.expect,bind_ok,
    n16 (us ((u.base.val >>> h.val)+i.val)) (by omega),w,bind_ok,core.result.Result.expect,bind_ok]
  exact e

theorem record_keep {A : Type} (t : Usize) (s : Sibs H) (es : List Emission)
    (k : Usize × Sibs H → A) (limit : H.val ≤ 16) :
    visitKeep (subWriter H) es (t,s) k = ok (k (t,recordSiblings t s es)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [visitKeep,note_sibling t s e limit]
    erw [bind_ok]
    exact ih _

def SubJob.stack (u : SubJob H) (i : Nat) := built u.p u.a H u.leaf i
def SubJob.siblings (u : SubJob H) (i : Nat) (s : Sibs H) :=
  recordSiblings u.target s (u.stack i).events

theorem sub_push (u : SubJob H) (i : Nat) (hi : i < 2^H.val) (s : Sibs H) :
    MerkleStack.push_borrow (subAddr H) (subWriter H) (u.stack i).state (engineFor u.p)
        (us i) (shortOf (u.leaf i)) (u.base,u.l,u.t) (u.target,u.siblings i s) =
      ok ((u.stack (i+1)).state,u.target,u.siblings (i+1) s) := by
  have := u.bound
  have := u.room
  rw [fix_counter,push_borrow_correct u.p u.a _ (sub_ctr u) _ _ _ _ _ u.pos (by omega)
    (by rw [usval _ (by omega)];exact hi),record_keep _ _ _ _ (by omega)]
  simp only [SubJob.stack,SubJob.siblings,built,extendStack,recordSiblings,List.foldl_append]

end Blincs.Direct
#print axioms Blincs.Direct.sub_ctr
#print axioms Blincs.Direct.record_keep
#print axioms Blincs.Direct.sub_push
