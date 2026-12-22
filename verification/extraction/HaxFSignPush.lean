import HaxFSignWrite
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
open blincs.few_time

noncomputable def forsAddr : AddrFn (U32 × U8) :=
  fors_sign_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64

theorem sign_ctr (u : FSign) :
    CounterFor u.addr (bindCounter forsAddr (u.j,u.t)) 11#usize 2048 := by
  intro h i _ hh hi
  change h.val ≤ 11 at hh
  have e := (fors_address u.j u.t h.val i.val u.hj
    (by rw [sign_tree];exact u.i.isLt) (by omega) (by omega)).1
  simp only [bindCounter,forsAddr,fors_sign_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64,
    fors_sign_compact.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64.call,
    Aeneas.Std.uncurry,n8 h (by omega),n16 i (by omega),bind_ok,core.result.Result.expect,
    blincs_verify.__internal.t_fors_node,e,FSign.addr]

theorem fors_keep {A : Type} (u : FSign) (out : FrameBuf) (es : List Emission) (k : FState → A) :
    visitKeep forsWrite es (u.target,u.base,out) k =
      ok (k (u.target,u.base,u.writes out es)) := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih =>
    rw [visitKeep,fors_note u out e]
    erw [bind_ok]
    exact ih _

/-- The two inner loops have independent progress counters. Opening
    the selected secret commutes with all sibling writes. -/
def FSign.prior (u : FSign) (out : FrameBuf) (opened : Nat) :=
  if u.idx.val < opened then putField out u.start u.opening else out
def FSign.image (u : FSign) (out : FrameBuf) (opened pushed : Nat) :=
  u.writes (u.prior out opened) (u.stack pushed).events

theorem fors_push (u : FSign) (out : FrameBuf) (n i : Nat) (hi : i < 2048) :
    MerkleStack.push_borrow forsAddr forsWrite (u.stack i).state (engineFor u.p)
        (us i) (shortOf (u.leaf i)) (u.j,u.t) (u.target,u.base,u.image out n i) =
      ok ((u.stack (i+1)).state,u.target,u.base,u.image out n (i+1)) := by
  rw [fix_counter,push_borrow_correct u.p u.addr _ (sign_ctr u) _ _ _ _ _
    (by decide) (by decide) (by rw [usval _ (by omega)];exact hi),fors_keep]
  simp only [FSign.stack,FSign.image,built,extendStack,FSign.writes,List.foldl_append]

theorem fors_commute (u : FSign) (out : FrameBuf) (es : List Emission) :
    u.writes (putField out u.start u.opening) es =
      putField (u.writes out es) u.start u.opening := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih =>
    change u.writes (u.note (putField out u.start u.opening) e) es =
      putField (u.writes (u.note out e) es) u.start u.opening
    unfold FSign.note
    split
    · rename_i hit
      have := sign_span u
      rw [field_swap _ _ _ _ _ (by omega) (by omega) (by omega),ih]
    exact ih out

theorem fors_take (u : FSign) (out : FrameBuf) (n i : Nat) (hit : i = u.idx.val) :
    putField (u.image out i n) u.start (shortOf (u.raw i)) = u.image out (i+1) n := by
  subst i
  simp only [FSign.image,FSign.prior,Nat.lt_irrefl,Nat.lt_succ_self,↓reduceIte,
    fors_commute]
  rfl

theorem fors_skip (u : FSign) (out : FrameBuf) (n i : Nat) (miss : i ≠ u.idx.val) :
    u.image out i n = u.image out (i+1) n := by
  simp only [FSign.image,FSign.prior,show (u.idx.val < i) = (u.idx.val < i+1) by
    apply propext;omega]

end Blincs.Direct
#print axioms Blincs.Direct.sign_ctr
#print axioms Blincs.Direct.fors_keep
#print axioms Blincs.Direct.fors_push
#print axioms Blincs.Direct.fors_commute
#print axioms Blincs.Direct.fors_take
#print axioms Blincs.Direct.fors_skip
