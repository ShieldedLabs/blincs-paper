import HaxSubPush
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

def SubJob.output (u : SubJob H) (i : Nat) (buf : Slice U8) :=
  if u.target.val < i then u.signed else buf

noncomputable def subAt (u : SubJob H) (i : Nat) (buf : Slice U8) (s : Sibs H) :=
  stream_subtree_compact_loop (rg i (2^H.val)) u.sk (engineFor u.p) u.l u.t u.base
    u.target u.d (u.output i buf) (u.stack i).state (u.siblings i s)

theorem sub_stop (u : SubJob H) (buf : Slice U8) (s : Sibs H) :
    subAt u (2^H.val) buf s =
      ok (u.signed,(u.stack (2^H.val)).state,u.siblings (2^H.val) s) := by
  rw [subAt,stream_subtree_compact_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [stream_subtree_compact_loop.body]
  have e := range_stop (2^H.val)
  unfold nextRange at e
  erw [e,bind_ok]
  simp only [Aeneas.Std.uncurry,bind_ok,SubJob.output,ite_eq_left u.idx]

theorem sub_next (u : SubJob H) (buf : Slice U8) (len : buf.val.length = 1024)
    (s : Sibs H) (i : Nat) (hi : i < 2^H.val) :
    subAt u i buf s = subAt u (i+1) buf s := by
  have := u.room
  have ui := usval i (by omega)
  have push := sub_push u i hi s
  unfold subAddr subWriter at push
  rw [subAt,stream_subtree_compact_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [stream_subtree_compact_loop.body]
  have e := range_more i (2^H.val) hi (by omega)
  unfold nextRange at e
  erw [e,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  have uv := usval (u.base.val+i) (by omega)
  erw [plus u.base (us i) (by omega),ui,bind_ok,n16 (us (u.base.val+i)) (by omega),
    uv,bind_ok,core.result.Result.expect,bind_ok]
  by_cases hit : us i = u.target
  · have eq : i = u.target.val := ui.symm.trans (congrArg UScalar.val hit)
    subst i
    have initial : u.output u.target.val buf = buf := ite_eq_right (by omega)
    erw [ite_eq_left hit,initial,sub_capture u buf len,bind_ok,bind_ok]
    dsimp only [Aeneas.Std.uncurry]
    erw [push,bind_ok,bind_ok]
    have last : u.output (u.target.val+1) buf = u.signed := ite_eq_left (by omega)
    rw [subAt,last]
    rfl'
  have ne : i ≠ u.target.val := fun h => hit (UScalar.eq_of_val_eq (ui.trans h))
  have hold : u.output (i+1) buf = u.output i buf := by
    simp only [SubJob.output,show (u.target.val < i+1) = (u.target.val < i) by apply propext;omega]
  erw [ite_eq_right hit,sub_public u i hi,bind_ok,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [push,bind_ok,bind_ok]
  rw [subAt,hold]
  rfl'

theorem sub_loop (u : SubJob H) (buf : Slice U8) (len : buf.val.length = 1024)
    (s : Sibs H) :
    subAt u 0 buf s = ok (u.signed,(u.stack (2^H.val)).state,u.siblings (2^H.val) s) := by
  have at_i (i : Nat) (hi : i ≤ 2^H.val) : subAt u 0 buf s = subAt u i buf s := by
    induction i with
    | zero => rfl
    | succ i ih => exact (ih (by omega)).trans (sub_next u buf len s i hi)
  exact (at_i _ le_rfl).trans (sub_stop ..)

end Blincs.Direct
#print axioms Blincs.Direct.sub_stop
#print axioms Blincs.Direct.sub_next
#print axioms Blincs.Direct.sub_loop
