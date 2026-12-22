import HaxFSignFour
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

noncomputable def quadAt (u : FSign) (out : FrameBuf) (q : Nat) (w y : Intermediate) :=
  fors_sign_compact_loop0_loop0 (rg q 512) u.sk u.j (u.image out (q*4) (q*4))
    (engineFor u.p) u.t u.target u.base (u.stack (q*4)).state w y

theorem quad_stop (u : FSign) (out : FrameBuf) (w y : Intermediate) :
    quadAt u out 512 w y =
      ok (u.image out 2048 2048,(u.stack 2048).state) := by
  rw [quadAt,fors_sign_compact_loop0_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0.body]
  have e := range_stop 512
  unfold nextRange at e
  erw [e,bind_ok,bind_ok]

theorem quad_next (u : FSign) (out : FrameBuf) (q : Nat) (hq : q < 512) (w y : Intermediate) :
    ∃ w' y', quadAt u out q w y = quadAt u out (q+1) w' y' := by
  obtain ⟨v,z,prf,ev,hash,ez⟩ := sign_batch u q hq w y
  have raw := raw_four u out q hq _ ev
  have leaf := leaf_four u out q hq _ ez
  unfold RawLoop sharedIt at raw
  unfold LeafLoop sharedIt at leaf
  refine ⟨w.from_slice v,y.from_slice z,?_⟩
  have nt := range_more q 512 hq (by decide)
  unfold nextRange at nt
  have hi := usval q (by omega)
  have h2 := usval (q*2) (by omega)
  have h4 := usval (q*4) (by omega)
  rw [quadAt,fors_sign_compact_loop0_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0.body]
  erw [nt,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  have e4 : us q * 4#usize = ok (us (q*4)) := by
    rw [times _ _ (by rw [hi];change q*4 < 2^32;omega),hi];rfl
  have e2 : us q * 2#usize = ok (us (q*2)) := by
    rw [times _ _ (by rw [hi];change q*2 < 2^32;omega),hi];rfl
  erw [e4,bind_ok,e2,bind_ok,n16 (us (q*2)) (by omega),h2,bind_ok,core.result.Result.expect,bind_ok]
  simp only [core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new,
    bind_ok,Aeneas.Std.uncurry,prf,n16 (us (q*4)) (by omega),h4,core.result.Result.expect,
    blincs_verify.__internal.t_fors_leaf,(sign_leaf_ctr u q hq).1,hash]
  erw [bind_ok,bind_ok,raw,bind_ok,bind_ok,bind_ok,leaf,bind_ok,bind_ok]
  rw [quadAt,show (q+1)*4 = q*4+4 by omega]
  rfl'

theorem sign_quads (u : FSign) (out : FrameBuf) (w y : Intermediate) :
    quadAt u out 0 w y = ok (u.image out 2048 2048,(u.stack 2048).state) := by
  have go (q : Nat) (hq : q ≤ 512) : ∃ w' y', quadAt u out 0 w y = quadAt u out q w' y' := by
    induction q with
    | zero => exact ⟨w,y,rfl⟩
    | succ q ih =>
      obtain ⟨w1,y1,prev⟩ := ih (by omega)
      obtain ⟨w2,y2,next⟩ := quad_next u out q hq w1 y1
      exact ⟨w2,y2,prev.trans next⟩
  obtain ⟨_,_,e⟩ := go 512 le_rfl
  exact e.trans (quad_stop ..)

end Blincs.Direct
#print axioms Blincs.Direct.quad_stop
#print axioms Blincs.Direct.quad_next
#print axioms Blincs.Direct.sign_quads
