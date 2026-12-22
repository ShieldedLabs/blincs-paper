import HaxFSignBatch
import HaxFSignPush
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

noncomputable abbrev RawLoop := fors_sign_compact_loop0_loop0_loop0
noncomputable abbrev LeafLoop := fors_sign_compact_loop0_loop0_loop1

noncomputable def rawAt (u : FSign) (out : FrameBuf) (q k : Nat) (it : SharedIt ShortBlock) :=
  RawLoop it (u.image out (q*4+k) (q*4)) u.target u.base (us (q*4))

noncomputable def leafAt (u : FSign) (out : FrameBuf) (q k : Nat) (it : SharedIt ShortBlock) :=
  LeafLoop it u.j (u.image out (q*4+4) (q*4+k)) (engineFor u.p) u.t u.target u.base
    (u.stack (q*4+k)).state (us (q*4))

theorem quad_add (q : Nat) (hq : q < 512) (k : Fin 4) (i : Usize) (cnt : i.val = k.val) :
    us (q*4) + i = ok (us (q*4+k.val)) := by
  rw [plus _ _ (by rw [usval _ (by omega)];omega),usval _ (by omega),cnt]

theorem raw_next (u : FSign) (out : FrameBuf) (q : Nat) (hq : q < 512)
    (k : Fin 4) (it j : SharedIt ShortBlock) (cnt : it.count.val = k.val)
    (nt : sharedNext ShortBlock it = ok (some (it.count,u.raw4 q k),j)) :
    rawAt u out q k.val it = rawAt u out q (k.val+1) j := by
  unfold sharedNext at nt
  rw [rawAt,RawLoop,fors_sign_compact_loop0_loop0_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0_loop0.body]
  erw [nt,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [quad_add q hq k it.count cnt,bind_ok]
  have eq : us (q*4+k.val) = u.target ↔ q*4+k.val = u.idx.val := by
    have e := usval (q*4+k.val) (by omega)
    have t := sign_target u
    exact ⟨fun h => e.symm.trans ((congrArg UScalar.val h).trans t),
      fun h => UScalar.eq_of_val_eq (e.trans (h.trans t.symm))⟩
  by_cases hit : q*4+k.val = u.idx.val
  · have fit : u.start < 416 := by have := sign_span u;omega
    obtain ⟨s,back,e,cp,v⟩ := copy_field (u.image out (q*4+k.val) (q*4)) u.start (u.raw4 q k) fit
    unfold viewMut at e
    rw [ite_eq_left (eq.mpr hit),export_n]
    erw [bind_ok,field_end u.start fit,bind_ok,e,bind_ok]
    simp only [Aeneas.Std.uncurry,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
      bind_ok,cp,v]
    erw [fors_take u out (q*4) _ hit]
    rfl'
  rw [ite_eq_right (mt eq.mp hit),fors_skip u out (q*4) _ hit]
  erw [bind_ok]
  rfl'

theorem leaf_next (u : FSign) (out : FrameBuf) (q : Nat) (hq : q < 512)
    (k : Fin 4) (it j : SharedIt ShortBlock) (cnt : it.count.val = k.val)
    (nt : sharedNext ShortBlock it = ok (some (it.count,u.leaf4 q k),j)) :
    leafAt u out q k.val it = leafAt u out q (k.val+1) j := by
  have push := fors_push u out (q*4+4) (q*4+k.val) (by omega)
  unfold forsAddr forsWrite at push
  unfold sharedNext at nt
  rw [leafAt,LeafLoop,fors_sign_compact_loop0_loop0_loop1,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0_loop1.body]
  erw [nt,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [quad_add q hq k it.count cnt,bind_ok,push,bind_ok,bind_ok]
  rfl'

end Blincs.Direct
#print axioms Blincs.Direct.quad_add
#print axioms Blincs.Direct.raw_next
#print axioms Blincs.Direct.leaf_next
