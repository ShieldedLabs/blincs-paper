import HaxFSignJob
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

def FSign.note (u : FSign) (out : FrameBuf) (e : Emission) :=
  if e.1.val < 11 ∧ e.2.1.val = siblingOf u.idx.val e.1.val then
    putField out (u.start+(1+e.1.val)) e.2.2
  else out
def FSign.writes (u : FSign) (out : FrameBuf) (es : List Emission) := es.foldl u.note out

abbrev FState := Usize × Usize × FrameBuf
noncomputable def forsWrite : WriteNode FState :=
  fors_sign_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared7ArrayU816Tuple

theorem field_end (i : Nat) (fit : i < 416) :
    us (i*16) + 16#usize = ok (us (i*16+16)) := by
  have l := usval (i*16) (by omega)
  rw [plus _ _ (by simp [l];omega),l]
  rfl

theorem record_offset (u : FSign) (h : Usize) (hh : h.val < 11) :
    ∃ a b, 1#usize + h = ok a ∧ a * 16#usize = ok b ∧
      u.base + b = ok (us ((u.start+(1+h.val))*16)) := by
  have one : (1#usize).val = 1 := rfl
  have n : (16#usize).val = 16 := rfl
  have := sign_span u
  refine ⟨us (1+h.val),us ((1+h.val)*16),?_,?_,?_⟩
  · exact plus _ _ (by omega)
  · rw [times _ _ (by rw [usval _ (by omega),n];omega),usval _ (by omega),n]
  rw [plus _ _ (by rw [sign_base,usval _ (by omega)];omega),sign_base,usval _ (by omega),Nat.add_mul u.start]

theorem fors_note (u : FSign) (out : FrameBuf) (e : Emission) :
    forsWrite.call_mut (u.target,u.base,out) e = ok ((),u.target,u.base,u.note out e) := by
  rcases e with ⟨h,i,x⟩
  simp only [forsWrite,fors_sign_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared7ArrayU816Tuple,
    fors_sign_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared7ArrayU816Tuple.call_mut,
    Aeneas.Std.uncurry,FSign.note,fors_height,bind_ok]
  by_cases hh : h < 11#usize
  · have hv : h.val < 11 := hh
    have eq : i = (us (u.target.val >>> h.val) ^^^ 1#usize) ↔
        i.val = siblingOf u.idx.val h.val := by
      have z := toggle_index (us (u.target.val >>> h.val))
      rw [shift_value,sign_target] at z
      rw [sign_target,siblingOf,← z]
      exact ⟨fun k => congrArg UScalar.val k,UScalar.eq_of_val_eq⟩
    simp only [hh,hv,↓reduceIte,shift_index u.target h (by omega),bind_ok,lift,eq,true_and]
    by_cases hit : i.val = siblingOf u.idx.val h.val
    · have := sign_span u
      let pos := u.start+(1+h.val)
      have fit : pos < 416 := by unfold pos;omega
      obtain ⟨a,b,ha,hb,hc⟩ := record_offset u h hv
      obtain ⟨s,back,w,cp,res⟩ := copy_field out pos x fit
      unfold viewMut at w
      simp only [hit,↓reduceIte,ha,bind_ok,export_n,hb,hc]
      erw [field_end pos fit,bind_ok,w,bind_ok]
      simp only [Aeneas.Std.uncurry,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
        bind_ok,cp,res]
      rfl
    simp only [hit,↓reduceIte,bind_ok]
    rfl
  have hv : ¬ h.val < 11 := hh
  simp only [hh,hv,↓reduceIte,false_and,bind_ok]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.field_end
#print axioms Blincs.Direct.record_offset
#print axioms Blincs.Direct.fors_note
