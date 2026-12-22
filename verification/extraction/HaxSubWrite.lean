import HaxSubCall
import HaxChunkInit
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

abbrev Sibs (H : Usize) := Std.Array ShortBlock H
noncomputable def subWriter (H : Usize) : WriteNode (Usize × Sibs H) :=
  stream_subtree_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared6ArrayU816Tuple H

def siblingOf (t h : Nat) := (t >>> h) ^^^ 1

def noteSibling (t : Usize) (s : Sibs H) (e : Emission) : Sibs H :=
  if e.1.val < H.val ∧ e.2.1.val = siblingOf t.val e.1.val then
    Std.Array.from (s.val.set e.1.val e.2.2) (by rw [List.length_set,s.property])
  else s

theorem note_sibling (t : Usize) (s : Sibs H) (e : Emission) (limit : H.val ≤ 16) :
    (subWriter H).call_mut (t,s) e = ok ((),t,noteSibling t s e) := by
  rcases e with ⟨h,i,x⟩
  simp only [subWriter,stream_subtree_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared6ArrayU816Tuple,
    stream_subtree_compact.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared6ArrayU816Tuple.call_mut,
    Aeneas.Std.uncurry,noteSibling]
  by_cases hh : h < H
  · have hv : h.val < H.val := hh
    have eq : i = (us (t.val >>> h.val) ^^^ 1#usize) ↔ i.val = siblingOf t.val h.val := by
      have z := toggle_index (us (t.val >>> h.val))
      rw [shift_value] at z
      change _ ↔ i.val = (t.val >>> h.val) ^^^ 1
      rw [← z]
      exact ⟨fun k => congrArg UScalar.val k,UScalar.eq_of_val_eq⟩
    simp only [hh,hv,↓reduceIte,shift_index t h (by omega),bind_ok,lift,eq,true_and]
    by_cases hit : i.val = siblingOf t.val h.val
    · obtain ⟨b,eb,v⟩ := write_cell s h x hv
      have e : b = Std.Array.from (s.val.set h.val x) (by rw [List.length_set,s.property]) :=
        Std.Array.ext _ _ (by rw [Array.from_val,v])
      simp only [hit,↓reduceIte,eb,bind_ok,e]
      rfl
    simp only [hit,↓reduceIte,bind_ok]
    rfl
  have hv : ¬ h.val < H.val := hh
  simp only [hh,hv,↓reduceIte,false_and,bind_ok]
  rfl

def recordSiblings (t : Usize) (s : Sibs H) (es : List Emission) :=
  es.foldl (noteSibling t) s

theorem record_trace {A : Type} (t : Usize) (s : Sibs H) (es : List Emission)
    (k : Usize × Sibs H → RustM A) (limit : H.val ≤ 16) :
    writeTrace (subWriter H) es (t,s) k = k (t,recordSiblings t s es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [writeTrace,note_sibling t s e limit]
    erw [bind_ok]
    exact ih _

theorem sibling_slot (t : Usize) (s : Sibs H) (h : Nat) (e : Emission) (hh : h < H.val) :
    (noteSibling t s e).val[h]? =
    if e.1.val = h ∧ e.2.1.val = siblingOf t.val h then some e.2.2 else s.val[h]? := by
  unfold noteSibling
  by_cases eq : e.1.val = h
  · simp only [eq,hh,true_and]
    split
    · rw [Array.from_val,List.getElem?_set_self (by rw [s.property];exact hh)]
    rfl
  simp only [eq,false_and,↓reduceIte]
  split
  · rw [Array.from_val,List.getElem?_set_ne eq]
  rfl

theorem record_slot (t : Usize) (s : Sibs H) (h : Nat) (es : List Emission) (hh : h < H.val) :
    (recordSiblings t s es).val[h]? =
      ((valuesAt h (siblingOf t.val h) es).getLast?.map shortOf <|> s.val[h]?) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (recordSiblings t (noteSibling t s e) es).val[h]? = _
    rw [ih,sibling_slot _ _ _ _ hh,valuesAt]
    split
    · cases valuesAt h (siblingOf t.val h) es with
      | nil => simp [short_inverse]
      | cons y ys => rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (by simp)];rfl
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.record_trace
#print axioms Blincs.Direct.sibling_slot
#print axioms Blincs.Direct.record_slot
#print axioms Blincs.Direct.note_sibling
