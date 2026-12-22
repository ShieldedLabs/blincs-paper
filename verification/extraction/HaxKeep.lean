import HaxActive
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

abbrev Dig := Buf 64#usize
def SafeList (xs : List U8) := ∀ x ∈ xs, x.val < 64

theorem channel_safe : SafeList (channels 0 64) := by
  intro x h
  have hx : x.val ∈ (channels 0 64).map UScalar.val := List.mem_map.mpr ⟨x,h,rfl⟩
  rw [channels_val] at hx
  exact List.mem_range.mp hx

theorem no_safe (pm : Nat) (xs : List U8) (h : SafeList xs) : SafeList (no pm xs) :=
  fun x hx => h x ((selected_sublist pm false 0 xs).subset hx)

def Remaining (a : Dig) (i : Nat) (xs : List U8) : Prop :=
  (a.val.drop i).take xs.length = xs

theorem saved (a : Dig) (xs : List U8) (h : Stored a xs) : Remaining a 0 xs := by
  rw [Remaining,List.drop_zero]
  exact h

theorem remaining_read (a : Dig) (i : Nat) (x : U8) (xs : List U8)
    (h : Remaining a i (x::xs)) (hi : i < 64) :
    Array.index_usize a (us i) = ok x ∧ Remaining a (i+1) xs := by
  unfold Remaining at *
  rw [List.length_cons] at h
  constructor
  · have r := congrArg (fun l : List U8 => l[0]?) h
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop,Nat.add_zero] at r
    exact fetch_at _ _ _ (by rw [usval i (by omega)];exact r)
  · rw [← List.drop_drop]
    cases e : a.val.drop i with
    | nil => rw [e] at h; simp at h
    | cons z zs =>
      rw [e,List.take_succ_cons,List.cons.injEq] at h
      exact h.2

theorem remaining_write (a : Dig) (i : Nat) (x : U8) (keep : Bool) (pre xs : List U8)
    (h : Remaining a (i+1) xs) (savedPre : Stored a pre) (le : pre.length ≤ i) (hi : i < 64) :
    ∃ b, Array.update a (us pre.length) x = ok b ∧
      Stored b (pushIf pre x keep) ∧ Remaining b (i+1) xs := by
  have lt : pre.length < (64#usize).val := by simp;omega
  have v := usval pre.length (by omega)
  obtain ⟨b,e,r⟩ := update_at a (us pre.length) x (by omega)
  rw [v] at r
  have st := append_stored a b pre x savedPre lt r
  refine ⟨b,e,by cases keep <;> [exact st.1;exact st.2],?_⟩
  rw [Remaining,r,List.drop_set_of_lt (by omega)]
  exact h

def setOne (v x : U8) (bit : Bool) (ds : List U8) :=
  if bit then ds.set x.val v else ds

def paint (v : U8) : List U8 → List U8 → List U8
  | [],ds => ds
  | x::xs,ds => paint v xs (ds.set x.val v)

theorem paint_step (v : U8) (m i : Nat) (x : U8) (xs ds : List U8) :
    paint v (select m true (i+1) xs) (setOne v x (m.testBit i) ds) =
    paint v (select m true i (x::xs)) ds := by
  cases h : m.testBit i <;> simp [setOne,select,h,paint]

theorem digit_write (d : Dig) (v x : U8) (bit : Bool) (h : x.val < 64) :
    ∃ w d', (if bit then ok v else Array.index_usize d (us x.val)) = ok w ∧
      Array.update d (us x.val) w = ok d' ∧ d'.val = setOne v x bit d.val := by
  have hv := usval x.val (by omega)
  have lt : (us x.val).val < (64#usize).val := by rw [hv];simpa
  have l : x.val < d.val.length := by rw [d.property];simpa
  cases bit with
  | false =>
    obtain ⟨d',e,r⟩ := update_at d (us x.val) d.val[x.val] lt
    refine ⟨_,d',?_,e,?_⟩
    · have f := fetch_at d (us x.val) d.val[x.val] (by rw [hv,List.getElem?_eq_getElem l])
      exact f
    · rw [r,hv,List.set_getElem_self];rfl
  | true =>
    obtain ⟨d',e,r⟩ := update_at d (us x.val) v lt
    exact ⟨v,d',rfl,e,by rw [r,hv];rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.channel_safe
#print axioms Blincs.Direct.no_safe
#print axioms Blincs.Direct.saved
#print axioms Blincs.Direct.remaining_read
#print axioms Blincs.Direct.remaining_write
#print axioms Blincs.Direct.paint_step
#print axioms Blincs.Direct.digit_write
