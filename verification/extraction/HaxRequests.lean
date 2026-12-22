import HaxHtWire
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {S E : Type}
abbrev InputReader (S E : Type) := Read16 S E

/-- On a complete read the slice is filled and the reader advances.
    This specification allows a stateful reader and an arbitrary suffix. -/
def Supplies (f : InputReader S E) (s : S) (bytes : List U8) (t : S) :=
  ∀ buf : Slice U8, buf.val.length = bytes.length → ∃ w : Slice U8,
    f.call_mut s buf = ok (core.result.Result.Ok (),t,w) ∧ w.val = bytes

/-- On error the reader may have made partial progress. The caller
    propagates that exact error and reader state. -/
def ReadFault (f : InputReader S E) (s : S) (n : Nat) (e : E) (t : S) :=
  ∀ buf : Slice U8, buf.val.length = n → ∃ w : Slice U8,
    f.call_mut s buf = ok (core.result.Result.Err e,t,w)

inductive Requests (f : InputReader S E) : S → List (List U8) → Except (E × S) S → Prop where
  | stop (s : S) : Requests f s [] (.ok s)
  | more {s t : S} {x : List U8} {xs : List (List U8)} {res : Except (E × S) S}
      (h : Supplies f s x t) (rest : Requests f t xs res) : Requests f s (x::xs) res
  | fault {s t : S} {x : List U8} {xs : List (List U8)} {e : E}
      (h : ReadFault f s x.length e t) : Requests f s (x::xs) (.error (e,t))

/-- A reference reader that leaves a short final request unconsumed. -/
noncomputable def streamReader : InputReader (List U8) Unit :=
  ⟨fun src buf =>
    if h : buf.val.length ≤ src.length then
      let w := Slice.from (src.take buf.val.length) (by rw [List.length_take,min_eq_left h];exact buf.property)
      ok (core.result.Result.Ok (),src.drop buf.val.length,w)
    else ok (core.result.Result.Err (),src,buf)⟩

theorem supply_bytes (xs tail : List U8) :
    Supplies streamReader (xs++tail) xs tail := by
  intro buf l
  have h : buf.val.length ≤ (xs++tail).length := by rw [l,List.length_append];omega
  simp only [streamReader,dite_eq_left h]
  have drop : (xs++tail).drop buf.val.length = tail := by rw [l,List.drop_left]
  rw [drop]
  refine ⟨_,rfl,?_⟩
  erw [Slice.from_val,l,List.take_left]

theorem request_bytes (xs : List (List U8)) (tail : List U8) :
    Requests streamReader (xs.flatten++tail) xs (.ok tail) := by
  induction xs with
  | nil => exact .stop tail
  | cons x xs ih =>
    rw [List.flatten_cons,List.append_assoc]
    exact .more (supply_bytes _ _) ih

theorem stream_short (xs : List U8) (n : Nat) (h : xs.length < n) :
    ReadFault streamReader xs n () xs := by
  intro buf l
  exact ⟨buf,by simp only [streamReader,dite_eq_right (by omega : ¬buf.val.length ≤ xs.length)]⟩

theorem request_append {f : InputReader S E} {s t : S} {xs ys : List (List U8)}
    {res : Except (E × S) S} (h : Requests f s xs (.ok t)) (k : Requests f t ys res) :
    Requests f s (xs++ys) res := by
  induction xs generalizing s with
  | nil => cases h;exact k
  | cons x xs ih =>
    cases h with
    | more first rest => exact .more first (ih rest)

theorem request_split {f : InputReader S E} {s : S} {xs ys : List (List U8)}
    {res : Except (E × S) S} (h : Requests f s (xs++ys) res) :
    (∃ t, Requests f s xs (.ok t) ∧ Requests f t ys res) ∨
    (∃ e t, Requests f s xs (.error (e,t)) ∧ res = .error (e,t)) := by
  induction xs generalizing s with
  | nil => exact Or.inl ⟨s,.stop s,h⟩
  | cons x xs ih =>
    cases h with
    | fault bad => exact Or.inr ⟨_,_,.fault bad,rfl⟩
    | more first rest =>
      rcases ih rest with ⟨t,a,b⟩|⟨e,t,a,b⟩
      · exact Or.inl ⟨t,.more first a,b⟩
      · exact Or.inr ⟨e,t,.more first a,b⟩

end Blincs.Direct
#print axioms Blincs.Direct.supply_bytes
#print axioms Blincs.Direct.request_bytes
#print axioms Blincs.Direct.stream_short
#print axioms Blincs.Direct.request_append
#print axioms Blincs.Direct.request_split
