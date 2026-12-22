import HaxFSignQuads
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

def FSign.record (u : FSign) (out : FrameBuf) := u.image out 2048 2048
def FSign.parts (u : FSign) := u.opening :: u.path.map shortOf

theorem parts_length (u : FSign) : u.parts.length = 12 := by
  rw [FSign.parts,List.length_cons,List.length_map,FSign.path,merkleAuth,merkleAuthFrom_length]

theorem outside_writes (u : FSign) (out : FrameBuf) (es : List Emission)
    (k : Nat) (sep : k ≤ u.start ∨ u.start+12 ≤ k) :
    field (u.writes out es) k = field out k := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih =>
    change field (u.writes (u.note out e) es) k = _
    rw [ih,FSign.note]
    split
    · rename_i hit
      have := sign_span u
      rw [field_write _ _ _ (by omega),ite_eq_right (by omega)]
    rfl

theorem record_outside (u : FSign) (out : FrameBuf) (k : Nat) (sep : k < u.start ∨ u.start+12 ≤ k) :
    field (u.record out) k = field out k := by
  have := sign_span u
  rw [FSign.record,FSign.image,outside_writes _ _ _ k (by omega),FSign.prior,ite_eq_left u.bound,
    field_write _ _ _ (by omega),ite_eq_right (by omega)]

theorem record_secret (u : FSign) (out : FrameBuf) :
    field (u.record out) u.start = octets u.opening := by
  have := sign_span u
  rw [FSign.record,FSign.image,outside_writes _ _ _ _ (.inl le_rfl),FSign.prior,ite_eq_left u.bound,
    field_write _ _ _ (by omega),ite_eq_left rfl]

theorem note_field (u : FSign) (out : FrameBuf) (h : Nat) (e : Emission) (hh : h < 11) :
    field (u.note out e) (u.start+(1+h)) =
      if e.1.val = h ∧ e.2.1.val = siblingOf u.idx.val h then octets e.2.2
      else field out (u.start+(1+h)) := by
  have := sign_span u
  by_cases eq : e.1.val = h
  · simp only [FSign.note,eq,hh,true_and]
    split
    · rw [field_write _ _ _ (by omega),ite_eq_left rfl]
    rfl
  simp only [FSign.note,eq,false_and,↓reduceIte]
  split
  · rename_i hit
    rw [field_write _ _ _ (by omega),ite_eq_right (by omega)]
  rfl

theorem writes_at (u : FSign) (out : FrameBuf) (h : Nat) (es : List Emission) (hh : h < 11) :
    field (u.writes out es) (u.start+(1+h)) =
      ((valuesAt h (siblingOf u.idx.val h) es).getLast?.map (fun v => octets (shortOf v))).getD
        (field out (u.start+(1+h))) := by
  induction es generalizing out with
  | nil => rfl
  | cons e es ih =>
    change field (u.writes (u.note out e) es) _ = _
    rw [ih,note_field _ _ _ _ hh,valuesAt]
    split
    · cases valuesAt h (siblingOf u.idx.val h) es with
      | nil => simp [short_inverse]
      | cons y ys => rw [List.getLast?_cons_cons,List.getLast?_eq_some_getLast (by simp)];rfl
    rfl

theorem record_part (u : FSign) (out : FrameBuf) (k : Nat) (x : ShortBlock)
    (atK : u.parts[k]? = some x) : field (u.record out) (u.start+k) = octets x := by
  cases k with
  | zero =>
    simp only [FSign.parts,List.getElem?_cons_zero,Option.some.injEq] at atK
    exact atK ▸ record_secret u out
  | succ h =>
    have hh : h < 11 := by
      by_contra bad
      rw [List.getElem?_eq_none (by rw [parts_length];omega)] at atK
      contradiction
    rw [FSign.parts,List.getElem?_cons_succ,List.getElem?_map,FSign.path,auth_slot _ _ _ _ _ hh,
      Option.map_some,Option.some.injEq] at atK
    rw [Nat.add_comm h 1,FSign.record,FSign.image,writes_at _ _ h _ hh,sign_auth u h hh,← atK]
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.parts_length
#print axioms Blincs.Direct.outside_writes
#print axioms Blincs.Direct.record_outside
#print axioms Blincs.Direct.record_secret
#print axioms Blincs.Direct.note_field
#print axioms Blincs.Direct.writes_at
#print axioms Blincs.Direct.record_part
