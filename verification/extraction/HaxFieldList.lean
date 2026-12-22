import HaxFSignRecord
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

theorem put_exact (out : FrameBuf) (off : Nat) (bs : List U8) (fit : off+bs.length ≤ 6656) :
    (putBytes out off bs).val = out.val.take off ++ bs ++ out.val.drop (off+bs.length) := by
  have l : out.val.length = 6656 := out.property
  rw [put_bytes,List.setSlice!,min_eq_left (by omega : bs.length ≤ out.val.length-off),
    List.take_length]

theorem put_fields (a b : FrameBuf) (off : Nat) (xs : List ShortBlock)
    (fit : off+xs.length ≤ 416)
    (inside : ∀ k x, xs[k]? = some x → field b (off+k) = octets x)
    (outside : ∀ k, k < off ∨ off+xs.length ≤ k → field b k = field a k) :
    b = putBytes a (off*16) (wire16 xs) := by
  have al : a.val.length = 6656 := a.property
  have len := wire16_len xs
  have t : (a.val.take (off*16)).length = off*16 := by rw [List.length_take];omega
  have w : (a.val.take (off*16) ++ wire16 xs).length = off*16+xs.length*16 := by
    rw [List.length_append,t,len]
  apply field_ext
  intro k _
  funext j
  have hj := j.isLt
  conv => rhs; rw [field,put_exact _ _ _ (by omega)]
  by_cases before : k < off
  · rw [outside k (.inl before),field,List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),List.getElem?_take_of_lt (by omega)]
  by_cases after : off+xs.length ≤ k
  · rw [outside k (.inr after),field,List.getElem?_append_right (by omega),
      w,List.getElem?_drop,len,Nat.add_sub_of_le (by omega)]
  have atK := List.getElem?_eq_getElem (show k-off < xs.length by omega) (l:=xs)
  have h := inside _ _ atK
  rw [Nat.add_sub_of_le (by omega : off ≤ k)] at h
  rw [h,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),
    t,show k*16+j.val-off*16 = (k-off)*16+j.val by omega,window_in_wire _ _ _ atK _ hj]
  rfl

theorem record_bytes (u : FSign) (out : FrameBuf) :
    u.record out = putBytes out (u.start*16) (wire16 u.parts) := by
  have := sign_span u
  apply put_fields _ _ _ _ (by rw [parts_length];omega) (record_part u out)
  intro k sep
  rw [parts_length] at sep
  exact record_outside u out k sep

theorem piece_bytes (u : FSign) : wire16 u.parts = u.piece.chunks.flatten := by
  rw [FSign.parts,wire16,List.flatMap_cons,List.flatMap_def]
  rfl

theorem piece_root (u : FSign) : u.piece.root u.p u.j.val u.i.val = u.root := by
  rw [ForsPiece.root,Stream.path_ok]
  have h : u.piece.auth.map nodeOf = u.path := by
    change (u.path.map shortOf).map nodeOf = _
    simp only [List.map_map,Function.comp_def,short_value]
    exact List.map_id _
  have e : u.piece.leaf u.p u.j.val u.i.val = u.leaf u.idx.val := by
    simp only [ForsPiece.leaf,FSign.piece,FSign.opening,short_value,FSign.leaf]
  rw [h,e]
  exact merkleEval_merkleAuth u.hash u.leaf 11 u.idx.val u.bound

end Blincs.Direct
#print axioms Blincs.Direct.put_exact
#print axioms Blincs.Direct.put_fields
#print axioms Blincs.Direct.record_bytes
#print axioms Blincs.Direct.piece_bytes
#print axioms Blincs.Direct.piece_root
