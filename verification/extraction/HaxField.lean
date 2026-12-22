import HaxSubPaper
import RustCoreFors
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

/-- The serialized signature destination. A block number counts
    16-byte fields starting at the beginning of the signature. -/
abbrev FrameBuf := Buf 6656#usize

def putBytes (out : FrameBuf) (off : Nat) (bs : List U8) : FrameBuf :=
  Array.from (out.val.setSlice! off bs) (by rw [List.length_setSlice!,out.property])
def putField (out : FrameBuf) (i : Nat) (x : ShortBlock) := putBytes out (i*16) x.val
def field (out : FrameBuf) (i : Nat) (j : Fin 16) := out.val[i*16+j.val]?
def octets (x : ShortBlock) (j : Fin 16) := x.val[j.val]?

theorem put_bytes (out : FrameBuf) (off : Nat) (bs : List U8) :
    (putBytes out off bs).val = out.val.setSlice! off bs := Array.from_val ..

theorem field_ext (a b : FrameBuf) (eq : ∀ i, i < 416 → field a i = field b i) : a = b := by
  apply Std.Array.ext
  apply List.ext_getElem?
  intro k
  by_cases hk : k < 6656
  · have e := congrFun (eq (k/16) (by omega)) ⟨k%16,by omega⟩
    simp only [field,show k/16*16+k%16 = k by omega] at e
    exact e
  rw [List.getElem?_eq_none (by rw [a.property];exact Nat.le_of_not_lt hk),
    List.getElem?_eq_none (by rw [b.property];exact Nat.le_of_not_lt hk)]

theorem field_write (out : FrameBuf) (i : Nat) (x : ShortBlock) (fit : i < 416) (k : Nat) :
    field (putField out i x) k = if k = i then octets x else field out k := by
  funext j
  have fl : out.val.length = 6656 := out.property
  have l : x.val.length = 16 := x.property
  have t : (out.val.take (i*16)).length = i*16 := by rw [List.length_take];omega
  have b : (out.val.take (i*16) ++ x.val).length = i*16+16 := by rw [List.length_append,t,l]
  have v := j.isLt
  rw [field,putField,put_bytes]
  by_cases e : k = i
  · subst k
    rw [ite_eq_left rfl]
    exact (window_after_write out.val i x (by omega)).1 _ v
  rw [ite_eq_right e,field,List.setSlice!,min_eq_left (by omega : x.val.length ≤ out.val.length-i*16),
    List.take_length,l]
  rcases Nat.lt_or_gt_of_ne e with lt|gt
  · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt (by omega)]
  rw [List.getElem?_append_right (by omega),b,List.getElem?_drop,Nat.add_sub_of_le (by omega)]

theorem field_swap (out : FrameBuf) (i k : Nat) (x y : ShortBlock)
    (fi : i < 416) (fk : k < 416) (ne : i ≠ k) :
    putField (putField out i x) k y = putField (putField out k y) i x := by
  apply field_ext
  intro a _
  rw [field_write _ k y fk,field_write _ i x fi,field_write _ i x fi,field_write _ k y fk]
  split <;> split <;> first | rfl | omega

theorem copy_field (out : FrameBuf) (i : Nat) (x : ShortBlock) (fit : i < 416) :
    ∃ s back, viewMut out (us (i*16)) (us (i*16+16)) = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s x.to_slice = ok x.to_slice ∧
      back x.to_slice = putField out i x := by
  have lo := usval (i*16) (by omega)
  have hi := usval (i*16+16) (by omega)
  obtain ⟨s,back,e,l,b⟩ := view_mut out (us (i*16)) (us (i*16+16)) (by omega)
    (by change _ ≤ 6656;omega)
  refine ⟨s,back,e,copy_ok _ _ ?_,?_⟩
  · rw [slice_val,x.property];change _ = 16;omega
  apply Std.Array.ext
  rw [b,lo,slice_val,putField,put_bytes]

end Blincs.Direct
#print axioms Blincs.Direct.put_bytes
#print axioms Blincs.Direct.field_ext
#print axioms Blincs.Direct.field_write
#print axioms Blincs.Direct.field_swap
#print axioms Blincs.Direct.copy_field
