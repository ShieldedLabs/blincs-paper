import HaxPaste
import RustPair
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable def place {R : Type} (a : Input) (x : ShortBlock) (lo hi : Usize) (k : Input → RustM R) : RustM R := do
  let (s,back) ← viewMut a lo hi
  let r ← core.array.Array.as_slice x
  let z ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s r
  k (back z)

theorem place_rule {R : Type} (a : Input) (x : ShortBlock) (lo hi : Usize)
    (k : Input → RustM R) (h : hi.val = lo.val+16) (le : hi.val ≤ 32) :
    ∃ z, place a x lo hi k = k z ∧
      z.val = a.val.take lo.val ++ x.val ++ a.val.drop hi.val := by
  obtain ⟨s,b,e,l,t⟩ := view_mut a lo hi (by omega) le
  have f : s.val.length = x.to_slice.val.length := by
    rw [l,slice_val,x.property,h];simp
  refine ⟨b x.to_slice,?_,?_⟩
  · simp only [place,e,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
      bind_ok,Aeneas.Std.uncurry,copy_ok s x.to_slice f]
  · rw [t,slice_val,List.setSlice!,min_eq_left
      (show x.val.length ≤ a.val.length-lo.val by rw [x.property,a.property];simp;omega),
      List.take_length,x.property,h]
    simp

theorem order_exact (dst : Input) (cur sib : ShortBlock) (right : Bool) :
    order_pair dst cur sib right = if right then
      place dst cur 16#usize 32#usize fun d => place d sib 0#usize 16#usize ok
    else place dst cur 0#usize 16#usize fun d => place d sib 16#usize 32#usize ok := by
  have e0 : core.Usize.Insts.CoreConvertFromBool.from false = ok 0#usize := by rfl'
  have e1 : core.Usize.Insts.CoreConvertFromBool.from true = ok 1#usize := by rfl'
  have m0 : 0#usize * 16#usize = ok 0#usize := times 0#usize 16#usize (by simp)
  have m1 : 1#usize * 16#usize = ok 16#usize := by
    rw [times 1#usize 16#usize (by simp)]; congr 1; apply UScalar.eq_of_val_eq; rw [usval _ (by simp)]; simp
  have s0 : 16#usize - 0#usize = ok 16#usize := by
    rw [checked_sub _ _ (by simp)];congr 1; apply UScalar.eq_of_val_eq; rw [num_val _ _ (small (by simp))]; simp
  have s1 : 16#usize - 16#usize = ok 0#usize := by rfl'
  have a0 : 0#usize + 16#usize = ok 16#usize := by
    rw [plus 0#usize 16#usize (by simp)]; congr 1; apply UScalar.eq_of_val_eq; rw [usval _ (by simp)]; simp
  have a1 : 16#usize + 16#usize = ok 32#usize := by
    rw [plus 16#usize 16#usize (by simp)]; congr 1; apply UScalar.eq_of_val_eq; rw [usval _ (by simp)]; simp
  cases right <;> simp only [order_pair,N.eq_def,e0,e1,m0,m1,s0,s1,a0,a1,bind_ok,
    Bool.false_eq_true,ite_false,ite_true] <;> rfl'

theorem order_pair_correct (dst : Input) (cur sib : ShortBlock) (right : Bool) :
    ∃ out, order_pair dst cur sib right = ok out ∧
      out.val = if right then sib.val ++ cur.val else cur.val ++ sib.val := by
  have c : cur.val.length = 16 := cur.property
  have d : dst.val.length = 32 := dst.property
  rw [order_exact]
  cases right
  · obtain ⟨z,e,p⟩ := place_rule dst cur 0#usize 16#usize (fun d => place d sib 16#usize 32#usize ok) (by simp) (by simp)
    obtain ⟨w,t,q⟩ := place_rule z sib 16#usize 32#usize ok (by simp) (by simp)
    refine ⟨w,by simp only [Bool.false_eq_true,ite_false,e,t],?_⟩
    have l : z.val.length = 32 := z.property
    simp only [q,Bool.false_eq_true,ite_false,show (32#usize).val = 32 by rfl,
      show (16#usize).val = 16 by rfl,List.drop_of_length_le (Nat.le_of_eq l),List.append_nil]
    simp only [p,show (0#usize).val = 0 by rfl,List.take_zero,List.nil_append]
    have tt := List.take_left (l₁ := cur.val) (l₂ := dst.val.drop (16#usize).val)
    rw [c] at tt
    rw [tt]
  · obtain ⟨z,e,p⟩ := place_rule dst cur 16#usize 32#usize (fun d => place d sib 0#usize 16#usize ok) (by simp) (by simp)
    obtain ⟨w,t,q⟩ := place_rule z sib 0#usize 16#usize ok (by simp) (by simp)
    refine ⟨w,by simp only [ite_true,e,t],?_⟩
    have l : (dst.val.take 16).length = 16 := by simp [d]
    simp only [q,p,ite_true,show (32#usize).val = 32 by rfl,show (16#usize).val = 16 by rfl,
      show (0#usize).val = 0 by rfl,List.take_zero,List.nil_append,
      List.drop_of_length_le (Nat.le_of_eq d),List.append_nil]
    have tt := List.drop_left (l₁ := dst.val.take 16) (l₂ := cur.val)
    rw [l] at tt
    rw [tt]

end Blincs.Direct
#print axioms Blincs.Direct.place_rule
#print axioms Blincs.Direct.order_exact
#print axioms Blincs.Direct.order_pair_correct
