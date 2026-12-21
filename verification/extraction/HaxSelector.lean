import HaxIndex
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def zeros := Array.repeat 16#usize 0#u16
noncomputable def start : Counted := ⟨zeros.to_slice,0#usize⟩

theorem start_ok : (data start).length = 16 := by
  unfold data start
  dsimp only
  erw [Array.to_slice, Slice.from_val,zeros.property]; simp

theorem input (x : Input) :
    ∃ t, parse_selector_loop start (fun e => e) x = ok t ∧
      data t = List.ofFn (fun i : Fin 16 => word x i.val) := by
  have h := run x start (fun e => e) 16 start_ok (by rfl)
  simpa only [show start.count.val = 0 by rfl,Nat.zero_add] using h

theorem full (x : Input) :
    ∃ v, blincs_verify.parse_selector x = ok v ∧
      v.1.val = List.ofFn (fun i : Fin 16 => word x i.val) ∧
      v.2 = (lane x 22 &&& 1073741823#u32) := by
  obtain ⟨t,h,d⟩ := input x
  have a : (data t).length = (16#usize).val := by rw [d,List.length_ofFn];simp
  simp only [blincs_verify.parse_selector,repeat_ok,bind_ok,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsIter.enumerate,
    core.iter.adapters.enumerate.Enumerate.new]
  erw [h]
  simp only [bind_ok, read_ok x 22#usize (by simp),read_ok x 23#usize (by simp),
    read_ok x 24#usize (by simp),read_ok x 25#usize (by simp),core.num.U32.from_le_bytes,
    rust_primitives.arithmetic.from_le_bytes_u32,hyper_mask,lift]
  refine ⟨_,rfl,?_,?_⟩
  · erw [Array.from_slice_val _ _ a]
    exact d
  · simp only [show (22#usize).val=22 by simp,show (23#usize).val=23 by simp,
      show (24#usize).val=24 by simp,show (25#usize).val=25 by simp]
    rfl

theorem parse_selector_correct (x : Input) :
    ∃ v, blincs_verify.parse_selector x = ok v ∧
      v.1.val.map UScalar.val = List.ofFn (Selector.parse (bytesOf x)).2 ∧
      v.2.val = (Selector.parse (bytesOf x)).1 := by
  obtain ⟨v,h,d,i⟩ := full x
  refine ⟨v,h,?_,?_⟩
  · rw [d,List.map_ofFn]; rfl
  · rw [i]
    change ((lane x 22).bv &&& (1073741823 : BitVec 32)).toNat = _
    rw [lane_ok]; rfl

end Blincs.Direct
#print axioms Blincs.Direct.start_ok
#print axioms Blincs.Direct.input
#print axioms Blincs.Direct.full
#print axioms Blincs.Direct.parse_selector_correct
