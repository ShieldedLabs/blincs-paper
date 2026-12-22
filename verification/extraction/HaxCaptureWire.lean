import HaxWots
import HaxDigits
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

def Window16 (xs : List U8) (i : Nat) (x : ShortBlock) :=
  ∀ j, j < 16 → xs[i*16+j]? = x.val[j]?

theorem window_after_write (xs : List U8) (i : Nat) (x : ShortBlock)
    (fit : (i+1)*16 ≤ xs.length) :
    Window16 (xs.setSlice! (i*16) x.val) i x ∧
    ∀ k y, k ≠ i → Window16 xs k y → Window16 (xs.setSlice! (i*16) x.val) k y := by
  have l : x.val.length = 16 := x.property
  have t : (xs.take (i*16)).length = i*16 := by rw [List.length_take];omega
  have b : (xs.take (i*16) ++ x.val).length = i*16+16 := by rw [List.length_append,t,l]
  have e : xs.setSlice! (i*16) x.val = xs.take (i*16) ++ x.val ++ xs.drop (i*16+16) := by
    rw [List.setSlice!,min_eq_left (by omega : x.val.length ≤ xs.length-i*16),
      List.take_length,l]
  rw [e]
  constructor
  · intro j hj
    rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),t,
      Nat.add_sub_cancel_left]
  · intro k y hk prev j hj
    rcases Nat.lt_or_gt_of_ne hk with lt|gt
    · rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega),
        List.getElem?_take_of_lt (by omega),prev j hj]
    · rw [List.getElem?_append_right (by omega),b,List.getElem?_drop,
        Nat.add_sub_of_le (by omega),prev j hj]

theorem window_in_wire (xs : List ShortBlock) (i : Nat) (x : ShortBlock)
    (h : xs[i]? = some x) : Window16 (wire16 xs) i x := by
  intro j hj
  induction xs generalizing i with
  | nil => simp at h
  | cons y xs ih =>
    have l : y.val.length = 16 := y.property
    change (y.val ++ wire16 xs)[i*16+j]? = _
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      rw [List.getElem?_append_left (by omega),h,Nat.zero_mul,Nat.zero_add]
    | succ i =>
      rw [List.getElem?_append_right (by omega),l,show (i+1)*16+j-16 = i*16+j by omega]
      exact ih i h

theorem windows_complete {n : Nat} (x : Fin n → ShortBlock) (xs : List U8)
    (len : xs.length = n*16) (all : ∀ i, Window16 xs i.val (x i)) :
    xs = wire16 (List.ofFn x) := by
  apply List.ext_getElem?;intro j
  by_cases h : j < n*16
  · let i : Fin n := ⟨j/16,by omega⟩
    have p : j = i.val*16+j%16 := by unfold i;dsimp;omega
    have w := window_in_wire (List.ofFn x) i.val (x i)
      (by rw [List.getElem?_ofFn,dite_eq_left i.isLt])
    exact (congrArg (fun u => xs[u]?) p).trans (((all i) _ (Nat.mod_lt j (by decide))).trans
      ((w _ (Nat.mod_lt j (by decide))).symm.trans
        (congrArg (fun u => (wire16 (List.ofFn x))[u]?) p.symm)))
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [wire16_len,List.length_ofFn];omega)]

end Blincs.Direct
#print axioms Blincs.Direct.window_after_write
#print axioms Blincs.Direct.window_in_wire
#print axioms Blincs.Direct.windows_complete
