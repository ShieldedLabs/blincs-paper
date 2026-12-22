import HaxQuad
import RangeView
import HaxKeySplit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

def wire32 (xs : List Input) := xs.flatMap (fun a => a.val)

def second16 (a : Input) : ShortBlock :=
  Array.make 16#usize (a.val.drop 16) (by rw [List.length_drop,a.property];rfl)

def expandPairs (xs : List Input) := xs.flatMap (fun a => [first16 a,second16 a])

theorem second_half (b : Seed) :
    nodeOf (second16 (inputOf b)) = (halves b).2 := by
  apply Subtype.ext
  change nativeBytes (second16 (inputOf b)).val = b.val.drop 16
  rw [second16,Array.make_val,nativeBytes,List.map_drop]
  exact congrArg (List.drop 16) (congrArg Subtype.val (input_value b))

theorem expand_len (xs : List Input) : (expandPairs xs).length = xs.length*2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [expandPairs,List.flatMap_cons,List.length_append,List.length_cons,← expandPairs,ih]
    simp;omega

theorem expand_wire (xs : List Input) : wire16 (expandPairs xs) = wire32 xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change wire16 (first16 a :: second16 a :: expandPairs xs) = a.val ++ wire32 xs
    change (first16 a).val ++ ((second16 a).val ++ wire16 (expandPairs xs)) = _
    rw [ih,first16,second16,Array.make_val,Array.make_val,← List.append_assoc,
      List.take_append_drop]

theorem wire32_len (xs : List Input) : (wire32 xs).length = xs.length*32 := by
  rw [← expand_wire,wire16_len,expand_len];omega

theorem wire16_get (xs : List ShortBlock) (i : Nat) (h : i < xs.length) :
    ((wire16 xs).drop (i*16)).take 16 = xs[i].val := by
  induction xs generalizing i with
  | nil => cases h
  | cons a xs ih =>
    change ((a.val ++ wire16 xs).drop (i*16)).take 16 = _
    cases i with
    | zero =>
      rw [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero]
      simpa only [show a.val.length = 16 from a.property] using List.take_left (l₁:=a.val) (l₂:=wire16 xs)
    | succ i =>
      have d : (a.val ++ wire16 xs).drop 16 = wire16 xs := by
        simpa only [show a.val.length = 16 from a.property] using
          (List.drop_left (l₁:=a.val) (l₂:=wire16 xs))
      rw [List.getElem_cons_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop,d]
      exact ih i (Nat.lt_of_succ_lt_succ h)

theorem chunks16_get (xs : List ShortBlock) (s : Slice U8)
    (e : s.val = wire16 xs) (hn : 0 < (16#usize).val) :
    chunks 16#usize s hn = xs := by
  unfold chunks
  apply List.ext_getElem
  · rw [List.length_ofFn,e,wire16_len];simp
  · intro i h1 h2
    rw [List.getElem_ofFn]
    apply Aeneas.Std.Array.ext
    rw [Array.make_val]
    change (s.val.drop (i*16)).take 16 = _
    rw [e]
    exact wire16_get xs i h2

end Blincs.Direct
#print axioms Blincs.Direct.second_half
#print axioms Blincs.Direct.expand_len
#print axioms Blincs.Direct.expand_wire
#print axioms Blincs.Direct.wire32_len
#print axioms Blincs.Direct.wire16_get
#print axioms Blincs.Direct.chunks16_get
