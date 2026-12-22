module
public import HashView

/- Library contracts used by the translated verifier. The keyed instance
   is defined from Blincs.short in HaxCompress. The hash interface is
   intentionally extensional and has no platform-selection state. -/
@[expose] public section
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
noncomputable section

namespace BlincsViews

def checked {α : Type} (xs : List α) : RustM (Slice α) :=
  if h : xs.length ≤ Usize.max then ok (Slice.from xs h) else fail .panic

def first16 (x : Array U8 32#usize) : Array U8 16#usize :=
  Array.make 16#usize (x.val.take 16) (by rw [List.length_take,x.property];simp)

/- The standard FnMut model loses the write-back for the mutable slice.
   Keep both outputs of the borrow in the generated call's order. -/
structure Reader (S : Type _) (Arg : Type _) (R : Type _) where
  call_mut : S → Arg → RustM (R × S × Arg)

def next (_ : core.iter.range.Step Usize) (it : core.ops.range.RangeInclusive Usize) :
    RustM (core.option.Option Usize × core.ops.range.RangeInclusive Usize) := do
  if it.exhausted || it.start_ > it.end_ then
    ok (core.option.Option.None,it)
  else if it.start_ = it.end_ then
    ok (core.option.Option.Some it.start_,{it with exhausted := true})
  else
    let i ← it.start_ + 1#usize
    ok (core.option.Option.Some it.start_,{it with start_ := i})

def chunks (n : Usize) (s : Slice U8) (hn : 0 < n.val) : List (Array U8 n) :=
  List.ofFn fun i : Fin (s.val.length / n.val) =>
    Array.make n ((s.val.drop (i.val*n.val)).take n.val) (by
      rw [List.length_take,List.length_drop]
      have le := (Nat.le_div_iff_mul_le hn).mp (show i.val+1 ≤ s.val.length / n.val from i.isLt)
      rw [Nat.add_mul,Nat.one_mul] at le
      omega)

end BlincsViews

namespace CoreModels.core.slice
def SliceArray.as_flattened {n : Usize} (s : Slice (Array U8 n)) : RustM (Slice U8) :=
  BlincsViews.checked (s.val.flatMap (fun a => a.val))

def Slice.as_chunks (n : Usize) (s : Slice U8) : RustM (Slice (Array U8 n) × Slice U8) := do
  if h : 0 < n.val then
    let blocks ← BlincsViews.checked (BlincsViews.chunks n s h)
    let tail ← BlincsViews.checked (s.val.drop (s.val.length/n.val*n.val))
    ok (blocks,tail)
  else fail .panic
end CoreModels.core.slice

namespace blake3_servil_core

def Hash.as_bytes (x : Hash) : RustM (Array U8 32#usize) := ok x

namespace throughput
structure TreeHasher where
  block : List U8 → U64 → Hash

def TreeHasher.compress_at (th : TreeHasher) (input : Slice U8) (counter : U64) :
    RustM Hash :=
  if input.val.length ≤ 64 then ok (th.block input.val counter) else fail .panic

def TreeHasher.compress_many_at_trunc16 {n : Usize} (th : TreeHasher)
    (inputs : Slice (Array U8 n)) (counters : Slice U64) (out : Slice (Array U8 16#usize)) :
    RustM (Slice (Array U8 16#usize)) :=
  if (n.val = 16 ∨ n.val = 32 ∨ n.val = 64) ∧
    inputs.val.length = out.val.length ∧ counters.val.length = out.val.length then
    BlincsViews.checked (List.zipWith (fun (a : Array U8 n) t => BlincsViews.first16 (th.block a.val t))
      inputs.val counters.val)
  else fail .panic
end throughput
end blake3_servil_core
