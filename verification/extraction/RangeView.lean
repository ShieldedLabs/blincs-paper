import KeyView
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM BlincsViews

/- Shape-preserving write-back for two mutable slice views. A borrow may
   replace the contents but cannot change the length. The fallback values
   totalize unreachable inputs to the backward functions. -/
namespace BlincsViews

def restoreNodes {n : Usize} (old : Slice (Array U8 n)) (s : Slice U8) :
    Slice (Array U8 n) :=
  if hn : 0 < n.val then
    if h : (chunks n s hn).length = old.val.length then
      Slice.from (chunks n s hn) (h.le.trans old.property)
    else old
  else old

def restoreBytes {n : Usize} (old : Slice U8) (p : Slice (Array U8 n) × Slice U8) : Slice U8 :=
  let xs := p.1.val.flatMap (fun a => a.val) ++ p.2.val
  if h : xs.length = old.val.length then Slice.from xs (h.le.trans old.property) else old

def offset (start : U64) (i : Nat) : U64 := ⟨BitVec.ofNat 64 (start.val+i)⟩

end BlincsViews

namespace CoreModels.core.slice

noncomputable def SliceArray.as_flattened_mut {n : Usize} (s : Slice (Array U8 n)) :
    RustM (Slice U8 × (Slice U8 → Slice (Array U8 n))) := do
  let flat ← SliceArray.as_flattened s
  ok (flat,restoreNodes s)

noncomputable def Slice.as_chunks_mut (n : Usize) (s : Slice U8) :
    RustM ((Slice (Array U8 n) × Slice U8) × ((Slice (Array U8 n) × Slice U8) → Slice U8)) := do
  let split ← Slice.as_chunks n s
  ok (split,restoreBytes s)

end CoreModels.core.slice

namespace blake3_servil_core.throughput

/-- A full digest for each consecutive counter in output order. -/
noncomputable def TreeHasher.compress_counter_range (th : TreeHasher) (x : Slice U8)
    (start : U64) (out : Slice (Array U8 32#usize)) : RustM (Slice (Array U8 32#usize)) :=
  if x.val.length ≤ 64 then
    checked (List.ofFn fun i : Fin out.val.length => th.block x.val (offset start i.val))
  else fail .panic

end blake3_servil_core.throughput
