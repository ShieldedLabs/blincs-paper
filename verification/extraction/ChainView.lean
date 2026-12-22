import RangeView
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM BlincsViews

/- Functional contract of the Servil strided chain interface. Counter
   arithmetic wraps at 64 bits. Each step compresses exactly 16 input
   bytes and retains the first half of the keyed digest. -/
namespace blake3_servil_core.throughput
open SlincsV2EndToEnd

def TreeHasher.chain (th : TreeHasher) (start : U64) (stride : U32) (lane steps : Nat)
    (input : Array U8 16#usize) : Array U8 16#usize :=
  chainIter (fun step x =>
    first16 (th.block x.val (offset start (lane*stride.val+step)))) 0 steps input

noncomputable def TreeHasher.compress_chains_16_strided_trunc16 (th : TreeHasher)
    (init : Slice (Array U8 16#usize)) (start : U64) (stride steps : U32)
    (out : Slice (Array U8 16#usize)) : RustM (Slice (Array U8 16#usize)) :=
  if init.val.length = out.val.length then
    checked (List.ofFn fun i : Fin init.val.length =>
      th.chain start stride i.val steps.val (init.val.get i))
  else fail .panic

end blake3_servil_core.throughput
