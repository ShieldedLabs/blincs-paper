import HaxCompress

/- The external library has initialized successfully. The functional
   interface records the entire 32-byte key and the compression function.
   Platform dispatch is reviewed separately. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Blincs.Direct
namespace blake3_servil_core

def «initialize» : RustM Unit := ok ()

inductive Mode where
  | Keyed (key : Array U8 32#usize)

namespace throughput

def TreeHasher.new : Mode → RustM TreeHasher
  | .Keyed key => ok (keyed (bytesOf key))

def TreeHasher.on_this_core (th : TreeHasher) : RustM TreeHasher := ok th

end throughput
end blake3_servil_core

/- Shared slice to shared array conversion. Success keeps every byte of
   the borrowed range and requires an exact length match. -/
def CoreModels.core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from
    (n : Usize) (s : Slice U8) :
    RustM (core.result.Result (Array U8 n) core.array.TryFromSliceError) :=
  if h : s.val.length = n.val then ok (.Ok (Array.make n s.val h)) else ok (.Err ())
