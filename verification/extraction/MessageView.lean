import KeyView

/- The external incremental hash contract records the exact key and
   byte history across calls. It admits any partition of the input. -/
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM Blincs.Direct
namespace blake3_servil_core.incremental

structure Hasher where
  key : Array U8 32#usize
  history : List U8

def Hasher.new (mode : Mode) (_ : Option U64) : RustM Hasher :=
  match mode with
  | .Keyed k => ok ⟨k,[]⟩

def Hasher.add (h : Hasher) (bytes : List U8) : Hasher :=
  {h with history := h.history ++ bytes}

def Hasher.update (h : Hasher) (bytes : Slice U8) : RustM (Hasher × (Hasher → Hasher)) :=
  ok (h.add bytes.val,id)

def Hasher.finalize (h : Hasher) : RustM Hash :=
  ok (inputOf (Blincs.digest (bytesOf h.key) (nativeBytes h.history)))

end blake3_servil_core.incremental

/-- A producer can mutate the sink while retaining the write-back that
    the generated code applies before releasing its inner borrows. -/
structure BlincsViews.Producer (S : Type _) (Arg : Type _) (R : Type _) where
  call_once : S → Arg → RustM (R × Arg × (Arg → Arg))
