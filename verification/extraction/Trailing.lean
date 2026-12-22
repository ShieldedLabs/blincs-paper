module
public import Aeneas
public import CoreModels

/- The trailing_zeros intrinsic is absent from the pinned CoreModels.
   Interpret the 32-bit argument with Lean's fixed-width count. -/
@[expose] public section
open Aeneas Aeneas.Std
namespace CoreModels.core.num.U32
def trailing_zeros (x : Aeneas.Std.U32) : RustM Aeneas.Std.U32 :=
  RustM.ok ⟨x.bv.ctz⟩
end CoreModels.core.num.U32
