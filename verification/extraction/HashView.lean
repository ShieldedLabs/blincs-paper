module
public import Aeneas
public import CoreModels

/- Functional interface for the two external calls to blake3_servil_core.
   The instruction correspondence for eq_32 is proved separately. -/
@[expose] public section
open Aeneas Aeneas.Std
namespace blake3_servil_core
abbrev Hash := Array U8 32#usize
def Hash.from_bytes (x : Array U8 32#usize) : RustM Hash := RustM.ok x
def Hash.Insts.CoreCmpPartialEqArrayU832.eq (x : Hash) (y : Array U8 32#usize) :
    RustM Bool := RustM.ok (decide (x.val = y.val))
end blake3_servil_core
