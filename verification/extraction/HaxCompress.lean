import RustQuad
import HaxPair
import HaxCounters
import BlincsStream
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample blake3_servil_core throughput BlincsViews

def nativeBytes (xs : List U8) : List UInt8 := xs.map fun b => b.val.toUInt8
def rustByte (x : UInt8) : U8 := ⟨x.toBitVec⟩

theorem native_rust (xs : List UInt8) : nativeBytes (xs.map rustByte) = xs := by
  have h (x : UInt8) : (rustByte x).val.toUInt8 = x := by
    apply UInt8.toNat_inj.mp
    exact Nat.mod_eq_of_lt x.toBitVec.isLt
  simp [nativeBytes,List.map_map,Function.comp_def,h]

theorem native_append (a b : List U8) : nativeBytes (a++b) = nativeBytes a ++ nativeBytes b :=
  List.map_append

def inputOf (b : Seed) : Input :=
  Array.make 32#usize (b.val.map rustByte) (by rw [List.length_map,b.property];simp)

def shortOf (b : Node) : ShortBlock :=
  Array.make 16#usize (b.val.map rustByte) (by rw [List.length_map,b.property];simp)

theorem input_value (b : Seed) : bytesOf (inputOf b) = b := by
  apply Subtype.ext
  change nativeBytes (inputOf b).val = _
  rw [inputOf,Array.make_val,native_rust]

theorem short_value (b : Node) : nodeOf (shortOf b) = b := by
  apply Subtype.ext
  change nativeBytes (shortOf b).val = _
  rw [shortOf,Array.make_val,native_rust]

theorem first_half (b : Seed) :
    nodeOf (first16 (inputOf b)) = (halves b).1 := by
  apply Subtype.ext
  change nativeBytes (first16 (inputOf b)).val = b.val.take 16
  rw [first16,Array.make_val,nativeBytes, List.map_take]
  exact congrArg (List.take 16) (congrArg Subtype.val (input_value b))

def keyed (p : Seed) : TreeHasher :=
  ⟨fun x t => inputOf (short p (nativeBytes x) t.val)⟩

theorem compress_ok (th : TreeHasher) (x : Slice U8) (t : U64)
    (h : x.val.length ≤ 64) :
    compress_at_n th x t = ok (first16 (th.block x.val t)) := by
  let y := th.block x.val t
  let a : ShortBlock := Array.repeat 16#usize 0#u8
  obtain ⟨s,hs,v⟩ := view_to y 16#usize (by simp)
  have l : s.val.length = (16#usize).val := by rw [v,List.length_take,y.property];simp
  unfold viewTo at hs
  simp only [compress_at_n,N.eq_def,TreeHasher.compress_at,ite_eq_left h,Hash.as_bytes,
    bind_ok,new_buf,core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,Aeneas.Std.uncurry]
  erw [hs,bind_ok,copy_ok a.to_slice s (by rw [slice_val,a.property,l]),bind_ok]
  congr 1
  apply Aeneas.Std.Array.ext
  erw [Array.from_slice_val _ _ l,v,first16,Array.make_val]
  rfl

theorem compress_at_n_correct (p : Seed) (x : Slice U8) (t : U64)
    (h : x.val.length ≤ 64) :
    ∃ out, compress_at_n (keyed p) x t = ok out ∧
      nodeOf out = (halves (short p (nativeBytes x.val) t.val)).1 :=
  ⟨_,compress_ok _ _ _ h,first_half _⟩

end Blincs.Direct
#print axioms Blincs.Direct.native_rust
#print axioms Blincs.Direct.native_append
#print axioms Blincs.Direct.input_value
#print axioms Blincs.Direct.short_value
#print axioms Blincs.Direct.first_half
#print axioms Blincs.Direct.compress_ok
#print axioms Blincs.Direct.compress_at_n_correct
