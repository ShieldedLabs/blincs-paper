import RustStreamTop
import HaxFors
import HaxMsgResult
import HaxIdBytes
import HaxKeySplit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
variable {U M : Type}
open Capped

def publicId (p : Seed) (r : Node) : blincs_verify.SignetId :=
  ⟨Array.make 48#usize ((p.val ++ r.val).map rustByte)
    (by rw [List.length_map,List.length_append,p.property,r.property];rfl)⟩

theorem public_id_bytes (p : Seed) (r : Node) :
    nativeBytes (publicId p r).bytes.val = concreteEncVK (p,r) := by
  rw [publicId,Array.make_val,native_rust]
  rfl

theorem split_id_bytes (a : blincs_verify.SignetId) :
    ∃ p r, blincs_verify.SignetId.split a = ok (p,r) ∧
      p.val = a.bytes.val.take 32 ∧ r.val = a.bytes.val.drop 32 := by
  obtain ⟨x,u,ex⟩ := view_to a.bytes 32#usize (by simp)
  obtain ⟨y,v,ey⟩ := view_from a.bytes 32#usize (by simp)
  let p := Array.repeat 32#usize 0#u8
  let r := Array.repeat 16#usize 0#u8
  have lx : x.val.length = (32#usize).val := by rw [ex,List.length_take,a.bytes.property];simp
  have ly : y.val.length = (16#usize).val := by rw [ey,List.length_drop,a.bytes.property];simp
  have c := copy_ok p.to_slice x (by rw [slice_val,p.property,lx])
  have d := copy_ok r.to_slice y (by rw [slice_val,r.property,ly])
  unfold viewTo at u
  unfold viewFrom at v
  refine ⟨p.from_slice x,r.from_slice y,?_,?_,?_⟩
  · simp only [blincs_verify.SignetId.split,blincs_verify.KEY_LEN,new_buf,bind_ok,
      core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
      Aeneas.Std.uncurry,u,v]
    erw [c,bind_ok,d,bind_ok]
  · erw [Array.from_slice_val _ _ lx,ex]
    rfl
  · erw [Array.from_slice_val _ _ ly,ey]
    rfl

theorem split_correct (a : blincs_verify.SignetId) :
    ∃ p r, blincs_verify.SignetId.split a = ok (inputOf p,shortOf r) ∧
      publicId p r = a ∧ concreteDecVK (nativeBytes a.bytes.val) = some (p,r) := by
  obtain ⟨p,r,g,first,last⟩ := split_id_bytes a
  have eq : publicId (bytesOf p) (nodeOf r) = a := by
    cases a with
    | mk x =>
      unfold publicId
      congr 1
      apply Aeneas.Std.Array.ext
      rw [Array.make_val]
      change (nativeBytes p.val ++ nativeBytes r.val).map rustByte = _
      rw [← native_append,first,last,List.take_append_drop,rust_native]
  refine ⟨bytesOf p,nodeOf r,?_,eq,?_⟩
  · rw [input_of_value,short_inverse,g]
  · rw [← eq,public_id_bytes,concrete_vk_rt]

theorem split_public (p : Seed) (r : Node) :
    blincs_verify.SignetId.split (publicId p r) = ok (inputOf p,shortOf r) := by
  obtain ⟨a,b,split,_,dec⟩ := split_correct (publicId p r)
  rw [public_id_bytes,concrete_vk_rt,Option.some.injEq,Prod.mk.injEq] at dec
  obtain ⟨rfl,rfl⟩ := dec
  exact split

end Blincs.Direct
#print axioms Blincs.Direct.public_id_bytes
#print axioms Blincs.Direct.split_id_bytes
#print axioms Blincs.Direct.split_correct
#print axioms Blincs.Direct.split_public
