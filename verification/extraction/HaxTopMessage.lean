import HaxTopFORS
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

def msgKey (p r : Seed) := inputOf (short p r.val tKMsg)

theorem message_hash (p r : Seed) (msg : Msg) :
    messageHash (msgKey p r) (msg.val.map rustByte) = inputOf (Runtime.messageDigest p r msg) := by
  rw [messageHash,msgKey,native_rust,input_value]
  rfl

theorem after_rand (f : InputReader S E) (g : MessageProducer U M) (p : Seed) (r : Node)
    (salt : Seed) (s : S) (u : U) (msg : Msg) (h : Emits g u (msg.val.map rustByte)) :
    afterRand f g (keyed p) (shortOf r) s u (inputOf salt) =
      afterMessage M f (keyed p) (shortOf r) s (inputOf (Runtime.messageDigest p salt msg)) := by
  obtain ⟨ctr,z,count,_⟩ := t_k_msg_correct
  have a := hash_message_with_correct g u (msgKey p salt) _ h
  rw [message_hash] at a
  unfold msgKey at a
  simp only [afterRand,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    bind_ok,z,hash_input,count,blake3_servil_core.Hash.as_bytes,a,core.result.Result.map_err,proceed_ok]

theorem after_rand_failed (f : InputReader S E) (g : MessageProducer U M) (p : Seed) (r : Node)
    (salt : Seed) (s : S) (u : U) (e : M) (err : Rejects g u (msgKey p salt) none e) :
    afterRand f g (keyed p) (shortOf r) s u (inputOf salt) =
      ok (core.result.Result.Err (.Message e)) := by
  obtain ⟨ctr,z,count,_⟩ := t_k_msg_correct
  have a := hash_message_failed g u _ e err
  unfold msgKey at a
  simp only [afterRand,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    bind_ok,z,hash_input,count,blake3_servil_core.Hash.as_bytes,a,core.result.Result.map_err,
    P.Insts.CoreOpsFunctionFnOnceTupleMStreamVerifyError.call_once,
    StreamVerifyError.Message.constructor,proceed_err]

def zeroSalt : Input := Array.repeat 32#usize 0#u8

theorem first_read (f : InputReader S E) (g : MessageProducer U M)
    (p : Seed) (r : Node) (s : S) (u : U) (salt : Seed) (t : S)
    (h : Supplies f s (inputOf salt).val t) :
    SignetId.verify_streaming f g (publicId p r) s u =
      afterRand f g (keyed p) (shortOf r) t u (inputOf salt) := by
  obtain ⟨b,z,bv⟩ := h zeroSalt.to_slice (by rw [slice_val,zeroSalt.property,(inputOf salt).property])
  have eq : zeroSalt.from_slice b = inputOf salt := by
    apply Aeneas.Std.Array.ext
    erw [Array.from_slice_val _ _ (by rw [bv,(inputOf salt).property]),bv]
  unfold zeroSalt at z eq
  simp only [verify_decompose,verifyTop,split_public,TreeHasher.new,input_value,
    TreeHasher.on_this_core,new_buf,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    z,core.result.Result.map_err,proceed_ok,eq]

theorem first_read_failed (f : InputReader S E) (g : MessageProducer U M)
    (p : Seed) (r : Node) (s : S) (u : U) (e : E) (t : S)
    (h : ReadFault f s 32 e t) :
    SignetId.verify_streaming f g (publicId p r) s u =
      ok (core.result.Result.Err (.Reader e)) := by
  obtain ⟨b,z⟩ := h zeroSalt.to_slice (by rw [slice_val,zeroSalt.property];rfl)
  unfold zeroSalt at z
  simp only [verify_decompose,verifyTop,split_public,TreeHasher.new,
    TreeHasher.on_this_core,new_buf,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    z,core.result.Result.map_err,P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError.call_once,
    StreamVerifyError.Reader.constructor,proceed_err]

end Blincs.Direct
#print axioms Blincs.Direct.message_hash
#print axioms Blincs.Direct.after_rand
#print axioms Blincs.Direct.after_rand_failed
#print axioms Blincs.Direct.first_read
#print axioms Blincs.Direct.first_read_failed
