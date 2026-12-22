import HaxTopConcrete
import HaxKeyInputs
import RustWrapper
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

theorem verifier_from_bytes (x : IdBlock) :
    SignetId.from_bytes x = ok ⟨x⟩ := by
  simp only [SignetId.from_bytes,blake3_servil_core.initialize,bind_ok]

theorem verifier_as_bytes (a : SignetId) : SignetId.as_bytes a = ok a.bytes := rfl

theorem wrapper_stream (f : InputReader S E) (g : MessageProducer U M)
    (a : blincs.SignetId) (src : S) (u : U) :
    blincs.SignetId.verify_streaming f g a src u =
      SignetId.verify_streaming f g ⟨a.bytes⟩ src u := by
  rw [blincs.SignetId.verify_streaming,verifier_from_bytes,bind_ok]

theorem host_verify_streaming_correct (a : blincs.SignetId) (m : Msg) (bs : List U8) :
    blincs.SignetId.verify_streaming streamReader (chunkProducer Unit) a bs (m.val.map singleByte) =
      ok (if bs.length < 6656 then core.result.Result.Err (.Reader ())
          else verdict Unit Unit (verify (nativeBytes a.bytes.val) m (nativeBytes (bs.take 6656)))) := by
  rw [wrapper_stream,rust_stream_all]

/-- The SUF-CMA game calls Verify on a whole candidate signature. A
    stream protocol with more data must isolate the signature field. -/
def strictAccept (a : blincs.SignetId) (msg : Msg) (bs : List UInt8) : Prop :=
  bs.length = 6656 ∧
  blincs.SignetId.verify_streaming streamReader (chunkProducer Unit) a
    (bs.map rustByte) (msg.val.map singleByte) = ok (core.result.Result.Ok ())

theorem strict_iff (a : blincs.SignetId) (msg : Msg) (bs : List UInt8) :
    strictAccept a msg bs ↔ verify (nativeBytes a.bytes.val) msg bs = true := by
  by_cases h : bs.length = 6656
  · have lim : (bs.map rustByte).length ≤ 6656 := by rw [List.length_map,h]
    rw [strictAccept,host_verify_streaming_correct,
      List.take_of_length_le lim,native_rust,List.length_map,h,ite_eq_right (by decide),
      RustM.ok.injEq,verdict]
    split <;> simp_all
  · exact iff_of_false (fun z => h z.1) (fun z => h (accepted_lengths z).2)

end Blincs.Direct
#print axioms Blincs.Direct.verifier_from_bytes
#print axioms Blincs.Direct.verifier_as_bytes
#print axioms Blincs.Direct.wrapper_stream
#print axioms Blincs.Direct.host_verify_streaming_correct
#print axioms Blincs.Direct.strict_iff
