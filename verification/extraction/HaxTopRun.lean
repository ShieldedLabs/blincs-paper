import HaxTopMessage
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

/-- A producer error follows the first complete 32-byte read and
    takes precedence over the rest of the stream. -/
theorem verify_streaming_message_error (f : InputReader S E) (g : MessageProducer U M)
    (p : Seed) (r : Node) (s : S) (u : U) (salt : Seed) (t : S)
    (first : Supplies f s (inputOf salt).val t) (e : M)
    (err : Rejects g u (msgKey p salt) none e) :
    SignetId.verify_streaming f g (publicId p r) s u =
      ok (core.result.Result.Err (.Message e)) := by
  rw [first_read f g p r s u salt t first,after_rand_failed f g p r salt t u e err]

/-- A successful input trace yields the verifier's decision. A reader
    failure in any section, including the very first read, propagates its error. -/
theorem verify_streaming_correct (f : InputReader S E) (g : MessageProducer U M)
    (p : Seed) (r : Node) (s : S) (u : U) (msg : Msg) (sig : Imprint) (wf : sig.wellFormed)
    (em : Emits g u (msg.val.map rustByte)) (res : Except (E × S) S)
    (read : Requests f s (signatureReads sig) res) :
    SignetId.verify_streaming f g (publicId p r) s u =
      observe res fun _ => ok (verdict E M (decide (verifyRoot suite p msg sig = r))) := by
  cases read with
  | fault err =>
    rw [(inputOf sig.rand).property] at err
    exact first_read_failed f g p r s u _ _ err
  | @more _ t _ _ _ first rest =>
    rw [first_read f g p r s u sig.rand t first,after_rand f g p r sig.rand t u msg em]
    have q := after_message M f p (Runtime.messageDigest p sig.rand msg) r sig wf t res rest
    have z := sections_paper p msg sig
    unfold Runtime.selector at z
    dsimp only at q
    rw [z] at q
    exact q

end Blincs.Direct
#print axioms Blincs.Direct.verify_streaming_message_error
#print axioms Blincs.Direct.verify_streaming_correct
