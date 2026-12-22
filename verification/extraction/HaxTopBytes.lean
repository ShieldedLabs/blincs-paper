import HaxTopWire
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

theorem signature_decode (bs : List U8) (h : bs.length = 6656) :
    ∃ sig : Imprint, sig.wellFormed ∧ concreteDecSig (nativeBytes bs) = some sig ∧
      (signatureReads sig).flatten = bs := by
  have len : (nativeBytes bs).length = 6656 := by rw [nativeBytes,List.length_map,h]
  cases dec : concreteDecSig (nativeBytes bs) with
  | none => simp [concreteDecSig,len] at dec
  | some sig =>
    have wf := decoded_wellFormed dec
    refine ⟨sig,wf,rfl,?_⟩
    rw [signature_wire sig wf,concrete_sig_canon _ _ dec,rust_native]

theorem verifier_bytes (a : SignetId) (g : MessageProducer U M) (u : U)
    (msg : Msg) (em : Emits g u (msg.val.map rustByte))
    (bs tail : List U8) (len : bs.length = 6656) :
    SignetId.verify_streaming streamReader g a (bs ++ tail) u =
      ok (verdict Unit M (verify (nativeBytes a.bytes.val) msg (nativeBytes bs))) := by
  obtain ⟨sig,wf,ds,enc⟩ := signature_decode bs len
  obtain ⟨p,r,_,eq,dk⟩ := split_correct a
  have tr := request_bytes (signatureReads sig) tail
  rw [enc] at tr
  have run := verify_streaming_correct streamReader g p r (bs++tail) u msg sig wf em _ tr
  rw [eq] at run
  rw [verify,ds,dk]
  exact run

theorem verifier_incomplete (a : SignetId) (g : MessageProducer U M) (u : U)
    (msg : Msg) (em : Emits g u (msg.val.map rustByte))
    (bs : List U8) (lt : bs.length < 6656) :
    SignetId.verify_streaming streamReader g a bs u =
      ok (core.result.Result.Err (.Reader ())) := by
  let full := bs ++ List.replicate (6656-bs.length) 0#u8
  have len : full.length = 6656 := by
    unfold full
    rw [List.length_append,List.length_replicate]
    omega
  obtain ⟨sig,wf,_,enc⟩ := signature_decode full len
  obtain ⟨p,r,_,eq,_⟩ := split_correct a
  obtain ⟨t,tr⟩ := read_prefix_failure (signatureReads sig) bs.length (by rw [enc,len];exact lt)
  rw [enc] at tr
  unfold full at tr
  rw [List.take_left] at tr
  rw [← eq]
  exact verify_streaming_correct streamReader g p r bs u msg sig wf em _ tr

/-- The Rust streaming boundary consumes one frame. The caller owns the
    suffix. The statement covers every byte sequence including short inputs. -/
theorem verifier_all_bytes (a : SignetId) (g : MessageProducer U M) (u : U)
    (msg : Msg) (em : Emits g u (msg.val.map rustByte)) (bs : List U8) :
    SignetId.verify_streaming streamReader g a bs u =
      ok (if bs.length < 6656 then core.result.Result.Err (.Reader ())
          else verdict Unit M (verify (nativeBytes a.bytes.val) msg (nativeBytes (bs.take 6656)))) := by
  split
  · exact verifier_incomplete a g u msg em bs ‹_›
  · have len : (bs.take 6656).length = 6656 := by rw [List.length_take];omega
    have h := verifier_bytes a g u msg em _ (bs.drop 6656) len
    rw [List.take_append_drop] at h
    exact h

end Blincs.Direct
#print axioms Blincs.Direct.signature_decode
#print axioms Blincs.Direct.verifier_bytes
#print axioms Blincs.Direct.verifier_incomplete
#print axioms Blincs.Direct.verifier_all_bytes
