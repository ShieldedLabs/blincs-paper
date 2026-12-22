import HaxTopBytes
import HaxWriterKey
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

def singleByte (b : UInt8) : Slice U8 := Slice.from [rustByte b] (by have := space;simp;omega)

theorem byte_chunks (bs : List UInt8) :
    messageBytes (bs.map singleByte) = bs.map rustByte := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    change (singleByte x).val ++ messageBytes (xs.map singleByte) = _
    rw [ih,singleByte,Slice.from_val]
    rfl

theorem every_message (m : Msg) :
    Emits (chunkProducer Unit) (m.val.map singleByte) (m.val.map rustByte) := by
  rw [← byte_chunks]
  exact chunk_emits _ _ (by rw [byte_chunks,List.length_map];exact m.property)

/-- No producer or reader premises. Either read a full frame and return
    its paper decision, or return a reader error on a short stream. -/
theorem rust_stream_all (a : SignetId) (m : Msg) (bs : List U8) :
    SignetId.verify_streaming streamReader (chunkProducer Unit) a bs (m.val.map singleByte) =
      ok (if bs.length < 6656 then core.result.Result.Err (.Reader ())
          else verdict Unit Unit (verify (nativeBytes a.bytes.val) m (nativeBytes (bs.take 6656)))) :=
  verifier_all_bytes a _ _ m (every_message m) bs

theorem stream_signed (a : SignetId) (k : Key) (coins : Seed) (m : Msg)
    (hk : nativeBytes a.bytes.val = keyGen k) (tail : List U8) :
    SignetId.verify_streaming streamReader (chunkProducer Unit) a
      ((sign k coins m).map rustByte ++ tail) (m.val.map singleByte) =
      ok (core.result.Result.Ok ()) := by
  rw [verifier_bytes a _ _ m (every_message m) _ tail (by rw [List.length_map,signature_length]),
    native_rust,hk,sign_verify]
  rfl

/-- Translated compact key construction, reference signing and translated
    streaming verification. The two constructors use identical identifier bytes. -/
theorem keygen_stream (x : Buf 64#usize) (coins : Seed) (m : Msg) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id,
      blincs.compact.CompactSignet.from_seed x =
        ok (blincs.compact.CompactSignet.mk x (secretOf k) id) ∧
      blincs.compact.CompactSignet.from_seed_core x =
        ok (blincs.compact.CompactSignet.mk x (secretOf k) id) ∧
      ∀ tail : List U8, SignetId.verify_streaming streamReader (chunkProducer Unit) ⟨id.bytes⟩
        ((sign k coins m).map rustByte ++ tail) (m.val.map singleByte) =
        ok (core.result.Result.Ok ()) := by
  obtain ⟨id,h,hk⟩ := from_seed_correct x
  exact ⟨id,h,by rw [compact_seed_modes];exact h,stream_signed ⟨id.bytes⟩ _ coins m hk⟩

end Blincs.Direct
#print axioms Blincs.Direct.byte_chunks
#print axioms Blincs.Direct.every_message
#print axioms Blincs.Direct.rust_stream_all
#print axioms Blincs.Direct.stream_signed
#print axioms Blincs.Direct.keygen_stream
