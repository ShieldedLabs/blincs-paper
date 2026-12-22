import HaxLayer
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}

open blincs.one_time

/-- The translated no_std signer writes the actual input of the translated
    streaming verifier, for every digest, key, address and stream suffix. -/
theorem rust_wots_roundtrip (a : WotsAt) (sk : SecretKey) (p : Seed)
    (d : ShortBlock) (buf : Slice U8) (len : buf.val.length = 1024) :
    ∃ pub out, wots_sign_capture_single sk (engineFor p) a.l a.t a.b d buf = ok (pub,out) ∧
      nodeOf pub = a.pk sk p ∧ out.val.length = 1024 ∧ ∀ tail : List U8,
      stream_wots_layer Unit streamReader (keyed p) a.l a.t a.b d (out.val ++ tail) =
        ok (core.result.Result.Ok pub,tail) := by
  let u : Capture := ⟨a,sk,p,nodeOf d⟩
  let w : WotsFrame := ⟨a,p,d,u.block⟩
  obtain ⟨out,write,bytes⟩ := wots_sign_capture_single_correct a sk p d buf len
  have wire : out.val = w.wire := bytes
  have key : w.key = a.pk sk p := capture_roundtrip u
  refine ⟨_,out,write,short_value _,by rw [wire,layer_size_bytes],?_⟩
  intro tail
  have read := layer_bytes w tail
  rw [key] at read
  rw [wire];exact read

theorem read_prefix_failure (xs : List (List U8)) (n : Nat) (lt : n < xs.flatten.length) :
    ∃ t, Requests streamReader (xs.flatten.take n) xs (.error ((),t)) := by
  induction xs generalizing n with
  | nil => simp at lt
  | cons x xs ih =>
    rw [List.flatten_cons] at lt ⊢
    by_cases smallRead : n < x.length
    · exact ⟨_,.fault (stream_short _ _ (by rw [List.length_take];omega))⟩
    · rw [List.length_append] at lt
      obtain ⟨t,h⟩ := ih (n-x.length) (by omega)
      rw [List.take_append,List.take_of_length_le (by omega : x.length ≤ n)]
      exact ⟨t,.more (supply_bytes x _) h⟩

theorem layer_short (w : WotsFrame) (n : Nat) (lt : n < 1024) :
    ∃ rest, stream_wots_layer Unit streamReader (keyed w.p) w.a.l w.a.t w.a.b
      w.digest (w.wire.take n) =
        ok (core.result.Result.Err (StreamVerifyError.Reader ()),rest) := by
  obtain ⟨t,h⟩ := read_prefix_failure w.frames n (by rw [frame_join,layer_size_bytes];exact lt)
  rw [frame_join] at h
  exact ⟨t,stream_wots_layer_correct Unit streamReader w _ _ h⟩

end Blincs.Direct
#print axioms Blincs.Direct.rust_wots_roundtrip
#print axioms Blincs.Direct.read_prefix_failure
#print axioms Blincs.Direct.layer_short
