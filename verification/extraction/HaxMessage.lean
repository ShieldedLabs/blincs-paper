import HaxSelector
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample Capped SlincsV2EndToEnd

def encode (b : Seed) : Input :=
  Array.make 32#usize (b.val.map fun u => (⟨u.toBitVec⟩ : U8))
    (by rw [List.length_map,b.property];simp)

theorem encode_ok (b : Seed) : bytesOf (encode b) = b := by
  apply Subtype.ext
  change (encode b).val.map (fun a => a.val.toUInt8) = _
  unfold encode
  rw [Array.make_val,List.map_map]
  suffices h : ((fun a : U8 => a.val.toUInt8) ∘ fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) = id by
    rw [h,List.map_id]
  funext u
  change u.toNat.toUInt8 = u
  simp

theorem selector_and_coords (b : Seed) :
    ∃ v c, blincs_verify.parse_selector (encode b) = ok v ∧
      blincs_verify.ht_coords v.2 = ok c ∧
      v.2.val = (Selector.parse b).1 ∧
      v.1.val.map UScalar.val = List.ofFn (Selector.parse b).2 ∧
      c.1.val.map UScalar.val = List.ofFn (htTree (Selector.parse b).1) ∧
      c.2.val.map UScalar.val = List.ofFn (htLeaf (Selector.parse b).1) := by
  obtain ⟨v,hv,hf,hj⟩ := parse_selector_correct (encode b)
  rw [encode_ok] at hj hf
  have small : v.2.val < 2^30 := by
    rw [hj,Selector.parse_ok]; exact Nat.mod_lt _ (by decide)
  obtain ⟨c,hc,h1,h2⟩ := ht_coords_correct v.2 small
  rw [hj] at h1 h2
  exact ⟨v,c,hv,hc,hj,hf,h1,h2⟩

/-- The input here is the selector digest of the Lean hash suite.
    There is no assumption of Rust hash equivalence in the proof. -/
theorem from_message (p r : Seed) (m : Msg) :
    let b := short p (digest (short p r.val SlincsV2S1.tKMsg) m.val).val SlincsV2S1.tHMsgFin
    let s := suite.hMsg p r m
    ∃ v c, blincs_verify.parse_selector (encode b) = ok v ∧
      blincs_verify.ht_coords v.2 = ok c ∧ v.2.val = s.1 ∧
      v.1.val.map UScalar.val = List.ofFn s.2 ∧
      c.1.val.map UScalar.val = List.ofFn (htTree s.1) ∧
      c.2.val.map UScalar.val = List.ofFn (htLeaf s.1) := by
  dsimp only
  rw [← Selector.message_selector]
  apply selector_and_coords
end Blincs.Direct
#print axioms Blincs.Direct.encode_ok
#print axioms Blincs.Direct.selector_and_coords
#print axioms Blincs.Direct.from_message
