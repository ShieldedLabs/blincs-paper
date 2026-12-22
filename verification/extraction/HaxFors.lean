import HaxForsWire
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

theorem node_lengths (xs : List ShortBlock) :
    (xs.map fun y => y.val).map List.length = List.replicate xs.length 16 := by
  rw [List.map_map,List.map_eq_replicate_iff]
  exact fun y _ => y.property

theorem piece_lengths (xs : List ForsPiece) :
    (xs.flatMap ForsPiece.chunks).map List.length = List.replicate (12*xs.length) 16 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,ih,ForsPiece.chunks,List.map_cons,
      node_lengths,x.size,List.length_cons,Nat.mul_succ,Nat.add_comm,List.replicate_add]
    rw [x.secret.property]
    rfl

theorem fors_schedule (w : ForsFrame) :
    w.frames.map List.length = List.replicate 192 16 := by
  rw [ForsFrame.frames,ForsFrame.remaining,List.drop_zero,piece_lengths,List.length_ofFn]

theorem fors_size (w : ForsFrame) : w.wire.length = 3072 := by
  rw [ForsFrame.wire,List.length_flatten,fors_schedule]
  exact List.sum_replicate_nat ..

theorem fors_short (w : ForsFrame) (n : Nat) (lt : n < 3072) :
    ∃ rest, stream_fors Unit streamReader (keyed w.p) w.j w.indices (w.wire.take n) =
      ok (core.result.Result.Err (StreamVerifyError.Reader ()),rest) := by
  obtain ⟨t,h⟩ := read_prefix_failure w.frames n (by change n < w.wire.length;rw [fors_size];exact lt)
  exact ⟨t,stream_fors_correct Unit streamReader w _ _ h⟩

/-- The same translated indices that the Rust selector returns feed the
    FORS verifier. The 3,072 bytes are exactly the paper encoding. -/
theorem rust_fors_bytes (p : Seed) (u : Input) (s : Sig128 Node Seed) (wf : s.wellFormed)
    (tail : List U8) :
    let x := bytesOf u
    let idx := Selector.parse x
    (do
      let (v,j) ← parse_selector u
      stream_fors Unit streamReader (keyed p) j v ((forsEncoding s).map rustByte ++ tail)) =
        ok (core.result.Result.Ok (shortOf (verifyForsPk suite p idx.1 idx.2 s)),tail) := by
  let w := paperFors p (bytesOf u) s wf
  have h := stream_fors_correct Unit streamReader w _ _ (request_bytes w.frames tail)
  change stream_fors _ _ _ _ _ (w.wire ++ tail) = ok (core.result.Result.Ok (shortOf w.key),tail) at h
  unfold w at h
  rw [paper_fors_wire,paper_fors_key] at h
  simp only [paper_selector p u s wf,bind_ok,Aeneas.Std.uncurry]
  exact h

end Blincs.Direct
#print axioms Blincs.Direct.node_lengths
#print axioms Blincs.Direct.piece_lengths
#print axioms Blincs.Direct.fors_schedule
#print axioms Blincs.Direct.fors_size
#print axioms Blincs.Direct.fors_short
#print axioms Blincs.Direct.rust_fors_bytes
