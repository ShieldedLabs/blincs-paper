import HaxSubLoop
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
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}

def SubJob.root (u : SubJob H) := merkleBuild u.f u.leaf H.val 0
def SubJob.path (u : SubJob H) := merkleAuth u.f u.leaf H.val u.target.val
def SubJob.auth (u : SubJob H) : Sibs H :=
  Array.from (u.path.map shortOf) (by rw [List.length_map,SubJob.path,merkleAuth,merkleAuthFrom_length])

theorem sub_root_bytes (u : SubJob H) :
    (u.stack (2^H.val)).state.root = shortOf u.root := by
  have := u.bound
  have x := built_root (H:=H) u.p u.a u.f (sub_contract u) (by omega) u.leaf
  rw [SubJob.root,← x,short_inverse]
  rfl

theorem sub_auth (u : SubJob H) (s : Sibs H) :
    u.siblings (2^H.val) s = u.auth := by
  have := u.bound
  apply Std.Array.ext
  rw [SubJob.auth,Array.from_val]
  exact recorded_auth u.p u.a u.f (sub_contract u) (by omega) u.leaf u.target s u.idx

theorem sub_count (h : Usize) (hh : h.val ≤ 14) :
    1#usize <<< h = ok (us (2^h.val)) := by
  have hv : us h.val = h := UScalar.eq_of_val_eq (usval _ (by omega))
  have e := heapShift h.val hh
  rw [hv] at e
  exact e

/-- All three outputs of the no_std compact signer subtree. The input
    signature area can contain arbitrary bytes. -/
theorem stream_subtree_compact_correct (u : SubJob H) (buf : Slice U8) (len : buf.val.length = 1024) :
    stream_subtree_compact H u.sk (engineFor u.p) u.l u.t u.base u.target u.d buf =
      ok ((shortOf u.root,u.auth),u.signed) := by
  have trace := sub_loop u buf len (Array.repeat H emptyNode)
  rw [subAt,sub_auth,show u.output 0 buf = buf by simp [SubJob.output]] at trace
  rw [stream_subtree_compact,sub_count H u.bound,bind_ok,stack_new_correct,bind_ok,new_buf,bind_ok,
    repeat_nodes,bind_ok]
  erw [trace,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  rw [MerkleStack.impl.root,bind_ok,sub_root_bytes]

theorem sub_wire (u : SubJob H) :
    u.signed.val = u.capture.wire ∧ u.auth.val = u.path.map shortOf := by
  rw [SubJob.signed,Slice.from_val,SubJob.auth,Array.from_val]
  exact ⟨rfl,rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.sub_root_bytes
#print axioms Blincs.Direct.sub_auth
#print axioms Blincs.Direct.sub_count
#print axioms Blincs.Direct.stream_subtree_compact_correct
#print axioms Blincs.Direct.sub_wire
