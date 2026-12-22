import HaxSubAlign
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

def SubJob.publicLeaf (u : SubJob H) :=
  wotsPkDigitOblivious suite u.p (suite.prfWots (bytesOf u.sk.sk_seed)) ⟨u.l.val,u.hl⟩ u.t.val
def SubJob.parent (u : SubJob H) := suite.htNode u.p u.l.val u.t.val
def SubJob.fullIndex (u : SubJob H) := u.base.val+u.target.val

theorem aligned_result (u : SubJob H) (al : 2^H.val ∣ u.base.val) :
    u.root = merkleBuild u.parent u.publicLeaf H.val (u.base.val >>> H.val) ∧
    u.path = merkleAuth u.parent u.publicLeaf H.val u.fullIndex := by
  exact ⟨build_aligned u.parent u.publicLeaf u.base.val H.val 0 al,
    path_aligned u.parent u.publicLeaf u.base.val H.val u.target.val al⟩

def SubJob.signature (u : SubJob H) (c : Fin 64) :=
  chainIter (suite.wotsStep u.p u.l.val u.t.val u.fullIndex c.val)
    0 (cutPointOf suite (nodeOf u.d) c)
    (suite.prfWots (bytesOf u.sk.sk_seed) ⟨u.l.val,u.hl⟩ u.t.val u.fullIndex c)

theorem sub_signature (u : SubJob H) :
    nativeBytes u.signed.val = (List.ofFn fun c => (u.signature c).val).flatten := by
  have := u.idx
  have := u.room
  rw [(sub_wire u).1,capture_bytes]
  simp only [SubJob.capture,SubJob.atLeaf,WotsAt.layer,SubJob.signature,SubJob.fullIndex,
    num_val .U16 (u.base.val+u.target.val) (show u.base.val+u.target.val < 65536 by omega)]

/-- A full lower tree has offset zero. The cached upper subtree has
    height seven and an offset divisible by 128. Both are instances. -/
theorem subtree_paper (u : SubJob H) (al : 2^H.val ∣ u.base.val)
    (buf : Slice U8) (len : buf.val.length = 1024) :
    ∃ root path sig, stream_subtree_compact H u.sk (engineFor u.p) u.l u.t u.base u.target u.d buf =
      ok ((root,path),sig) ∧
      nodeOf root = merkleBuild u.parent u.publicLeaf H.val (u.base.val >>> H.val) ∧
      path.val.map nodeOf = merkleAuth u.parent u.publicLeaf H.val u.fullIndex ∧
      nativeBytes sig.val = (List.ofFn fun c => (u.signature c).val).flatten := by
  refine ⟨_,_,_,stream_subtree_compact_correct u buf len,?_,?_,sub_signature u⟩
  · rw [short_value,(aligned_result u al).1]
  rw [(sub_wire u).2,List.map_map,(aligned_result u al).2]
  simp only [Function.comp_def,short_value]
  exact List.map_id _

end Blincs.Direct
#print axioms Blincs.Direct.aligned_result
#print axioms Blincs.Direct.sub_signature
#print axioms Blincs.Direct.subtree_paper
