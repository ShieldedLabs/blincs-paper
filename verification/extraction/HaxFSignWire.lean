import HaxFSignPaper
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 200000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}
open blincs.few_time
open SlincsV2Prob.Capped

def signedSeries (k : Key) (r : Seed) (m : Msg) :=
  signingSeries k (Runtime.selector k.publicSeed r m)

theorem signed_secret (k : Key) (r : Seed) (m : Msg) (i : Fin 16) :
    ((signedSeries k r m).tree i).opening = shortOf ((Cache.unsigned k r m).forsSk i) := by
  have e : bytesOf (signedSeries k r m).sk.sk_seed = k.secret := input_value _
  rw [FSign.opening,FSign.raw]
  simp only [FSeries.tree,e]
  simp only [signedSeries,sign_idx,sign_j,sign_selection]
  rfl

theorem signed_path (k : Key) (r : Seed) (m : Msg) (i : Fin 16) :
    ((signedSeries k r m).tree i).path = (Cache.unsigned k r m).forsAuth i := by
  rw [signedSeries,FSign.path,signed_leaves]
  simp only [FSign.hash,FSeries.tree,sign_idx,sign_j,sign_selection]
  rfl

theorem signed_wire (k : Key) (r : Seed) (m : Msg) :
    (signedSeries k r m).frame.wire = (forsEncoding (Cache.unsigned k r m)).map rustByte := by
  rw [← paper_fors_wire k.publicSeed (Runtime.selector k.publicSeed r m) _
    (Runtime.honest_shape k r m)]
  have eq : (signedSeries k r m).frame.piece =
      (paperFors k.publicSeed (Runtime.selector k.publicSeed r m) (Cache.unsigned k r m)
        (Runtime.honest_shape k r m)).piece := by
    funext i
    change ((signedSeries k r m).tree i).piece = _
    simp only [FSign.piece,signed_secret,signed_path,paperFors]
    rfl
  rw [ForsFrame.wire,ForsFrame.wire,ForsFrame.frames,ForsFrame.frames,
    ForsFrame.remaining,ForsFrame.remaining,eq]

theorem signed_selector (k : Key) (x : Input) :
    parse_selector x =
      ok ((signingSeries k (bytesOf x)).frame.indices,(signingSeries k (bytesOf x)).j) := by
  let s := signingSeries k (bytesOf x)
  obtain ⟨⟨a,j⟩,h,d,z⟩ := parse_selector_correct x
  have hj : j = s.j := UScalar.eq_of_val_eq (z.trans (sign_j k _).symm)
  have ha : a = s.frame.indices := by
    apply Std.Array.ext
    have val : a.val.map UScalar.val = s.frame.indices.val.map UScalar.val := by
      rw [d,ForsFrame.indices,Array.make_val,List.map_ofFn]
      congr 1
      exact funext fun i => (sign_idx k _ i).symm
    have inv := congrArg (List.map (num .U16)) val
    have iden : num .U16 ∘ (@UScalar.val .U16) = id := funext fun i => (num_same i _ rfl).symm
    simpa only [List.map_map,iden,List.map_id] using inv
  exact h.trans (by rw [ha,hj])

/-- A complete translated signing section. The exact FORS bytes, the
    public key fed into WOTS and the unchanged neighboring regions. -/
theorem fors_sign_paper (k : Key) (r : Seed) (m : Msg) (a : blincs.SignetId)
    (hk : nativeBytes a.bytes.val = keyGen k) (out : FrameBuf) :
    ∃ key signed,
      (do
        let (idx,j) ← parse_selector (inputOf (Runtime.selector k.publicSeed r m))
        fors_sign_compact (secretOf k) a j idx out) = ok (key,signed) ∧
      nodeOf key = forsKey k (suite.hMsg k.publicSeed r m).1 ∧
      signed.val = out.val.take 32 ++
        (forsEncoding (Cache.unsigned k r m)).map rustByte ++ out.val.drop 3104 := by
  let s := signedSeries k r m
  have hp := (signer_fields a k.publicSeed (Cache.top k) (hk.trans (Cache.key_ok k).symm)).1
  refine ⟨shortOf s.frame.key,putBytes out 32 s.frame.wire,?_,?_,?_⟩
  · rw [signed_selector k,input_value,bind_ok]
    exact fors_sign_compact_correct s a out hp
  · rw [short_value]
    unfold s signedSeries
    rw [signed_fors_key,sign_selection]
  rw [fors_record_region,signed_wire]

end Blincs.Direct
#print axioms Blincs.Direct.signed_secret
#print axioms Blincs.Direct.signed_path
#print axioms Blincs.Direct.signed_wire
#print axioms Blincs.Direct.signed_selector
#print axioms Blincs.Direct.fors_sign_paper
