import HaxTopLoop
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

def forsReads (sig : Imprint) :=
  (List.ofFn (fun i : Fin 16 =>
    (shortOf (sig.forsSk i)).val :: nodeReads ((sig.forsAuth i).map shortOf))).flatten

def signatureReads (sig : Imprint) :=
  (inputOf sig.rand).val :: (forsReads sig ++ treeReads sig)

theorem frame_fors_reads (p x : Seed) (sig : Imprint) (wf : sig.wellFormed) :
    (paperFors p x sig wf).frames = forsReads sig := by
  rw [ForsFrame.frames,ForsFrame.remaining,List.drop_zero,List.flatMap_def,List.map_ofFn]
  rfl

theorem hash_input (p b : Seed) (t : U64) :
    TreeHasher.compress_at (keyed p) (inputOf b).to_slice t =
      ok (inputOf (short p b.val t.val)) := by
  have h : (inputOf b).to_slice.val.length ≤ 64 := by rw [slice_val,(inputOf b).property];simp
  rw [TreeHasher.compress_at,ite_eq_left h,keyed,slice_val]
  have z : nativeBytes (inputOf b).val = b.val := congrArg Subtype.val (input_value b)
  simp only [z]

def sectionRoot (p x : Seed) (sig : Imprint) :=
  let (j,v) := Selector.parse x
  upperRoot p j sig (verifyForsPk suite p j v sig) [0,1,2]

theorem sections_paper (p : Seed) (msg : Msg) (sig : Imprint) :
    sectionRoot p (Runtime.selector p sig.rand msg) sig = verifyRoot suite p msg sig := by
  unfold sectionRoot verifyRoot
  rw [show Selector.parse (Runtime.selector p sig.rand msg) = suite.hMsg p sig.rand msg from
    Selector.message_selector ..]
  rfl

theorem after_message (M : Type) (f : InputReader S E) (p d : Seed) (r : Node)
    (sig : Imprint) (wf : sig.wellFormed) (s : S) (res : Except (E × S) S)
    (read : Requests f s (forsReads sig ++ treeReads sig) res) :
    let x := short p d.val tHMsgFin
    afterMessage M f (keyed p) (shortOf r) s (inputOf d) =
      observe res fun _ => ok (verdict E M (decide (sectionRoot p x sig = r))) := by
  let x := short p d.val tHMsgFin
  let w := paperFors p x sig wf
  obtain ⟨ctr,z,count,_⟩ := t_h_msg_fin_correct
  have select : parse_selector (inputOf x) = ok (w.indices,w.j) := by
    have q := paper_selector p (inputOf x) sig wf
    rw [input_value] at q
    exact q
  obtain ⟨c,coords,cj⟩ := make_table w.j w.bound
  simp only [afterMessage,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    bind_ok,z,hash_input,count,blake3_servil_core.Hash.as_bytes]
  erw [select,bind_ok,Aeneas.Std.uncurry,coords,bind_ok,Aeneas.Std.uncurry]
  rw [← frame_fors_reads p x sig wf] at read
  rcases request_split read with ⟨u,first,rest⟩|⟨e,u,bad,rfl⟩
  · have q := stream_fors_correct M f w s _ first
    have run := run_layers M f p c sig wf r w.key u res rest
    erw [q,bind_ok,Aeneas.Std.uncurry]
    simp only [proceed_ok]
    have jval : c.j.val = (Selector.parse x).1 := by rw [cj];exact paper_j p x sig wf
    have key : w.key = verifyForsPk suite p (Selector.parse x).1 (Selector.parse x).2 sig :=
      paper_fors_key p x sig wf
    rw [run,jval,key]
    rfl
  · have q := stream_fors_correct M f w s _ bad
    erw [q,bind_ok,Aeneas.Std.uncurry]
    simp only [proceed_err,observe]

end Blincs.Direct
#print axioms Blincs.Direct.frame_fors_reads
#print axioms Blincs.Direct.hash_input
#print axioms Blincs.Direct.sections_paper
#print axioms Blincs.Direct.after_message
