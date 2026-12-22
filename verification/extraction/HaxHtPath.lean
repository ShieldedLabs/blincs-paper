import HaxHtPrefix
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample SlincsV2EndToEnd

variable {S E : Type}

theorem ht_start (M : Type) (f : Read16 S E) (p : Seed) (l : U8) (t : U32)
    (leaf : U16) (height : Usize) (cur : ShortBlock) (s : S) :
    stream_ht_path M f (keyed p) l t leaf height cur s =
      stream_ht_path_loop M f ⟨1#usize,us height.val,false⟩ (keyed p) l t cur s (us leaf.val)
        (Array.repeat 16#usize 0#u8) (Array.repeat 32#usize 0#u8) := by
  have g : us height.val = height := (num_same height _ rfl).symm
  simp only [stream_ht_path,zext_leaf,bind_ok,new_buf,core.ops.range.RangeInclusive.new,g]

theorem stream_ht_path_correct (M : Type) (f : Read16 S E) (p : Seed) (l : U8) (t : U32)
    (leaf : U16) (height : Usize) (cur : ShortBlock) {s u : S} {xs : List ShortBlock}
    (tr : Reads16 f s xs u) (n : xs.length = height.val)
    (hl : l.val < 4) (ht : t.val < 2^22) (hi : leaf.val < 2^14) (hh : height.val ≤ 14) :
    ∃ out, stream_ht_path M f (keyed p) l t leaf height cur s =
      ok (core.result.Result.Ok out,u) ∧
      nodeOf out = merkleEval (suite.htNode p l.val t.val) 0 leaf.val (nodeOf cur) (xs.map nodeOf) := by
  obtain ⟨it,out,j,prev,old,last,eq,val⟩ := ht_prefix M f p l t hl ht tr
    ⟨1#usize,us height.val,false⟩ 0 leaf.val 0 cur (Array.repeat 16#usize 0#u8)
    (Array.repeat 32#usize 0#u8) (by rw [n];exact initial_levels _) (by omega) hi
  refine ⟨out,?_,val.trans (Stream.path_ok ..)⟩
  rw [ht_start,eq,stream_ht_path_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  erw [ht_stop M f u p l t it _ last out prev j old,bind_ok]

theorem stream_ht_path_failed (M : Type) (f : Read16 S E) (p : Seed) (l : U8) (t : U32)
    (leaf : U16) (height : Usize) (cur : ShortBlock) {s v u : S} {xs : List ShortBlock}
    (e : E) (tr : Reads16 f s xs v) (n : xs.length < height.val) (bad : Fails16 f v e u)
    (hl : l.val < 4) (ht : t.val < 2^22) (hi : leaf.val < 2^14) (hh : height.val ≤ 14) :
    stream_ht_path M f (keyed p) l t leaf height cur s =
      ok (core.result.Result.Err (StreamVerifyError.Reader e),u) := by
  let k := height.val - xs.length - 1
  have len : xs.length+(k+1) = height.val := by unfold k;omega
  obtain ⟨it,out,j,prev,old,last,eq,_⟩ := ht_prefix M f p l t hl ht tr
    ⟨1#usize,us height.val,false⟩ 0 leaf.val (k+1) cur (Array.repeat 16#usize 0#u8)
    (Array.repeat 32#usize 0#u8) (by rw [len];exact initial_levels _) (by omega) hi
  obtain ⟨it',nt,_⟩ := advance_step _ _ _ last (by omega)
  rw [ht_start,eq,stream_ht_path_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  erw [ht_reader_error M f v u p l t it it' _ nt out prev j old e bad,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.ht_start
#print axioms Blincs.Direct.stream_ht_path_correct
#print axioms Blincs.Direct.stream_ht_path_failed
