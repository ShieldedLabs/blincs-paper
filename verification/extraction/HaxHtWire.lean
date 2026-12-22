import HaxHtPath
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample SlincsV2EndToEnd

/-- A deterministic reader for the 16-byte request issued at every step.
    The reader reports a short final request without consuming it. -/
noncomputable def readBlocks : Read16 (List U8) Unit :=
  ⟨fun src buf =>
    if h : 16 ≤ src.length then
      let x : ShortBlock := Array.make 16#usize (src.take 16)
        (by rw [List.length_take,min_eq_left h];rfl)
      ok (core.result.Result.Ok (),src.drop 16,x.to_slice)
    else ok (core.result.Result.Err (),src,buf)⟩

def wire16 (xs : List ShortBlock) : List U8 := xs.flatMap (fun x => x.val)

theorem wire16_len (xs : List ShortBlock) : (wire16 xs).length = xs.length*16 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.val ++ wire16 xs).length = _
    rw [List.length_append,ih,x.property,List.length_cons,Nat.succ_mul];simp [Nat.add_comm]

theorem read_blocks_ok (xs : List ShortBlock) (tail : List U8) :
    Reads16 readBlocks (wire16 xs ++ tail) xs tail := by
  induction xs with
  | nil => exact .stop tail
  | cons x xs ih =>
    change Reads16 _ ((x.val ++ wire16 xs) ++ tail) _ _
    rw [List.append_assoc]
    apply Reads16.more _ ih
    intro buf
    have hx : x.val.length = 16 := x.property
    have l : 16 ≤ (x.val ++ (wire16 xs ++ tail)).length := by rw [List.length_append,hx];omega
    have take := List.take_left (l₁ := x.val) (l₂ := wire16 xs ++ tail)
    have drop := List.drop_left (l₁ := x.val) (l₂ := wire16 xs ++ tail)
    rw [hx] at take drop
    simp only [readBlocks,dite_eq_left l,drop]
    congr 4
    apply Aeneas.Std.Array.ext
    rw [Array.make_val,take]

theorem read_blocks_short (tail : List U8) (h : tail.length < 16) :
    Fails16 readBlocks tail () tail := by
  intro buf
  exact ⟨buf.to_slice,by simp only [readBlocks,dite_eq_right (Nat.not_le.mpr h)]⟩

theorem ht_path_bytes (p : Seed) (l : U8) (t : U32) (leaf : U16) (height : Usize)
    (cur : ShortBlock) (xs : List ShortBlock) (tail : List U8)
    (hl : l.val < 4) (ht : t.val < 2^22) (hi : leaf.val < 2^14) (hh : height.val ≤ 14)
    (n : xs.length = height.val) :
    ∃ out, stream_ht_path Unit readBlocks (keyed p) l t leaf height cur (wire16 xs ++ tail) =
       ok (core.result.Result.Ok out,tail) ∧
       nodeOf out = merkleEval (suite.htNode p l.val t.val) 0 leaf.val (nodeOf cur) (xs.map nodeOf) ∧
       (wire16 xs).length = height.val*16 := by
  obtain ⟨out,z,v⟩ := stream_ht_path_correct Unit readBlocks p l t leaf height cur
    (read_blocks_ok xs tail) n hl ht hi hh
  exact ⟨out,z,v,by rw [wire16_len,n]⟩

theorem ht_path_short (p : Seed) (l : U8) (t : U32) (leaf : U16) (height : Usize)
    (cur : ShortBlock) (xs : List ShortBlock) (tail : List U8)
    (hl : l.val < 4) (ht : t.val < 2^22) (hi : leaf.val < 2^14) (hh : height.val ≤ 14)
    (n : xs.length < height.val) (lt : tail.length < 16) :
    stream_ht_path Unit readBlocks (keyed p) l t leaf height cur (wire16 xs ++ tail) =
      ok (core.result.Result.Err (StreamVerifyError.Reader ()),tail) :=
  stream_ht_path_failed Unit readBlocks p l t leaf height cur () (read_blocks_ok xs tail)
    n (read_blocks_short tail lt) hl ht hi hh

end Blincs.Direct
#print axioms Blincs.Direct.wire16_len
#print axioms Blincs.Direct.read_blocks_ok
#print axioms Blincs.Direct.read_blocks_short
#print axioms Blincs.Direct.ht_path_bytes
#print axioms Blincs.Direct.ht_path_short
