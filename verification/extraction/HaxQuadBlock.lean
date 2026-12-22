import HaxHtWire
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open BlincsViews

abbrev Roots := Std.Array ShortBlock 16#usize
abbrev Chunk := Buf 64#usize

def nodes16 (x : Roots) (i : Fin 16) : ShortBlock :=
  x.val[i.val]'(by rw [x.property];exact i.isLt)

theorem nodes_ok (x : Roots) : List.ofFn (nodes16 x) = x.val := by
  apply List.ext_getElem (by rw [List.length_ofFn,x.property];rfl)
  intro i h1 h2
  rw [List.getElem_ofFn]
  rfl

def block4 (a b c d : ShortBlock) : Chunk :=
  Array.make 64#usize (a.val ++ b.val ++ c.val ++ d.val) (by
    rw [List.length_append,List.length_append,List.length_append,
      a.property,b.property,c.property,d.property];rfl)

def group4 (x : Fin 16 → ShortBlock) (i : Fin 4) : Chunk :=
  block4 (x ⟨4*i.val,by omega⟩) (x ⟨4*i.val+1,by omega⟩)
    (x ⟨4*i.val+2,by omega⟩) (x ⟨4*i.val+3,by omega⟩)

theorem all4 (x : Fin 16 → ShortBlock) :
    wire16 (List.ofFn x) =
      (group4 x 0).val ++ ((group4 x 1).val ++ ((group4 x 2).val ++ (group4 x 3).val)) := by
  simp only [List.ofFn_succ,List.ofFn_zero,wire16,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,group4,block4,Array.make_val,List.append_assoc]
  rfl

theorem take_block (x : Chunk) (ys : List U8) :
    (x.val ++ ys).take 64 = x.val := by
  have l : x.val.length = 64 := x.property
  have z := List.take_left (l₁ := x.val) (l₂ := ys)
  rw [l] at z;exact z

theorem drop_block (x : Chunk) (ys : List U8) (n : Nat) :
    (x.val ++ ys).drop (64+n) = ys.drop n := by
  have l : x.val.length = 64 := x.property
  have z := List.drop_left (l₁ := x.val) (l₂ := ys)
  rw [l] at z
  rw [← List.drop_drop,z]

theorem chunks_four (s : Slice U8) (x : Fin 16 → ShortBlock)
    (v : s.val = wire16 (List.ofFn x)) (h : 0 < (64#usize).val) :
    chunks 64#usize s h = [group4 x 0,group4 x 1,group4 x 2,group4 x 3] := by
  have hs : s.val.length = 256 := by rw [v,wire16_len,List.length_ofFn]
  have l : (chunks 64#usize s h).length = 4 := by
    rw [chunks,List.length_ofFn,hs];rfl
  apply List.ext_getElem l
  intro j hj k
  simp only [chunks,List.getElem_ofFn]
  apply Aeneas.Std.Array.ext
  rw [Array.make_val,v,all4,show (64#usize).val = 64 by rfl]
  rw [l] at hj
  have r : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases r with rfl|rfl|rfl|rfl
  · exact take_block _ _
  · rw [show 1*64 = 64+0 by decide,drop_block,List.drop_zero]
    exact take_block _ _
  · rw [show 2*64 = 64+(64+0) by decide,drop_block,drop_block,List.drop_zero]
    exact take_block _ _
  · rw [show 3*64 = 64+(64+(64+0)) by decide,drop_block,drop_block,drop_block,List.drop_zero]
    exact List.take_of_length_le (by rw [(group4 x 3).property];exact le_rfl)

end Blincs.Direct
#print axioms Blincs.Direct.nodes_ok
#print axioms Blincs.Direct.all4
#print axioms Blincs.Direct.take_block
#print axioms Blincs.Direct.drop_block
#print axioms Blincs.Direct.chunks_four
