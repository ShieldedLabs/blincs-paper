import HaxTopPath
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

theorem layer_height (i : Fin 3) : htHeight i ≤ 14 := by
  rcases i with ⟨i,h⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [htHeight]

theorem layer_bounds (j : U32) (h : j.val < 2^30) (i : Fin 3) :
    htTree j.val i < 2^22 ∧ htLeaf j.val i < 2^14 := by
  obtain ⟨e,t,l⟩ := Selector.coords_ok j.bv h i
  rw [e] at t l
  exact ⟨t,lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (layer_height i))⟩

/-- Both coordinate arrays are the actual output of ht_coords. -/
structure LayerTable where
  j : U32
  bound : j.val < 2^30
  trees : TreeNos
  leaves : Leaves
  treeEq : trees.val.map UScalar.val = List.ofFn (htTree j.val)
  leafEq : leaves.val.map UScalar.val = List.ofFn (htLeaf j.val)

def LayerTable.addr (c : LayerTable) (i : Fin 3) : WotsAt :=
  let b := layer_bounds c.j c.bound i
  { l := un8 i.val
    t := un32 (htTree c.j.val i)
    b := num .U16 (htLeaf c.j.val i)
    hl := by rw [num_val _ _ (show i.val < 256 by omega)];exact i.isLt
    ht := by rw [num_val _ _ (show htTree c.j.val i < 2^32 by omega)];exact b.1
    hb := by rw [num_val _ _ (show htLeaf c.j.val i < 2^16 by omega)];exact b.2 }

theorem layer_addr (c : LayerTable) (i : Fin 3) :
    (c.addr i).layer = i ∧ (c.addr i).t.val = htTree c.j.val i ∧ (c.addr i).b.val = htLeaf c.j.val i := by
  have b := layer_bounds c.j c.bound i
  exact ⟨Fin.ext (num_val .U8 _ (show i.val < 256 by omega)),
    num_val .U32 _ (show htTree c.j.val i < 2^32 by omega),
    num_val .U16 _ (show htLeaf c.j.val i < 2^16 by omega)⟩

theorem coordinate_at {t : UScalarTy} (a : Std.Array (UScalar t) 3#usize)
    (fn : Fin 3 → Nat) (h : a.val.map UScalar.val = List.ofFn fn)
    (i : Fin 3) (k : Usize) (hk : k.val = i.val) :
    Array.index_usize a k = ok (num t (fn i)) := by
  apply read_cell
  rw [hk,List.getElem?_eq_getElem (by rw [a.property];exact i.isLt)]
  congr 1
  apply num_same
  have g := congrArg (fun l => l[i.val]?) h
  simp only [List.getElem?_map,List.getElem?_eq_getElem (by rw [a.property];exact i.isLt : i.val < a.val.length),
    Option.map_some,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact i.isLt : i.val < (List.ofFn fn).length),
    List.getElem_ofFn,Option.some.injEq] at g
  exact g

theorem layer_read (c : LayerTable) (i : Fin 3) (k : Usize) (hk : k.val = i.val) :
    Array.index_usize c.trees k = ok (c.addr i).t ∧
    Array.index_usize c.leaves k = ok (c.addr i).b :=
  ⟨coordinate_at _ _ c.treeEq i k hk,coordinate_at _ _ c.leafEq i k hk⟩

theorem make_table (j : U32) (h : j.val < 2^30) :
    ∃ c : LayerTable, ht_coords j = ok (c.trees,c.leaves) ∧ c.j = j := by
  obtain ⟨⟨a,b⟩,eq,t,l⟩ := ht_coords_correct j h
  exact ⟨⟨j,h,a,b,t,l⟩,eq,rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.layer_height
#print axioms Blincs.Direct.layer_bounds
#print axioms Blincs.Direct.layer_addr
#print axioms Blincs.Direct.coordinate_at
#print axioms Blincs.Direct.layer_read
#print axioms Blincs.Direct.make_table
