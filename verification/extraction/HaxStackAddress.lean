import HaxStackDrive
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes
open ControlFlow
variable {S : Type}

def htAddress (l : U8) (t : U32) (base : Nat) : Address :=
  fun h i => num .U64 (tHtNode l.val t.val h ((base >>> h)+i))

def subHash (p : Seed) (l : U8) (t : U32) (base : Nat) : Cache.Hash Node :=
  fun h i => suite.htNode p l.val t.val h ((base >>> h)+i)

theorem ht_address (l : U8) (t : U32) (base h i : Nat)
    (hl : l.val < 4) (ht : t.val < 2^22) (hh : h < 16)
    (hu : (base >>> h)+i < 2^14) :
    t_ht_node l t (un8 h) (num .U16 ((base >>> h)+i)) = ok (htAddress l t base h i) ∧
      (htAddress l t base h i).val = tHtNode l.val t.val h ((base >>> h)+i) := by
  obtain ⟨ctr,e,v⟩ := ht_valid l t h _ hl ht hh hu
  have exact_ctr : ctr = htAddress l t base h i := num_same ctr _ v
  rw [← exact_ctr];exact ⟨e,v⟩

theorem subtree_contract (p : Seed) (l : U8) (t : U32) (base d : Nat)
    (hl : l.val < 4) (ht : t.val < 2^22) (bound : d ≤ 14) (room : base + 2^d ≤ 2^14) :
    ParentContract p (htAddress l t base) (subHash p l t base) d := by
  intro h rem i _ depth hi x y
  have b := Nat.shiftRight_le base h
  have lte : 2^rem ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  rw [(ht_address l t base h i hl ht (by omega) (by omega)).2];rfl

theorem top_contract (k : Key) :
    ParentContract k.publicSeed (htAddress 2#u8 0#u32 0) (Cache.hash k) 14 := by
  have e : subHash k.publicSeed 2#u8 0#u32 0 = Cache.hash k := by
    funext h i
    rw [subHash,Nat.zero_shiftRight,Nat.zero_add];rfl
  rw [← e]
  exact subtree_contract _ _ _ _ _ (by decide) (by decide) le_rfl (by decide)

def forsAddress (j : U32) (t : U8) : Address :=
  fun h i => num .U64 (tForsNode j.val t.val h i)

theorem fors_address (j : U32) (t : U8) (h i : Nat)
    (hj : j.val < 2^30) (ht : t.val < 16) (hh : h < 16) (hu : i < 2^11) :
    t_fors_node j t (un8 h) (num .U16 i) = ok (forsAddress j t h i) ∧
      (forsAddress j t h i).val = tForsNode j.val t.val h i := by
  have eh : (un8 h).val = h := num_val _ _ (show h < 256 by omega)
  have eu : (num .U16 i).val = i := num_val _ _ (show i < 65536 by omega)
  obtain ⟨w,z,r,_⟩ := t_fors_node_correct (BitVec.ofNat 30 j.val) (BitVec.ofNat 4 t.val)
    (BitVec.ofNat 4 (un8 h).val) (BitVec.ofNat 11 (num .U16 i).val)
  erw [widened j _ hj,widened t 4 ht,widened (un8 h) 4 (by rw [eh];exact hh),
    widened (num .U16 i) 11 (by rw [eu];exact hu)] at z
  simp only [BitVec.toNat_ofNat,eh,eu,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hu] at r
  have ew : w = forsAddress j t h i := num_same w _ r
  rw [← ew];exact ⟨z,r⟩

theorem fors_contract (p : Seed) (j : U32) (t : U8) (hj : j.val < 2^30) (ht : t.val < 16) :
    ParentContract p (forsAddress j t) (suite.forsNode p j.val t.val) 11 := by
  intro h rem i _ depth hi x y
  have u : i < 2^11 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  rw [(fors_address j t h i hj ht (by omega) u).2];rfl

theorem fors_stack_root (p : Seed) (j : U32) (t : U8) (hj : j.val < 2^30) (ht : t.val < 16)
    (leaf : Nat → Node) (w : WriteNode S) (hw : Responds w) (s : Nat → S) :
    ∃ m r, drive p (forsAddress j t) 11#usize leaf w s 2048 = ok m ∧
      MerkleStack.impl.root m = ok r ∧
      nodeOf r = merkleBuild (suite.forsNode p j.val t.val) leaf 11 0 :=
  drive_root p _ _ 11#usize (fors_contract p j t hj ht) (by simp) (by simp) leaf w hw s

end Blincs.Direct
#print axioms Blincs.Direct.ht_address
#print axioms Blincs.Direct.subtree_contract
#print axioms Blincs.Direct.top_contract
#print axioms Blincs.Direct.fors_address
#print axioms Blincs.Direct.fors_contract
#print axioms Blincs.Direct.fors_stack_root
