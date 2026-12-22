import HaxStackOnce
import HaxStackAddress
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

def pathFrom (es : List Emission) : Nat → Nat → Nat → List Node
  | _,0,_ => []
  | h,n+1,i => valuesAt h (i ^^^ 1) es ++ pathFrom es (h+1) n (i >>> 1)

variable {H : Usize}

theorem callback_path (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16) (leaf : Nat → Node)
    (h n i : Nat) (height : h+n = H.val) (bound : i < 2^n) :
    pathFrom (built p a H leaf (2^H.val)).events h n i = merkleAuthFrom f leaf h n i := by
  induction n generalizing h i with
  | zero => rfl
  | succ n ih =>
    have hi : i ^^^ 1 < 2^(H.val-h) := by
      rw [Cache.sibling,show H.val-h=n+1 by omega,Nat.pow_succ]
      rw [Nat.pow_succ] at bound
      split <;> omega
    rw [pathFrom,complete_once p a f contract limit leaf h _ (by omega) hi,Cache.sibling,
      Nat.shiftRight_eq_div_pow,ih (h+1) (i/2) (by omega) (by rw [Nat.pow_succ] at bound;omega),
      merkleAuthFrom]
    rfl

theorem fors_stack_path (p : Seed) (j : U32) (t : U8) (hj : j.val < 2^30) (ht : t.val < 16)
    (leaf : Nat → Node) (i : Fin 2048) :
    pathFrom (built p (forsAddress j t) 11#usize leaf 2048).events 0 11 i.val =
      merkleAuth (suite.forsNode p j.val t.val) leaf 11 i.val :=
  callback_path (H:=11#usize) p _ _ (fors_contract p j t hj ht) (by simp)
    leaf 0 11 i.val rfl i.isLt

theorem subtree_path (p : Seed) (l : U8) (t : U32) (base : Nat)
    (hl : l.val < 4) (ht : t.val < 2^22) (bound : H.val ≤ 14)
    (room : base + 2^H.val ≤ 2^14) (leaf : Nat → Node) (i : Fin (2^H.val)) :
    pathFrom (built p (htAddress l t base) H leaf (2^H.val)).events 0 H.val i.val =
      merkleAuth (subHash p l t base) leaf H.val i.val :=
  callback_path p _ _ (subtree_contract p l t base H.val hl ht bound room) (by omega)
    leaf 0 H.val i.val (Nat.zero_add _) i.isLt

theorem sub_root (p : Seed) (l : U8) (t : U32) (base : Nat)
    (hl : l.val < 4) (ht : t.val < 2^22) (pos : 0 < H.val) (bound : H.val ≤ 14)
    (room : base + 2^H.val ≤ 2^14) (leaf : Nat → Node)
    (w : WriteNode S) (hw : Responds w) (s : Nat → S) :
    ∃ m r, drive p (htAddress l t base) H leaf w s (2^H.val) = ok m ∧
      MerkleStack.impl.root m = ok r ∧
      nodeOf r = merkleBuild (subHash p l t base) leaf H.val 0 :=
  drive_root p _ _ H (subtree_contract p l t base H.val hl ht bound room) pos (by omega)
    leaf w hw s

end Blincs.Direct
#print axioms Blincs.Direct.callback_path
#print axioms Blincs.Direct.fors_stack_path
#print axioms Blincs.Direct.subtree_path
#print axioms Blincs.Direct.sub_root
