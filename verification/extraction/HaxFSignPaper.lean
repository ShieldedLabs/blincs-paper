import HaxFSign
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
open blincs.few_time
open SlincsV2Prob.Capped

def signingSeries (k : Key) (x : Seed) : FSeries where
  sk := secretOf k
  p := k.publicSeed
  j := num .U32 (Selector.parse x).1
  hj := by
    have h := selector_j x
    rw [num_val _ _ (show (Selector.parse x).1 < 4294967296 by omega)]
    exact h
  idx i := num .U16 ((Selector.parse x).2 i)
  bound i := by
    have h := selector_slot x i
    rw [num_val _ _ (show (Selector.parse x).2 i < 65536 by omega)]
    exact h

theorem sign_j (k : Key) (x : Seed) :
    (signingSeries k x).j.val = (Selector.parse x).1 :=
  num_val _ _ (show (Selector.parse x).1 < 4294967296 by have := selector_j x;omega)

theorem sign_idx (k : Key) (x : Seed) (i : Fin 16) :
    ((signingSeries k x).idx i).val = (Selector.parse x).2 i :=
  num_val _ _ (show (Selector.parse x).2 i < 65536 by have := selector_slot x i;omega)

def forsSeed (k : Key) := forsLeafHashesOf suite k.publicSeed (suite.prfFors k.secret)
def forsKey (k : Key) := buildForsPkFromLeaves suite k.publicSeed (forsSeed k)

theorem signed_leaves (k : Key) (x : Seed) (i : Fin 16) :
    ((signingSeries k x).tree i).leaf = forsSeed k (Selector.parse x).1 i := by
  funext b
  have eq : bytesOf (signingSeries k x).sk.sk_seed = k.secret := input_value _
  simp only [FSeries.tree,FSign.leaf,FSign.raw,eq,sign_j]
  rfl

theorem signed_root (k : Key) (x : Seed) (i : Fin 16) :
    (signingSeries k x).frame.root i =
      buildForsTreeRootFromLeaves suite k.publicSeed (forsSeed k) (Selector.parse x).1 i := by
  change ((signingSeries k x).tree i).piece.root _ _ _ = _
  erw [piece_root ((signingSeries k x).tree i),FSign.root,signed_leaves]
  simp only [FSign.hash,FSeries.tree,sign_j]
  rfl

theorem signed_fors_key (k : Key) (x : Seed) :
    (signingSeries k x).frame.key = forsKey k (Selector.parse x).1 := by
  change Stream.mid (suite.forsQuad k.publicSeed (signingSeries k x).j.val) 0
    (signingSeries k x).frame.root = _
  rw [Stream.mid_ok _ suite.defNode,sign_j,forsKey,buildForsPkFromLeaves]
  exact congrArg (quadFold16 _ _) (congrArg List.ofFn (funext (signed_root k x)))

theorem sign_selection (k : Key) (r : Seed) (m : Msg) :
    Selector.parse (Runtime.selector k.publicSeed r m) = suite.hMsg k.publicSeed r m :=
  Selector.message_selector ..

end Blincs.Direct
#print axioms Blincs.Direct.sign_j
#print axioms Blincs.Direct.sign_idx
#print axioms Blincs.Direct.signed_leaves
#print axioms Blincs.Direct.signed_root
#print axioms Blincs.Direct.signed_fors_key
#print axioms Blincs.Direct.sign_selection
