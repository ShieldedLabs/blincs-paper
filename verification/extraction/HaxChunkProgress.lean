import HaxChunkStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


def WotsChunk.position (u : WotsChunk) (g : Roots) (s : Nat) (i : Fin 16) : Node :=
  chainIter (u.a.step u.p (u.chain i)) (u.cut i) (s-u.cut i) (nodeOf (nodes16 g i))

def WotsChunk.endpoint (u : WotsChunk) (g : Roots) (i : Fin 16) : Node :=
  chainIter (u.a.step u.p (u.chain i)) (cutPointOf suite u.msg (u.chain i))
    (verStepOf suite u.msg (u.chain i)) (nodeOf (nodes16 g i))

theorem position_start (u : WotsChunk) (g : Roots) : nodeOf ∘ nodes16 g = u.position g 0 := by
  funext i
  simp only [Function.comp_apply,WotsChunk.position,Nat.zero_sub,chainIter]

theorem position_end (u : WotsChunk) (g : Roots) :
    u.position g 4 = u.endpoint g := by
  funext i
  have h : 4 - u.cut i = verStepOf suite u.msg (u.chain i) := by
    unfold WotsChunk.cut cutPointOf
    have := verStepOf_le4 suite u.msg (u.chain i)
    omega
  rw [WotsChunk.position,h]
  rfl

theorem chunk_hash_step (u : WotsChunk) (s : Nat) (hs : s < 4) (g : Roots) (i : Fin 16) :
    nodeOf (u.nextBlock s g i) = u.a.step u.p (u.chain i) s (nodeOf (nodes16 g i)) := by
  have hc : (u.ctr s i).val = u.a.addr (u.chain i).val s :=
    num_val _ _ (wchain_bound _ _ _ (u.chain i).isLt hs)
  rw [WotsChunk.nextBlock,applyBlock,keyed,first_half,hc]
  rfl

theorem chunk_progress (u : WotsChunk) (s : Nat) (hs : s < 4) (first g r : Roots)
    (shape : nodeOf ∘ nodes16 g = u.position first s)
    (done : RestoredLanes u s g (u.lanes s 16) r) :
    nodeOf ∘ nodes16 r = u.position first (s+1) := by
  funext i
  have now : nodeOf (nodes16 g i) = u.position first s i := congrFun shape i
  simp only [Function.comp_apply,done i,lanes_mem]
  split
  · rename_i yes
    rw [chunk_hash_step u s hs,now,WotsChunk.position,WotsChunk.position,
      show s+1-u.cut i = s-u.cut i+1 by omega,chainIter_split,Nat.add_sub_of_le yes]
    rfl
  · rename_i no
    rw [now,WotsChunk.position,WotsChunk.position,show s-u.cut i = 0 by omega,
      show s+1-u.cut i = 0 by omega]

end Blincs.Direct
#print axioms Blincs.Direct.position_start
#print axioms Blincs.Direct.position_end
#print axioms Blincs.Direct.chunk_hash_step
#print axioms Blincs.Direct.chunk_progress
