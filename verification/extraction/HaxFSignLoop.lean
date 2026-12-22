import HaxFSignRoots
import HaxFSignConst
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

noncomputable def treeAt (s : FSeries) (out : FrameBuf) (n : Nat) (it : SharedIt U16) :=
  fors_sign_compact_loop0 emptyNode it s.sk s.j (s.out out n) (engineFor s.p) (s.roots n)

theorem tree_next (s : FSeries) (out : FrameBuf) (i : Fin 16)
    (it j : SharedIt U16) (cnt : it.count.val = i.val)
    (nt : sharedNext U16 it = ok (some (it.count,s.idx i),j)) :
    treeAt s out i.val it = treeAt s out (i.val+1) j := by
  obtain ⟨v,mul,add⟩ := fors_record_base s it.count i cnt
  let w := Array.repeat 4#usize emptyNode
  have q := init_quad (s.tree i) (s.out out i.val) w w
  unfold sharedNext at nt
  rw [treeAt,fors_sign_compact_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0.body]
  erw [nt,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [n8 it.count (by omega),cnt,bind_ok,core.result.Result.expect,bind_ok,zext_leaf,bind_ok,
    fors_records,bind_ok,mul,bind_ok,fors_offset,bind_ok,add,bind_ok,stack_new_correct,bind_ok,
    repeat_nodes,bind_ok,bind_ok,fors_quads,bind_ok,q,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [MerkleStack.impl.root,sign_root,bind_ok,put_root s i it.count cnt,bind_ok,
    series_output,bind_ok]
  rfl'

theorem tree_stop (s : FSeries) (out : FrameBuf) (it j : SharedIt U16)
    (nt : sharedNext U16 it = ok (none,j)) :
    treeAt s out 16 it = ok (s.out out 16,s.roots 16) := by
  unfold sharedNext at nt
  rw [treeAt,fors_sign_compact_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0.body]
  erw [nt,bind_ok,bind_ok]

theorem sign_trees (s : FSeries) (out : FrameBuf) :
    fors_sign_compact_loop0 emptyNode (sharedIt s.frame.indices.to_slice) s.sk s.j out
      (engineFor s.p) (Array.repeat 16#usize emptyNode) = ok (s.out out 16,s.roots 16) := by
  have xs : s.frame.indices.to_slice.val = List.ofFn s.idx := by
    rw [arr_val,ForsFrame.indices,Array.make_val];rfl
  have h := shared_all (by decide : 16 < 2^32) s.idx _ xs (treeAt s out)
    _ (tree_next s out) (tree_stop s out)
  have init : s.out out 0 = out := put_empty out 32 (by decide)
  rw [treeAt,init,roots_empty] at h
  exact h

end Blincs.Direct
#print axioms Blincs.Direct.tree_next
#print axioms Blincs.Direct.tree_stop
#print axioms Blincs.Direct.sign_trees
