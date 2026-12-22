import HaxHtStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample blake3_servil_core throughput SlincsV2EndToEnd

variable {S E : Type}

theorem parent_path (p : Seed) (l t h i : Nat) (cur x : Node) (xs : List Node) :
    Stream.path (suite.htNode p l t) h i cur (x::xs) =
      Stream.path (suite.htNode p l t) (h+1) (i >>> 1) (parent p l t h i cur x) xs := by
  rw [Stream.path,parent]

theorem ht_prefix (M : Type) (f : Read16 S E) (p : Seed)
    (l : U8) (t : U32) (hl : l.val < 4) (ht : t.val < 2^22)
    {s u : S} {xs : List ShortBlock} (tr : Reads16 f s xs u)
    (it : Levels) (h i n : Nat) (cur sib : ShortBlock) (pair : Input)
    (g : levels h (xs.length+n) it) (hh : h+xs.length+n ≤ 14) (hi : i < 2^14) :
    ∃ it' out j prev old, levels (h+xs.length) n it' ∧
      stream_ht_path_loop M f it (keyed p) l t cur s (us i) sib pair =
      stream_ht_path_loop M f it' (keyed p) l t out u j prev old ∧
      nodeOf out = Stream.path (suite.htNode p l.val t.val) h i (nodeOf cur) (xs.map nodeOf) := by
  induction tr generalizing it h i cur sib pair with
  | stop s =>
    simp only [List.length_nil,Nat.zero_add] at g
    exact ⟨it,cur,us i,sib,pair,g,rfl,rfl⟩
  | @more s v u x xs b _ ih =>
    rw [List.length_cons,show xs.length+1+n = xs.length+n+1 by omega] at g
    rw [List.length_cons] at hh
    obtain ⟨it1,nt,g1⟩ := advance_step h (xs.length+n) it g (by omega)
    obtain ⟨pair1,cur1,step,z⟩ := ht_read M f s v p l t it it1 h i nt cur x sib pair (b sib)
      hl ht (by omega) hi
    obtain ⟨it2,out,j,prev,old,last,eq,val⟩ :=
      ih it1 (h+1) (i >>> 1) cur1 x pair1 g1 (by omega)
        (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hi)
    refine ⟨it2,out,j,prev,old,?_,?_,?_⟩
    · rw [List.length_cons,show h+(xs.length+1) = h+1+xs.length by omega]
      exact last
    · rw [← eq,stream_ht_path_loop,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok]
      rfl'
    · rw [val,z,List.map_cons,parent_path]

end Blincs.Direct
#print axioms Blincs.Direct.parent_path
#print axioms Blincs.Direct.ht_prefix
