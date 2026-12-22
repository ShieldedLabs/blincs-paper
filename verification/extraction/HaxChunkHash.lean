import HaxChunkView
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


noncomputable def hashFront (p : Seed) (x : Roots) (t : Counters16) (o : Roots)
    (n : Usize) : RustM Roots := do
  let a ← front x n
  let b ← front t n
  let (c,back) ← frontMut o n
  let y ← TreeHasher.compress_many_at_trunc16 (keyed p) a b c
  ok (back y)

def applyBlock (p : Seed) (x : ShortBlock) (t : U64) :=
  first16 ((keyed p).block x.val t)

theorem front_run (p : Seed) (x : Roots) (t : Counters16) (o : Roots) (n : Usize)
    (hn : n.val ≤ 16) :
    ∃ r, hashFront p x t o n = ok r ∧
      r.val.take n.val = List.zipWith (applyBlock p) (x.val.take n.val) (t.val.take n.val) := by
  obtain ⟨a,xa,ha⟩ := front_ok x n hn
  obtain ⟨b,tb,hb⟩ := front_ok t n hn
  obtain ⟨c,back,oc,hc,wb⟩ := front_mut o n hn
  have l : a.val.length = n.val := by
    rw [ha,List.length_take,x.property];exact min_eq_left hn
  have m : b.val.length = n.val := by
    rw [hb,List.length_take,t.property];exact min_eq_left hn
  have cond : ((16#usize).val = 16 ∨ (16#usize).val = 32 ∨ (16#usize).val = 64) ∧
      a.val.length = c.val.length ∧ b.val.length = c.val.length :=
    ⟨Or.inl rfl,l.trans hc.symm,m.trans hc.symm⟩
  have z : (List.zipWith (applyBlock p) a.val b.val).length = n.val := by
    rw [List.length_zipWith,l,m,min_self]
  obtain ⟨y,h,eq⟩ := checked_ok (List.zipWith (applyBlock p) a.val b.val) (by omega)
  have call : TreeHasher.compress_many_at_trunc16 (keyed p) a b c = ok y := by
    rw [TreeHasher.compress_many_at_trunc16,ite_eq_left cond];exact h
  refine ⟨back y,?_,?_⟩
  · simp only [hashFront,xa,tb,oc,bind_ok,Aeneas.Std.uncurry,call]
  · rw [wb _ (by rw [eq,z]),eq,ha,hb]

def WotsChunk.nextBlock (u : WotsChunk) (s : Nat) (g : Roots) (i : Fin 16) :=
  applyBlock u.p (nodes16 g i) (u.ctr s i)

def Hashed (u : WotsChunk) (s : Nat) (g : Roots) (lanes : List (Fin 16))
    (idx : ShortBlock) (o : Roots) :=
  ∀ (k : Nat) (i : Fin 16), lanes[k]? = some i →
    idx.val[k]? = some (un8 i.val) ∧ o.val[k]? = some (u.nextBlock s g i)

theorem hash_gathered (u : WotsChunk) (s : Nat) (g : Roots) (z : List (Fin 16))
    (x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (n : Usize)
    (h : Gathered u s g z x t idx) (hn : n.val = z.length) (lt : z.length ≤ 16) :
    ∃ r, hashFront u.p x t o n = ok r ∧ Hashed u s g z idx r := by
  obtain ⟨r,rn,hr⟩ := front_run u.p x t o n (by omega)
  refine ⟨r,rn,?_⟩
  intro k i e
  have lk : k < n.val := by rw [hn];exact (List.getElem?_eq_some_iff.mp e).choose
  obtain ⟨hx,ht,hi⟩ := h k i e
  refine ⟨hi,?_⟩
  rw [← List.getElem?_take_of_lt lk,hr,List.getElem?_zipWith,List.getElem?_take_of_lt lk,
    List.getElem?_take_of_lt lk,hx,ht]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.front_run
#print axioms Blincs.Direct.hash_gathered
