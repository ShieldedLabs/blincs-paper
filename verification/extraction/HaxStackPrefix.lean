import HaxStackSpec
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

structure Built (H : Usize) where
  state : MerkleStack H
  events : List Emission

variable {H : Usize}

def initialStack (H : Usize) : Built H :=
  ⟨⟨Array.repeat H emptyNode,emptyNode⟩,[]⟩

def extendStack (p : Seed) (a : Address) (b : Built H) (i : Usize) (leaf : ShortBlock) : Built H :=
  ⟨changed p a b.state i leaf,b.events ++ (changeStack p a b.state i leaf).events⟩

def built (p : Seed) (a : Address) (H : Usize) (leaf : Nat → Node) : Nat → Built H
  | 0 => initialStack H
  | k+1 => extendStack p a (built p a H leaf k) (us k) (shortOf (leaf k))

def Tracks (b : Built H) (s : Stack.Frames Node H.val) : Prop :=
  Fits b.state.slots.val b.state.root H.val s ∧
  ∀ h u, h ≤ H.val → replayAt b.events h u none = Stack.lookup H.val s h u

theorem blank_slots (n : Nat) (x : ShortBlock) :
    Fits (List.replicate n x) x n (Stack.blank (nodeOf x) n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,Stack.blank,fits_cons]
    exact ⟨rfl,ih⟩

theorem blank_read (n : Nat) (x : Node) (h i : Nat) :
    Stack.lookup n (Stack.blank x n) h i = none := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases h with
    | zero => rfl
    | succ h => rw [Stack.blank,Stack.lookup];exact ih h

theorem initial_tracks (H : Usize) :
    Tracks (initialStack H) (Stack.blank (nodeOf emptyNode) H.val) := by
  constructor
  · simp only [initialStack,Array.repeat_val]
    exact blank_slots _ _
  · intro h u _
    rw [blank_read];rfl

theorem extend_tracks (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (b : Built H) (s : Stack.Frames Node H.val) (prev : Tracks b s)
    (k : Nat) (hk : k < 2^H.val) (x : Node) :
    Tracks (extendStack p a b (us k) (shortOf x)) (Stack.push f H.val 0 k x s) := by
  have small : k < 2^32 := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))
  have t := slot_agreement p a f H.val contract limit H.val 0#usize (us k)
    (by simp) (by rw [usval k small];exact hk)
    b.state.slots.val b.state.root (shortOf x) s prev.1
  rw [show (0#usize).val = 0 by rfl,usval k small,short_value] at t
  constructor
  · simp only [extendStack,(changed_data ..).1,(changed_data ..).2]
    exact t.1
  · intro h u hh
    simp only [extendStack,replay_append,prev.2 h u hh]
    simpa only [changeStack,Nat.zero_add] using t.2 h u hh

theorem built_tracks (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) (k : Nat) (hk : k ≤ 2^H.val) :
    Tracks (built p a H leaf k) (Stack.stack f leaf (nodeOf emptyNode) H.val k) := by
  induction k with
  | zero => exact initial_tracks H
  | succ k ih =>
    rw [built,Stack.stack,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact extend_tracks p a f contract limit _ _ (ih (by omega)) k hk (leaf k)

theorem built_prefix (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) (k : Nat) (hk : k ≤ 2^H.val) (h u : Nat) (hh : h ≤ H.val) :
    replayAt (built p a H leaf k).events h u none =
      if u < k / 2^h then some (merkleBuild f leaf h u) else none := by
  rw [(built_tracks p a f contract limit leaf k hk).2 h u hh]
  rw [Stack.lookup_of_ready f leaf H.val 0 k _ (Stack.invariant _ _ _ _ _ hk) h u hh,Nat.zero_add]

theorem built_root (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) :
    nodeOf (built p a H leaf (2^H.val)).state.root = merkleBuild f leaf H.val 0 := by
  rw [(built_tracks p a f contract limit leaf _ le_rfl).1.2,Stack.root_ok]

end Blincs.Direct
#print axioms Blincs.Direct.blank_slots
#print axioms Blincs.Direct.blank_read
#print axioms Blincs.Direct.initial_tracks
#print axioms Blincs.Direct.extend_tracks
#print axioms Blincs.Direct.built_tracks
#print axioms Blincs.Direct.built_prefix
#print axioms Blincs.Direct.built_root
