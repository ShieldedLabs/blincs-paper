import HaxStackPrefix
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

/-- Explicit driver over the translated constructor and push method.
    The leaf producer and address closure are parameters. -/
noncomputable def drive (p : Seed) (a : Address) (H : Usize) (leaf : Nat → Node)
    (w : WriteNode S) (s : Nat → S) : Nat → RustM (MerkleStack H)
  | 0 => MerkleStack.new H
  | k+1 => do
    let m ← drive p a H leaf w s k
    MerkleStack.push (counterCall a) w m (engineFor p) (us k) (shortOf (leaf k)) () (s k)

/-- Replay the pure schedule, starting each push with its supplied closure. -/
def play (p : Seed) (a : Address) (H : Usize) (leaf : Nat → Node)
    (w : WriteNode S) (s : Nat → S) : Nat → RustM Unit
  | 0 => ok ()
  | k+1 => do
    let _ ← play p a H leaf w s k
    let b := built p a H leaf k
    withVisits w (changeStack p a b.state (us k) (shortOf (leaf k))).events (s k) ()

theorem drive_exact (p : Seed) (a : Address) (H : Usize) (lo : 0 < H.val) (hi : H.val ≤ 16)
    (leaf : Nat → Node) (w : WriteNode S) (s : Nat → S) (k : Nat) :
    drive p a H leaf w s k = (do
      let _ ← play p a H leaf w s k
      ok (built p a H leaf k).state) := by
  induction k with
  | zero =>
    simp only [drive,stack_new_correct,play,bind_ok,built,initialStack]
  | succ k ih =>
    rw [drive,ih,play]
    erw [Aeneas.Std.bind_assoc,Aeneas.Std.bind_assoc]
    congr 1
    funext u
    erw [bind_ok,push_correct _ _ _ _ _ _ _ lo hi]
    exact (visits_bind w _ _ () _ _ (by rfl)).symm

def Responds (w : WriteNode S) := ∀ s e, ∃ t, w.call_mut s e = ok ((),t)

theorem visits_ok {A : Type} (w : WriteNode S) (hw : Responds w) (es : List Emission)
    (s : S) (v : A) : withVisits w es s v = ok v := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t,ec⟩ := hw s e
    simp only [withVisits,ec,bind_ok,ih]
    rfl

theorem play_ok (p : Seed) (a : Address) (H : Usize) (leaf : Nat → Node)
    (w : WriteNode S) (hw : Responds w) (s : Nat → S) (k : Nat) :
    play p a H leaf w s k = ok () := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [play,ih,bind_ok,visits_ok w hw]

theorem drive_ok (p : Seed) (a : Address) (H : Usize) (lo : 0 < H.val) (hi : H.val ≤ 16)
    (leaf : Nat → Node) (w : WriteNode S) (hw : Responds w) (s : Nat → S) (k : Nat) :
    drive p a H leaf w s k = ok (built p a H leaf k).state := by
  rw [drive_exact p a H lo hi,play_ok _ _ _ _ w hw]
  erw [bind_ok]

theorem drive_root (p : Seed) (a : Address) (f : Cache.Hash Node) (H : Usize)
    (contract : ParentContract p a f H.val) (lo : 0 < H.val) (hi : H.val ≤ 16)
    (leaf : Nat → Node) (w : WriteNode S) (hw : Responds w) (s : Nat → S) :
    ∃ m r, drive p a H leaf w s (2^H.val) = ok m ∧
      MerkleStack.impl.root m = ok r ∧ nodeOf r = merkleBuild f leaf H.val 0 :=
  ⟨_,_,drive_ok p a H lo hi leaf w hw s _,stack_root_correct _,built_root p a f contract hi leaf⟩

end Blincs.Direct
#print axioms Blincs.Direct.drive_exact
#print axioms Blincs.Direct.visits_ok
#print axioms Blincs.Direct.play_ok
#print axioms Blincs.Direct.drive_ok
#print axioms Blincs.Direct.drive_root
