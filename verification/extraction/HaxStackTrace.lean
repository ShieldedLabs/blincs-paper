import HaxStackPush
import BlincsStack
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

def writtenAt (h i : Nat) (old : Option Node) (e : Emission) :=
  if e.1.val = h ∧ e.2.1.val = i then some (nodeOf e.2.2) else old

def replayAt (es : List Emission) (h i : Nat) (prev : Option Node) :=
  es.foldl (writtenAt h i) prev

theorem replay_append (es fs : List Emission) (h i : Nat) (prev : Option Node) :
    replayAt (es++fs) h i prev = replayAt fs h i (replayAt es h i prev) := by
  rw [replayAt,List.foldl_append];rfl

theorem next_level_val (h : Usize) (h0 : h.val ≤ 16) :
    (nextLevel h).val = h.val+1 := usval _ (by omega)

theorem events_bound (p : Seed) (a : Address) (r : ShortBlock)
    (xs : List ShortBlock) (h i : Usize) (x : ShortBlock) (limit : h.val+xs.length ≤ 16) :
    ∀ e ∈ (pushSlots p a r xs h i x).events, h.val ≤ e.1.val ∧ e.1.val ≤ h.val+xs.length := by
  induction xs generalizing h i x with
  | nil => simp [pushSlots]
  | cons y ys ih =>
    simp only [List.length_cons] at limit
    rw [pushSlots]
    split
    · simp
    · intro e g
      simp only [List.mem_cons] at g
      rcases g with rfl | tail
      · exact ⟨le_rfl,Nat.le_add_right ..⟩
      · have v := next_level_val h (by omega)
        have t := ih (nextLevel h) (upIndex i) (mergeAt p a (nextLevel h) i y x) (by omega) e tail
        rw [List.length_cons];omega

theorem events_increasing (p : Seed) (a : Address) (r : ShortBlock)
    (xs : List ShortBlock) (h i : Usize) (x : ShortBlock) (limit : h.val+xs.length ≤ 16) :
    (pushSlots p a r xs h i x).events.Pairwise (fun e f => e.1.val < f.1.val) := by
  induction xs generalizing h i x with
  | nil => simp [pushSlots]
  | cons y ys ih =>
    simp only [List.length_cons] at limit
    rw [pushSlots]
    split
    · simp
    · have v := next_level_val h (by omega)
      have l : (nextLevel h).val+ys.length ≤ 16 := by omega
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih _ _ _ l⟩
      intro e g
      have t := events_bound p a r ys (nextLevel h) (upIndex i)
        (mergeAt p a (nextLevel h) i y x) l e g
      change h.val < e.1.val
      omega

theorem earlier_untouched (p : Seed) (a : Address) (r : ShortBlock)
    (xs : List ShortBlock) (h i : Usize) (x : ShortBlock) (limit : h.val+xs.length ≤ 16)
    (l u : Nat) (lt : l < h.val) (prev : Option Node) :
    replayAt (pushSlots p a r xs h i x).events l u prev = prev := by
  have high := events_bound p a r xs h i x limit
  generalize (pushSlots p a r xs h i x).events = es at *
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ge := (high e List.mem_cons_self).1
    have ne : e.1.val ≠ l := by omega
    simp only [replayAt,List.foldl_cons,writtenAt,ne,false_and,ite_false]
    exact ih (fun y hy => high y (List.mem_cons_of_mem _ hy))

def frameSlots : (n : Nat) → Stack.Frames Node n → List Node
  | 0, _ => []
  | n+1, (f,t) => f.pending :: frameSlots n t

def Fits (xs : List ShortBlock) (r : ShortBlock) (n : Nat) (frames : Stack.Frames Node n) : Prop :=
  xs.map nodeOf = frameSlots n frames ∧ nodeOf r = Stack.peek n frames

theorem frame_len (n : Nat) (frames : Stack.Frames Node n) :
    (frameSlots n frames).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Stack.Frame Node × Stack.Frames Node n at frames
    rcases frames with ⟨f,t⟩
    rw [frameSlots,List.length_cons,ih]

theorem Fits.len {xs : List ShortBlock} {r : ShortBlock} {n : Nat}
    {frames : Stack.Frames Node n} (fit : Fits xs r n frames) :
    xs.length = n := by
  rw [← List.length_map (f:=nodeOf),fit.1,frame_len]

end Blincs.Direct
#print axioms Blincs.Direct.replay_append
#print axioms Blincs.Direct.next_level_val
#print axioms Blincs.Direct.events_bound
#print axioms Blincs.Direct.events_increasing
#print axioms Blincs.Direct.earlier_untouched
#print axioms Blincs.Direct.frame_len
#print axioms Blincs.Direct.Fits.len
