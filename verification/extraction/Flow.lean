import Std

/-!
An executable control-flow certificate for the two bounded reader loops.
The interpretation of each straight-line fragment and switch can change state
and fail. The state includes callback effects. No algebraic law on fragments
is required. Both fallthrough and a break targeting an enclosing loop matter.
-/
namespace Blincs.Flow

inductive Exit where
  | fall | ret | brk | outer | again
  deriving DecidableEq

inductive Code where
  | atom (key : Nat) (rest : Code)
  | branch (key : Nat) (left right : Code)
  | done (e : Exit)
  | trap

structure Ops (S : Type) where
  act : Nat → S → Option S
  test : Nat → S → Option (Bool × S)

variable {S : Type} (I : Ops S)
open Code Exit

def eval : Code → S → Option (Exit × S)
  | .atom i c, s => (I.act i s).bind (eval c)
  | .branch i l r, s => (I.test i s).bind fun (b,t) => if b then eval l t else eval r t
  | .done e, s => some (e,s)
  | .trap, _ => none

def sub (k : Exit → Code) : Code → Code
  | .atom i rest => .atom i (sub k rest)
  | .branch i l r => .branch i (sub k l) (sub k r)
  | .done e => k e
  | .trap => .trap

theorem eval_sub (k : Exit → Code) (c : Code) (s : S) :
    eval I (sub k c) s = (eval I c s).bind fun (e,t) => eval I (k e) t := by
  induction c generalizing s with
  | atom i c ih => simp only [sub, eval]; cases I.act i s <;> simp [ih]
  | branch i l r il ir =>
    simp only [sub, eval]
    cases I.test i s with
    | none => rfl
    | some p => rcases p with ⟨b,t⟩; cases b <;> simp [ir,il]
  | done e => rfl
  | trap => rfl

structure Loop where
  head : Nat
  test : Nat
  stop : Code
  work : Code

def enter (L : Loop) (work : Code) : Code := atom L.head (branch L.test L.stop work)

def leave : Exit → Option Exit
  | .ret => some .ret
  | .brk => some .fall
  | .outer => some .brk
  | _ => none

def outside (k : Code) (e : Exit) : Code :=
  if e = again then k else ((leave e).map done).getD trap

def expand (L : Loop) : Nat → Code
  | 0 => sub (outside trap) (enter L trap)
  | n+1 => sub (outside (expand L n)) (enter L L.work)

inductive Runs (L : Loop) : S → Exit → S → Prop
  | stop {s t e r} (body : eval I (enter L L.work) s = some (e,t))
      (exit : leave e = some r) : Runs L s r t
  | next {s t u r} (body : eval I (enter L L.work) s = some (again,t))
      (rest : Runs L t r u) : Runs L s r u

variable {L : Loop} {s t : S} {r : Exit}

theorem stop_only (h : eval I (enter L trap) s = some (r,t)) :
    eval I (enter L L.work) s = some (r,t) := by
  unfold enter at *
  simp only [eval] at *
  cases h₁ : I.act L.head s with
  | none => simp [h₁] at h
  | some u =>
    cases h₂ : I.test L.test u with
    | none => simp [h₁,h₂] at h
    | some p =>
      rcases p with ⟨b,v⟩
      cases b <;> simp [h₁,h₂] at h ⊢
      exact h

theorem one_step {w k : Code}
    (good : ∀ {e u}, eval I (enter L w) s = some (e,u) →
        eval I (enter L L.work) s = some (e,u))
    (more : ∀ {u}, eval I k u = some (r,t) → Runs I L u r t)
    (h : eval I (sub (outside k) (enter L w)) s = some (r,t)) :
    Runs I L s r t := by
  rw [eval_sub] at h
  cases g : eval I (enter L w) s with
  | none => simp [g] at h
  | some p =>
    rcases p with ⟨e,u⟩
    have b := good g
    simp only [g,Option.bind_some] at h
    by_cases he : e = again
    · subst e
      exact .next b (more (by simpa [outside] using h))
    · cases ex : leave e with
      | none => simp [outside,he,ex,eval] at h
      | some j =>
        simp [outside,he,ex,eval] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .stop b ex

/-- Every successful result, with its entire final reader state, is an
execution of the original loop. The guard adds no successful executions. -/
theorem expand_sound (n : Nat) (h : eval I (expand L n) s = some (r,t)) :
    Runs I L s r t := by
  induction n generalizing s with
  | zero => exact one_step I (fun e => stop_only I e) (by intros; contradiction) h
  | succ n ih => exact one_step I (fun e => e) (fun e => ih e) h

theorem runs_unique {t' : S} {r' : Exit} (left : Runs I L s r t)
    (right : Runs I L s r' t') : r = r' ∧ t = t' := by
  induction left generalizing r' t' with
  | stop body end1 =>
    cases right with
    | stop other end2 =>
      rw [body,Option.some.injEq,Prod.mk.injEq] at other
      obtain ⟨rfl,rfl⟩ := other
      rw [end1,Option.some.injEq] at end2
      exact ⟨end2,rfl⟩
    | next other _ =>
      rw [body,Option.some.injEq,Prod.mk.injEq] at other
      rw [other.1] at end1;contradiction
  | next body rest ih =>
    cases right with
    | stop other end2 =>
      rw [body,Option.some.injEq,Prod.mk.injEq] at other
      rw [← other.1] at end2;contradiction
    | next other tail =>
      rw [body,Option.some.injEq,Prod.mk.injEq] at other
      rw [← other.2] at tail
      exact ih tail

theorem unique_result (n : Nat) (h : eval I (expand L n) s = some (r,t))
    (v : Exit) (u : S) : Runs I L s v u ↔ v = r ∧ u = t := by
  have run := expand_sound I n h
  refine ⟨fun e => runs_unique I e run, ?_⟩
  rintro ⟨rfl,rfl⟩
  exact run

end Blincs.Flow
#print axioms Blincs.Flow.runs_unique
#print axioms Blincs.Flow.unique_result
#print axioms Blincs.Flow.eval_sub
#print axioms Blincs.Flow.stop_only
#print axioms Blincs.Flow.one_step
#print axioms Blincs.Flow.expand_sound
