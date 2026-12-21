/- The expression language covers the pinned Rust counter constructors.
   Casts from unsigned, narrower inputs are represented by zero extension.
   The lowering theorem is independent of the source reader and text emitter. -/
namespace Blincs.Codegen
abbrev Word := BitVec 64
inductive Expr where
  | var (i : Nat)
  | imm (x : Word)
  | shl (x : Expr) (n : Nat)
  | bor (x y : Expr)

def eval (ρ : Nat → Word) : Expr → Word
  | .var i => ρ i
  | .imm x => x
  | .shl x n => eval ρ x <<< n
  | .bor x y => eval ρ x ||| eval ρ y

inductive Op where
  | load (i : Nat)
  | push (x : Word)
  | shift (n : Nat)
  | merge

def lower : Expr → List Op
  | .var i => [.load i]
  | .imm x => [.push x]
  | .shl x n => lower x ++ [.shift n]
  | .bor x y => lower x ++ lower y ++ [.merge]

def execute (ρ : Nat → Word) : List Op → List Word → Option (List Word)
  | [], s => some s
  | .load i :: ops, s => execute ρ ops (ρ i :: s)
  | .push x :: ops, s => execute ρ ops (x :: s)
  | .shift n :: ops, x :: s => execute ρ ops ((x <<< n) :: s)
  | .merge :: ops, y :: x :: s => execute ρ ops ((x ||| y) :: s)
  | _, _ => none

theorem lower_correct (ρ : Nat → Word) (e : Expr) (ops : List Op) (s : List Word) :
    execute ρ (lower e ++ ops) s = execute ρ ops (eval ρ e :: s) := by
  induction e generalizing ops s with
  | var | imm => rfl
  | shl x n ih => simp only [lower, List.append_assoc, ih, List.cons_append, List.nil_append, execute, eval]
  | bor x y ih jh => simp only [lower, List.append_assoc, ih, jh, List.cons_append, List.nil_append, execute, eval]

theorem result (ρ : Nat → Word) (e : Expr) :
    execute ρ (lower e) [] = some [eval ρ e] := by
  simpa only [List.append_nil,execute] using lower_correct ρ e [] []

end Blincs.Codegen
#print axioms Blincs.Codegen.lower_correct
#print axioms Blincs.Codegen.result
