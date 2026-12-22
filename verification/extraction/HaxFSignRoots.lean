import HaxFSignSeries
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}
open blincs.few_time

def FSeries.roots (s : FSeries) (n : Nat) : Roots :=
  Array.make _ (List.ofFn fun i : Fin 16 =>
    if i.val < n then shortOf (s.frame.root i) else emptyNode) (by rw [List.length_ofFn];rfl)

theorem root_at (s : FSeries) (n : Nat) (i : Fin 16) :
    (s.roots n).val[i.val]? =
      some (if i.val < n then shortOf (s.frame.root i) else emptyNode) := by
  rw [FSeries.roots,Array.make_val,List.getElem?_ofFn,dite_eq_left i.isLt]

theorem series_roots (s : FSeries) : HasRoots s.frame (s.roots 16) 16 := by
  intro i hi
  have h := nodes_at (s.roots 16) i
  rw [root_at,ite_eq_left hi,Option.some.injEq] at h
  exact h.symm

theorem roots_empty (s : FSeries) : s.roots 0 = Array.repeat 16#usize emptyNode := by
  apply Std.Array.ext
  rw [FSeries.roots,Array.make_val,Array.repeat_val]
  simp only [Nat.not_lt_zero,↓reduceIte,List.ofFn_const]
  rfl

theorem put_root (s : FSeries) (i : Fin 16) (k : Usize) (cnt : k.val = i.val) :
    Array.update (s.roots i.val) k (shortOf (s.tree i).root) = ok (s.roots (i.val+1)) := by
  obtain ⟨r,er,put⟩ := write_cell (s.roots i.val) k (shortOf (s.tree i).root)
    (by rw [cnt];exact i.isLt)
  rw [er]
  congr 1
  apply Std.Array.ext
  rw [← nodes_ok,← nodes_ok (s.roots _)]
  apply congrArg List.ofFn
  funext j
  have a := (nodes_at r j).symm
  have b := nodes_at (s.roots (i.val+1)) j
  rw [put,cnt] at a
  rw [root_at] at b
  apply Option.some.inj
  rw [a,← b]
  by_cases h : i.val = j.val
  · have : i = j := Fin.ext h
    subst j
    rw [List.getElem?_set_self (by rw [Array.property];exact i.isLt),ite_eq_left (by omega)]
    exact congrArg (fun x => some (shortOf x)) (piece_root (s.tree i)).symm
  rw [List.getElem?_set_ne h,root_at]
  by_cases lt : j.val < i.val
  · rw [ite_eq_left lt,ite_eq_left (by omega)]
  rw [ite_eq_right lt,ite_eq_right (by omega)]

theorem signer_fold (s : FSeries) :
    blincs.few_time.fold_fors_quad (engineFor s.p) s.j (s.roots 16) =
      ok (shortOf s.frame.key) := by
  rw [blincs.few_time.fold_fors_quad,HashEngine.impl.hasher,bind_ok,
    blincs_verify.__internal.fold_fors_quad]
  exact fors_all s.frame (s.roots 16) (series_roots s)

end Blincs.Direct
#print axioms Blincs.Direct.root_at
#print axioms Blincs.Direct.series_roots
#print axioms Blincs.Direct.roots_empty
#print axioms Blincs.Direct.put_root
#print axioms Blincs.Direct.signer_fold
