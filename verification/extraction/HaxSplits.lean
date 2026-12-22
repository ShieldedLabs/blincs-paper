import HaxScatter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

theorem split0 (pm : U64) (t : Reader) (xs : List U8) (ready : Ready t 0 xs)
    (len : xs.length = 41) (ly : (yes pm.val xs).length = 14)
    (ln : (no pm.val xs).length = 27)
    (a : Buf 15#usize) (b : Buf 28#usize) :
    ∃ u v, partition_active_buckets_loop0 t pm b a 0#usize 0#usize =
      ok (v,u,14#usize) ∧ Stored u (yes pm.val xs) ∧ Stored v (no pm.val xs) := by
  have run := split_run (y:=15#usize) (n:=28#usize) pm
    (fun t a b ip iq => (t,b,a,ip,iq))
    (fun u v ip _ => (v,u,ip))
    (fun (t,a,b,ip,iq) => partition_active_buckets_loop0.body pm t a b ip iq)
    (by intros;rfl) xs t ready (by omega) (by rw [ly];simp) (by rw [ln];simp)
    (by simp) (by simp) a b
  have ey : us 14 = 14#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
  rw [ly,ey] at run
  exact run

theorem split1 (pm : U64) (t : Reader) (xs : List U8) (ready : Ready t 0 xs)
    (len : xs.length = 27) (ly : (yes pm.val xs).length = 12)
    (ln : (no pm.val xs).length = 15)
    (a : Buf 13#usize) (b : Buf 16#usize) :
    ∃ u v, partition_active_buckets_loop1 t pm b a 0#usize 0#usize =
      ok (v,u,12#usize) ∧ Stored u (yes pm.val xs) ∧ Stored v (no pm.val xs) := by
  have run := split_run (y:=13#usize) (n:=16#usize) pm
    (fun t a b ip iq => (t,b,a,ip,iq))
    (fun u v ip _ => (v,u,ip))
    (fun (t,a,b,ip,iq) => partition_active_buckets_loop1.body pm t a b ip iq)
    (by intros;rfl) xs t ready (by omega) (by rw [ly];simp) (by rw [ln];simp)
    (by simp) (by simp) a b
  have ey : us 12 = 12#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
  rw [ly,ey] at run
  exact run

theorem split2 (pm : U64) (t : Reader) (xs : List U8) (ready : Ready t 0 xs)
    (len : xs.length = 15) (ly : (yes pm.val xs).length = 9)
    (ln : (no pm.val xs).length = 6)
    (a : Buf 10#usize) (b : Buf 7#usize) :
    ∃ u v, partition_active_buckets_loop2 t pm a b 0#usize 0#usize =
      ok (u,v,9#usize,6#usize) ∧ Stored u (yes pm.val xs) ∧ Stored v (no pm.val xs) := by
  have run := split_run (y:=10#usize) (n:=7#usize) pm
    (fun t a b ip iq => (t,a,b,ip,iq))
    (fun u v ip iq => (u,v,ip,iq))
    (fun (t,a,b,ip,iq) => partition_active_buckets_loop2.body pm t a b ip iq)
    (by intros;rfl) xs t ready (by omega) (by rw [ly];simp) (by rw [ln];simp)
    (by simp) (by simp) a b
  have ey : us 9 = 9#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
  have en : us 6 = 6#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
  rw [ly,ey,ln,en] at run
  exact run

end Blincs.Direct
#print axioms Blincs.Direct.split0
#print axioms Blincs.Direct.split1
#print axioms Blincs.Direct.split2
