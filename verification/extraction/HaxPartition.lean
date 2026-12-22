import HaxPaste
import HaxSplits
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

noncomputable def visitBytes {R : Type} (s : Slice U8) (n : Usize)
    (k : Reader → RustM R) : RustM R := do
  let i ← core.slice.Slice.iter s
  let e ← core.iter.traits.iterator.Iterator.enumerate.default
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8) i
  let t ← core.iter.traits.iterator.Iterator.take.default
    (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8)) e n
  k t

theorem visitBytes_ok {R : Type} (s : Slice U8) (n : Usize) (k : Reader → RustM R) :
    visitBytes s n k = k (reader s n) := by
  simp only [visitBytes,core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,bind_ok,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new,
    core.iter.traits.iterator.Iterator.take.default,core.iter.adapters.take.Take.new,reader]
  erw [bind_ok,bind_ok]

noncomputable def grouped (a1 : Slice U8) (pm1 pm2 pm3 : U64) : RustM Active := do
  let a2 ← core.array.repeat 28#usize core.U8.Insts.CoreCloneClone 0#u8
  let a3 ← core.array.repeat 16#usize core.U8.Insts.CoreCloneClone 0#u8
  let b1 ← core.array.repeat 15#usize core.U8.Insts.CoreCloneClone 0#u8
  let b2 ← core.array.repeat 13#usize core.U8.Insts.CoreCloneClone 0#u8
  let b3 ← core.array.repeat 10#usize core.U8.Insts.CoreCloneClone 0#u8
  let b4 ← core.array.repeat 7#usize core.U8.Insts.CoreCloneClone 0#u8
  visitBytes a1 41#usize fun t => do
    let (a21,b11,p1) ← partition_active_buckets_loop0 t pm1 a2 b1 0#usize 0#usize
    let s ← core.array.Array.as_slice a21
    visitBytes s 27#usize fun u => do
      let (a31,b21,p2) ← partition_active_buckets_loop1 u pm2 a3 b2 0#usize 0#usize
      let r ← core.array.Array.as_slice a31
      visitBytes r 15#usize fun v => do
        let (b31,b41,p3,p4) ← partition_active_buckets_loop2 v pm3 b3 b4 0#usize 0#usize
        massert (p1 = 14#usize)
        massert (p2 = 12#usize)
        massert (p3 = 9#usize)
        massert (p4 = 6#usize)
        combineActive b41 b31 b21 b11

theorem grouped_exact (s : Slice U8) (x y z : U64) :
    partition_active_buckets s x y z = grouped s x y z := by rfl'

theorem partition_active_buckets_correct (s : Slice U8) (a b c : U64) (xs : List U8)
    (hit : s.val.take 41 = xs) (f : Fits a.val b.val c.val xs) :
    ∃ out, partition_active_buckets s a b c = ok out ∧ out.val = order a.val b.val c.val xs := by
  obtain ⟨l2,l3,l4⟩ := f.rest
  have r := start_reader s 41#usize xs (by rw [f.start];simp) (by rw [f.start];exact hit)
  obtain ⟨u1,v1,e1,y1,n1⟩ := split0 a _ xs r f.start f.first l2
    (Array.repeat _ 0#u8) (Array.repeat _ 0#u8)
  have r1 := stored_reader v1 27#usize _ (by rw [l2];simp) n1
  obtain ⟨u2,v2,e2,y2,n2⟩ := split1 b _ _ r1 l2 f.second l3
    (Array.repeat _ 0#u8) (Array.repeat _ 0#u8)
  have r2 := stored_reader v2 15#usize _ (by rw [l3];simp) n2
  obtain ⟨u3,v3,e3,y3,n3⟩ := split2 c _ _ r2 l3 f.third l4
    (Array.repeat _ 0#u8) (Array.repeat _ 0#u8)
  obtain ⟨o,e,w⟩ := combineActive_ok v3 u3 u2 u1 _ _ _ _ n3 y3 y2 y1 l4 f.third f.second f.first
  refine ⟨o,?_,w⟩
  simp only [grouped_exact,grouped,new_buf,bind_ok,visitBytes_ok,e1,e2,e3,Aeneas.Std.uncurry,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,massert,ite_true,e]

end Blincs.Direct
#print axioms Blincs.Direct.visitBytes_ok
#print axioms Blincs.Direct.grouped_exact
#print axioms Blincs.Direct.partition_active_buckets_correct
