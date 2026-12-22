import HaxFirst
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

abbrev Items8 := core.slice.iter.Iter U8
abbrev Reader := core.iter.adapters.take.Take (core.iter.adapters.enumerate.Enumerate Items8)
def items (t : Reader) := (show Slice U8 from t.iter.iter).val
def reader (s : Slice U8) (n : Usize) : Reader := ⟨⟨s,0#usize⟩,n⟩

structure Ready (t : Reader) (i : Nat) (xs : List U8) : Prop where
  count : t.iter.count = us i
  length : t.n.val = xs.length
  elems : (items t).take xs.length = xs

abbrev readNext := core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next
      (core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item
      (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT U8))

theorem start_reader (s : Slice U8) (n : Usize) (xs : List U8)
    (len : xs.length = n.val) (hit : s.val.take xs.length = xs) :
    Ready (reader s n) 0 xs := ⟨rfl,len.symm,hit⟩

theorem stored_reader {m : Usize} (a : Buf m) (n : Usize) (xs : List U8)
    (len : xs.length = n.val) (hit : Stored a xs) : Ready (reader a.to_slice n) 0 xs := by
  apply start_reader _ _ _ len
  erw [Array.to_slice,Slice.from_val]
  exact hit

theorem take_empty (t : Reader) (i : Nat) (h : Ready t i []) :
    readNext t = ok (none,t) := by
  have e : t.n = 0#usize := UScalar.eq_of_val_eq h.length
  simp only [readNext,core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next,e]
  rfl

theorem slice_next (s : Items8) (x : U8) (xs : List U8)
    (h : (show Slice U8 from s).val.take (xs.length+1) = x::xs) :
    ∃ r, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next s =
      ok (some x,r) ∧ (show Slice U8 from r).val.take xs.length = xs := by
  have idx : (0#usize).val < (show Slice U8 from s).val.length := by
    change 0 < _
    have e := congrArg List.length h
    rw [List.length_take,List.length_cons] at e;omega
  have ne : Slice.len s ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt idx)
  simp only [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next,
    rust_primitives.sequence.seq_len,bind_ok,ite_eq_right ne,rust_primitives.sequence.seq_remove,
    dite_eq_left idx]
  dsimp only [Aeneas.Std.uncurry]
  have eq : (show Slice U8 from s).val.get ⟨(0#usize).val,idx⟩ = x := by
    have q := congrArg (fun l : List U8 => l[0]?) h
    dsimp only at q
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem (by exact idx)] at q
    exact Option.some.inj q
  erw [eq]
  refine ⟨_,rfl,?_⟩
  · erw [Slice.from_val]
    change (((show Slice U8 from s).val.take 0 ++ (show Slice U8 from s).val.drop 1).take xs.length) = _
    rw [List.take_zero,List.nil_append,List.drop_one]
    cases e : (show Slice U8 from s).val with
    | nil => rw [e] at h; simp at h
    | cons a l =>
      rw [e,List.take_succ_cons,List.cons.injEq] at h
      exact h.2

theorem take_more (t : Reader) (i : Nat) (x : U8) (xs : List U8)
    (h : Ready t i (x::xs)) (lt : i < 64) :
    ∃ u, readNext t = ok (some (us i,x),u) ∧ Ready u (i+1) xs := by
  obtain ⟨r,step,val⟩ := slice_next t.iter.iter x xs h.elems
  have a : t.n.val = xs.length+1 := h.length
  have ne : (t.n != 0#usize) = true := bne_iff_ne.mpr
    (UScalar.ne_of_val_ne (by change _ ≠ 0;omega))
  have b : (1#usize).val ≤ t.n.val := by change 1 ≤ _; omega
  have hit : t.iter.count.val = i := by rw [h.count,usval i (by omega)]
  have sm : t.iter.count.val + (1#usize).val < 2^32 := by change _+1 < _;omega
  simp only [readNext,core.iter.adapters.take.Take.Insts.CoreIterTraitsIteratorIterator.next,
    ne,ite_true,checked_sub _ _ b,bind_ok,
    core.iter.adapters.enumerate.Enumerate.Insts.CoreIterTraitsIteratorIteratorPairUsizeClause0_Item.next]
  erw [step,bind_ok]
  simp only [Aeneas.Std.uncurry,plus _ _ sm,bind_ok,core.option.Option.Some,hit,
    show (1#usize).val = 1 by rfl]
  rw [h.count]
  refine ⟨_,rfl,rfl,?_,val⟩
  have sz : xs.length < 2^UScalarTy.Usize.numBits := by
    have : t.n.val < 2^UScalarTy.Usize.numBits := t.n.bv.isLt
    omega
  dsimp only
  rw [a,Nat.add_sub_cancel,num_val _ _ sz]

end Blincs.Direct
#print axioms Blincs.Direct.take_more
#print axioms Blincs.Direct.start_reader
#print axioms Blincs.Direct.stored_reader
#print axioms Blincs.Direct.take_empty
#print axioms Blincs.Direct.slice_next
