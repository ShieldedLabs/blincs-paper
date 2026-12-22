import HaxViews
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

theorem Stored.len_le {n : Usize} {a : Buf n} {xs : List U8} (h : Stored a xs) :
    xs.length ≤ n.val := by
  have v := congrArg List.length h
  rw [List.length_take,a.property] at v;omega

theorem Stored.complete {n : Usize} {a : Buf n} {xs : List U8} (h : Stored a xs)
    (len : xs.length = n.val) : a.val = xs := by
  unfold Stored at h
  rw [List.take_of_length_le (by rw [a.property,len])] at h
  exact h

theorem segment {n : Usize} (a : Buf n) (lo hi : Usize) (xs ys : List U8)
    (hl : xs.length = lo.val) (ht : xs.length+ys.length = hi.val)
    (le : hi.val ≤ n.val) (old : Stored a xs) :
    ∃ s back, viewMut a lo hi = ok (s,back) ∧ s.val.length = ys.length ∧
      ∀ r : Slice U8, r.val = ys → Stored (back r) (xs++ys) := by
  obtain ⟨s,back,e,l,b⟩ := view_mut a lo hi (by omega) le
  refine ⟨s,back,e,by omega,?_⟩
  intro r h
  unfold Stored at *
  rw [b,h,List.setSlice!,← hl,old,show min ys.length (a.val.length-xs.length) = ys.length by
    rw [a.property];omega,List.take_length]
  exact List.take_left

noncomputable def paste {n m : Usize} {R : Type} (a : Buf n) (lo hi : Usize)
    (b : Buf m) (count : Usize) (k : Buf n → RustM R) : RustM R := do
  let (s,back) ← viewMut a lo hi
  let r ← viewTo b count
  let y ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s r
  k (back y)

theorem paste_ok {n m : Usize} {R : Type} (a : Buf n) (lo hi : Usize) (b : Buf m)
    (count : Usize) (k : Buf n → RustM R)
    (xs ys : List U8) (hl : xs.length = lo.val) (hy : ys.length = count.val)
    (ht : xs.length+ys.length = hi.val) (le : hi.val ≤ n.val)
    (old : Stored a xs) (right : Stored b ys) :
    ∃ z, paste a lo hi b count k = k z ∧ Stored z (xs++ys) := by
  obtain ⟨s,back,e,l,w⟩ := segment a lo hi xs ys hl ht le old
  obtain ⟨r,u,t⟩ := view_to b count (by rw [← hy];exact right.len_le)
  have eq : r.val = ys := by rw [t,←hy];exact right
  refine ⟨back r,?_,w r eq⟩
  simp only [paste,e,u,bind_ok,Aeneas.Std.uncurry,copy_ok s r (by rw [l,eq])]

abbrev Active := Buf 41#usize

noncomputable def combineActive (b4 : Buf 7#usize) (b3 : Buf 10#usize)
    (b2 : Buf 13#usize) (b1 : Buf 15#usize) : RustM Active := do
  let a ← core.array.repeat 41#usize core.U8.Insts.CoreCloneClone 0#u8
  paste a 0#usize 6#usize b4 6#usize fun a =>
    paste a 6#usize 15#usize b3 9#usize fun a =>
      paste a 15#usize 27#usize b2 12#usize fun a =>
        paste a 27#usize 41#usize b1 14#usize ok

theorem combineActive_ok (b4 : Buf 7#usize) (b3 : Buf 10#usize)
    (b2 : Buf 13#usize) (b1 : Buf 15#usize) (x4 x3 x2 x1 : List U8)
    (s4 : Stored b4 x4) (s3 : Stored b3 x3) (s2 : Stored b2 x2) (s1 : Stored b1 x1)
    (l4 : x4.length = 6) (l3 : x3.length = 9) (l2 : x2.length = 12) (l1 : x1.length = 14) :
    ∃ a, combineActive b4 b3 b2 b1 = ok a ∧ a.val = x4++x3++x2++x1 := by
  simp only [combineActive,new_buf,bind_ok]
  let a := Array.repeat 41#usize 0#u8
  have g4 := paste_ok a 0#usize 6#usize b4 6#usize
    (fun z => paste z 6#usize 15#usize b3 9#usize fun z =>
      paste z 15#usize 27#usize b2 12#usize fun z =>
        paste z 27#usize 41#usize b1 14#usize ok) [] x4
    (by rfl) (by simp [l4]) (by simp [l4]) (by simp) (empty_stored _) s4
  obtain ⟨a4,h4,v4⟩ := g4
  obtain ⟨a3,h3,v3⟩ := paste_ok a4 6#usize 15#usize b3 9#usize
    (fun z => paste z 15#usize 27#usize b2 12#usize fun z =>
        paste z 27#usize 41#usize b1 14#usize ok) x4 x3
    (by simp [l4]) (by simp [l3]) (by simp [l3,l4]) (by simp) v4 s3
  obtain ⟨a2,h2,v2⟩ := paste_ok a3 15#usize 27#usize b2 12#usize
    (fun z => paste z 27#usize 41#usize b1 14#usize ok) (x4++x3) x2
    (by simp [l4,l3]) (by simp [l2]) (by simp [l4,l3,l2]) (by simp) v3 s2
  obtain ⟨a1,h1,v1⟩ := paste_ok a2 27#usize 41#usize b1 14#usize ok
    (x4++x3++x2) x1 (by simp [l4,l3,l2]) (by simp [l1])
    (by simp [l4,l3,l2,l1]) (by simp) v2 s1
  refine ⟨a1,?_,v1.complete (by simp [l1,l2,l3,l4])⟩
  rw [h4,h3,h2,h1]

end Blincs.Direct
#print axioms Blincs.Direct.Stored.len_le
#print axioms Blincs.Direct.Stored.complete
#print axioms Blincs.Direct.segment
#print axioms Blincs.Direct.paste_ok
#print axioms Blincs.Direct.combineActive_ok
