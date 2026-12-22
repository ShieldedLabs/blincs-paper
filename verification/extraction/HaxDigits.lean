import HaxLast
import HaxPaint
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets
open SlincsV2S1 SlincsV2Prob Sample

noncomputable def defaultPass (pm0 : U64) (k : Dig → Dig → RustM Dig) : RustM Dig := do
  let digits ← core.array.repeat 64#usize core.U8.Insts.CoreCloneClone 4#u8
  let avail ← core.array.repeat 64#usize core.U8.Insts.CoreCloneClone 0#u8
  let (s, as_mut_slice_back) ← core.array.Array.as_mut_slice digits
  let (im, iter_mut_back) ← core.slice.Slice.iter_mut s
  let (iter, enumerate_back) ←
    BlincsBytesIter.enumerate im
  let (avail1, back) ←
    wots_mt_unrank_loop0 iter (fun e => e) pm0 avail 0#usize
  let im1 := enumerate_back back
  let s1 := iter_mut_back im1
  let a := as_mut_slice_back s1
  k a avail1

noncomputable def otherDigits (m1 m2 m3 : U64) (d a : Dig) : RustM Dig := do
  let (d1,a2) ← rewriteLoop 1#u8 ⟨0#usize,41#usize⟩ m1 d a 0#usize
  let (d2,a3) ← rewriteLoop 2#u8 ⟨0#usize,27#usize⟩ m2 d1 a2 0#usize
  let s ← core.array.Array.as_slice a3
  visitBytes s 15#usize fun t => wots_mt_unrank_loop3 t m3 d2

theorem digits_exact (x : ShortBlock) :
    wots_mt_unrank x = (do
      let (m0,m1,m2,m3) ← wots_mt_unrank_masks x
      defaultPass m0 (otherDigits m1 m2 m3)) := by rfl'

theorem defaultPass_ok (pm : U64) (k : Dig → Dig → RustM Dig) :
    ∃ d a, defaultPass pm k = k d a ∧ d.val = defaults pm.val 0 64 ∧
      Stored a (no pm.val (channels 0 64)) := by
  obtain ⟨a,t,e,b,s⟩ := mut_full pm
  have l : (byteData t).length = (64#usize).val := by rw [b,defaults_len];simp
  simp only [defaultPass,new_buf,bind_ok,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsBytesIter.enumerate,
    core.iter.adapters.enumerate.Enumerate.new]
  erw [e,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  refine ⟨_,a,rfl,?_,s⟩
  erw [Array.from_slice_val _ _ l]
  exact b

theorem otherDigits_ok (m0 m1 m2 m3 : U64) (d a : Dig)
    (hd : d.val = defaults m0.val 0 64) (ha : Stored a (no m0.val (channels 0 64)))
    (f : Fits m1.val m2.val m3.val (no m0.val (channels 0 64))) :
    ∃ out, otherDigits m1 m2 m3 d a = ok out ∧
      out.val = overwritten m0.val m1.val m2.val m3.val := by
  obtain ⟨l2,l3,_⟩ := f.rest
  have sx := no_safe m0.val _ channel_safe
  have sy := no_safe m1.val _ sx
  have sz := no_safe m2.val _ sy
  obtain ⟨d1,a2,t1,b1,s2⟩ := rewrite_ok 1#u8 m1 41#usize d a _ ha sx
    (by rw [f.start];simp) (by simp)
  obtain ⟨d2,a3,t2,b2,s3⟩ := rewrite_ok 2#u8 m2 27#usize d1 a2 _ s2 sy
    (by rw [l2];simp) (by simp)
  have tr := stored_reader a3 15#usize _ (by rw [l3];simp) s3
  obtain ⟨d3,t3,b3⟩ := last_run m3 _ _ _ d2 tr sz (by rw [l3];decide)
  refine ⟨d3,?_,?_⟩
  · simp only [otherDigits,t1,bind_ok,Aeneas.Std.uncurry,t2,core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice,visitBytes_ok,t3]
  · rw [b3,b2,b1,hd]
    rfl

theorem all_writes (x : ShortBlock) (m0 m1 m2 m3 : U64)
    (hm : wots_mt_unrank_masks x = ok (m0,m1,m2,m3))
    (f : Fits m1.val m2.val m3.val (no m0.val (channels 0 64))) :
    ∃ out, wots_mt_unrank x = ok out ∧ out.val = overwritten m0.val m1.val m2.val m3.val := by
  obtain ⟨d,a,e,h,t⟩ := defaultPass_ok m0 (otherDigits m1 m2 m3)
  obtain ⟨out,z,w⟩ := otherDigits_ok m0 m1 m2 m3 d a h t f
  refine ⟨out,?_,w⟩
  simp only [digits_exact,hm,bind_ok,Aeneas.Std.uncurry,e,z]

theorem wots_mt_unrank_correct (x : ShortBlock) :
    ∃ out, wots_mt_unrank x = ok out ∧ out.val.map UScalar.val = wotsMtBytes (nodeOf x) := by
  let d := bytes16ToNat (nodeOf x)
  let m := paperMasks d
  have f := (order_ok (channels 0 64) d (channel_count _ _)).2.1
  obtain ⟨out,z,w⟩ := all_writes x m.1 m.2.1 m.2.2.1 m.2.2.2 (wots_mt_unrank_masks_correct x) f
  exact ⟨out,z,by rw [w];exact overwrite_ok d⟩

/-- Agreement between the translated streaming digit array and the
    translated slice verifier's stable active-chain order. -/
theorem paths_agree (x : ShortBlock) :
    ∃ digits activeIndices,
      wots_mt_unrank x = ok digits ∧ wots_mt_unrank_active x = ok activeIndices ∧
      let ds := digits.val.map UScalar.val
      ds = wotsMtBytes (nodeOf x) ∧
      activeIndices.val.map UScalar.val = byValue (List.range 64) ds ∧
      ds.length = 64 ∧ (∀ d ∈ ds, d ≤ 4) ∧ ds.sum = 89 ∧
      ds.count 0 = 23 ∧ ds.count 1 = 14 ∧ ds.count 2 = 12 ∧
      ds.count 3 = 9 ∧ ds.count 4 = 6 := by
  obtain ⟨digits,ed,hd⟩ := wots_mt_unrank_correct x
  obtain ⟨activeIndices,ea,ha⟩ := wots_mt_unrank_active_correct x
  refine ⟨digits,activeIndices,ed,ea,hd,?_,?_⟩
  · rw [hd,ha]
  · rw [hd]
    exact wotsMtUnrank_props (bytes16ToNat (nodeOf x))

end Blincs.Direct
#print axioms Blincs.Direct.paths_agree
#print axioms Blincs.Direct.digits_exact
#print axioms Blincs.Direct.defaultPass_ok
#print axioms Blincs.Direct.otherDigits_ok
#print axioms Blincs.Direct.all_writes
#print axioms Blincs.Direct.wots_mt_unrank_correct
