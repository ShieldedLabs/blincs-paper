import HaxCaptureLoop
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow


/-- The small-memory signing path, including every output byte and the
    public key returned alongside it. No initial buffer contents are assumed. -/
theorem wots_sign_capture_single_correct (a : WotsAt) (sk : SecretKey) (p : Seed)
    (d : ShortBlock) (buf : Slice U8) (len : buf.val.length = 1024) :
    ∃ out, wots_sign_capture_single sk (engineFor p) a.l a.t a.b d buf =
        ok (shortOf (a.pk sk p),out) ∧ out.val = Capture.wire ⟨a,sk,p,nodeOf d⟩ := by
  have l : buf.len = us 1024 := UScalar.eq_of_val_eq (by
    change buf.val.length = _
    rw [len,usval _ (by decide)])
  obtain ⟨v,dg,hv⟩ := compact_digits d
  let cap : Capture := ⟨a,sk,p,nodeOf d⟩
  let w : Intermediate := Array.repeat 4#usize emptyNode
  let m : Roots := Array.repeat 16#usize emptyNode
  obtain ⟨t,out,run,final,all⟩ := capture_all cap v hv w w m buf len
  obtain ⟨s,b,r,y,z,u,f,h,e,c,q,o,g⟩ := wots_collapse a p (m.from_slice t.iter) w
  have eu : u = shortOf (a.pk sk p) := by
    rw [← short_inverse u,g,all,reduce_wots]
  refine ⟨out,?_,final⟩
  simp only [wots_sign_capture_single,core.slice.Slice.len,rust_primitives.slice.slice_length,
    l,layer_size,massert,ite_true,dg,new_buf,repeat_nodes,bind_ok,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsNodes.enumerate,
    core.iter.adapters.enumerate.Enumerate.new,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,wquad_addr a 0#u8 0#u8 (by decide) (by decide),
    wquad_addr a 1#u8 0#u8 (by decide) (by decide),
    wquad_addr a 2#u8 0#u8 (by decide) (by decide)]
  erw [run,bind_ok]
  simp only [Aeneas.Std.uncurry]
  erw [wquad_lane a 1 (by decide) 1#u64 (by decide),bind_ok,
    wquad_lane a 1 (by decide) 2#u64 (by decide),bind_ok,
    wquad_lane a 1 (by decide) 3#u64 (by decide),bind_ok,f,bind_ok,h,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [e,bind_ok]
  simp only [ite_true,bind_ok]
  erw [c,bind_ok,q,bind_ok]
  erw [o,bind_ok,eu]

theorem capture_wrong_size (a : WotsAt) (sk : SecretKey) (p : Seed)
    (d : ShortBlock) (buf : Slice U8) (len : buf.val.length ≠ 1024) :
    wots_sign_capture_single sk (engineFor p) a.l a.t a.b d buf = fail .panic := by
  have ne : buf.len ≠ us 1024 := by
    intro e
    have h := congrArg UScalar.val e
    rw [usval _ (by decide)] at h
    exact len h
  simp only [wots_sign_capture_single,core.slice.Slice.len,rust_primitives.slice.slice_length,
    layer_size,massert,ne,ite_false,bind_ok,bind_fail]

theorem capture_bytes (u : Capture) :
    nativeBytes u.wire = (List.ofFn fun c : Fin 64 =>
      (chainIter (suite.wotsStep u.p u.a.layer.val u.a.t.val u.a.b.val c.val)
        0 (cutPointOf suite u.msg c)
        (suite.prfWots (bytesOf u.sk.sk_seed) u.a.layer u.a.t.val u.a.b.val c)).val).flatten := by
  rw [Capture.wire,wire16,nativeBytes,List.map_flatMap,List.flatMap_def,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext c
  exact congrArg Subtype.val (short_value (u.point (u.cut c) c))

theorem capture_roundtrip (u : Capture) :
    verifyWotsPk suite u.p u.a.layer u.a.t.val u.a.b.val u.msg
      (fun c => nodeOf (u.block c)) = u.a.pk u.sk u.p := by
  unfold verifyWotsPk WotsAt.pk wotsPkDigitOblivious
  apply congrArg (quadFold64 _ _)
  apply congrArg List.ofFn
  funext c
  have h : u.cut c + verStepOf suite u.msg c = 4 := by
    unfold Capture.cut cutPointOf
    have := verStepOf_le4 suite u.msg c
    omega
  have e := chainIter_split (u.a.step u.p c) 0 (u.cut c) (verStepOf suite u.msg c)
    (u.a.prf u.sk c)
  rw [h,Nat.zero_add] at e
  change chainIter (u.a.step u.p c) (u.cut c) (verStepOf suite u.msg c)
    (nodeOf (shortOf (u.point (u.cut c) c))) = _
  rw [short_value]
  exact e.symm

end Blincs.Direct
#print axioms Blincs.Direct.capture_wrong_size
#print axioms Blincs.Direct.capture_bytes
#print axioms Blincs.Direct.capture_roundtrip
#print axioms Blincs.Direct.wots_sign_capture_single_correct
