import HaxWotsFold
import HaxKeySplit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

theorem short_inverse (x : ShortBlock) : shortOf (nodeOf x) = x := by
  apply Aeneas.Std.Array.ext
  rw [shortOf,Array.make_val]
  exact rust_native _

theorem wots_pk_run (a : WotsAt) (sk : SecretKey) (p : Seed) :
    ∃ x, wots_pk_single sk (engineFor p) a.l a.t a.b = ok x ∧ nodeOf x = a.pk sk p := by
  let w : Intermediate := Array.repeat 4#usize emptyNode
  let m : Roots := Array.repeat 16#usize emptyNode
  obtain ⟨t,run,all⟩ := wots_pk_all a sk p w w m
  obtain ⟨s,b,r,y,z,u,f,h,e,c,q,o,g⟩ := wots_collapse a p (m.from_slice t.iter) w
  refine ⟨u,?_,by rw [g,all,reduce_wots]⟩
  simp only [wots_pk_single,new_buf,repeat_nodes,bind_ok,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsNodes.enumerate,
    core.iter.adapters.enumerate.Enumerate.new,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,wquad_addr a 0#u8 0#u8 (by decide) (by decide),
    wquad_addr a 1#u8 0#u8 (by decide) (by decide),
    wquad_addr a 2#u8 0#u8 (by decide) (by decide)]
  erw [run,bind_ok,wquad_lane a 1 (by decide) 1#u64 (by decide),bind_ok,
    wquad_lane a 1 (by decide) 2#u64 (by decide),bind_ok,
    wquad_lane a 1 (by decide) 3#u64 (by decide),bind_ok,f,bind_ok,h,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [e,bind_ok]
  simp only [massert,ite_true,bind_ok]
  erw [c,bind_ok,q,bind_ok]
  exact o

theorem wots_pk_single_correct (a : WotsAt) (sk : SecretKey) (p : Seed) :
    wots_pk_single sk (engineFor p) a.l a.t a.b =
      ok (shortOf (wotsPkDigitOblivious suite p (suite.prfWots (bytesOf sk.sk_seed))
        a.layer a.t.val a.b.val)) := by
  obtain ⟨x,h,g⟩ := wots_pk_run a sk p
  change _ = ok (shortOf (a.pk sk p))
  rw [h,← g,short_inverse]

theorem wots_pk_single_core_correct (a : WotsAt) (sk : SecretKey) (p : Seed) :
    wots_pk_single_core sk (engineFor p) a.l a.t a.b =
      ok (shortOf (wotsPkDigitOblivious suite p (suite.prfWots (bytesOf sk.sk_seed))
        a.layer a.t.val a.b.val)) := by
  rw [wots_modes];exact wots_pk_single_correct a sk p

end Blincs.Direct
#print axioms Blincs.Direct.short_inverse
#print axioms Blincs.Direct.wots_pk_run
#print axioms Blincs.Direct.wots_pk_single_correct
#print axioms Blincs.Direct.wots_pk_single_core_correct
