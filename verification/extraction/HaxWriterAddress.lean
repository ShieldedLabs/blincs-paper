import HaxWriterModes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}
open blincs.one_time
open blincs.compact.CompactSignet

noncomputable def writerCtr (w : CacheWriter S) : CounterCall := from_seed_with_cache_writer.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64 w
noncomputable def writerNode (w : CacheWriter S) : WriteNode S := from_seed_with_cache_writer.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared2ArrayU816Tuple w
noncomputable def noCache : CacheWriter Unit := from_seed.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared1ArrayU816Tuple

def upperCtr := htAddress 2#u8 0#u32 0

theorem writer_ctr (w : CacheWriter S) : CounterFor upperCtr (writerCtr w) 14#usize := by
  intro h i hh hi
  change h.val ≤ 14 at hh
  have q : (0 >>> h.val)+i.val = i.val := by simp
  have e := (ht_address 2#u8 0#u32 0 h.val i.val (by decide) (by decide)
    (by omega) (by rw [q];exact hi)).1
  rw [q] at e
  simp only [writerCtr,from_seed_with_cache_writer.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64,from_seed_with_cache_writer.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeU64.call,
    Aeneas.Std.uncurry,n8 h (by omega),n16 i (by omega),bind_ok,core.result.Result.expect,
    blincs_verify.__internal.t_ht_node,upperCtr,e]

theorem top_count : L2_LEAVES = ok (us 16384) := by
  rw [L2_LEAVES,blincs_verify.__internal.H_L2,H_L2]
  erw [bind_ok]
  have eq : 14#usize = us 14 := by
    apply UScalar.eq_of_val_eq;rw [usval _ (by decide)];simp
  rw [eq]
  exact heapShift 14 le_rfl

theorem top_leaf (k : Key) (i : Nat) (hi : i < 16384) :
    wots_pk_single (secretOf k) (engineFor k.publicSeed) 2#u8 0#u32 (num .U16 i) =
      ok (shortOf (Cache.tip k i)) := by
  have e : (num .U16 i).val = i := num_val _ _ (show i < 65536 by omega)
  let a : WotsAt := ⟨2#u8,0#u32,num .U16 i,by decide,by decide,by rw [e];exact hi⟩
  have r := wots_pk_single_correct a (secretOf k) k.publicSeed
  have z : bytesOf (secretOf k).sk_seed = k.secret := input_value _
  rw [z,show a.b.val = i from e] at r
  exact r

theorem no_cache_ok (s : Unit) (r : Usize × ShortBlock) :
    noCache.call_mut s r = ok ((),s) := by
  cases s
  simp only [noCache,from_seed.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared1ArrayU816Tuple,from_seed.closure.Insts.CoreOpsFunctionFnMutPairUsizeShared1ArrayU816Tuple.call_mut,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.writer_ctr
#print axioms Blincs.Direct.top_count
#print axioms Blincs.Direct.top_leaf
#print axioms Blincs.Direct.no_cache_ok
