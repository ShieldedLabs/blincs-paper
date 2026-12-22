import RustCoreWriter
import HaxBorrow
import HaxStackTop
import HaxWots
import HaxRange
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

abbrev CacheWriter (S : Type) := core.ops.function.FnMut S (Usize × ShortBlock) Unit

theorem seed_modes : SecretKey.from_keypair_seed_core = SecretKey.from_keypair_seed := by
  funext x
  simp only [SecretKey.from_keypair_seed_core,SecretKey.from_keypair_seed,
    new_core_correct,new_correct]

theorem from_keypair_seed_core_correct (x : Buf 64#usize) :
    let k := Entropy.unpack (seedBytes x)
    SecretKey.from_keypair_seed_core x = ok (secretOf k,inputOf k.publicSeed) := by
  rw [seed_modes]
  exact from_keypair_seed_correct x

theorem writer_body_modes (w : CacheWriter S) :
    from_seed_with_cache_writer_core_loop.body w = from_seed_with_cache_writer_loop.body w := by
  funext sk p i s m
  simp only [from_seed_with_cache_writer_core_loop.body,from_seed_with_cache_writer_loop.body,wots_modes]
  rfl

theorem writer_loop_modes (w : CacheWriter S) :
    from_seed_with_cache_writer_core_loop w = from_seed_with_cache_writer_loop w := by
  funext i s sk p m
  simp only [from_seed_with_cache_writer_core_loop,from_seed_with_cache_writer_loop,writer_body_modes]

theorem writer_modes (w : CacheWriter S) :
    from_seed_with_cache_writer_core w = from_seed_with_cache_writer w := by
  funext x s
  simp only [from_seed_with_cache_writer_core,from_seed_with_cache_writer,seed_modes,
    new_core_correct,new_correct,writer_loop_modes]

theorem compact_seed_modes : from_seed_core = from_seed := by
  funext x
  simp only [from_seed_core,from_seed,writer_modes]

theorem compact_restore_modes : from_seed_and_root_core = from_seed_and_root := by
  funext x r
  simp only [from_seed_and_root_core,from_seed_and_root,seed_modes]

end Blincs.Direct
#print axioms Blincs.Direct.seed_modes
#print axioms Blincs.Direct.from_keypair_seed_core_correct
#print axioms Blincs.Direct.writer_body_modes
#print axioms Blincs.Direct.writer_loop_modes
#print axioms Blincs.Direct.writer_modes
#print axioms Blincs.Direct.compact_seed_modes
#print axioms Blincs.Direct.compact_restore_modes
