import HaxKeySplit
import HaxIdBytes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params

def seedOf (bs : Bytes 64) : Buf 64#usize :=
  Array.make 64#usize (bs.val.map rustByte) (by rw [List.length_map,bs.property];rfl)

theorem seed_of_bytes (bs : Bytes 64) : seedBytes (seedOf bs) = bs := by
  apply Subtype.ext
  simp only [seedBytes,seedOf,Array.make_val,native_rust]

theorem seed_and_id (k : Key) :
    ∃ sk p id, SecretKey.from_keypair_seed (seedOf (Entropy.pack k)) = ok (sk,p) ∧
      bytesOf sk.sk_seed = k.secret ∧ bytesOf p = k.publicSeed ∧
      SignetId.from_parts p (shortOf (Cache.top k)) = ok id ∧
      nativeBytes id.bytes.val = keyGen k := by
  obtain ⟨id,e,h⟩ := key_id k
  have key := from_keypair_seed_correct (seedOf (Entropy.pack k))
  simp only [seed_of_bytes,Entropy.unpack_pack] at key
  exact ⟨_,_,_,key,input_value _,input_value _,e,h⟩

/-- From successful model draws to the translated byte inputs. No
    independence, randomness or OS liveness claim is assumed here. -/
theorem ratchet_to_salt (s : Entropy.State) (a b o : Seed)
    (v w : Entropy.State × List UInt8)
    (gen : Entropy.draw s (.keygen a b) = some v)
    (sig : Entropy.draw v.1 (.sign o) = some w) (m : Capped.Msg) :
    ∃ x coins sk p ks,
      (seedBytes x).val = v.2 ∧ (bytesOf coins).val = w.2 ∧
      SecretKey.from_keypair_seed x = ok (sk,p) ∧
      sk.derive_k_salt coins = ok ks ∧
      bytesOf p = (Entropy.unpack (seedBytes x)).publicSeed ∧
      digest (bytesOf ks) m.val = Cache.salt (Entropy.unpack (seedBytes x)) (bytesOf coins) m := by
  let x : Bytes 64 := ⟨v.2,(Entropy.keygen_draw _ _ _ _ gen).2.1⟩
  let c : Seed := ⟨w.2,(Entropy.signing_draw _ _ _ sig).2.1⟩
  obtain ⟨sk,p,ks,h⟩ := signer_salt_key (seedOf x) (inputOf c) m
  exact ⟨_,_,sk,p,ks,congrArg Subtype.val (seed_of_bytes x),congrArg Subtype.val (input_value c),h⟩

end Blincs.Direct
#print axioms Blincs.Direct.seed_of_bytes
#print axioms Blincs.Direct.seed_and_id
#print axioms Blincs.Direct.ratchet_to_salt
