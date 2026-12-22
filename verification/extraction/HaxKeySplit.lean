import HaxKeyEngine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params

def seedBytes (x : Buf 64#usize) : Bytes 64 :=
  ⟨nativeBytes x.val,by rw [nativeBytes,List.length_map,x.property];rfl⟩

def secretOf (k : Key) : SecretKey :=
  ⟨inputOf k.secret,inputOf (suite.prfSkPrf k.secret k.publicSeed)⟩

theorem rust_native (xs : List U8) : (nativeBytes xs).map rustByte = xs := by
  have h (x : U8) : rustByte x.val.toUInt8 = x := by
    apply UScalar.eq_of_val_eq
    change x.val.toUInt8.toNat = x.val
    exact Nat.mod_eq_of_lt x.bv.isLt
  simp [nativeBytes,List.map_map,Function.comp_def,h]

theorem input_of_value (x : Input) : inputOf (bytesOf x) = x := by
  apply Aeneas.Std.Array.ext
  rw [inputOf,Array.make_val]
  exact rust_native _

theorem copy_seed_parts (x : Buf 64#usize) (a b : Input)
    (ha : a.val = x.val.take 32) (hb : b.val = x.val.drop 32) :
    bytesOf a = (Entropy.unpack (seedBytes x)).secret ∧
    bytesOf b = (Entropy.unpack (seedBytes x)).publicSeed := by
  constructor
  · apply Subtype.ext
    change nativeBytes a.val = (nativeBytes x.val).take 32
    rw [ha,nativeBytes,List.map_take];rfl
  · apply Subtype.ext
    change nativeBytes b.val = ((nativeBytes x.val).drop 32).take 32
    rw [hb,nativeBytes,List.map_drop, List.take_of_length_le
      (by rw [List.length_drop,nativeBytes,List.length_map,x.property];simp)]
    rfl

theorem seed_key (x : Buf 64#usize) (a b : Input)
    (ha : a.val = x.val.take 32) (hb : b.val = x.val.drop 32) :
    let k := Entropy.unpack (seedBytes x)
    (do
      let he ← HashEngine.new a Dispatch.OnCore
      let s ← core.array.Array.as_slice b
      let i ← t_sk_prf
      let y ← he.compress_at s i
      ok (SecretKey.mk a y,b)) = ok (secretOf k,inputOf k.publicSeed) := by
  obtain ⟨t,r,v,_⟩ := t_sk_prf_correct
  obtain ⟨ea,eb⟩ := copy_seed_parts x a b ha hb
  have z := compress_at_correct (bytesOf a) b.to_slice t
    (by rw [slice_val,b.property];simp)
  rw [v,slice_val] at z
  simp only [new_correct,bind_ok,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,r,z]
  let k := Entropy.unpack (seedBytes x)
  change ok (SecretKey.mk a (inputOf (short (bytesOf a) (bytesOf b).val tSkPrf)),b) = _
  rw [ea,eb,secretOf,← ea,← eb,input_of_value,input_of_value]
  rfl

theorem from_keypair_seed_correct (x : Buf 64#usize) :
    let k := Entropy.unpack (seedBytes x)
    SecretKey.from_keypair_seed x = ok (secretOf k,inputOf k.publicSeed) := by
  obtain ⟨a,ea,va⟩ := view_to x 32#usize (by simp)
  obtain ⟨b,eb,vb⟩ := view_from x 32#usize (by simp)
  let f : Input := Array.repeat 32#usize 0#u8
  have la : a.val.length = (32#usize).val := by rw [va,List.length_take,x.property];simp
  have lb : b.val.length = (32#usize).val := by rw [vb,List.length_drop,x.property];simp
  unfold viewTo at ea
  unfold viewFrom at eb
  simp only [SecretKey.from_keypair_seed,ensure_init_correct,new_buf,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,export_len,
    ea,eb]
  erw [copy_ok f.to_slice a (by rw [slice_val,f.property,la]),bind_ok,
    copy_ok f.to_slice b (by rw [slice_val,f.property,lb]),bind_ok]
  apply seed_key
  · erw [Array.from_slice_val _ _ la];exact va
  · erw [Array.from_slice_val _ _ lb];exact vb

theorem signer_salt_key (x : Buf 64#usize) (o : Input) (m : Capped.Msg) :
    ∃ sk p ks, SecretKey.from_keypair_seed x = ok (sk,p) ∧
      sk.derive_k_salt o = ok ks ∧
      bytesOf p = (Entropy.unpack (seedBytes x)).publicSeed ∧
      digest (bytesOf ks) m.val = Cache.salt (Entropy.unpack (seedBytes x)) (bytesOf o) m := by
  refine ⟨_,_,_,from_keypair_seed_correct x,derive_k_salt_correct _ o,input_value _,?_⟩
  let k := Entropy.unpack (seedBytes x)
  have sk : bytesOf (secretOf k).sk_prf = suite.prfSkPrf k.secret k.publicSeed :=
    input_value _
  have e : digest (short (suite.prfSkPrf k.secret k.publicSeed) (bytesOf o).val tKdfSalt)
      m.val = Cache.salt k (bytesOf o) m := rfl
  refine Eq.trans (congrArg (fun b => digest b m.val) (input_value _)) ?_
  exact Eq.trans
    (congrArg (fun b => digest (short b (bytesOf o).val tKdfSalt) m.val) sk) e

end Blincs.Direct
#print axioms Blincs.Direct.rust_native
#print axioms Blincs.Direct.input_of_value
#print axioms Blincs.Direct.copy_seed_parts
#print axioms Blincs.Direct.seed_key
#print axioms Blincs.Direct.from_keypair_seed_correct
#print axioms Blincs.Direct.signer_salt_key
