import BlincsRuntime
import BlincsStack
open Blincs SlincsV2Prob.Sample SlincsV2Prob.Capped

def readBytes (path : String) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

def readSeed (path : String) : IO Seed := do
  let b ← readBytes path
  if h : b.length = 32 then return ⟨b,h⟩
  throw (IO.userError "expected 32 bytes")

def readMsg (path : String) : IO Msg := do
  let b ← readBytes path
  if h : b.length < 2^64 then return ⟨b,h⟩
  throw (IO.userError "message too long")

def writeBytes (path : String) (b : List UInt8) : IO Unit :=
  IO.FS.writeBinFile path ⟨b.toArray⟩

def stackBatch (k : Key) (vk table : String) (cases : List String) : IO Unit := do
  let s := Stack.keyStack k
  let root := Stack.peek 14 s
  let key := SlincsV2EndToEnd.concreteEncVK (k.publicSeed,root)
  writeBytes vk key
  let read := Stack.cache 7 s suite.defNode
  let nodes := (List.range 256).flatMap fun i => (read i).val
  writeBytes table nodes
  for dir in cases do
    let opt ← readSeed (dir ++ "/opt")
    let m ← readMsg (dir ++ "/msg")
    let some sig := Cache.cachedSign k opt m (Cache.compact (Cache.hash k) (Cache.tip k) read root)
      | throw (IO.userError "cache check stopped")
    if Stream.check key m (sig ++ [174,235,19]) != some (true,[174,235,19]) then
      throw (IO.userError "framed verification")
    writeBytes (dir ++ "/stack") sig

def main (args : List String) : IO Unit := do
  match args with
  | "stack" :: s :: p :: v :: c :: cases => stackBatch ⟨← readSeed s,← readSeed p⟩ v c cases
  | ["key",s,p,v] => writeBytes v (keyGen ⟨← readSeed s,← readSeed p⟩)
  | ["sign",s,p,o,m,r] =>
    writeBytes r (sign ⟨← readSeed s,← readSeed p⟩ (← readSeed o) (← readMsg m))
  | ["verify",v,m,r] =>
    IO.println (verify (← readBytes v) (← readMsg m) (← readBytes r))
  | ["hash",k,b,t,r] =>
    let key ← readSeed k
    let block ← readBytes b
    if t = "tree" then writeBytes r (digest key block).val
    else if let some ctr := t.toNat? then writeBytes r (short key block ctr).val
    else throw (IO.userError "expected counter")
  | _ => throw (IO.userError "expected key, sign, verify or hash")
