import BlincsHost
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

def saveState (path : String) (s : Entropy.State) : IO Unit :=
  writeBytes path (Entropy.le 8 s.count.val ++ s.run.val ++ s.gen.val)

def hostBatch (dir : String) (cases : List String) (ratchet : Bool) : IO Unit := do
  let (state,k) ← if ratchet then do
      let st : Entropy.State := ⟨← readSeed (dir++"/run"),← readSeed (dir++"/gen"),0⟩
      let some (s,k) := Host.generate st (← readSeed (dir++"/a")) (← readSeed (dir++"/b"))
        | throw (IO.userError "keygen stopped")
      saveState (dir++"/after") s
      writeBytes (dir++"/seed") (Entropy.pack k).val
      pure (some s,k)
    else do
      let raw ← readBytes (dir++"/seed")
      if h : raw.length = 64 then pure (none,Entropy.unpack ⟨raw,h⟩)
      else throw (IO.userError "seed must have 64 bytes")
  let cache := Host.init k
  writeBytes (dir++"/host-vk") (Host.publicKey cache)
  let mut nodes := ByteArray.empty
  for slot in [1:32768] do
    nodes := nodes ++ bytes (cache.read slot).val
  IO.FS.writeBinFile (dir++"/host-nodes") nodes
  let mut next := state
  for folder in cases do
    let m ← readMsg (folder++"/msg")
    if let some s := next then
      let os ← readSeed (folder++"/os")
      let some (t,o) := Host.coins s os | throw (IO.userError "no coins")
      saveState (folder++"/draw") t
      writeBytes (folder++"/opt") o.val
      let some (u,some sig) := Host.session cache true s os (some m) (some m)
        | throw (IO.userError "session stopped")
      next := some u
      saveState (folder++"/mix") u
      writeBytes (folder++"/host") sig
    else
      let o ← readSeed (folder++"/opt")
      let x := Runtime.selector k.publicSeed (Cache.salt k o m) m
      let some sig := Host.release cache false o m x
        | throw (IO.userError "host stopped")
      writeBytes (folder++"/host") sig
    if !(verify (Host.publicKey cache) m (← readBytes (folder++"/host"))) then
      throw (IO.userError "rejected host signature")

def main (args : List String) : IO Unit := do
  match args with
  | "host" :: dir :: cases => hostBatch dir cases false
  | "session" :: dir :: cases => hostBatch dir cases true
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
