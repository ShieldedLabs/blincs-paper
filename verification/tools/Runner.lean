import Blincs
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

def main (args : List String) : IO Unit := do
  match args with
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
