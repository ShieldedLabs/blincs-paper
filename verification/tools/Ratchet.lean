import BlincsEntropy

open Blincs Blincs.Entropy SlincsV2Prob SlincsV2Prob.Sample

def seedAt (b : ByteArray) (i : Nat) : IO Seed := do
  let s := (b.extract i (i+32)).data.toList
  if h : s.length = 32 then return ⟨s,h⟩
  throw (IO.userError "partial fixture seed")

def replay (b : ByteArray) : IO ByteArray := do
  if b.size < 72 || (b.size - 72) % 65 != 0 then
    throw (IO.userError "bad fixture length")
  let count := bytesToNatLE (b.extract 0 8).data.toList
  if h : count < 2^64 then
    let mut st : State := ⟨← seedAt b 8,← seedAt b 40,⟨count,h⟩⟩
    let mut result := ByteArray.empty
    for i in [0:(b.size - 72) / 65] do
      let k := 72 + 65*i
      let a ← seedAt b (k+1)
      let r ← match b[k]! with
        | 0 => pure (Request.sign a)
        | 1 => pure (Request.keygen a (← seedAt b (k+33)))
        | 2 => pure (Request.mix a)
        | _ => throw (IO.userError "bad request")
      match draw st r with
      | none => return result.push 0
      | some (s,out) =>
        result := result.push 1 ++ bytes (le 8 s.count.val ++ s.run.val ++ s.gen.val ++ out)
        st := s
    return result
  throw (IO.userError "bad counter")

def main (args : List String) : IO Unit := do
  match args with
  | [src,out] => IO.FS.writeBinFile out (← replay (← IO.FS.readBinFile src))
  | _ => throw (IO.userError "expected fixture input and output paths")
