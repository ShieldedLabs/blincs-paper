import Lean
import SlincsV2Reduction
import BlincsStream
import BlincsEqObject
import BlincsEqDecode
import BlincsEquality
import BlincsBuckets
import BlincsDecode
import BlincsObject
import BlincsMachine
import BlincsHost
import BlincsCns
import BlincsRuntime
import BlincsStack
import BlincsEntropy
import BlincsCache
import BlincsRust
import Sound

/- Read only elaborated constants of the pinned proof modules. Keep type
   references separate from theorem proofs and definition bodies. -/
open Lean
set_option maxHeartbeats 0
run_cmd Lean.Elab.Command.liftTermElabM do
  let env ← getEnv
  let extra := (← IO.getEnv "EXTRACTED_MODULES").getD ""
  let path := if extra.isEmpty then "build/declarations.jsonl" else "build/hax-declarations.jsonl"
  let out ← IO.FS.Handle.mk path .write
  for mod in env.header.moduleNames, md in env.header.moduleData do
    let m := mod.toString
    if !extra.isEmpty then
      if !(extra.trimAscii.toString.splitOn " ").contains m then continue
    else if !(m.startsWith "SlincsV2" || m.startsWith "Blincs" ||
          ["Blake3","Generic","Bridge","Term","Sound","S1_Formal"].contains m) then continue
    for c in md.constants do
      let cid := c.name
      let kind := match c with
        | .thmInfo .. => "theorem"
        | .defnInfo .. => "definition"
        | .ctorInfo .. => "constructor"
        | .inductInfo .. => "inductive"
        | .recInfo .. => "recursor"
        | .opaqueInfo .. => "opaque"
        | .axiomInfo .. => "axiom"
        | .quotInfo .. => "quotient"
      let pos ← findDeclarationRanges? cid
      let line := pos.map (·.range.pos.line) |>.getD 0
      let last := pos.map (·.range.endPos.line) |>.getD 0
      let typ := c.type.getUsedConstants.map (·.toString)
      let deps := (c.value? true).map (·.getUsedConstants) |>.getD #[]
      let mut stmt := ""
      if line > 0 && !cid.isInternal && !c.isUnsafe then
        stmt := (← Meta.ppExpr c.type).pretty 100
      let recd := Json.mkObj [
        ("id",toJson cid.toString),("module",toJson m),("kind",toJson kind),
        ("start",toJson line),("end",toJson last),("type",toJson typ),
        ("value",toJson (deps.map (·.toString))),("statement",toJson stmt)]
      out.putStrLn recd.compress
  out.flush
