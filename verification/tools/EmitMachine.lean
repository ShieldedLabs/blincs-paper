import BlincsDecode
open Blincs.Machine
def emit (name : String) (arch : Isa) (bytes : List Nat) : IO Unit := do
  let some prog := decode arch bytes | throw (IO.userError s!"undecodable body {name}")
  let text := (repr prog).pretty 90
  IO.println ("def " ++ name ++ "_program : List Inst :=\n  " ++
    text.replace "Blincs.Machine.Inst." ".")
  IO.println "-- split"
