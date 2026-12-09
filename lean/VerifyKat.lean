import Blincs128.VerifyRef

open Blincs128.VerifyRef

/-- Minimal extractor for `"key": "hex..."` fields inside `blincs_0x63_kat.json`. -/
def extractAllHex (content : String) (key : String) : Array String := Id.run do
  let needle := s!"\"{key}\": \""
  let parts := content.splitOn needle
  let mut out : Array String := #[]
  for idx in [1:parts.length] do
    let rest := parts[idx]!
    match rest.splitOn "\"" with
    | hex :: _ => out := out.push hex
    | [] => pure ()
  return out

def main (args : List String) : IO UInt32 := do
  -- 1. Standard BLAKE3("abc") sanity check
  let abcGot := bytesToHex (blake3Hash b3IV 0 "abc".toUTF8)
  let abcExp := "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
  if abcGot != abcExp then
    IO.eprintln s!"BLAKE3(\"abc\") FAILED: got {abcGot}"
    return 1
  IO.println "BLAKE3(\"abc\") pure-Lean reference: PASS"

  -- 2. Verify all official BLINCS-128 (0x63) E2E KATs + negative bit flips
  let path := args.headD "../blincs_0x63_kat.json"
  let content ← IO.FS.readFile path
  let vks  := extractAllHex content "vk"
  let msgs := extractAllHex content "message"
  let sigs := extractAllHex content "sig"
  if vks.size == 0 || vks.size != msgs.size || vks.size != sigs.size then
    IO.eprintln s!"Failed to parse KAT JSON at {path} (vks={vks.size}, msgs={msgs.size}, sigs={sigs.size})"
    return 1

  for i in [:vks.size] do
    let vk  := hexToBytes vks[i]!
    let msg := hexToBytes msgs[i]!
    let sig := hexToBytes sigs[i]!
    if !verify0x63 vk msg sig then
      IO.eprintln s!"KAT {i} (len={msg.size}) FAILED verification!"
      return 1
    IO.println s!"KAT {i} (msg_len={msg.size} B, sig_len={sig.size} B): PASS"

    -- Negative test: flip 1 bit in 11 distinct regions (incl. pk_seed at 32) + wrong message
    let offsets : Array Nat := #[0, 32, 56, 60, 72, 136, 392, 1416, 3464, 5000, 6519]
    for off in offsets do
      let bad := sig.set! off ((sig.get! off) ^^^ 1)
      if verify0x63 vk msg bad then
        IO.eprintln s!"KAT {i} negative bit-flip at offset {off} ACCEPTED!"
        return 1
    let badMsg := msg ++ ByteArray.mk #[0x00]
    if verify0x63 vk badMsg sig then
      IO.eprintln s!"KAT {i} wrong message ACCEPTED!"
      return 1

  IO.println s!"All {vks.size} official 0x63 E2E KATs + {vks.size * 12} negative tests PASSED in pure Lean 4!"
  return 0
