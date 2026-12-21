#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD/build"
export LEANC="$(lean --print-prefix)/bin/leanc"
cp tools/{Runner,Ratchet}.lean build/
cd build
mkdir -p native_src
{ echo "import BlincsPad"; cat ../cache/core/c2sp/BLAKE3/Blake3.lean; } >native_src/Blake3.lean
compile() {
  local m=$1 input=$1
  if [[ "$m" = Blake3 ]]; then input=native_src/Blake3; fi
  lean -R "$(dirname "$input")" -DwarningAsError=true -c "$m.c" "$input.lean" >"$m.compile.log" || { tail -50 "$m.compile.log"; return 1; }
  python3 ../tools/prune.py "$m.c"
  "$LEANC" -ffunction-sections -fdata-sections -O2 -c "$m.c" -o "$m.o"
}
export -f compile
mods=(S1_Formal SlincsV2{Fors,EndToEnd,Prob,MuNa,Log,Registration,Views,Sampling,Targets,Capped,Wire} BlincsPad Blake3 BlincsFast BlincsHash Blincs BlincsEntropy BlincsSelector BlincsStream BlincsCache BlincsStack BlincsRuntime BlincsHost)
printf '%s\n' "${mods[@]}" Runner Ratchet | xargs -P 5 -n 1 bash -ec 'compile "$1"' --
"$LEANC" -Wl,--gc-sections -o runner "${mods[@]/%/.o}" Runner.o
"$LEANC" -Wl,--gc-sections -o ratchet "${mods[@]/%/.o}" Ratchet.o
