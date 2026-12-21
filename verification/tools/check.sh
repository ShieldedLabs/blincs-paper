#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
paper=${PAPER:-cache/paper}
test "$(git -C "$paper" rev-parse HEAD)" = 196261e6a4633b43a2255c387f21d16375d6c47f
test -z "$(git -C "$paper" status --porcelain --untracked-files=no)"
mkdir -p build logs
export LEAN_PATH="$PWD/build"
lean --version | tee logs/lean.version
grep -q '4.36.0,.*611c117bf' logs/lean.version
for m in S1_Formal SlincsV2{Fors,Reduction,EndToEnd,Prob,MuNa,Log,Registration,Views,Sampling,Targets,Capped,Wire}; do
 cp "$paper/lean/$m.lean" "build/$m.lean"
done
cp src/*.lean build/
cd build
for m in S1_Formal SlincsV2{Fors,Reduction,EndToEnd,Prob,MuNa,Log,Registration,Views,Sampling,Targets,Capped,Wire} BlincsHash Blincs; do
 echo "$m"
 lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "../logs/$m.log" || { tail -60 "../logs/$m.log"; exit 1; }
done
python3 ../tools/axioms.py
"$(lean --print-prefix)/bin/leanchecker" --verbose --fresh Blincs
"$(lean --print-prefix)/bin/leanchecker" --verbose SlincsV2Reduction
