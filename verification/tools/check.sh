#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
paper=${PAPER:-cache/paper}
bash tools/fetch.sh
test "$(git -C "$paper" rev-parse HEAD)" = 196261e6a4633b43a2255c387f21d16375d6c47f
test -z "$(git -C "$paper" status --porcelain --untracked-files=no)"
mkdir -p build logs
export LEAN_PATH="$PWD/build"
lean --version | tee logs/lean.version
grep -q '4.36.0,.*611c117bf' logs/lean.version
for m in S1_Formal SlincsV2{Fors,Reduction,EndToEnd,Prob,MuNa,Log,Registration,Views,Sampling,Targets,Capped,Wire}; do
 cp "$paper/lean/$m.lean" "build/$m.lean"
done
cp cache/core/c2sp/BLAKE3/Blake3.lean cache/core/tools/verify/lean/{Generic,Bridge,Term,Sound}.lean build/
cp src/*.lean build/
python3 tools/comparison.py
cmp build/BlincsEqObject.lean generated/BlincsEqObject.lean
python3 tools/counters.py
cmp build/BlincsRust.lean generated/BlincsRust.lean
cd build
while read -r m checks; do
 if [ "$m" = BlincsObject ]; then
   (cd .. && python3 tools/machine.py && cmp build/BlincsObject.lean generated/BlincsObject.lean &&
     cmp build/HaxObject.lean extraction/HaxObject.lean)
 fi
 echo "$m"
 lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "../logs/$m.log" || { tail -60 "../logs/$m.log"; exit 1; }
done < ../tools/modules
python3 ../tools/axioms.py
"$(lean --print-prefix)/bin/leanchecker" --verbose --fresh BlincsStream
for mod in BlincsEqObject BlincsEqDecode BlincsEquality BlincsBuckets BlincsObject BlincsDecode BlincsMachine BlincsHost BlincsCns BlincsRuntime BlincsStack BlincsEntropy BlincsCache BlincsCodegen BlincsRust SlincsV2Reduction Sound Bridge Generic Term; do
  "$(lean --print-prefix)/bin/leanchecker" --verbose "$mod"
done
cd ..
lean --run cache/core/tools/verify/lean/Emit.lean build/compress.json build/samples.json
cmp build/compress.json cache/core/tools/verify/lean/compress.json
lean --run build/Emit.lean
cmp build/counters.rs generated/counters.rs
lean tools/Export.lean
