#!/usr/bin/env bash
# Run after tools/check.sh. Use tools/extract.sh to also regenerate the raw translations.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH
root=$PWD
pkg=${HAX_LEAN_DIR:-"$PWD/cache/hax/lean"}
mkdir -p "$pkg" build logs
lean --version | tee logs/lean.version
grep -q '4.36.0,.*611c117bf' logs/lean.version
test -s build/BlincsRust.olean
test -s build/BlincsCache.olean
cp extraction/{lakefile.toml,lake-manifest.json} lean-toolchain "$pkg/"
(
  cd "$pkg"
  if [ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
    lake exe cache get > "$root/logs/hax-mathlib.log" 2>&1 ||
      { tail -15 "$root/logs/hax-mathlib.log"; exit 1; }
  fi
  lake build CoreModels > "$root/logs/hax-deps.log" 2>&1 ||
    { tail -15 "$root/logs/hax-deps.log"; exit 1; }
  lake env printenv LEAN_PATH > "$root/build/hax-path"
)
cmp extraction/lake-manifest.json "$pkg/lake-manifest.json"
export LEAN_PATH="$root/build:$(cat build/hax-path)"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
cp extraction/*.lean build/
python3 tools/adapter.py build
python3 tools/borrow.py build
python3 tools/writer.py build
python3 -B tools/capture_sign.py build
python3 -B tools/chunk.py build
python3 -B tools/stream_layer.py build
python3 -B tools/fors.py build
python3 -B tools/message.py build
python3 -B tools/stream_top.py build
python3 -B tools/subtree.py build
python3 -B tools/core_fors.py build
python3 tools/hax_counters.py
for m in RustSelector RustSigner RustVerifier RustShape RustPair RustTreeTypes RustTree RustQuad RustExports RustKeysTypes RustKeys RustRange RustCoreRangeTypes RustCoreRange RustStackTypes RustStack RustWotsExports RustWots RustCoreWots RustBorrow RustWriterTypes RustWriterExports RustWriter RustCoreWriter RustCaptureExports RustCoreCapture RustChunk RustStreamLayer RustFors RustMessageTypes RustMessage RustStreamTopTypes RustStreamTop RustVerifyID RustWrapper RustCoreSubTypes RustCoreSub RustForsExports RustCoreForsTypes RustCoreFors HaxCounters; do
  cmp "extraction/$m.lean" "build/$m.lean"
done
cd build
python3 ../tools/hax_build.py
cd ..
{
  awk '{print "import " $1}' extraction/modules
  cat tools/Export.lean
} > build/HaxExport.lean
EXTRACTED_MODULES="$(cut -d' ' -f1 extraction/modules | paste -sd' ')" lean build/HaxExport.lean
