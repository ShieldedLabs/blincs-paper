#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cmp build/compress.json cache/core/tools/verify/lean/compress.json
cd cache/core
python3 tools/verify/prove_packed_x86.py
python3 tools/verify/prove_packed_aarch64.py
cd ../..
python3 tools/objects.py
python3 tools/capture.py
cmp build/counter-bytes.json generated/counter-bytes.json
