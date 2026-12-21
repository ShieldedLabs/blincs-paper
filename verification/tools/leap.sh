#!/usr/bin/env bash
# Optional development path in a separate directory after tools/check.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/leap
cp lean-toolchain build/leap/
while read -r m count; do
  if [ -f "src/$m.lean" ]; then
    cp "src/$m.lean" build/leap/
  else
    cp "build/$m.lean" build/leap/
  fi
done < tools/modules
python3 - <<'PY'
from pathlib import Path
import json
modules=[s.split()[0] for s in Path('tools/modules').read_text().splitlines()]
Path('build/leap/lakefile.toml').write_text(
    'name = "formal"\n[[lean_lib]]\nname = "Blincs"\nglobs = '+json.dumps(modules)+'\n')
PY
cd build/leap
exec "${LEAP:-leap}" lean "${1:-BlincsStream}.lean"
