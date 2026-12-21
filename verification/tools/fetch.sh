#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p cache
fetch() {
  local folder=cache/$1 slug=$2 revision=$3
  if [ ! -e "$folder" ]; then
    git init -q "$folder"
    git -C "$folder" remote add origin "https://github.com/servil-software-factory/$slug.git"
    git -C "$folder" fetch --depth 1 origin "$revision"
    git -C "$folder" checkout --detach FETCH_HEAD
  fi
  test "$(git -C "$folder" rev-parse HEAD)" = "$revision"
  test -z "$(git -C "$folder" status --porcelain --untracked-files=no)"
}
fetch paper blincs-paper 196261e6a4633b43a2255c387f21d16375d6c47f
fetch rust blincs 27445c6005f8f8a7702078a77452e01ce71db865
fetch core BLAKE3 b11ce5e5f98016088c3c23edce871816207e6ec9
