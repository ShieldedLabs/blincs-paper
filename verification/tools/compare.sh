#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
cargo build --manifest-path compare/Cargo.toml --locked --release
mkdir -p build/production/src
sed -e 's|../cache/rust|../../cache/rust|' -e '/^\[patch.crates-io\]/,/^$/d' compare/Cargo.toml >build/production/Cargo.toml
cp compare/src/main.rs build/production/src/
cp compare/production.lock build/production/Cargo.lock
cargo build --manifest-path build/production/Cargo.toml --locked --release
python3 tools/compare.py
