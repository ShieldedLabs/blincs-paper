#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../cache/rust"
cargo test --workspace --locked
cargo test --workspace --locked --features glitch-hardening
cargo test --locked -p blincs-verify --no-default-features
cargo test --locked --no-default-features --test no_std_compact
cargo test --locked --no-default-features --test no_std_compact --features glitch-hardening
cargo test --locked -p blincs --no-default-features --doc
python3 tools/domain_sep.py
python3 tools/controls.py
