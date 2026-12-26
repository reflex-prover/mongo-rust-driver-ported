#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
# diff.sh and recovery.sh build the same copy of the driver, from different commits: one at a time
exec 9> third_party/.mongo-access.in-use
flock 9
scripts/fetch_sdam.sh
scripts/sdam/upstream.sh
: "${VERUS_BIN:?Set VERUS_BIN to the Verus release binary}"
vdir=$(dirname "$(realpath "$VERUS_BIN")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$REFLEX" && "$VERUS_BIN" --cfg vstd_hash_wf --crate-name=sdam_port --crate-type=rlib --compile \
    "$CASE_REL/src/sdam_harness.rs" -o "$out/libsdam_port.rlib")
cargo +1.100.1 rustc --locked --manifest-path scripts/sdam/Cargo.toml --bin diff -- \
    -L "dependency=$vdir" --extern "sdam_port=$out/libsdam_port.rlib" --extern "vstd=$vdir/libvstd.rlib"
"${CARGO_TARGET_DIR:-scripts/sdam/target}/debug/diff"
