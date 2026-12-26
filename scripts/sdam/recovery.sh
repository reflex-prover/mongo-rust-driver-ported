#!/usr/bin/env bash
# Recovery paths and the witnesses of the findings on the unmodified driver, at the pin and at the head of third_party/mongo-head.lock,
# with overflow checks and without. The Verus port has no part in it.
set -euo pipefail
cd "$(dirname "$0")/../.."
# diff.sh and recovery.sh build the same copy of the driver, from different commits: one at a time
exec 9> third_party/.mongo-access.in-use
flock 9
scripts/fetch_sdam.sh
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/sdam/target}
for from in mongo mongo-head; do
    scripts/sdam/upstream.sh $from
    cargo +1.100.1 run --locked --manifest-path scripts/sdam/Cargo.toml --bin recovery
done
scripts/sdam/upstream.sh mongo
cargo +1.100.1 run --locked --release --manifest-path scripts/sdam/Cargo.toml --bin recovery
