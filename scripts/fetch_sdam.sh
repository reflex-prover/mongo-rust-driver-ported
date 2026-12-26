#!/usr/bin/env bash
# Unmodified checkouts at the pinned commits: the MongoDB Rust driver, its head when the findings were last tried, and the driver
# specifications.
set -euo pipefail
cd "$(dirname "$0")/../third_party"
fetch() {
    local dir=$1 lock=$2 url commit
    url=$(sed -n 's/^url=//p' "$lock")
    commit=$(sed -n 's/^commit=//p' "$lock")
    if [[ ! -d $dir/.git ]]; then
        git init -q "$dir"
    fi
    if [[ $(git -C "$dir" rev-parse -q --verify HEAD || true) != "$commit" ]]; then
        git -C "$dir" fetch -q --depth 1 "$url" "$commit"
        git -C "$dir" checkout -q --detach FETCH_HEAD
    fi
    [[ $(git -C "$dir" rev-parse HEAD) == "$commit" ]] || { echo "Wrong upstream commit" >&2; exit 1; }
    git -C "$dir" diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
    echo "$dir @ $commit"
}
fetch mongo mongo.lock
fetch mongo-head mongo-head.lock
fetch specifications specifications.lock
