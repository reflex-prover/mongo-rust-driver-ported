#!/usr/bin/env bash
# upstream.sh [mongo|mongo-head]: a copy of the unmodified checkout with one module more, access.rs, and two lines that declare it.
set -euo pipefail
cd "$(dirname "$0")/../../third_party"
from=${1:-mongo}; to=mongo-access
mkdir -p $to
rsync -a --delete --exclude .git --exclude target "$from/" $to/
mkdir -p $to/driver/src/sdam
cp ../scripts/sdam/access.rs $to/driver/src/sdam/reflex_access.rs
printf '\npub mod reflex_access;\n' >> $to/driver/src/sdam.rs
printf '\npub use sdam::reflex_access;\n' >> $to/driver/src/lib.rs
# nothing else differs
changed=$(diff -rq --exclude .git --exclude target "$from" $to | LC_ALL=C sort || true)
[[ $changed == "Files $from/driver/src/lib.rs and $to/driver/src/lib.rs differ
Files $from/driver/src/sdam.rs and $to/driver/src/sdam.rs differ
Only in $to/driver/src/sdam: reflex_access.rs" ]] || { echo "unexpected difference: $changed"; exit 1; }
for f in lib sdam; do
    [[ $(diff "$from/driver/src/$f.rs" $to/driver/src/$f.rs | grep '^[<>]' | grep -vc '^> *$') == 1 ]] || { echo "$f.rs differs in more than the declaration"; exit 1; }
done
echo "$to: $from @ $(git -C "$from" rev-parse HEAD) and access.rs"
