#!/usr/bin/env bash
# Every function of the port is upstream's token for token, or tagged and listed in port-audit.md.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_sdam.sh
python3 -I scripts/sdam/port_diff.py third_party/mongo/driver/src
