# mongo-rust-driver SDAM: gate

Run from a reflex checkout with this repository mounted at `cases/mongo-rust-driver-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/sdam/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current | `check.log` |
| `scripts/sdam/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`) is rejected with the error it names, and each alternative fix verifies | `negative-controls.txt` |
| `scripts/sdam/diff.sh` | The port and unmodified upstream agree on 20,000 random histories, after every step; the port passes the standard's test files; the host keeps its contract | `diff.log` |
| `scripts/sdam/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/sdam/recovery.sh` | Upstream, at the pin and at head, behaves on each recovery path and finding as the documents say | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

Where a fix makes the port differ, `diff.sh` ends that history and counts it.

`scripts/sdam/upstream.sh` adds one file to a copy of upstream (`access.rs`, plain-data wrappers around private functions) and checks that nothing else
in the copy differs.
