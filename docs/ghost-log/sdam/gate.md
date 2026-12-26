# mongo-rust-driver SDAM: gate

Run from a reflex checkout with this repository mounted at `cases/mongo-rust-driver-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/sdam/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; `gates.py` (below); Verus on the whole case, with debug assertions and without; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current | `check.log` |
| `scripts/sdam/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`) is rejected by Verus with the error it names, or verifies and is stopped by the gate it names; each alternative fix verifies | `negative-controls.txt` |
| `scripts/sdam/diff.sh` | The port and unmodified upstream agree on 20,000 random histories, after every step; the port passes the standard's test files; the host keeps its contract | `diff.log` |
| `scripts/sdam/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/sdam/recovery.sh` | Upstream, at the pin and at head, behaves on each recovery path and finding as the documents say | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

`gates.py` checks two things that Verus does not see, and a wrong port is accepted only if it passes them too:

- The program that is verified is the one that runs: no conditional compilation, no text that depends on where or how it is compiled, and no code outside `verus!`.
- Every executable function of the port that others can call has its contract in [contracts.rs](../../../src/ports/sdam/contracts.rs). It reads this off Verus's log of the case (VIR). The port
  asks nothing of its surroundings that is not declared there, and implements no trait but by `#[derive]`.

Where a fix makes the port differ, `diff.sh` ends that history and counts it.

`scripts/sdam/upstream.sh` adds one file to a copy of upstream (`access.rs`, plain-data wrappers around private functions) and checks that nothing else
in the copy differs.
