# mongo-rust-driver SDAM: gate

Run from a reflex checkout with this repository mounted at `cases/mongo-rust-driver-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/sdam/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; `gates.py` (below); Verus on the whole case, with debug assertions and without; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifest is empty; `audit-surface.md` is current | `check.log` |
| `scripts/sdam/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`) is rejected by Verus with the error it names, or verifies and is stopped by the gate it names; each alternative fix verifies | `negative-controls.txt` |
| `scripts/sdam/diff.sh` | The port and unmodified upstream agree on 20,000 random histories, after every step and on every selection, by new copies of the description and by older ones; the port passes the standard's test files; the host keeps its contract | `diff.log` |
| `scripts/sdam/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/sdam/recovery.sh` | Upstream, at the pin and at head, behaves on each recovery path and finding as the documents say | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

`gates.py` checks what Verus does not see, and a wrong port is accepted only if it passes this too:

- The program that is verified is the one that runs: no conditional compilation, no text that depends on where or how it is compiled, no code outside `verus!`, and a harness that only lists files.
- The attributes, the macros and the traits that the port implements are those of three short lists. What is not on a list is stopped, harmless or not.
- Nothing is taken on faith, in the port or in the specification: Verus's log of the case (VIR) has no assumption, no function without a body, and none that Verus was told to check less of
  (`external_body`, a loop that need not end, a raised limit). Every function of `contracts.rs` and `published.rs` is in the log.
- Every part of every type of the port is held against its type in [published.rs](../../../src/ports/sdam/published.rs) (`*_typed`). A type that is new, or that has a part more, is stopped.
- What the port's programs call outside the port, of std, vstd or the framework, is on a list of 27 functions. None waits for anything, and none takes memory for a number of elements that it is told. No
  executable function calls itself. Verus proves neither, since it does not know of waiting, memory or the stack.
- Every executable function of the port that others can call has its contract in [contracts.rs](../../../src/ports/sdam/contracts.rs), and every constant its value. This too is read off the log. The port
  asks nothing of its surroundings that is not declared there. The one trait that it implements with code of its own is `PartialEq` for addresses, which has its contract there.

Where a fix makes the port differ, `diff.sh` ends that history and counts it.

`scripts/sdam/upstream.sh` adds one file to a copy of upstream (`access.rs`, plain-data wrappers around private functions) and checks that nothing else
in the copy differs.
