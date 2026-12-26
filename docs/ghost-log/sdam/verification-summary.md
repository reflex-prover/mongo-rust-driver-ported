# mongo-rust-driver SDAM: verification results

[theorem_exec_sdam](../../../src/ports/sdam/exec_bridge.rs) is about a run of the ported worker, call by call, together with the members of a replica set, over a
network that loses, delays, repeats and reorders messages. It ensures:

- the run is a behavior of the [model](spec.md), and the client in it ends as the worker did (`is_world`);
- in every state of it, writes follow elections (`writes_follow_elections`) and the client is safe (`client_safe`);
- the description shows what the model's client believes, at every call (`shows`), and has no stale primary (`no_stale_server`);
- every operation was done as the standard says, in order, and nothing else was (`all_done`).

`theorem_client` has all but the first two for the client alone, with no premise on the servers. `run_client` is executable. It starts the worker and
gives it any sequence of messages and selections, and it ensures that the run is one that the theorems are about, with one operation for each input.

## What makes the statement mean what it says

- `Worker::state_match` ties the model's client to the description. The clauses are also stated on the description itself.
- The references are functions of what crossed the host's boundary: each operation in the history holds the reply, the address and the time as they were given.
- [published.rs](../../../src/ports/sdam/published.rs) spells out every definition the theorem is written with, so none can be weakened alone. `theorem_stated` and
  `operations_stated` restate the theorem with its premises written out.
- [contracts.rs](../../../src/ports/sdam/contracts.rs) states each public function's contract a second time and calls it, so a contract cannot be weakened, nor its precondition
  strengthened, in the port alone. It also states what is asked of the host a second time, and `Plain` is a host that meets it.

## What it does not say

- That a server is found, a selection ends, or a check is made.
- Which of the allowed servers is chosen.
- Which errors of an operation mark a server Unknown. 72 of the standard's test files are about that, and are not run.
- Anything about the logical session timeout but what the code does: it is only ever lowered (F5).

[spec.md](spec.md) has the whole list.

## Results

Run on 2026-12-25 with Verus 0.2026.12.20.7c69201. The logs are in [evidence/](evidence/). Everything ran on this repository's commit `56391e1`; the next one adds
the logs and this section.

- `check.sh`: 561 verified, 0 errors; no trusted items.
- `negative_controls.py`: 121 wrong versions rejected, each with the error it names, and 6 alternative fixes accepted.
- `diff.sh`: the port and unmodified upstream agree after every step of 20,000 random histories (183,686 steps, 177,386 selections, of which 41,892 had a server to
  choose). A history ends early where a fix makes the two differ (F1 3,203 times, F2 2,367, F6 622, F7 427), and where upstream's random choice of hosts
  differs from the port's (352). That choice is not seeded, so these numbers vary a little from run to run.
- The standard's test files, in `diff.sh`: the port passes 106 files for discovery and 119 for selection and staleness. Upstream fails five of the 106: the ones
  that it skips itself under RUST-1081 (F1). Not run: 72 files about errors of operations, one file whose options the driver rejects, and the tests of
  monitoring (`monitoring/`, `unified/`), which is not ported.
- `port_diff.sh`: 3 functions as upstream, 44 changed, 52 only in the port and 94 not ported; each change is tagged and audited.
- `recovery.sh`: 13 witnesses behave as described on unmodified upstream, at the pin and at head, and at the pin in a release build.
- Reflex's `ci_local.sh lint`: passed, with this case mounted.
