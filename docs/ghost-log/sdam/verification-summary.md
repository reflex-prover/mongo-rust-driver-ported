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

Pending.
