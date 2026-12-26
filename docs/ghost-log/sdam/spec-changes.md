# mongo-rust-driver SDAM: spec changes

Changes to the specification, the theorem or its views after the first proof, each with its reason.

| Change | Reason |
|---|---|
| `Worker` keeps the history of every operation with the description it left (`all_done`, `did`), and `run_client` runs any sequence of messages and selections | The top theorem took the client's calls as a premise. Now the code shows it, and a message that is dropped or taken for another one fails |
| `Choice` has all four results of a selection, and `NoServer` is allowed only if none of the allowed servers has a pool | A selection could have said "none" at any time |
| `called`, `grew` and `stepped` name one step of a run | With `st[c]` and `st[c + 1]` in one quantifier a wrong claim ran Verus out of resources instead of failing |

## Review round 1

A reviewer wrote 25 wrong ports: programs that do something else, with their proofs and the port's own definitions changed to fit, and with `published.rs`,
`contracts.rs` and the specification as they were. Verus accepted nine. All 25 are now rejected. They are kept as controls in
[wrong_ports.py](../../../scripts/sdam/wrong_ports.py), with one probe that the reviewer did not count.

| Accepted | Why | What closed it |
|---|---|---|
| The run gives an operation without criteria to the nearest server; the run drops the deprioritized servers | `Input::is` ties `run_client` to its inputs, and nothing said what it is | `inputs_fixed` in [published.rs](../../../src/ports/sdam/published.rs) writes out `Input::is` and `Input::ok` |
| The run makes `secondary` `secondaryPreferred` | `asked` was written out for two of its three cases | `criteria_fixed` has every case |
| Every server is filed with a round-trip time of 0 | The operation that a reply is (`hello_op`) was named and not written out | `messages_fixed` writes out `hello_op` and every case of `UpdateMessage::is` |
| A preference without options has a `maxStalenessSeconds` of 90 | The view of a preference was written out only for one with options | `criteria_fixed` has the whole view |
| Every check is dated with the clock as it was at the start | The specification asked for a time that the clock had shown at some moment | `Host::told` records each reading, in order. The history holds what the host said during each operation (`Done::said`), and `does` asks that the date of a check is a reading of that operation. `run_client` ensures that the records together are all that the host said |
| The first compatibility error stays, though its server was upgraded | The description in the specification had only "compatible, yes or no", and the contract of `update` allowed the error before | `Topology::incompatible` holds the server and the version that the error names (`Blame`), and after every update that ran to its end it is true of a server that is there (`checked`). A selection that fails with it gives the same error |
| What a check reported is filed as a bad host name | Three kinds of error had one name in the specification | `Cause` has a name for each. An error that a check reported keeps its identity, a number that stands for it |
| The first new hosts of an SRV record are taken, not some at random | Only their number was specified | `Host::choose_n` records the list and what was picked, and `by_lot` asks that the hosts taken are those, from a list of all the new ones |
| Probe: an update that a bad host name stops says that the primary is stale | The contract said when `update` fails, and not why | `updated` gives the cause, and the contracts of `update` and of the functions below it say that the error has it |

Changed beyond the gaps:

- `published.rs` now writes out every definition of the port that the claim or a contract uses, by equality and not by implication, so that a case left out
  cannot be changed with the code.
- `updates` is a relation, since several servers may be incompatible and the error names one of them. For everything else it is still the function `updated`.
- `theorem_stated` says that the behavior starts in the model's initial state, that each step is one of the model, and that every state is safe; before, it said
  so of the last state only.
- The getters of a server's description say which error they return, not only that they fail.
- `diff.sh` compares the text of the compatibility error, in the description and from a selection, and which reported error a server has.

## Review round 2

A second reviewer wrote 15 wrong ports. Verus accepted five, and a probe. None of the five changes what a function does with the values that it has. They
get round the statements. All 16 are kept as controls in [wrong_ports.py](../../../scripts/sdam/wrong_ports.py), adapted to the code as it is now. Verus rejects 15 of them, one of
these only when it verifies the case as a release build. It still accepts the last, the new public function: only a gate of `check.sh` stops that one, so
this is a check of the case and not a theorem.

| Accepted | Why | What closed it |
|---|---|---|
| An electionId is kept in eight octets, so all elections of a set look the same | `published.rs` said what number the octets of an id write, and not that there are twelve | `values_fixed`: `i.bytes@.len() == 12`. MongoDB's text: "It compares electionIds as 12-byte sequence" |
| The increment of a cluster time is kept in 16 bits | The view of a number is a number, whatever the type that holds it | [contracts.rs](../../../src/ports/sdam/contracts.rs), "what can come": every type of an input is made there from the types of BSON and of std, and the result shows each value whole. The same closes narrower types for the counter of a topologyVersion and the session timeout, which are two more controls, and any condition hidden in a type |
| In a release build no primary is stale (`cfg!(debug_assertions)`) | Verus verifies one configuration | `check.sh` verifies the case a second time without debug assertions, and [gates.py](../../../scripts/sdam/gates.py) fails on any conditional compilation, on text that depends on where or how it is compiled, and on code outside `verus!`. The port is kept twice: Verus rejects it as a release build, and the gate stops it |
| A host name that does not parse is asked for 2^64 times, so the worker never comes back | Verus shows that a call ends, and not after how much work | `Host::questions` counts every call of the host. Each function says how many it makes. An operation makes at most 6, two for each server there is, and three for each name that comes with it (`most_questions`), and `run_client` says so of a whole run (`all_questions`). Work that asks the host nothing is a named omission ([spec.md](spec.md)) |
| A new public function gives a retry the server that has just failed | `contracts.rs` restates the public functions there are, and nothing noticed a new one | [gates.py](../../../scripts/sdam/gates.py) reads Verus's own log of the case. Every executable function that others can call must be called in `contracts.rs`, where its contract is written out; the port may ask nothing of its surroundings that is not declared there; and it may implement no trait but by `#[derive]`. The only functions that hand out a server are `run_client`, `Worker::select_server` and `attempt_to_select_server` |
| Probe: the error of an update that stopped has the topologyVersion of the reply | The contract gave the cause of the error, and not the rest | `stopped` is the whole error. It has no topologyVersion |

The reviewer also tried to hide a condition in the type of an input, twice, with a `type_invariant` (a modern primary always has an electionId; `maxStalenessSeconds` is
never too small). Neither compiles, since Verus wants private fields for that, so neither is a control. "What can come" would have to prove such a condition for every input.

Changed beyond the gaps:

- `Host::to_lowercase` and `Host::parse` take `&mut self`, so that the host can count them. They leave its names and its record as they were.
- The runner of the controls counts apart what Verus rejects and what a gate stops. What a gate stops must verify, or the control fails.
