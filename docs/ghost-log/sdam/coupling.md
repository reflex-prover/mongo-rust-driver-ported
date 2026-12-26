# mongo-rust-driver SDAM: coupling

[worker.rs](../../../src/ports/sdam/worker.rs) stands where the driver's `TopologyWorker` does, together with one attempt of `select_server` in its two steps, the look and the choice. It holds the topology
description, a ghost journal ([journal.rs](../../../src/ports/sdam/journal.rs)) and a ghost history. The journal has the log, what was received and what was
handed out. Every action is one closed segment of the log: its trigger, one `Set` of the whole state, its message if it has one, and the close.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Worker::state_match`. `is_set`, `newest` and `primaries` are read off the description. `trusted`, `looks` and `writes` are the log's alone; the comment there says how they stand to the code. `saw_all` ties each look in the log to the copy that was given out |
| IOMatch | `Journal::io_ok`: the records of what crossed are what the log says was received and sent. `update_server` records the reply as the host gave it, and `select_server` the server that it hands out |
| LogLegal | `Journal::inv`, kept by `record`: an action needs its guard `client_can` in the state before it |
| Growth | `log_grows` at every step |
| Composition | `theorem_exec_sdam` in [exec_bridge.rs](../../../src/ports/sdam/exec_bridge.rs): `theorem_exec_run` makes one behavior of the client's log and the members' logs, and `world_is_safe` holds in every state of it |

## Which action an operation is

| Operation | Action | Proved by |
|---|---|---|
| A reply (`update_server`) | `Hear`. Its claim is trusted if the server is known, the reply is not older by topologyVersion, the set name fits and the tuple is not stale | `hello_is_heard` |
| A failed check, a new seed list, a cluster time, the start | `Forget`: the primaries can only become fewer | `failure_is_forgotten`, `sync_is_forgotten`, `time_is_forgotten`, `starts` |
| An operation takes a copy of the description (`observe_latest`) | `Look`. It sends nothing | `one_look_more` |
| A selection for the primary that found a server | `Write { to, by }`. `by` is the number of the look whose copy it went by | `write_is_allowed` |
| A selection with criteria that found a server | `Read` | |
| A selection that found none or failed | None. It is in the history, and the log does not change | |

## Not recorded in the log

- The parts of the description that the clauses do not speak of: the other server types, sets of hosts, sessions, compatibility. The history has them, and
  `all_done` says that each is what the standard's table gives.
- A selection with criteria for a read that prefers the primary is a `Read`, even if it gets the primary.
