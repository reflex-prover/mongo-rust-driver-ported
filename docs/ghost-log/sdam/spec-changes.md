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

## Review round 3

A third reviewer wrote 18 wrong ports and one probe. Verus accepted seven, and the probe. The reviewer did not run the gates of `check.sh`: those of the reviewed commit already
stop two of the seven and the probe, and five got through everything. None of the seven changes what a result that the specification speaks of means. All 19 are kept as controls in
[wrong_ports.py](../../../scripts/sdam/wrong_ports.py). Verus now rejects 16 of them. The other three it still accepts, and a gate stops them, so for those this is a check of the case and
not a theorem.

| Accepted | Why | What closed it |
|---|---|---|
| The description has a new public field, the address of the last server that claimed to be the primary, a deposed one too | `published.rs` said what each known field means, and nothing noticed a new one | "The values have no other parts" in [published.rs](../../../src/ports/sdam/published.rs): two values of a type that agree on the fields named there are the same value. It is said of every struct that the port's code has. With a new field the proof fails |
| The worker has a new public field, a copy of the description for those who watch it, which a bad host name keeps from being renewed | The same | The same |
| A selection gives, in a new field, the address of another server than the one it gives | The same | The same |
| A server that was never checked says that it was last checked in 1970 | The view of a description had the date only if there was a reply | The date is in the view also before the first check, and it is none. The standard: "`lastUpdateTime`: when this server was last checked. Default "infinity ago"" |
| `==` on addresses is derived, and says that `db1` and `db1:27017` are two servers | The port's comparison was a function of its own, `eq`, so the operator was free for a trait that nothing speaks of | The port implements `PartialEq`, as upstream does, and `contracts.rs` says what `==` and `!=` give. The attributes are a list (below), and only copies of plain values may be derived |
| A variable of the build switches the check for a stale primary off (`option_env!`) | Verus sees the program as it is where Verus runs | A gate had it. Now the macros that the port may use are a list of three |
| A selection waits until the server that it drew is idle, with the attribute that lets a loop go on for ever | The attribute switches off one of Verus's checks | `check.sh` had it in its list of forbidden attributes. Now the attributes that the port may have are a list, and the gate reads in Verus's log that no function has less checked than the others |
| Probe: a new function, public in the crate, gives the first server there is | As in round 2 | The gate of round 2 has it, since it reads the visibility off Verus's log |

Looking for more of these kinds, we found and closed what follows. Each has a control, but for the order of a reply's hosts.

- **A name of the language with another meaning.** `contracts.rs` and `published.rs` took all names of the port's files (`use super::types::*`). A port that calls `u16` by the name `u32` changed what
  the contracts say, and `srvMaxHosts` could be kept in 16 bits. The two files now name what they take, one by one.
- **A server listed twice.** The lists that the filters of the selection give were compared as sets. The standard draws "from the set of suitable servers in the latency window", so a server that is
  there twice would be drawn more often. `once` says that none is. Likewise the hosts that a reply lists are now said to be parsed name by name, in the reply's order.
- **The date of a failed check in a copy.** A copy of a description keeps it.
- **Constants.** `contracts.rs` says the value of each public constant, and a gate finds one that it does not have.
- **What the gate could not read.** It took a quotation mark in a comment for the start of a string, so a condition between two such comments could be hidden from it. It now reads comments and strings
  as the compiler does.
- **What is taken on faith.** The trusted manifest looks for words at the start of a line, and `admit` under another name is none of them. The gate now reads in Verus's log that no function of the port or the
  specification has an assumption, no body, or less checked than the others.
- **Statements left out.** The gate fails if Verus did not see each function of `contracts.rs` and `published.rs`.

`worker_start` in `contracts.rs` hides definitions that it only passes on. Without that, the wrong port that drops failures ended in a resource limit and not in a verdict.

## Review round 4

A fourth reviewer wrote 20 wrong ports and two probes, and again ran Verus alone. Verus accepted ten, and both probes. All 22 are kept as controls in
[wrong_ports.py](../../../scripts/sdam/wrong_ports.py). Verus now rejects 20 of them. Two it still accepts, the lock and the room for a list, and a gate stops them.

Nine of the ten have one cause: a statement names a place in a value, and the compiler infers what is there. So a new type can stand in between, whose view says less than it holds, or something else.

| Accepted | What a user would see | What closed it |
|---|---|---|
| A failed check loses its topologyVersion on the way to the worker | An older reply of the same server is taken, and a deposed primary is the primary again | "The parts of the values have these types" in [published.rs](../../../src/ports/sdam/published.rs): each part of each type is held against a value of the type that it must have. A part of another type is a proof that fails (`Is`). A gate reads in Verus's log that no part of any type of the port is missing there: 118 parts of 31 types |
| A reply loses its electionId on the way to the worker | All elections look alike | The same |
| Of the messages that waited together only the last is handled | The new primary's reply is dropped | The same |
| An electionId is kept in eight octets, in a type that is viewed as twelve | The first eight octets of real electionIds are the same for all elections of a set | The same |
| The error of an incompatible topology comes with a server to use instead | A write goes to a secondary, and the record says that no server was given | The same |
| The worker has the primary's address beside the description, and a new list of hosts does not renew it | Writes go to a server that has left the SRV record | The same |
| A server that is too new is reported as too old. The truth is in a part that only the proof sees | The operator upgrades the server and not the driver | The same |
| Only the first tag set is tried | A read finds no server, though its second tag set has one | The same |
| The compatibility error shows a server without its port. The port is in a part that only the proof sees | Of two members on one machine the operator upgrades the wrong one | The same |
| A selection waits for a lock of vstd that it holds itself | The operation never gets its server | A gate: what the port may call of std and vstd is a list of 27 functions. None of them waits for anything. Verus shows that loops end, and says nothing of locks, so this is a check of the case and not a theorem |
| Probe: the claim about the client alone has a premise on the servers | [property-map.md](property-map.md) says that it has none | `client_stated` in `published.rs` says that claim again, with its one premise |
| Probe: room for as many numbers as a reply says is asked for at once | One small reply stops the worker, for want of memory | The list of what the port may call has nothing that takes memory for a number of elements. That a call may run out of memory stays an omission, and [spec.md](spec.md) now says what a reply can do to it |

Ours, of the same kinds, each with a control:

- **The payload of the criteria.** The reviewer named three places that no statement gave a type and that no wrong port used. For one of them we wrote one: `maxStalenessSeconds` is dropped, and
  the view of the criteria has none. Verus rejects it.
- **A function that calls itself.** Verus shows that it ends, and not that the stack is large enough. A search that calls itself for each server of a list fails on a long one. The gate now finds
  every executable function of the port that calls itself; there is none.
- **A type that nothing speaks of.** The gate fails on it.

This was the last of the four rounds. What closed its gaps has not been reviewed by anyone else.

## After the reviews: an independent check of the documents

A check of the finished case found that the documents claimed more than the theorem says. The specification, the port and the proofs did not change; the documents did.

- **Clause 3b.** The documents gave "no older election's primary" for every client. `writes_follow_elections` and `no_older_write` have conditions on the primaries that the client has trusted
  (`all_modern`, `all_before`), and say nothing of a client that has trusted primaries from before 6.0 and from 6.0 on. A lemma on a copy, which Verus accepts, has such a client that writes to the older
  election's primary after the newer one's. It keeps the standard's rules, and `client_safe` is true at the end. [property-map.md](property-map.md) now has the exception and this example.
- **Addresses.** That a member answers only under its own address, and that the address leads to it for the whole run, is a premise of `writes_follow_elections` that no document named.
- **What the caller does first.** The documents did not say that upstream may change the criteria of an aggregation before the attempt that is ported.

A stronger statement was possible, for more clients. It was left for later then, and is part of the case now ("The exceptions made narrower" below).

## After a second check: an operation looks, and chooses later

The second independent check found that the theorem took every selection to run on the worker's description, between two messages, and that no document said so. The driver does otherwise: an operation takes a copy of the
published description and chooses by it in its own task. So "a write never goes to an older election's primary after the client has trusted a newer one" was claimed, and is false of the driver when the newer
primary is trusted between the two steps. This time the specification, the port and the theorem changed:

| | Before | Now |
|---|---|---|
| Model | `Write { to }`, allowed if `to` is held to be the primary | `Look` records what the client believes. `Write { to, by }` is allowed if the look number `by` held `to` to be the primary |
| Clause 3b | Compared with all that was trusted before the write, and with all earlier writes | Compared with all that was trusted before the look, and with all writes whose operation had heard no more when it looked |
| Port | `select_server` read the worker's description | `observe_latest` gives a copy. `select_server` reads the copy that it is given |
| `run_client` | Messages and selections | Messages, looks and selections. A selection names the copy it goes by, which may be any that was taken |
| New clause | | `writes_by_looks`, a part of `client_safe`: each write went by a look, to the server that the look held to be the primary |
| New example | | `late_write`: what clause 3b leaves open |

Clause 3b is weaker in words than before. For a client whose operations each choose at once after they look, it says the same as before.

`diff.sh` now lets operations keep their copies over several steps, on both sides. The controls have ports that choose by the worker's description, that ask for the newest copy, that forbid messages in between, that give a stale
or reduced copy, or that do not record a look; and weaker definitions of each new part. No reviewer has seen this change.

## The exceptions made narrower

The conditions of clause 3b spoke of all that the client had trusted from its start on, and the exception of clause 2 of any half tuple since then. So one old primary took a client out of the claim for good, though the
standard keeps most of what comes later in order. The specification's conclusions changed; the model's actions, the port and the standard's table did not:

| | Before | Now |
|---|---|---|
| Clause 3b by elections | Only for a client that had trusted no primary from before 6.0 | For every client, but for a step at which a primary from before 6.0 reports a greater setVersion and an older electionId than the primary before it (`settled`) |
| Clause 3b by tuples | For a client that had trusted only primaries from 6.0 on, or only primaries from before, all with whole tuples | For every client: compared with the primaries trusted since the last one of the other kind (`one_kind`), where a half tuple is left out by itself, and not the whole client. New: by electionId alone, across both kinds, with the condition of clause 3b by elections |
| Clause 2 | The exception held for the rest of the run after any setVersion without an electionId (`half_told`) | It holds only while the newest tuple is one (`after_half`) |
| New examples | | `reconfigured_write` and `half_tuples`: runs of the model in which the clauses, without their exceptions, are false |

The new conclusions imply the old ones. Verus proved that on a copy that had both, with the old definitions under other names; the proof is not in this repository. The controls have the clauses without
each of the exceptions, and Verus rejects them all. No reviewer has seen this change.

In the same session we wrote seven more wrong ports for the two steps of a selection. They try the worker's description when the copy gives no server, look again and tell nobody, turn an old copy away, choose the primary by an
old copy whatever was asked for, let the worker forget the primary, renew a copy that was used, or leave servers out of a copy. Verus rejects all seven, and they are controls. This was our own test, and not a review.
