# mongo-rust-driver SDAM: host contract

What the port leaves to others. The content of the replies, their order, the servers they come from and the order of the operations are arbitrary unless
a row says otherwise.

| Provider | Contract | Checked by |
|---|---|---|
| The servers | For clauses 1, 2, 3a and 3b by tuples: nothing. 3b by tuples says nothing, though, of a client that has trusted primaries from before 6.0 and from 6.0 on, or one from before 6.0 with half a tuple ([property-map.md](property-map.md)). For 3b by elections, which is only about clients that have trusted no primary from before 6.0: each member of the replica set wins elections in later and later terms, and says that it is the primary only while it leads, with the electionId of the election it won last and its configuration's version (`members_ok`); a later election has a greater electionId (`set_ok`) | premise |
| The addresses | For 3b by elections: the list of members is fixed, each member answers only under its own address, and an address leads to the same member for the whole run (`can`, `Replicas`). A changed DNS entry or a replaced host that brings another member to an address is outside. For the other clauses: nothing | premise |
| The network | For 3b by elections: what arrives was sent, by a member, at some time. It may be late, repeated or lost. For the other clauses: nothing | premise (`net_ok`) |
| `str::to_lowercase` (`Host::to_lowercase`) | A function of the text; lower case stays as it is | `scripts/sdam/diff.sh`: every char, and 200,000 random texts |
| `ServerAddress::parse` (`Host::parse`) | A function of the text; the host name in the result is in lower case | `diff.sh`, on 144,317 addresses |
| `DateTime::now` (`Host::now`) | Any number of milliseconds in 64 bits, and the host's record (`told`) grows by this reading. The clock may go back | |
| `choose_n` (`Host::choose_n`) | The number asked for, or all if there are fewer, of different positions in the list, and the record grows by the list and these positions. That they are random is the host's word | `diff.sh`, on lists of up to 11 |
| The record `told` | Only `now` and `choose_n` make it longer. It is ghost: the program does not keep it | the contracts of the four functions |
| The count `questions` | Each call of one of the four functions counts once. It is ghost too | the same |
| A reported error | A number stands for it: a different error has a different number, as far as anyone wants to tell them apart | |
| The user's test of a server (`Predicate`) | A function of the address and the description | the caller's |
| The operation count (`ServerHandle`) | Nothing: any number | |
| The monitor | A reply reaches the worker only if it is `ok: 1` (upstream: `cmap/conn/command.rs`, `into_hello_reply`), with the round trip time it measured | |
| The caller: messages | One operation at a time, each to its end (upstream has one task with a channel) | the type of the port's functions: `&mut self` |
| The caller: a new list of hosts | The names are in lower case (upstream: `srv.rs`) | precondition `UpdateMessage::ok` |
| The caller: the criteria of an operation | Those that the driver ends up with: `override_criteria` may have put the primary in the place of what the user asked for ([port-audit.md](port-audit.md), `Worker::select_server`) | |
| The caller: the pools | At most one for each address | precondition of `select_server` |
| Allocation | Succeeds | |

`Plain` in [contracts.rs](../../../src/ports/sdam/contracts.rs) is a host that meets `Host`, so the contract can be met.

Not ported: the monitors, connection pools, SRV polling, the channels and tasks, `handle_application_error`, the loop around a selection, events,
`Display`, `serde`, and `Drop` of `SelectedServer`.
