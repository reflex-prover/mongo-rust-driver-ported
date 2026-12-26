# mongo-rust-driver SDAM: property map

**Shape.** Several nodes: yes (the client learns about elections that happen at the members of the replica set, through replies that may be old).
Interleaving: no (`TopologyDescription::update` and `attempt_to_select_server` run to their end on one description; the worker applies one update
at a time and publishes the result whole). Restart: no (nothing is stored; a new client starts empty).

The clauses of the row's Property, one by one. "Tuple" is (electionId, setVersion).

| # | Clause | Source | Model | Conjunct for the port | Status |
|---:|---|---|---|---|---|
| 1 | The topology's (maxElectionId, maxSetVersion) never decreases in the version-appropriate order | SDAM, "updateRSFromPrimary" and "Using electionId and setVersion to detect stale primaries" | `newest_grows` | `grew` at every call | proved |
| 2 | A server whose tuple is below it is never RSPrimary in the description | the same | `no_stale_primary` | `client_safe` and `shows` at every call, `no_stale_server` for the description itself | proved, but for the exception below |
| 3a | Writes are only selected onto the description's RSPrimary | Server Selection, "Write operations" | guard of `Write` | `did` of a `Select` that asks for the primary (`for_write`): the event is `Write`, and its guard holds; `chooses`: the server is one of `choices` | proved |
| 3b | No oscillation to an older election's primary | SDAM, "Detecting a stale primary" | `no_older_write`, `writes_follow_elections` | `client_safe` at every call; `writes_follow_elections` in every world | proved; by elections for servers from 6.0 on |

`theorem_client` in [exec_bridge.rs](../../../src/ports/sdam/exec_bridge.rs) has the first three and 3b by tuples, with no premise on the servers or the network (`client_stated` in
[published.rs](../../../src/ports/sdam/published.rs) says it a second time, so a premise added there fails).
`theorem_exec_sdam` adds the members and the network and has 3b by elections. Its premises are that the client's calls do not overlap, that what
arrives was sent, that the members keep the model's contract, and that electionIds grow with the term. `run_client` shows by code that the calls of
the worker are what the theorem takes them to be: it starts the worker and gives it any sequence of messages and selections.

**What clause 1 means.** The order is the one of the primary that changes the tuple. In a set that has primaries before and after 6.0 there is no order that all of them share,
so the clause is about each change.

**The exception in clause 2 is `not proved`, because the standard does not have it.** Before 6.0 the standard compares tuples only if both halves are there. It trusts a primary that
reports half a tuple, and one that comes after a setVersion without an electionId (`half_told`). Such a primary may be below the newest tuple. From 6.0 on there is no exception.

**Which operations are writes (3a, 3b).** The driver has no word for it at the selection: an operation asks for a server by its criteria, and one without criteria asks for the
primary. In upstream these are the inserts, updates, deletes, bulk writes, `findAndModify`, and the commands that create and drop things. So `Write` is every
selection that asks for the primary, and some reads are among them. Two sorts of operation can write with another read preference, and are `Read` to the claim: an
aggregation that ends in `$out` or `$merge`, and a command that the user writes. In a sharded cluster an operation of a transaction can be bound to a mongos.

**What 3b by elections says.** In a client that has trusted only primaries from 6.0 on, each write went to a member that won some election. No claim trusted before the write
is of a later election, and no earlier write went to the winner of a later one. So the primary of an older election never gets a write after the client has
heard of a newer one.

Beyond the row's Property:

- `does` ([worker.rs](../../../src/ports/sdam/worker.rs)) says of every operation what the whole description is afterwards, by the standard's table: server types,
  set name, hosts added and removed, `topologyVersion`, compatibility and the server that is to blame, and the rest. The date of a reply is a reading of the
  clock made during that operation, and new hosts beyond `srvMaxHosts` are the ones drawn in it. `all_done` says it of all of them in order.
- `chooses` says of every selection which servers it may give: read preference, tag sets, `maxStalenessSeconds`, deprioritized servers and the latency
  window. It also says when the answer is an error and which, and that it is "none" only if no allowed server has a pool.

- An operation asks the host for the time, a random choice or a name only so many times (`most_questions`), in proportion to the names that come with it and the
  servers there are. Other work is not bounded ([spec.md](spec.md)).

**"Only" in clause 3a.** Three public functions hand out a server: `attempt_to_select_server`, `Worker::select_server` and `run_client`, which calls the second. Each is bound to
`choices`, and the last two record what they hand out. That there is no fourth is not a theorem: a gate of `check.sh` finds every function that others can call, and fails if
[contracts.rs](../../../src/ports/sdam/contracts.rs) does not say what it does.

`source: code` clauses are listed in [spec.md](spec.md): partial updates after a name that does not parse, `me`, sessions and transactions, load balancing,
the user's own test, and the corners of staleness.
