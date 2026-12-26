# mongo-rust-driver SDAM: property map

**Shape.** Several nodes: yes (the client learns about elections that happen at the members of the replica set, through replies that may be old).
Interleaving: yes. An operation takes a copy of the published description and chooses its server by that copy, in its own task (`Client::select_server` in client.rs).
Meanwhile the worker handles messages, and other operations do the same. So an attempt is two operations of the port, `observe_latest` and `select_server`, and two
actions of the model, `Look` and `Write`, and anything may happen between the two. Restart: no (nothing is stored; a new client starts empty).

**No tickets.** The framework has a ticket library for calls that interleave, and this case does not use it. A look sends nothing and owes nothing: a copy may be used once, more often or never. So
each of the two is a whole action, and nothing is pending between them. With a ticket a write would stand in the model where its operation looked, and the model would not show
that the client may have trusted a newer primary since.

The clauses of the row's Property, one by one. "Tuple" is (electionId, setVersion).

| # | Clause | Source | Model | Conjunct for the port | Status |
|---:|---|---|---|---|---|
| 1 | The topology's (maxElectionId, maxSetVersion) never decreases in the version-appropriate order | SDAM, "updateRSFromPrimary" and "Using electionId and setVersion to detect stale primaries" | `newest_grows` | `grew` at every call | proved |
| 2 | A server whose tuple is below it is never RSPrimary in the description | the same | `no_stale_primary` | `client_safe` and `shows` at every call, `no_stale_server` for the description itself | proved, but for the exception below |
| 3a | Writes are only selected onto the description's RSPrimary | Server Selection, "Write operations" | guard of `Write` | `did` of a `Select` that asks for the primary (`for_write`): the event is `Write`, and its guard holds; `chooses`: the server is one of `choices`, by the copy that the operation took (`went_by`) | proved, for the RSPrimary of that copy |
| 3b | No oscillation to an older election's primary | SDAM, "Detecting a stale primary" | `no_older_write`, `writes_follow_elections` | `client_safe` at every call; `writes_follow_elections` in every world | proved up to the moment when the operation looked at the description, not up to the write ("What clause 3b leaves open" below). So far for a client that has trusted only primaries from 6.0 on, by tuples and by elections. By tuples alone for one that has trusted only primaries from before 6.0, each with both halves. Not proved for any other client: the exception below |

`theorem_client` in [exec_bridge.rs](../../../src/ports/sdam/exec_bridge.rs) has the first three and 3b by tuples (`no_older_write`), with no premise on the servers or the network (`client_stated` in
[published.rs](../../../src/ports/sdam/published.rs) says it a second time, so a premise added there fails).
`theorem_exec_sdam` adds the members and the network and has 3b by elections. Its premises are that no two of the client's calls overlap (a call is one update, one look or one choice, and an operation's look and its choice are two calls; why upstream's
tasks fit this is in the [host contract](host-contract.md)), that what
arrives was sent, that the members keep the model's contract, each under its own address, and that electionIds grow with the term. `run_client` shows by code that the calls of
the worker are what the theorem takes them to be: it starts the worker and gives it any sequence of messages, looks and selections, where a selection may go by any copy that was taken before.

**What clause 1 means.** The order is the one of the primary that changes the tuple. In a set that has primaries before and after 6.0 there is no order that all of them share,
so the clause is about each change.

**The exception in clause 2 is `not proved`: the clause is false of the standard there.** Before 6.0 the standard compares tuples only if both halves are there. It trusts a primary that
reports half a tuple, and one that comes after a setVersion without an electionId (`half_told`). Such a primary may be below the newest tuple. From 6.0 on there is no exception.

**The exception in clause 3b is `not proved`: over the whole life of such a client the clause is false of the standard.** A client is outside `writes_follow_elections` as soon as it has trusted one primary from before 6.0. It is outside
`no_older_write` too, if it has also trusted one from 6.0 on, or if one from before 6.0 reported half a tuple. The proof says nothing of older primaries in such a client. What was trusted counts
from the start of the client, so one that lives through a rolling upgrade to 6.0 stays outside until it is started anew. An example that the standard's rules and the model allow:

1. B, from 6.0 on, says that it is the primary, with electionId 2 and setVersion 1. The client trusts it and writes to it.
2. A, from before 6.0, says that it is the primary, with electionId 1 and setVersion 2. For its version setVersion goes first, and 2 is more than 1. So the client trusts it and writes to it, the
   primary of the older election.

If all servers are from before 6.0 the same can happen, because setVersion goes first there as well: the tuples then grow and the elections do not. The standard has kept it so on purpose
([DRIVERS-2412](https://jira.mongodb.org/browse/DRIVERS-2412)). 3a holds in all these cases.

The exception is wider than it has to be. Once such a client trusts only primaries from 6.0 on, the standard keeps these in order among themselves, and the port computes the standard's table. The theorem does not
say so, because its condition is on all that the client has trusted ([spec-changes.md](spec-changes.md)).

**Which operations are writes (3a, 3b).** The driver has no word for it at the selection: an operation asks for a server by its criteria, and one without criteria asks for the
primary. In upstream these are the inserts, updates, deletes, bulk writes, `findAndModify`, and the commands that create and drop things. So `Write` is every
selection that asks for the primary, and some reads are among them. Two sorts of operation can write with another read preference, and are `Read` to the claim: an
aggregation that ends in `$out` or `$merge`, and a command that the user writes. In a sharded cluster an operation of a transaction can be bound to a mongos.

**What clause 3b leaves open: the time between the look and the write.** Both forms of 3b speak of what the client had trusted when the operation looked. What it trusts after that does not count for this write.
So a write can go to the primary of an older election after the client has trusted a newer one, and after another operation has written to the newer one:

1. A says that it is the primary, with electionId 1. The client trusts it. Operation 1 takes its copy.
2. B says that it is the primary, with electionId 2. The client trusts it. Operation 2 takes its copy and writes to B.
3. Operation 1 chooses by its copy, and writes to A.

`late_write` in [elections.rs](../../../src/protocol/Sdam/elections.rs) proves that the model has this run, with true replies and all servers from 6.0 on. `recovery.sh` shows it on the unmodified driver, with its own
worker and channel. It is `not proved` because it is false of the driver, and it is no finding: the standard allows it. It says that drivers should treat descriptions as immutable, so that readers "can simply acquire a reference to the current
one and read it, without holding a lock that would block a monitor from making further updates" (SDAM, "Immutable data"). Its example of a selection holds one lock over both steps, and it leaves drivers "free to
implement whatever concurrency model best suits their design" (Server Selection, "Multi-threaded server selection implementation"). In the driver the time is short, since nothing waits between the two steps. Each further attempt of an operation takes a new copy, and so does a retry.

**What 3b by tuples says** (`no_older_write`). Take the primaries that the client had trusted when the operation of a write looked. If all are from 6.0 on, the tuple of the primary that got the write is below none of theirs, with
electionId first. If all are from before 6.0, and each reported both halves, it is below none of theirs, with setVersion first.

**What 3b by elections says** (`writes_follow_elections`). If all the primaries that the client had trusted when the operation of a write looked are from 6.0 on, the write went to the address of a member that won some
election. No claim that was trusted by then is of a later election. And no other write went to the winner of a later one, if its operation had heard no more when it looked; that is so for every
operation that looked before. So once such a client has trusted a newer primary, no operation that looks after that writes to the primary of an older election. The write goes to an address: that the same member is still behind it is an assumption ([spec.md](spec.md), "Members and addresses").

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
