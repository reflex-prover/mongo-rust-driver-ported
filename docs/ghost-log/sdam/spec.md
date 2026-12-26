# mongo-rust-driver SDAM: the specification

**Not reviewed by a person.**

The specification is `src/protocol/Sdam/`. It has two layers. The lower one is MongoDB's published rules, written as functions; the port's
functions are proved to compute them. The upper one is a model of a client and the members of a replica set, about which the clauses are
stated. `link.rs` proves that a step of the lower layer is a step of the model's client.

The sources are three documents of [mongodb/specifications](https://github.com/mongodb/specifications/tree/49d9ac24315a5d4b3d0ab367bdc42b4374dd5e6d/source)
at 49d9ac24: Server Discovery and Monitoring (SDAM), Server Selection, and Polling SRV Records.

| File | What it states | Source |
|---|---|---|
| `hello.rs` | A reply to `hello`, and the type of the server that sent it | SDAM, "type" of a ServerDescription |
| `table.rs` | `updated`: the description after one check; `initial`; `synced`: after the seed list changed | SDAM, "Updating the TopologyDescription"; Polling SRV Records |
| `select.rs` | `choices`: the servers an operation may be given | Server Selection, "Rules for server selection" |
| `elections.rs` | The client and a member, action by action; `client_safe`: clauses 1 to 3 for any replies | SDAM, "Using electionId and setVersion to detect stale primaries" |
| `system.rs` | The client and the members over a network; `writes_follow_elections`: clause 3 in terms of elections | SDAM, the same; the electionId's order |
| `link.rs` | The table implements the client | |

## The model

| Action | Guard | Source |
|---|---|---|
| `Hear`: the client takes in a reply. If it trusts a primary's claim, that server becomes the only primary | The reply was sent at some time (any reply may arrive late, twice or never). A claim is trusted only if it is not `stale` | SDAM, "updateRSFromPrimary" |
| `Forget`: a check failed, or the list of servers changed | None. The client can only stop holding a server to be the primary | SDAM, "Network error during server check" |
| `Write`: an operation asked for the primary and was given a server | In a replica set, only to the server held to be the primary | Server Selection, "Write operations" |
| `Read`: an operation asked for something else | None | |
| `Win`: a member wins an election | Its term is later than any it won before | |
| `Reconfigure`, `Follow`: the configuration changes; a member steps down | Only a member that leads may raise the version | |
| `Answer`: a member answers a check | If it says that it is the primary, it leads, and it reports the electionId of the election it won last and its configuration's version | SDAM, "electionId" and "setVersion" |

`stale` and `newer` have the two orders of the standard: from MongoDB 6.0 on (maxWireVersion 17) electionId goes before setVersion, and before that setVersion
goes first.

**What is proved of it.** `holds_is_safe`, for any replies: clause 2 (`no_stale_primary`) and clause 3 by tuples (`no_older_write`); `holds_step`: clause 1
(`newest_grows`). `world_is_safe`, for truthful members whose electionIds grow with the term: clause 3 by elections (`writes_follow_elections`).

## Choices

- **Any reply can arrive.** The client's own clauses have no premise on what a server says. The member's contract is a premise of
  `writes_follow_elections` alone.
- **Two members may win an election in the same term** as far as the model goes. The conclusion does not need more: it speaks of the term of the election,
  not of the member.
- **`source: code`.** The standard is silent or different here, and the specification follows the driver. The claim names these:
  - a host name in a reply that names no server ends the update where it is, and leaves what was done so far (`updated`, the second part);
    the compatibility error is then left as it was, as it is by a reply that is ignored and by a new list of hosts, even if the server that it names is gone;
  - a server that does not report `me` is kept;
  - the logical session timeout is only ever lowered (F5 in [findings.md](findings.md)), and support for transactions follows from it;
  - in a load-balanced topology the one server is described once, and nothing is heard of it;
  - a user's own test of a server decides only about data-bearing servers, unless the connection is direct;
  - in mode `nearest` with `maxStalenessSeconds`, the primary is judged by the formula for a secondary, where the standard gives it zero staleness. The
    results differ only if the primary reports no lastWriteDate: the code then chooses no server;
  - with `maxStalenessSeconds`, without a primary, and if no secondary reports a lastWriteDate, no server is left out;
  - sums of durations that do not fit count as the longest duration;
  - how often one operation may ask the host for anything (`most_questions`). The standard does not speak of the work that an update takes. The driver puts each name
    that comes with a reply in lower case and parses it, and reads the clock for each server that it describes anew.

## Assumptions and omissions

- **ElectionIds grow with the term** (`set_ok`). The standard says so of MongoDB 3.2.1 and later. It is a premise of `writes_follow_elections`, as is that every member
  keeps the model's contract. A set with servers before 6.0 among the trusted primaries is outside `writes_follow_elections`; there clause 3 holds by tuples only.
- **How members vote and what they do with a write** is not modeled. The claim is about which server a write is sent to, not whether it is accepted or lasts.
- **A stale primary can still get a write** if the client has not heard of the later election. That is so in the standard too.
- **Nothing says that a server is found**, or that a selection ends. `does` says of each selection what it may give; the loop that waits
  for the next description and gives up after `serverSelectionTimeoutMS` is not ported.
- **Which of the allowed servers is chosen** is not claimed. The driver takes the less busy one of two at random; the claim is that the choice is allowed.
- **Which incompatible server the compatibility error names**, if there are several, is not claimed: in the driver it depends on the order of a hash map.
- **The time of a check.** The date of a reply is a reading of the clock made while the worker takes it in. The standard says that clients SHOULD use a monotonic
  clock; the driver uses the system's, which may be set back, and the claim allows that. A server that was never checked has no date. The date of a check that
  failed is not in the specification: only `ServerInfo` shows it, and no rule reads it. The contracts say of it that a description made for an error has the clock's reading, and that a copy keeps it.
- **Which errors of an operation mark a server Unknown** is the host's decision (`handle_application_error`: its comparison of topologyVersion and of the pool's
  generation, and its kinds of errors). The claim starts at the mark.
- **Monitors and pools are not ported.** Nothing says when a server is checked, that a pool is cleared, or that a selected server's connection works.
- **SRV polling:** the message with the new hosts is an input. Nothing says that it comes, or that it comes only in the topologies where the standard polls.
  If one comes for a replica set, the claim holds, and the hosts are replaced as the message says.
- **Events, `Display`, `serde`, and `PartialEq` of the descriptions** are not ported, so nothing is said of what an application is told. `==` of two addresses is, and has a contract; their `Hash` is not.
- **Texts of errors** are replaced by their facts: a kind, and for the compatibility error the server and its version. A selection reports two: the topology is
  incompatible, with that error, or `maxStalenessSeconds` is too small.
- **Which operation asks for what** is the caller's. A selection for the primary is a `Write` in the claim. An aggregation with `$out` or `$merge`, or a command of the
  user's own, goes by the read preference it is given, and is a `Read`; the standard's rules for `$out` and `$merge` are outside.
- **`hedge`** is outside. So are the checks of options when a client is created, for
  example that mode `primary` has no tags.
- **How long a call takes.** Every call ends, and how often it asks the host is bounded. Verus proves both of the port's own code, on the assumption that the functions it calls end. That
  none of these waits for a lock or for another thread is a gate of `check.sh`, with a list of what the port may call, and not a proof. Nothing is said of the rest of its work: a loop that asks
  the host nothing may take any time. So nothing says how soon a reply is taken in.
- **How often a user's test of a server is run, and on which servers,** is not claimed, nor how often the operation counts are read. The test is taken to be a function.
- **Memory:** a call that runs out of memory or of stack fails, and Verus does not see that. A server's reply has a part in it: the names that it lists are kept, so the memory grows with the
  length of the reply. No number in a reply makes the port ask for memory, and no function calls itself. These two are gates of `check.sh` as well.
- **The operation count** that a selection raises, and its fall when the server is dropped, are not claimed.
