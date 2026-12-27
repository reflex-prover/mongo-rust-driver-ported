# mongo-rust-driver SDAM: findings

Pin: fcbb705d (2026-12-18). Head: 93f49d03 (2026-12-23), which has the same driver code. `scripts/sdam/recovery.sh` shows each on both, built with and without
overflow checks. Before we reported them, F2 to F7 had no public reference that we could find: nothing in the driver's code and tests, and nothing in what was public on 2026-12-26 of its issue tracker (project RUST, 2,394 issues with their comments), of the tracker for all
drivers (project DRIVERS, 2,037 issues), of its issues and pull requests on GitHub (1,926, titles and descriptions), and of its six security advisories. We searched copies of these for key words, and did not read them all.
We reported all seven on 2026-12-27.

| Finding | At the pin | At head | In the port | Public reference |
|---|---|---|---|---|
| F1: from MongoDB 6.0 on, electionId must be compared before setVersion. The driver always compares setVersion first. After a failover to a primary whose setVersion is lower, it refuses the new primary and sends writes to the old one | yes | yes | fixed | [RUST-1081](https://jira.mongodb.org/browse/RUST-1081), closed as a duplicate of [RUST-1446](https://jira.mongodb.org/browse/RUST-1446), which was closed as fixed in 3.3.0. The [change](https://github.com/mongodb/mongo-rust-driver/pull/1424) brought only the standard's tests, and the driver skips those that show this. Reported again as [#1931](https://github.com/mongodb/mongo-rust-driver/issues/1931) |
| F2: when the only primary answers as a secondary, the topology stays `ReplicaSetWithPrimary`. Members that the others list are then not found, until a check fails, a server is removed or a primary answers | yes | yes | fixed | [#1932](https://github.com/mongodb/mongo-rust-driver/issues/1932), reported by us. A comment in [DRIVERS-2054](https://jira.mongodb.org/browse/DRIVERS-2054) proposes a test for the standard that would show it |
| F3: `logicalSessionTimeoutMinutes * 60` overflows for a reply with more than 2^64/60 minutes: a panic in a build with overflow checks, a wrong and much smaller timeout without (44 seconds in the test) | yes | yes | fixed | [#1934](https://github.com/mongodb/mongo-rust-driver/issues/1934), reported by us |
| F4: the staleness of a secondary is computed in 64 bits. A `lastWriteDate` near the ends of the range overflows: a panic in a build with overflow checks; without them a server of any staleness can count as fresh | yes | yes | fixed | [#1934](https://github.com/mongodb/mongo-rust-driver/issues/1934), reported by us |
| F5: the topology's logical session timeout is only ever lowered. The standard asks for the least of the servers there are now | yes | yes | not fixed; the specification follows the code | [#1934](https://github.com/mongodb/mongo-rust-driver/issues/1934), reported by us |
| F6: a seed given as `ServerAddress::Tcp` with a capital letter is filed under that name, and every reply looks for the name in lower case, so the server stays Unknown | yes | yes | fixed | [#1933](https://github.com/mongodb/mongo-rust-driver/issues/1933), reported by us |
| F7: a reply with `isWritablePrimary: false` and `ismaster: true` counts as a primary's. The standard: drivers "MUST first check for the `isWritablePrimary` field and fall back to checking for an `ismaster` field if `isWritablePrimary` was not found" | yes | yes | fixed | [#1934](https://github.com/mongodb/mongo-rust-driver/issues/1934), reported by us |

F2 and F6 also show on real servers (MongoDB 9.0.9, driver 3.11.0). During an ordinary step-down of a three-member set, the driver reported a primary for 7 ms while there was none. With `LOCALHOST` as a
`ServerAddress::Tcp` seed every operation ends in a server selection timeout, and with `localhost` it works. The programs are in the reports. F1 was seen with simulated replies only.

F3 and F4 need a server that reports absurd numbers. A driver trusts the servers it is told to connect to, and a server that wants to stop its client has
simpler means, so they are listed here and not reported as security problems. The owner of this repository agreed to that before the case was published ([HANDOFF.md](../../../HANDOFF.md)).

## The fixes

| Fix | In the port |
|---|---|
| F1 | `is_stale_primary` and `take_newest` ([topology.rs](../../../src/ports/sdam/topology.rs)): from maxWireVersion 17 on, electionId first, and both halves are taken. The port passes the five test files of the standard that the driver skips |
| F2 | `update_rs_with_primary_from_member` ends with `record_primary_state` |
| F3 | `logical_session_timeout` ([server.rs](../../../src/ports/sdam/server.rs)): no more seconds than 64 bits hold |
| F4 | `lag` and `filter_servers_by_max_staleness` ([server_selection.rs](../../../src/ports/sdam/server_selection.rs)) compute in 128 bits |
| F6 | `initialize` files the server under its own address, which is in lower case |
| F7 | `server_type` ([hello.rs](../../../src/ports/sdam/hello.rs)): `ismaster` counts only if `isWritablePrimary` is missing |
