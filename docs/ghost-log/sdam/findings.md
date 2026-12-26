# mongo-rust-driver SDAM: findings

Pin: fcbb705d (2026-12-18). Head: 93f49d03 (2026-12-23), which has the same driver code. `scripts/sdam/recovery.sh` shows each on both, built with and without
overflow checks. "None in the driver" means that its code and tests do not mention the problem; its issue tracker was not searched.

| Finding | At the pin | At head | In the port | Public reference |
|---|---|---|---|---|
| F1: from MongoDB 6.0 on, electionId must be compared before setVersion. The driver always compares setVersion first. After a failover to a primary whose setVersion is lower, it refuses the new primary and sends writes to the old one | yes | yes | fixed | [RUST-1081](https://jira.mongodb.org/browse/RUST-1081): the driver skips the standard's tests for it |
| F2: when the only primary answers as a secondary, the topology stays `ReplicaSetWithPrimary`. Members that the others list are then not found, until a check fails, a server is removed or a primary answers | yes | yes | fixed | none in the driver |
| F3: `logicalSessionTimeoutMinutes * 60` overflows for a reply with more than 2^64/60 minutes: a panic in a build with overflow checks, a wrong and much smaller timeout without (44 seconds in the test) | yes | yes | fixed | none in the driver |
| F4: the staleness of a secondary is computed in 64 bits. A `lastWriteDate` near the ends of the range overflows: a panic in a build with overflow checks; without them a server of any staleness can count as fresh | yes | yes | fixed | none in the driver |
| F5: the topology's logical session timeout is only ever lowered. The standard asks for the least of the servers there are now | yes | yes | not fixed; the specification follows the code | none in the driver |
| F6: a seed given as `ServerAddress::Tcp` with a capital letter is filed under that name, and every reply looks for the name in lower case, so the server stays Unknown | yes | yes | fixed | none in the driver |
| F7: a reply with `isWritablePrimary: false` and `ismaster: true` counts as a primary's. The standard: drivers "MUST first check for the `isWritablePrimary` field and fall back to checking for an `ismaster` field if `isWritablePrimary` was not found" | yes | yes | fixed | none in the driver |

F3 and F4 need a server that reports absurd numbers. A driver trusts the servers it is told to connect to, and a server that wants to stop its client has
simpler means, so they are listed here and not reported as security problems.

## The fixes

| Fix | In the port |
|---|---|
| F1 | `is_stale_primary` and `take_newest` ([topology.rs](../../../src/ports/sdam/topology.rs)): from maxWireVersion 17 on, electionId first, and both halves are taken. The port passes the five test files of the standard that the driver skips |
| F2 | `update_rs_with_primary_from_member` ends with `record_primary_state` |
| F3 | `logical_session_timeout` ([server.rs](../../../src/ports/sdam/server.rs)): no more seconds than 64 bits hold |
| F4 | `lag` and `filter_servers_by_max_staleness` ([server_selection.rs](../../../src/ports/sdam/server_selection.rs)) compute in 128 bits |
| F6 | `initialize` files the server under its own address, which is in lower case |
| F7 | `server_type` ([hello.rs](../../../src/ports/sdam/hello.rs)): `ismaster` counts only if `isWritablePrimary` is missing |
