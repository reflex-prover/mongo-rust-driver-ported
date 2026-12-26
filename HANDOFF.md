The specification has not been reviewed by a person.

**Do not publish this case before a person has decided about F3 and F4** ([why](#decisions-a-reviewer-may-want-to-change)).

# mongo-rust-driver, server discovery and selection: handoff

## Claim

Verus accepts the port and rejects these 216 named controls, under the [host contract](docs/ghost-log/sdam/host-contract.md). It accepts 17 more wrong versions, and the gates of
`check.sh` stop those. So what these 17 are about is checked, and not proved.

The port is how the MongoDB Rust driver at `fcbb705d` keeps its view of a deployment and picks a server for an operation: the description of the topology and its updates, and one attempt of
a selection. For any replies, in any order, late or repeated, the clauses of the [property map](docs/ghost-log/sdam/property-map.md) hold:

1. the greatest (electionId, setVersion) never goes down, in the order that fits the primary's version;
2. a server below it is not held to be the primary;
3. in a replica set, an operation that asks for the primary, as the driver's writes do, is given only the server that is held to be the primary. What is claimed of the primaries before that one
   depends on which primaries the client has trusted, from its start until that operation:
   - all from MongoDB 6.0 on: the pair of the primary is not below that of any of them. On the premises below, it is also not the primary of an earlier election than any of them, or than the
     primary of an earlier write;
   - all from before 6.0, and each reported both halves of the pair: the pair is not below that of any of them, in the order of those versions, with setVersion first. This is not the order of the elections;
   - any other client: nothing.

- **Not proved,** since it is false of the standard itself:
  - clause 2 for a primary before 6.0 that reports half of the pair, or that comes after a setVersion without an electionId. The standard trusts such a primary;
  - the part of clause 3 that says that writes do not go back to the primary of an older election, for a client that has trusted a primary from before 6.0. Since everything counts that the client
    has trusted from its start on, a client that lives through a rolling upgrade to 6.0 stays outside until it is started anew. The [property map](docs/ghost-log/sdam/property-map.md) has an example.
    After the upgrade the standard does keep the primaries from 6.0 on in order among themselves. That part is true of it, and the theorem does not say it.
- **Premises.** Clauses 1 and 2, and clause 3 by pairs, have none on the servers or the network: the conditions in clause 3 are about what the client has trusted. Clause 3 by elections needs more: every reply
  comes from a member of the set that tells the truth about itself and answers only under its own address; an address leads to the same member for the whole run; and electionIds grow with the term,
  which is the protocol's own rule.
- **Shape:** several nodes yes, interleaving no, restart no.
- **`source: code` clauses**, where the standard is silent or the driver differs from it: what is left of an update that a bad host name ends; a server that does not report `me`; the logical
  session timeout, which is only ever lowered (F5), and the support for transactions that follows from it; load balancing; a user's own test of a server; the primary's staleness in mode
  `nearest`; staleness without any date; sums of durations that do not fit; and how often an operation asks the host.
- **Fixes in the port:** F1, F2, F3, F4, F6 and F7 ([findings](docs/ghost-log/sdam/findings.md)). F1 breaks clauses 1 and 3 upstream. The others
  break the standard's table or its rules for a selection, which the claim has too.
- **Trusted items:** none.
- **What ran:** every check, on commit `15dda99`, with Verus 0.2026.12.20.7c69201: 601 verified, 0 errors. The numbers and logs are in the [results](docs/ghost-log/sdam/verification-summary.md#results).

## Assumptions and omissions

Those of [spec.md](docs/ghost-log/sdam/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- Nothing says that a server is found, that a selection ends, or that a server is checked. Monitors, pools, SRV polling and the loop around a selection are not ported.
- Which errors of an operation mark a server Unknown is the host's decision. 72 of the standard's test files are about that and are not run.
- Which of the allowed servers an operation gets is not claimed.
- An aggregation with `$out` or `$merge`, and a command of the user's own, count as reads if the selection is given another read preference. For the first two the driver puts the primary in its place
  while a server from before 5.0 is there. That step is before the port, and not in the claim.
- A write goes to an address. If the address has come to lead to another member (a changed DNS entry, a replaced host), clause 3 by elections says nothing of who gets the write.
- A stale primary can still get a write if the client has not heard of the later election. That is so in the standard too.
- How long a call takes is not claimed, beyond that it ends and how often it asks the host.

## Controls

`scripts/sdam/negative_controls.py` changes a copy of the case and runs Verus. [controls.py](scripts/sdam/controls.py) and [wrong_ports.py](scripts/sdam/wrong_ports.py) name the changes;
[expected.json](scripts/sdam/expected.json) has the error that each has to give.

- Verus rejects 216: upstream's code put back at each fix, a wrong step in each clause, records that do not match what crossed, weaker definitions and contracts, a weaker model, `assert(false)`
  at the end of the theorems and the entry points, and the wrong ports of the reviews.
- The gates stop 17 that Verus accepts: code that differs from build to build, a public function, constant or type that no statement speaks of, a trait, an attribute or a function of std or
  vstd that is not on the lists, a function that calls itself, and proofs that take something on faith.
- 6 other fixes are accepted, so the claim does not depend on how the findings were fixed.

## Findings

All seven are described in this repository. F1 is [RUST-1081](https://jira.mongodb.org/browse/RUST-1081), which upstream has closed, though the driver still behaves so. For the others we found nothing in the
driver's code and tests, its public issue tracker, its pull requests or its security advisories ([what was searched](docs/ghost-log/sdam/findings.md)).
Nothing was reported upstream. MongoDB's `CONTRIBUTING.md` asks contributors to disclose the use of an LLM and not to answer maintainers with generated text, so a report is for a person to write.

## How far the specification was tested

Four reviews, each by a fresh agent, looked for wrong ports that Verus accepts. They found 9 of 25, 5 of 15, 7 of 18 and 10 of 20, and five probes. All were then closed, or are stopped by a
gate ([spec changes](docs/ghost-log/sdam/spec-changes.md)), and all 78 and the probes are controls.

**No review came back empty.** The rule for this work is to stop after four, so expect that more gaps can be found. What closed those of the last round has been reviewed by nobody. In the last three
rounds no accepted port did something else with the values that it had. They got round the statements: a type too narrow, a part that no statement named, a type in between, a build that differs, a lock.

Beyond the proof, `diff.sh` compares the port with unmodified upstream on 20,000 random histories and runs 225 of the standard's test files on it.

## Decisions a reviewer may want to change

- **F3 and F4: a person has to decide before anything of this case is published.** A server that reports absurd numbers makes the driver panic, if it was built with overflow checks, and gives wrong
  results otherwise. We list this as ordinary, since a driver trusts the servers that it is told to connect to. Upstream has handled other overflows in the open
  ([RUST-1476](https://jira.mongodb.org/browse/RUST-1476), pull requests [1530](https://github.com/mongodb/mongo-rust-driver/pull/1530) and [1707](https://github.com/mongodb/mongo-rust-driver/pull/1707)).
  On the other side, nothing public names these two, and a server's first reply comes before anyone has authenticated.
  If the decision is to hold them back, nothing of this repository can go out: the findings, tests and controls name them in 31 of the first 34 commits and in all later ones, and the port's fixes would
  show them in a history without the names. If the decision is that they are ordinary, remove the line at the top of this file.
- F5 is not fixed. The row's Property does not speak of sessions, and a fix would change what the driver tells its users.
- A selection that asks for the primary, with no tags and no staleness, is a write to the claim. The driver has no other mark for writes at that point.
- The model has the members of a replica set as nodes with a contract. How they vote is not modeled.
- Errors are kinds and facts, not texts. `diff.sh` compares the texts of the compatibility errors.
- The port asks the host for the clock, the random choice and the grammar of host names. Each is a call with a contract.

## Not applicable from the control list

Nothing is stored and no effect is owed, so there is no control for a send before a durable write, a resume past a durable prefix, or an effect redeemed twice.

## License files

`src/ports/sdam/LICENSE` (Apache-2.0), copied from upstream. The rest is under the MIT license ([LICENSE](LICENSE)).
