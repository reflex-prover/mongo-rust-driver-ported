The specification has not been reviewed by a person.

# mongo-rust-driver, server discovery and selection: handoff

## Claim

Verus accepts the port and rejects these 216 named controls, under the [host contract](docs/ghost-log/sdam/host-contract.md). It accepts 17 more wrong versions, and the gates of
`check.sh` stop those. So what these 17 are about is checked, and not proved.

The port is how the MongoDB Rust driver at `fcbb705d` keeps its view of a deployment and picks a server for an operation: the description of the topology and its updates, and one attempt of
a selection. For any replies, in any order, late or repeated, the clauses of the [property map](docs/ghost-log/sdam/property-map.md) hold:

1. the greatest (electionId, setVersion) never goes down, in the order that fits the primary's version;
2. a server below it is not held to be the primary;
3. an operation that asks for the primary, as the driver's writes do, is given only the server that is held to be the primary, and never the primary of an earlier election than one that the
   client had trusted or written to.

- **Not proved:** clause 2 for a primary before MongoDB 6.0 that reports half of the pair, or that comes after a setVersion without an electionId. The standard itself trusts such a primary,
  so the clause is false of the standard there.
- **Premises.** Clauses 1 to 3 by (electionId, setVersion) have none on the servers or the network. Clause 3 by elections needs servers from 6.0 on that tell the truth about themselves, and
  electionIds that grow with the term, which is the protocol's own rule.
- **Shape:** several nodes yes, interleaving no, restart no.
- **`source: code` clauses**, where the standard is silent or the driver differs from it: what is left of an update that a bad host name ends; a server that does not report `me`; the logical
  session timeout, which is only ever lowered (F5), and the support for transactions that follows from it; load balancing; a user's own test of a server; the primary's staleness in mode
  `nearest`; staleness without any date; sums of durations that do not fit; and how often an operation asks the host.
- **Fixes in the port:** F1, F2, F3, F4, F6 and F7 ([findings](docs/ghost-log/sdam/findings.md)). F1 breaks clauses 1 and 3 upstream. The others
  break the standard's table or its rules for a selection, which the claim has too.
- **Trusted items:** none.
- **What ran:** every check, on commit `f0c3359`, with Verus 0.2026.12.20.7c69201: 601 verified, 0 errors. The numbers and logs are in the [results](docs/ghost-log/sdam/verification-summary.md#results).

## Assumptions and omissions

Those of [spec.md](docs/ghost-log/sdam/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- Nothing says that a server is found, that a selection ends, or that a server is checked. Monitors, pools, SRV polling and the loop around a selection are not ported.
- Which errors of an operation mark a server Unknown is the host's decision. 72 of the standard's test files are about that and are not run.
- Which of the allowed servers an operation gets is not claimed.
- An aggregation with `$out` or `$merge`, and a command of the user's own, count as reads if they are given another read preference.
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

All seven are public in this repository. F1 is [RUST-1081](https://jira.mongodb.org/browse/RUST-1081). For the others the driver's code and tests mention nothing; its issue tracker was not searched.
Nothing was reported upstream. MongoDB's `CONTRIBUTING.md` asks contributors to disclose the use of an LLM and not to answer maintainers with generated text, so a report is for a person to write.

## How far the specification was tested

Four reviews, each by a fresh agent, looked for wrong ports that Verus accepts. They found 9 of 25, 5 of 15, 7 of 18 and 10 of 20, and five probes. All were then closed, or are stopped by a
gate ([spec changes](docs/ghost-log/sdam/spec-changes.md)), and all 78 and the probes are controls.

**No review came back empty.** The rule for this work is to stop after four, so expect that more gaps can be found. What closed those of the last round has been reviewed by nobody. In the last three
rounds no accepted port did something else with the values that it had. They got round the statements: a type too narrow, a part that no statement named, a type in between, a build that differs, a lock.

Beyond the proof, `diff.sh` compares the port with unmodified upstream on 20,000 random histories and runs 225 of the standard's test files on it.

## Decisions a reviewer may want to change

- **F3 and F4 are listed as ordinary findings.** A server that reports absurd numbers makes the driver panic, if it was built with overflow checks, and gives wrong results otherwise. We took this for
  no security problem, since a driver trusts the servers that it is told to connect to. Whoever publishes the case should agree with that first.
- F5 is not fixed. The row's Property does not speak of sessions, and a fix would change what the driver tells its users.
- A selection that asks for the primary, with no tags and no staleness, is a write to the claim. The driver has no other mark for writes at that point.
- The model has the members of a replica set as nodes with a contract. How they vote is not modeled.
- Errors are kinds and facts, not texts. `diff.sh` compares the texts of the compatibility errors.
- The port asks the host for the clock, the random choice and the grammar of host names. Each is a call with a contract.

## Not applicable from the control list

Nothing is stored and no effect is owed, so there is no control for a send before a durable write, a resume past a durable prefix, or an effect redeemed twice.

## License files

`src/ports/sdam/LICENSE` (Apache-2.0), copied from upstream. The rest is under the MIT license ([LICENSE](LICENSE)).
