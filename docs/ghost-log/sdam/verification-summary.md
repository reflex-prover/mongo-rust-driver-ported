# mongo-rust-driver SDAM: verification results

[theorem_exec_sdam](../../../src/ports/sdam/exec_bridge.rs) is about a run of the ported worker, call by call, together with the members of a replica set, over a
network that loses, delays, repeats and reorders messages. It ensures:

- the run is a behavior of the [model](spec.md), and the client in it ends as the worker did (`is_world`);
- in every state of it, writes follow elections up to the look of each operation, but for the case that a primary from before 6.0 reports a newer configuration and an older election (`writes_follow_elections`), and the client is safe (`client_safe`);
- the description shows what the model's client believes, at every call (`shows`), and has no stale primary (`no_stale_server`);
- every operation was done as the standard says, in order, and nothing else was (`all_done`). The clock's readings and the random choices that an operation used are
  those that the host gave during it.

`theorem_client` has all but the first two for the client alone, with no premise on the servers. `run_client` is executable. It starts the worker and
gives it any sequence of messages, looks and selections, where a selection goes by any copy that was taken before, and it ensures that the run is one that the theorems are about, with one operation for each input, and that the
history has all that the host said.

## What makes the statement mean what it says

- `Worker::state_match` ties the model's client to the description. The clauses are also stated on the description itself.
- The references are functions of what crossed the host's boundary: each operation in the history holds the reply, the address and the time as they were given.
- [published.rs](../../../src/ports/sdam/published.rs) spells out every definition of the port that the theorem is written with, so none of these can be weakened alone. The specification's own definitions are not repeated there, but for those that tie the standard's table to the model: they are for a person to read ([spec.md](spec.md), [audit-surface.md](audit-surface.md)). `theorem_stated` and
  `operations_stated` restate the theorem with its premises written out.
- [contracts.rs](../../../src/ports/sdam/contracts.rs) states each public function's contract a second time and calls it, so a contract cannot be weakened, nor its precondition
  strengthened, in the port alone. It also states what is asked of the host a second time, and `Plain` is a host that meets it. And it makes each input from the types of
  BSON and of std, so no type of the port is too narrow for what can come, or has a condition of its own.
- `published.rs` also says that the port's values have no other fields than those it speaks of, so nothing new can stand beside them unseen, and of what type each field is, so nothing can stand in
  between. `client_stated` restates `theorem_client`.
- [gates.py](../../../scripts/sdam/gates.py) finds what Verus does not see: a public function or constant without such a statement, a part of a type that `published.rs` gives no type, code that is compiled
  in one build and not in another, an attribute, a macro, a trait or a function of std or vstd that is not on its lists, a function that calls itself, and anything taken on faith ([gate.md](gate.md)). The case is verified with debug assertions and without.
- Every call of the host is counted, and each operation has a bound on them (`most_questions`).

## What it does not say

- That a write never goes to an older election's primary once the client has trusted a newer one. It says so of operations that look at the description after that. One that looked before may still write to the old primary
  ([property-map.md](property-map.md), "What clause 3b leaves open").
- That upstream's overlapping tasks do what some order of whole calls does. That is an argument on paper ([host-contract.md](host-contract.md), "Tasks that overlap").
- That a write does not go to the primary of an older election when a primary from before 6.0 has reported a greater setVersion and an older electionId than the primary before it. The standard does not ensure it
  ([property-map.md](property-map.md), the exception in clause 3b).
- Who gets a write if its address has come to lead to another member.
- That a server is found, a selection ends, or a check is made.
- How long a call takes, beyond that it ends and how often it asks the host.
- Which of the allowed servers is chosen, and which of several incompatible servers the error names.
- When a check that failed was made; and that the clock never goes back.
- Which errors of an operation mark a server Unknown. 72 of the standard's test files are about that, and are not run.
- Anything about the logical session timeout but what the code does: it is only ever lowered (F5).

[spec.md](spec.md) has the whole list.

## Results

Run on 2026-12-26 with Verus 0.2026.12.20.7c69201. The logs are in [evidence/](evidence/). Everything ran on this repository's commit `1483c3b`; the next one adds
the logs and this section.

- `check.sh`: 621 verified, 0 errors, with debug assertions and without; no trusted items; 63 public functions of the port, each with its contract in `contracts.rs`, and
  7 constants, each with its value there; 121 parts of 31 types, each with its type in `published.rs`.
- `negative_controls.py`: Verus rejected 257 wrong versions, each with the error it names, one of them only as a release build. It accepts 17 more, and a gate stopped each of
  these. The 6 alternative fixes are accepted. Among the wrong versions are all wrong ports of the reviews: 25 of round 1, 15 of round 2, 18 of round 3, 20 of round 4, and the reviewers' five
  probes ([spec-changes.md](spec-changes.md)). Of the 78, Verus accepts five and a gate stops them: two from round 2, one of which Verus rejects as a release build, two from round 3 and one from
  round 4. Two of the probes are stopped by a gate too.
- `diff.sh`: the port and unmodified upstream agree after every step of 20,000 random histories (182,911 steps, 161,873 selections, of which 37,538 had a server to
  choose). Operations keep their copies on both sides: 72,371 of the selections came after more steps, and 40,445 went by a copy that was no longer the description. A history ends early where a fix makes the two differ (F1 3,259 times, F2 2,411, F6 622, F7 386), where upstream's random choice of hosts
  differs from the port's (366), and where the two blame different servers of several incompatible ones (84). Upstream's choices are not seeded, so these numbers vary
  a little from run to run. The texts of the compatibility errors are compared too.
- The standard's test files, in `diff.sh`: the port passes 106 files for discovery and 119 for selection and staleness. Upstream fails five of the 106: the ones
  that it skips itself under RUST-1081 (F1). Not run: 72 files about errors of operations, one file whose options the driver rejects, and the tests of
  monitoring (`monitoring/`, `unified/`), which is not ported. Of Server Selection, also not run: `in_window` (8 files, how often each of several allowed servers is chosen, which is not claimed), `rtt` (7, how the round trip time is averaged,
  which the monitor does) and `logging` (5).
- `port_diff.sh`: 3 functions as upstream, 44 changed, 55 only in the port and 94 not ported; each change is tagged and audited.
- `recovery.sh`: 14 witnesses behave as described on unmodified upstream, at the pin and at head, and at the pin in a release build.
- Reflex's `ci_local.sh lint`: passed, with this case mounted.
