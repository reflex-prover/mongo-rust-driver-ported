# mongo-rust-driver: server discovery and selection

- **Implementation:** mongodb (the Rust driver), commit `fcbb705d31df5394f0dd4136de44c9292ded8117` (2026-12-18).
- **Component:** in `driver/src/`: `sdam/description/topology.rs`, `sdam/description/server.rs`,
  `sdam/description/topology/server_selection.rs`, the reply type of `hello.rs`, the part of `sdam/topology.rs` that changes the
  description, `TopologyWatcher::observe_latest` there, and one attempt of `select_server` in `client.rs`.
- **Entry points:** `Worker::start` (its loop over messages, one `handle` each), `Worker::observe_latest` and `Worker::select_server`; below them
  `TopologyDescription::{initialize, update, sync_hosts, advance_cluster_time}` and `attempt_to_select_server`.
- **Host:** the monitors, the pools, SRV polling, the channels, the loop that repeats a selection, the clock and the address parser. See the
  [host contract](host-contract.md).
- **Specification:** [spec.md](spec.md). Not reviewed by a person.
- **Claim:** [property-map.md](property-map.md), proved by `theorem_exec_sdam`, and by `theorem_client` for the client alone.
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- **Findings:** [findings.md](findings.md).
