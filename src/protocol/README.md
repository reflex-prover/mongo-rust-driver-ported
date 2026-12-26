# Protocol specifications

`Sdam/` states MongoDB's Server Discovery and Monitoring and Server Selection specifications as functions (`hello.rs`, `table.rs`, `select.rs`),
and a model of a client with a replica set that elects primaries (`elections.rs`, `system.rs`). `link.rs` shows that the first implements the
client of the second. See `docs/ghost-log/sdam/spec.md`.
