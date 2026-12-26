# mongo-rust-driver SDAM: property map

**Shape.** Several nodes: yes (the client learns about elections that happen at the members of the replica set, through replies that
may be old). Interleaving: no (`TopologyDescription::update` and `attempt_to_select_server` run to their end on one description; the
worker applies one update at a time and publishes the result whole). Restart: no (nothing is stored; a new client starts empty).

The clauses of the row's Property, one by one. "Tuple" is (electionId, setVersion).

| # | Clause | Source | Model | Conjunct for the port |
|---:|---|---|---|---|
| 1 | The topology's (maxElectionId, maxSetVersion) never decreases in the version-appropriate order | SDAM, updateRSFromPrimary; "Using electionId and setVersion to detect stale primaries" | | |
| 2 | A server whose tuple is below it is never RSPrimary in the description | SDAM, the same | | |
| 3a | Writes are only selected onto the description's RSPrimary | Server Selection, "Write operations" | | |
| 3b | No oscillation to an older election's primary | SDAM, "Detecting a stale primary" | | |
