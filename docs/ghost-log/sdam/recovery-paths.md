# mongo-rust-driver SDAM: recovery paths

Every path at fcbb705d by which the client gets over an error, a stale or odd reply, or a server that is gone. "topology.rs" is `driver/src/sdam/description/topology.rs`,
"server.rs" the one beside it, "selection.rs" is `topology/server_selection.rs` there, and "worker" is `driver/src/sdam/topology.rs`.

| Group | Paths | Behavior on upstream | Judged by | Tested by |
|---|---|---|---|---|
| R1 a check fails, or an operation does with an error that marks the server | worker 617, 623, 720; topology.rs 483-580 (Unknown) | The server is Unknown; without a primary the topology is `ReplicaSetNoPrimary`; the tuple stays | `Op::Failed`, `Forget` | `recovery.sh`, `diff.sh` |
| R2 a replaced primary comes back | topology.rs 655-682 | It is Unknown, and the primary stays. F1: from 6.0 on, by the wrong order | clauses 1, 2 | `recovery.sh`, spec tests |
| R3 a reply or an error older than the last | topology.rs 422-431 | Ignored | `outdated` | `recovery.sh`, spec tests |
| R4 a host name that names no server | topology.rs 609, 611, 631, 715; server.rs 362 | The update ends there. What it did before stays: from a primary the tuple is taken and the other primary is gone, and no host is added or removed | `updated`, `source: code` | `recovery.sh`, `diff.sh` |
| R5 a reply of a server that was removed | topology.rs 419 | Ignored | `updated` | `recovery.sh`, `diff.sh` |
| R6 a server of another replica set, or known by another name | topology.rs 434-458, 603-606, 611-613, 624-629, 631-636, 648-653 | It is removed, or Unknown in a direct connection. F2: the topology's type is not looked at again after an ordinary reply | `verified`, the table | spec tests, `diff.sh` |
| R7 a server too old or too new | server.rs 290-315; selection.rs 65-70 | Every selection fails until no such server is there | `checked`, `Choice::Incompatible` | `recovery.sh`, `diff.sh` |
| R8 `maxStalenessSeconds` too small | topology.rs 790-810; selection.rs 73 | The selection fails | `Choice::MaxStalenessTooSmall` | spec tests, `diff.sh` |
| R9 a server without the dates that staleness needs | selection.rs 306, 340, 349-359, 373-378 | It is not chosen. Without a primary, and if no secondary has a date, nothing is left out (selection.rs 331) | `at_most`, `fresh` | `diff.sh` |
| R10 the only servers left are deprioritized | selection.rs, `filter_servers_by_selection_criteria` | They are used | `suitable` | spec tests, `diff.sh` |
| R11 no server is suitable | client.rs 545-580 | Waits for the next description, up to the timeout | One attempt says `NoServer`. The loop is out of scope | `diff.sh` |
| R17 an operation chooses by a copy that is no longer the newest | client.rs 523-540 | It gets the server that its copy shows, even if a newer primary is known by then. The next attempt takes a new copy | `Look`, `Write`, `went_by` | `recovery.sh`, `diff.sh` |
| R12 the SRV lookup fails or is empty | srv_polling.rs 86-107 | Nothing changes, and it is tried again after the heartbeat interval, but not within a minute | Out of scope: no message comes | |
| R13 numbers that overflow | server.rs 416-418; selection.rs 299-378 | F3, F4 | the fixes | `recovery.sh` |
| R14 a load balancer where there should be none | topology.rs 519, 554, 579 | An error, and nothing changes. The worker makes such a description only at the start | the table | `diff.sh` |
| R15 a monitor's timeout, or its cancellation | sdam/monitor.rs | It becomes R1 | Out of scope up to the message | |
| R16 the end of the worker | worker 340-420 | Monitors are closed | Out of scope | |

`recovery.sh` runs 14 witnesses on unmodified upstream: R1 to R5, R7, R17, and F1 to F7. The one of R17 runs the driver's own worker, channel and pools.

There is no restart, partial write or resume: nothing is stored.
