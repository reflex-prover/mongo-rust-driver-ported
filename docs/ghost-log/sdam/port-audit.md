# mongo-rust-driver: port ledger

Source: [mongo-rust-driver](https://github.com/mongodb/mongo-rust-driver/tree/fcbb705d31df5394f0dd4136de44c9292ded8117/driver/src) at
fcbb705d, under Apache-2.0 (the license is copied into the port). The port keeps upstream's functions. Its files are
`sdam/description/topology.rs`, `sdam/description/topology/server_selection.rs`, `sdam/description/server.rs`, `hello.rs`, and as
`worker.rs` the part of `sdam/topology.rs` that changes the description.

`scripts/sdam/port_diff.sh` reads both sides as tokens, removes from the port what Verus erases, and compares them function by
function. It fails on a difference that has no tag in the code or no row here, and on a row for no difference.
`scripts/sdam/diff.sh` runs both sides on random histories and compares the whole description after every step, every selection's
candidates and every error ([verification-summary.md](verification-summary.md)).

Before it compares, `port_diff.py` removes upstream's log lines. Tags and rows are for whole functions, not for single lines.

It does not read `client.rs` and `selection_criteria.rs`. What the port has from there (`Worker::select_server`, `ReadPreference::max_staleness`, `ReadPreference::options`) is "only in the port" to it, and was
compared by eye.

## Kinds of change

| Tag | Change | Why the behavior is the same |
|---|---|---|
| T1 | Iterator chains, closures, `Option` combinators and `==` on enums as loops, `match` and `matches!` | The same elements and the same early exits |
| T2 | `HashMap` and `HashSet` as lists of entries without repetition (`AddressMap`, `Vec`) | The order of a hash map means nothing: `diff.sh` compares as maps and sets |
| T3 | `Duration`, `DateTime`, `ObjectId`, `Timestamp`, `ClientOptions`, `ReadPreference` and the server's pool as plain data or a small trait | The same values: nanoseconds, milliseconds, octets, numbers |
| T4 | The clock, `str::to_lowercase`, `ServerAddress::parse` and `choose_n` through the trait `Host` | [host-contract.md](host-contract.md) |
| T5 | An error as its kind and its facts, without its text; one that a check reported as a number | No ported function reads the text |
| T6 | A function split in parts, or parts joined; derived code written out; an entry of the map changed by a method | The same statements in the same order |
| T7 | The tasks, channels, monitors, pools and events around the worker dropped | They read the description; what they send to the worker is its input |
| T8 | Ghost code | Erased |

## Fixes

| Fix | |
|---|---|
| F1, F2, F3, F4, F6, F7 | [findings.md](findings.md). `diff.sh` and `recovery.sh` show the difference on upstream |

## Changed functions and functions of the port alone

| Function | Tags | Note |
|---|---|---|
| `topology.rs: TopologyDescription::act` | T6 | The `match` in `update` and the four functions it calls, one arm each. |
| `topology.rs: TopologyDescription::add_new_servers` | T1, T2, T4 |  |
| `topology.rs: TopologyDescription::adopt_members` | T1, T2, T4, T6 |  |
| `topology.rs: TopologyDescription::advance_cluster_time` | T3 | `ClusterTime` is ordered by its timestamp. |
| `topology.rs: TopologyDescription::check_compatibility` | T1, T2 |  |
| `topology.rs: TopologyDescription::clone` | T6 | Derived. |
| `topology.rs: TopologyDescription::heartbeat_frequency` | T1, T3 |  |
| `topology.rs: TopologyDescription::initialize` | F6, T1, T2, T4 | `self` was `default()`; the description is built here. So upstream's `debug_assert!` that `self` is still empty has nothing left to check, and is dropped. |
| `topology.rs: TopologyDescription::invalidate_others` | T1, T2, T6 | The loop over the other primaries in `update_rs_from_primary_server`. |
| `topology.rs: TopologyDescription::is_replica_set` | T1 |  |
| `topology.rs: TopologyDescription::is_stale_primary` | F1, T6 |  |
| `topology.rs: TopologyDescription::min_timeout` | T1, T6 | The iterator chain at the end of `update_logical_session_timeout`. |
| `topology.rs: TopologyDescription::primary` | T1, T2 | server_selection.rs has it upstream. |
| `topology.rs: TopologyDescription::put` | T2, T6 | `servers.insert(..)`. |
| `topology.rs: TopologyDescription::record_primary_state` | T1 | Through `primary`. |
| `topology.rs: TopologyDescription::remove` | T2, T6 | `servers.remove(..)`. |
| `topology.rs: TopologyDescription::remove_unlisted` | T1, T2, T6 | `servers.retain(..)`, here and in `update_rs_from_primary_server`. |
| `topology.rs: TopologyDescription::sync_hosts` | T1, T2, T4 |  |
| `topology.rs: TopologyDescription::take_newest` | F1, T6 |  |
| `topology.rs: TopologyDescription::update` | T1, T2, T4, T5, T6 | The table is in `act`. |
| `topology.rs: TopologyDescription::update_logical_session_timeout` | T1, T2 | [F5](findings.md) is recorded there, not changed here. |
| `topology.rs: TopologyDescription::update_rs_from_primary_server` | T2, T4, T5, T6 | In four functions: `is_stale_primary`, `take_newest`, `adopt_members`. |
| `topology.rs: TopologyDescription::update_rs_with_primary_from_member` | F2, T2, T4, T5, T6 |  |
| `topology.rs: TopologyDescription::update_rs_without_primary_server` | T2, T4, T5, T6 |  |
| `topology.rs: TopologyDescription::update_transaction_support_status` | T1 |  |
| `topology.rs: compare_ids` | T1 | The order of `Option<ObjectId>` (none is least), for F1. |
| `topology.rs: lower` | T1 | The order of `Option<i32>` (none is least). |
| `topology.rs: pick` | T1 | The elements that `choose_n` takes. |
| `server_selection.rs: ReadPreference::max_staleness` | T3 | selection_criteria.rs. |
| `server_selection.rs: ReadPreference::options` | T3 | selection_criteria.rs has it upstream, over the same variants. |
| `server_selection.rs: SelectedServer::new` | T3, T6 |  |
| `server_selection.rs: TopologyDescription::filter_servers_by_max_staleness` | F4, T1, T6 | With the four functions it calls. |
| `server_selection.rs: TopologyDescription::filter_servers_by_selection_criteria` | T1, T2 |  |
| `server_selection.rs: TopologyDescription::filter_servers_by_selection_criteria_inner` | T1, T2 |  |
| `server_selection.rs: TopologyDescription::filter_servers_by_tag_sets` | T1, T6 |  |
| `server_selection.rs: TopologyDescription::filter_servers_in_replica_set` | T1 |  |
| `server_selection.rs: TopologyDescription::filter_servers_with_read_preference` | T1, T6 | The callers have filtered by type: every caller gives `RSSecondary`, or both types for `Nearest`. |
| `server_selection.rs: TopologyDescription::max_write_date` | T1, T6 | The chain in `filter_servers_by_max_staleness_without_primary`. |
| `server_selection.rs: TopologyDescription::of_type` | T1, T6 | `.filter(|sd| sd.server_type == ..)`. |
| `server_selection.rs: TopologyDescription::prioritized` | T1, T2, T6 | The first statement of `filter_servers_by_selection_criteria_inner`. |
| `server_selection.rs: TopologyDescription::retain_servers_within_latency_window` | T1, T3 | `saturating_add` for `checked_add(..).unwrap_or(Duration::MAX)`. |
| `server_selection.rs: attempt_to_select_server` | T1, T2, T4, T5 |  |
| `server_selection.rs: filter` | T1 | `Iterator::filter`. |
| `server_selection.rs: lag` | F4, T6 | `last_update_time - last_write_date`. |
| `server_selection.rs: same_type` | T6 | Derived. |
| `server_selection.rs: verify_max_staleness` | T3, T5, T6 | topology.rs has it upstream. Without the text of the error. |
| `server.rs: CompatibilityError::clone` | T6 | `String::clone` of the message. |
| `server.rs: ServerDescription::clone` | T6 | Derived. |
| `server.rs: ServerDescription::cluster_time` | T1, T5 |  |
| `server.rs: ServerDescription::compatibility_error_message` | T1, T5 | The address and the wire version without the text. `diff.sh` makes the text of them and compares it. |
| `server.rs: ServerDescription::election_id` | T1, T5 |  |
| `server.rs: ServerDescription::invalid_me` | T1, T4, T5 |  |
| `server.rs: ServerDescription::known_hosts` | T1, T4, T5 |  |
| `server.rs: ServerDescription::last_write_date` | T1, T3, T5 |  |
| `server.rs: ServerDescription::logical_session_timeout` | F3, T1, T3, T5 |  |
| `server.rs: ServerDescription::matches_tag_set` | T1, T2 |  |
| `server.rs: ServerDescription::max_wire_version` | F1, T1, T5 | F1 needs it. None of the ported functions calls it upstream; `override_criteria` of an aggregation does (`operation/aggregate.rs`:154), which is not ported. |
| `server.rs: ServerDescription::new` | T4 |  |
| `server.rs: ServerDescription::new_from_error` | T4 |  |
| `server.rs: ServerDescription::new_from_hello_reply` | T1, T4, T6 |  |
| `server.rs: ServerDescription::set_name` | T1, T5 |  |
| `server.rs: ServerDescription::set_version` | T1, T5 |  |
| `server.rs: ServerDescription::topology_version` | T5 |  |
| `server.rs: has_pair` | T1, T2 | `server_tags.get(key) == Some(val)`. |
| `server.rs: lowercase_all` | T1, T6 | One of the three equal blocks of `new_from_hello_reply`. |
| `server.rs: parse_all` | T1, T4, T5, T6 | One of the three parts of the chain in `known_hosts`. |
| `hello.rs: HelloCommandResponse::server_type` | F7, T1 |  |
| `hello.rs: HelloReply::clone` | T6 | Derived. |
| `hello.rs: clone_pairs` | T6 | Derived. |
| `hello.rs: clone_texts` | T6 | Derived. |
| `hello.rs: is` | T1 | `== Some(true)`. |
| `worker.rs: Worker::advance_cluster_time` | T7 | `update_topology` written out. |
| `worker.rs: Worker::close` | T8 | Records the action. Only ghost code. |
| `worker.rs: Worker::handle` | T6, T7 | The body of the loop. |
| `worker.rs: Worker::initialize` | T4, T7 | With `new`. Upstream then sends an acknowledgement and starts the monitors. A difference: for a load balancer upstream takes `hosts[0]`, which panics if there is no host. The port asks `hosts.len() > 0` first, and describes no server if there is none. A `mongodb://` string always names a host, but `ClientOptions` built by hand with an empty list pass `ClientOptions::validate`, and then the worker's task would end in this panic. We read this and did not run it. |
| `worker.rs: Worker::mark_server_as_unknown` | T4, T7 | `update_topology` written out. |
| `worker.rs: Worker::observe_latest` | T6, T7 | `TopologyWatcher::observe_latest`: a clone of what the worker published last. Here it is a clone of the worker's description, which is the same, since each update ends with `publish_state`. The servers' pools, which are in upstream's state too, are an input of the choice. |
| `worker.rs: Worker::select_server` | T6, T7 | One attempt of the loop in `Client::select_server` (client.rs:490), after its look (client.rs:523). Upstream runs both in the operation's own task, on a copy, beside the worker and other operations. In the port the choice reads only the copy `state`, too. It is a method of the worker because the record of what was handed out is there ([host-contract.md](host-contract.md), "Tasks that overlap"). Upstream first asks the operation for other criteria (`op_info.override_criteria`, client.rs:526). Only an aggregation with `$out` or `$merge` has any: the primary, while a server from before 5.0 is there. That is left out, and the port is given the criteria after it. The wait for the next description, the timeout and the tracing events are left out too. |
| `worker.rs: Worker::start` | T1, T7 | The loop, over the messages that came. Upstream adds a shutdown and the check requests, which leave the description alone. |
| `worker.rs: Worker::sync_hosts` | T7 | `update_topology` written out. |
| `worker.rs: Worker::update_server` | T4, T6, T7 | With the `new_from_hello_reply` that the monitor calls before it sends the message, and `update_topology` and `update` of the description. |
| `types.rs` | T2, T3 | Every function of the file. |

## Not ported

| Function | | Note |
|---|---|---|
| `topology.rs: choose_n` | not ported | The host's: [host-contract.md](host-contract.md). |
| `topology.rs: verify_max_staleness` | not ported | In server_selection.rs. |
| `topology.rs: TopologyType::as_str`, `topology.rs: TopologyType::fmt`, `topology.rs: TopologyDescription::eq`, `topology.rs: TopologyDescription::diff` | not ported | Display, and what the events and the watchers are told. |
| `topology.rs: TopologyDescription::default`, `topology.rs: TopologyDescription::topology_type`, `topology.rs: TopologyDescription::server_addresses`, `topology.rs: TopologyDescription::cluster_time`, `topology.rs: TopologyDescription::transaction_support_status`, `topology.rs: TopologyDescription::compatibility_error`, `topology.rs: TopologyDescription::server` | not ported | Accessors; the fields are public. |
| `topology.rs: TopologyDescription::update_command_with_read_pref`, `topology.rs: TopologyDescription::update_command_read_pref_for_mongos` | not ported | What a command says to its server. |
| `topology.rs: TopologyDescription::update_unknown_topology`, `topology.rs: TopologyDescription::update_sharded_topology`, `topology.rs: TopologyDescription::update_replica_set_no_primary_topology`, `topology.rs: TopologyDescription::update_replica_set_with_primary_topology`, `topology.rs: TopologyDescription::update_unknown_with_standalone_server` | not ported | In `act`. |
| `server_selection.rs: TopologyDescription::fmt`, `server_selection.rs: TopologyDescription::server_selection_timeout_error_message`, `server_selection.rs: TopologyDescription::has_available_servers` | not ported | Texts. |
| `server_selection.rs: SelectedServer::deref`, `server_selection.rs: SelectedServer::drop` | not ported | The count of operations goes down when a selected server is dropped; the claim says nothing on the count. |
| `server_selection.rs: filter_servers_by_tag_sets`, `server_selection.rs: TopologyDescription::primary` | not ported | A method in the port; in topology.rs. |
| `server_selection.rs: TopologyDescription::filter_servers_by_max_staleness_with_primary`, `server_selection.rs: TopologyDescription::filter_servers_by_max_staleness_without_primary`, `server_selection.rs: TopologyDescription::calculate_secondary_staleness_with_primary`, `server_selection.rs: TopologyDescription::calculate_secondary_staleness_without_primary` | not ported | In `filter_servers_by_max_staleness`. |
| `server.rs: ServerType::fmt`, `server.rs: ServerDescription::eq`, `server.rs: hello_command_eq`, `server.rs: Bson::from`, `server.rs: RawBson::from` | not ported | Display, events, and what the driver writes. |
| `server.rs: ServerType::can_auth`, `server.rs: ServerDescription::min_wire_version` | not ported | Not used by the ported functions. |
| `server.rs: TopologyVersion::is_more_recent_than` | not ported | Only `handle_application_error` uses it. |
| `hello.rs: hello_command`, `hello.rs: run_hello` | not ported | What the monitor sends. |
| `worker.rs: Topology::new`, `worker.rs: Topology::watcher`, `worker.rs: Topology::updater`, `worker.rs: Topology::latest`, `worker.rs: Topology::shutdown`, `worker.rs: TopologySpec::try_from`, `worker.rs: TopologyState::servers`, `worker.rs: TopologyShutdown::new`, `worker.rs: MonitoredServer::deref` | not ported | Starts the tasks and hands out the channels. |
| `worker.rs: TopologyUpdater::advance_cluster_time`, `worker.rs: TopologyUpdater::channel`, `worker.rs: TopologyUpdater::fill_pool`, `worker.rs: TopologyUpdater::handle_application_error`, `worker.rs: TopologyUpdater::handle_monitor_error`, `worker.rs: TopologyUpdater::send_message`, `worker.rs: TopologyUpdater::sync_hosts`, `worker.rs: TopologyUpdater::sync_workers`, `worker.rs: TopologyUpdater::update`, `worker.rs: TopologyUpdateReceiver::recv` | not ported | The channel to the worker. |
| `worker.rs: TopologyWatcher::channel`, `worker.rs: TopologyWatcher::cluster_time`, `worker.rs: TopologyWatcher::description`, `worker.rs: TopologyWatcher::drop`, `worker.rs: TopologyWatcher::is_alive`, `worker.rs: TopologyWatcher::logical_session_timeout`, `worker.rs: TopologyWatcher::peek_latest`, `worker.rs: TopologyWatcher::request_immediate_check`, `worker.rs: TopologyWatcher::retract_immediate_check_request`, `worker.rs: TopologyWatcher::server_addresses`, `worker.rs: TopologyWatcher::server_description`, `worker.rs: TopologyWatcher::servers`, `worker.rs: TopologyWatcher::subscribe_to_topology_check_requests`, `worker.rs: TopologyWatcher::topology_type`, `worker.rs: TopologyWatcher::transaction_support_status`, `worker.rs: TopologyWatcher::update_command_with_read_pref`, `worker.rs: TopologyWatcher::wait_for_update`, `worker.rs: TopologyWatcher::wait_until_initialized`, `worker.rs: TopologyCheckRequestReceiver::wait_for_check_request`, `worker.rs: TopologyPublisher::publish_new_state` | not ported | The channel from the worker, and the wait of an operation that found no server. |
| `worker.rs: TopologyWatcher::observe_latest` | not ported | Under this name. In the port it is `Worker::observe_latest`. |
| `worker.rs: HandshakePhase::after_completion`, `worker.rs: HandshakePhase::is_before_completion`, `worker.rs: HandshakePhase::service_id`, `worker.rs: HandshakePhase::wire_version`, `worker.rs: Worker::handle_application_error`, `worker.rs: Worker::handle_monitor_error` | not ported | Which errors mark a server Unknown, and which clear its pool: [spec.md](spec.md), "Assumptions and omissions". |
| `worker.rs: Worker::emit_event`, `worker.rs: SdamEventEmitter::emit`, `worker.rs: Worker::monitoring_enabled`, `worker.rs: Worker::publish_state`, `worker.rs: Worker::server`, `worker.rs: Worker::server_description`, `worker.rs: Worker::update_topology` | not ported | Events, monitors, pools, and the state for the watchers. Of `update_topology` the assignment of the new description is in the callers. |
