//! What each definition of this directory that the claim uses means, said a second time. If one of them changes, a lemma here fails, so
//! a view cannot be changed along with the code unseen. The specification's own definitions are not repeated, but for those of link.rs
//! that tie the standard's table to the model.
use vstd::prelude::*;
// The port's names one by one, never `*`: a name that the port adds then cannot stand here for one of the language's or of std's.
use super::exec_bridge::{asked, called, carries, client_ok, copies, has_copy, client_run, grew, is_world, members_ok, no_stale_server, shunned, stepped, theorem_client, theorem_exec_sdam, Input, Wire};
use super::hello::{list, pairs, texts, whole_number, HelloCommandResponse, HelloReply, ServerType};
use super::journal::{gained, rx, tx, Journal, Log};
use super::server::{blame, CompatibilityError, ServerDescription};
use super::server_selection::{
    avoided, lists, no_longer, once, sets, staleness_ok, Predicate, ReadPreference, ReadPreferenceOptions, SelectedServer, SelectionCriteria, SelectionError, ServerHandle, TagSet,
};
use super::topology::{because, heartbeat, stopped, views, ClientOptions, TopologyDescription, TopologyType, TransactionSupportStatus};
use super::types::{
    addrs, addrs_has, asked_more, cluster_time, id, nanos, number, only_names, positions, said, text, topology_version, AddressMap, ClusterTime, Duration, Error, ErrorKind, Host,
    ObjectId, ServerAddress,
};
use super::worker::{
    all_done, all_questions, all_said, before, choice_of, chooses, does, event, fixed_of, hello_op, looked, names_given, opened, replies, saw_all, went_by, Choice, Done, Fixed, Op, UpdateMessage,
    Worker,
};
use crate::protocol::ghost_log_compose::{node_cert_from, ComposeProtocol};
use crate::protocol::ghost_log_core::{log_grows, replay, Entry};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::ghost_log_handle::{GHist, GLog};
use crate::protocol::ghost_log_io::IoRec;
use crate::protocol::Sdam::elections::*;
use crate::protocol::Sdam::hello::{Addr, ClusterTime as Timestamp, Hello, ServerType as Kind, TopologyVersion as Version};
use crate::protocol::Sdam::link::*;
use crate::protocol::Sdam::select as sel;
use crate::protocol::Sdam::select::{Criteria, Limits, Mode};
use crate::protocol::Sdam::system::*;
use crate::protocol::Sdam::table as sp;
use crate::protocol::Sdam::table::{Answer, Blame, Cause, Failure, Names, Server, Settings, Told, Topology};

verus! {

// ---- the values have no other parts ----
//
// Two values that agree on the fields named here are the same value. A new field of any of these types makes a lemma fail, whoever writes it
// and reads it: it would be a thing that the caller sees and that no view and no contract speaks of. (The variants of the enums are written
// out field by field in the matches of this file.)

pub proof fn values_whole(
    a: Duration, b: Duration, c: ObjectId, d: ObjectId, e: super::types::TopologyVersion, f: super::types::TopologyVersion, g: ClusterTime, h: ClusterTime, i: Error, j: Error,
    k: ReadPreferenceOptions, l: ReadPreferenceOptions, m: ClientOptions, n: ClientOptions,
)
    ensures
        a.nanos == b.nanos ==> a == b,
        c.bytes == d.bytes ==> c == d,
        e.process_id == f.process_id && e.counter == f.counter ==> e == f,
        g.time == h.time && g.increment == h.increment && g.signature == h.signature ==> g == h,
        i.kind == j.kind && i.topology_version == j.topology_version ==> i == j,
        k.tag_sets == l.tag_sets && k.max_staleness == l.max_staleness ==> k == l,
        m.hosts == n.hosts && m.direct_connection == n.direct_connection && m.load_balanced == n.load_balanced && m.repl_set_name == n.repl_set_name &&
            m.local_threshold == n.local_threshold && m.heartbeat_freq == n.heartbeat_freq && m.srv_max_hosts == n.srv_max_hosts ==> m == n,
{
}

pub proof fn replies_whole(a: HelloCommandResponse, b: HelloCommandResponse, c: HelloReply, d: HelloReply)
    ensures
        a.is_writable_primary == b.is_writable_primary && a.is_master == b.is_master && a.hosts == b.hosts && a.passives == b.passives && a.arbiters == b.arbiters &&
            a.msg == b.msg && a.me == b.me && a.set_name == b.set_name && a.set_version == b.set_version && a.election_id == b.election_id &&
            a.secondary == b.secondary && a.arbiter_only == b.arbiter_only && a.hidden == b.hidden && a.is_replica_set == b.is_replica_set &&
            a.logical_session_timeout_minutes == b.logical_session_timeout_minutes && a.last_write == b.last_write && a.min_wire_version == b.min_wire_version &&
            a.max_wire_version == b.max_wire_version && a.tags == b.tags && a.topology_version == b.topology_version ==> a == b,
        c.command_response == d.command_response && c.cluster_time == d.cluster_time ==> c == d,
{
}

pub proof fn descriptions_whole<V>(a: ServerDescription, b: ServerDescription, c: AddressMap<V>, d: AddressMap<V>, e: TopologyDescription, f: TopologyDescription)
    ensures
        a.address == b.address && a.server_type == b.server_type && a.last_update_time == b.last_update_time && a.average_round_trip_time == b.average_round_trip_time &&
            a.reply == b.reply ==> a == b,
        c.entries == d.entries ==> c == d,
        e.single_seed == f.single_seed && e.topology_type == f.topology_type && e.set_name == f.set_name && e.max_set_version == f.max_set_version &&
            e.max_election_id == f.max_election_id && e.compatibility_error == f.compatibility_error && e.logical_session_timeout == f.logical_session_timeout &&
            e.transaction_support_status == f.transaction_support_status && e.cluster_time == f.cluster_time && e.local_threshold == f.local_threshold &&
            e.heartbeat_freq == f.heartbeat_freq && e.servers == f.servers && e.srv_max_hosts == f.srv_max_hosts ==> e == f,
{
}

/// What a selection hands out, and the worker.
pub proof fn worker_whole<'a, H: Host, T: ServerHandle>(a: SelectedServer<'a, T>, b: SelectedServer<'a, T>, c: Journal, d: Journal, e: Worker<H>, f: Worker<H>)
    ensures
        a.server == b.server && a.address == b.address ==> a == b,
        c.log == d.log && c.received == d.received && c.sent == d.sent && c.input == d.input && c.output == d.output ==> c == d,
        e.host == f.host && e.topology_description == f.topology_description && e.journal == f.journal && e.history == f.history ==> e == f,
{
}

// ---- the parts of the values have these types ----
//
// The other statements say what a part means, and leave it to the compiler to find out what is there. So a type of the port's own could stand
// between a value and its part, with a view that says less than it holds, or something else. Here each part of each type is held against a
// value of the type that it must have. A gate of check.sh fails if one is missing (`*_typed`, scripts/sdam/gates.py).

/// Two values, to ask whether they are of one type. For `Is<T, T>` Rust takes the method that is written for it, and for every other pair the
/// one of the trait. So a part of another type is a proof that fails, and not only an error of the compiler. No other file can name `Is`.
struct Is<A, B>(A, B);
impl<T> Is<T, T> { spec fn same(self) -> bool { true } }
trait Differ: Sized { spec fn same(self) -> bool; }
impl<A, B> Differ for Is<A, B> { spec fn same(self) -> bool { false } }

/// That it tells the two cases apart.
proof fn is_works(a: ObjectId, b: ObjectId, c: Error, v: Vec<ObjectId>, w: Vec<Error>)
    ensures Is(a, b).same(), !Is(a, c).same(), Is(v, v).same(), !Is(v, w).same(),
{
}

proof fn values_typed<V>(
    duration: Duration, object_id: ObjectId, version: super::types::TopologyVersion, time: ClusterTime, address: ServerAddress, kind: ErrorKind, error: Error, map: AddressMap<V>,
    n32: u32, n64: u64, n128: u128, i: i64, octets: [u8; 12], signature: Vec<u8>, string: String, port: Option<u16>, maybe_version: Option<super::types::TopologyVersion>, entries: Vec<(ServerAddress, V)>,
)
    ensures
        Is(duration.nanos, n128).same(), Is(object_id.bytes, octets).same(), Is(version.process_id, object_id).same(), Is(version.counter, i).same(),
        Is(time.time, n32).same(), Is(time.increment, n32).same(), Is(time.signature, signature).same(),
        match address { ServerAddress::Tcp { host, port: p } => Is(host, string).same() && Is(p, port).same(), ServerAddress::Unix { path } => Is(path, string).same() },
        kind matches ErrorKind::Reported(n) ==> Is(n, n64).same(), Is(error.kind, kind).same(), Is(error.topology_version, maybe_version).same(),
        Is(map.entries, entries).same(),
{
}

proof fn replies_typed(
    c: HelloCommandResponse, r: HelloReply, yes: Option<bool>, string: Option<String>, strings: Option<Vec<String>>, i: Option<i32>, long: Option<i64>, n: Option<u64>, object_id: Option<ObjectId>,
    tags: Option<Vec<(String, String)>>, version: Option<super::types::TopologyVersion>, time: Option<ClusterTime>,
)
    ensures
        Is(c.is_writable_primary, yes).same(), Is(c.is_master, yes).same(), Is(c.hosts, strings).same(), Is(c.passives, strings).same(), Is(c.arbiters, strings).same(),
        Is(c.msg, string).same(), Is(c.me, string).same(), Is(c.set_name, string).same(), Is(c.set_version, i).same(), Is(c.election_id, object_id).same(),
        Is(c.secondary, yes).same(), Is(c.arbiter_only, yes).same(), Is(c.hidden, yes).same(), Is(c.is_replica_set, yes).same(), Is(c.logical_session_timeout_minutes, n).same(),
        Is(c.last_write, long).same(), Is(c.min_wire_version, i).same(), Is(c.max_wire_version, i).same(), Is(c.tags, tags).same(), Is(c.topology_version, version).same(),
        Is(r.command_response, c).same(), Is(r.cluster_time, time).same(),
{
}

proof fn descriptions_typed(
    s: ServerDescription, t: TopologyDescription, o: ClientOptions, e: CompatibilityError, address: ServerAddress, server_type: ServerType, date: Option<i64>, duration: Option<Duration>,
    reply: Result<Option<HelloReply>, Error>, yes: bool, topology_type: TopologyType, transactions: TransactionSupportStatus, string: Option<String>, i: Option<i32>, object_id: Option<ObjectId>,
    refusal: Option<CompatibilityError>, time: Option<ClusterTime>, servers: AddressMap<ServerDescription>, max: Option<u32>, hosts: Vec<ServerAddress>, maybe: Option<bool>, wire: i32,
)
    ensures
        Is(s.address, address).same(), Is(s.server_type, server_type).same(), Is(s.last_update_time, date).same(), Is(s.average_round_trip_time, duration).same(), Is(s.reply, reply).same(),
        Is(t.single_seed, yes).same(), Is(t.topology_type, topology_type).same(), Is(t.set_name, string).same(), Is(t.max_set_version, i).same(), Is(t.max_election_id, object_id).same(),
        Is(t.compatibility_error, refusal).same(), Is(t.logical_session_timeout, duration).same(), Is(t.transaction_support_status, transactions).same(), Is(t.cluster_time, time).same(),
        Is(t.local_threshold, duration).same(), Is(t.heartbeat_freq, duration).same(), Is(t.servers, servers).same(), Is(t.srv_max_hosts, max).same(),
        Is(o.hosts, hosts).same(), Is(o.direct_connection, maybe).same(), Is(o.load_balanced, maybe).same(), Is(o.repl_set_name, string).same(), Is(o.local_threshold, duration).same(),
        Is(o.heartbeat_freq, duration).same(), Is(o.srv_max_hosts, max).same(),
        match e {
            CompatibilityError::ServerTooNew { address: a, min_wire_version } => Is(a, address).same() && Is(min_wire_version, wire).same(),
            CompatibilityError::ServerTooOld { address: a, max_wire_version } => Is(a, address).same() && Is(max_wire_version, wire).same(),
        },
{
}

proof fn selections_typed<'a, T: ServerHandle, P: Predicate>(
    p: ReadPreference, o: ReadPreferenceOptions, c: SelectionCriteria<P>, s: SelectedServer<'a, T>, e: SelectionError, options: Option<ReadPreferenceOptions>,
    tag_sets: Option<Vec<Vec<(String, String)>>>, duration: Option<Duration>, test: P, server: &'a T, address: Ghost<Addr>, refusal: CompatibilityError,
)
    ensures
        match p {
            ReadPreference::Primary => true, ReadPreference::Secondary { options: x } => Is(x, options).same(), ReadPreference::PrimaryPreferred { options: x } => Is(x, options).same(),
            ReadPreference::SecondaryPreferred { options: x } => Is(x, options).same(), ReadPreference::Nearest { options: x } => Is(x, options).same(),
        },
        Is(o.tag_sets, tag_sets).same(), Is(o.max_staleness, duration).same(),
        match c { SelectionCriteria::ReadPreference(x) => Is(x, p).same(), SelectionCriteria::Predicate(f) => Is(f, test).same() },
        Is(s.server, server).same(), Is(s.address, address).same(),
        match e { SelectionError::Incompatible(x) => Is(x, refusal).same(), SelectionError::MaxStalenessTooSmall => true },
{
}

proof fn worker_typed<H: Host, T: ServerHandle, P: Predicate>(
    w: Worker<H>, m: UpdateMessage, i: Input<T, P>, j: Journal, host: H, t: TopologyDescription, history: Tracked<GHist<Done>>, time: ClusterTime, address: ServerAddress, reply: HelloReply,
    duration: Duration, hosts: Vec<ServerAddress>, error: Error, criteria: Option<SelectionCriteria<P>>, servers: AddressMap<T>, avoid: Option<Vec<ServerAddress>>, log: Tracked<GLog<S>>,
    crossed: Tracked<GHist<Msg>>, record: Tracked<IoRec<Msg>>, position: usize,
)
    ensures
        Is(w.host, host).same(), Is(w.topology_description, t).same(), Is(w.journal, j).same(), Is(w.history, history).same(),
        match m {
            UpdateMessage::AdvanceClusterTime(x) => Is(x, time).same(),
            UpdateMessage::ServerUpdate { address: a, reply: r, average_rtt } => Is(a, address).same() && Is(r, reply).same() && Is(average_rtt, duration).same(),
            UpdateMessage::SyncHosts(x) => Is(x, hosts).same(),
            UpdateMessage::ServerError { address: a, error: e } => Is(a, address).same() && Is(e, error).same(),
        },
        match i {
            Input::Message(x) => Is(x, m).same(),
            Input::Look => true,
            Input::Select { by, criteria: c, servers: s, deprioritized } => Is(by, position).same() && Is(c, criteria).same() && Is(s, servers).same() && Is(deprioritized, avoid).same(),
        },
        Is(j.log, log).same(), Is(j.received, crossed).same(), Is(j.sent, crossed).same(), Is(j.input, record).same(), Is(j.output, record).same(),
{
}

/// The history's.
proof fn records_typed(
    d: Done, f: Fixed, c: Choice, op: Op, said: Seq<Told>, t: Topology, names: Names, limits: Limits, n: nat, a: Addr, b: Blame, settings: Settings, h: Hello, i: int, x: Failure, s: Set<Addr>, time: Timestamp,
    criteria: Criteria,
)
    ensures
        Is(d.op, op).same(), Is(d.said, said).same(), Is(d.left, t).same(), Is(f.names, names).same(), Is(f.limits, limits).same(), Is(f.max_hosts, n).same(),
        match c { Choice::Server(y) => Is(y, a).same(), Choice::Incompatible(y) => Is(y, b).same(), Choice::NoServer | Choice::MaxStalenessTooSmall => true },
        match op {
            Op::Start { settings: y } => Is(y, settings).same(), Op::Balancer { at } => Is(at, a).same(),
            Op::Hello { at, hello, rtt, updated } => Is(at, a).same() && Is(hello, h).same() && Is(rtt, n).same() && Is(updated, i).same(),
            Op::Failed { at, failure } => Is(at, a).same() && Is(failure, x).same(), Op::Hosts { hosts } => Is(hosts, s).same(), Op::ClusterTime { time: y } => Is(y, time).same(),
            Op::Look => true,
            Op::Select { by, shown, criteria: y, avoid, servers, choice } => Is(by, n).same() && Is(shown, t).same() && Is(y, criteria).same() && Is(avoid, s).same() && Is(servers, s).same() && Is(choice, c).same(),
        },
{
}

// ---- what the code's values mean ----

/// The values, field by field: nothing that arrived is left out of its view.
pub proof fn values_fixed(d: Duration, i: ObjectId, a: ServerAddress, c: ClusterTime, e: Error, v: Vec<ServerAddress>, s: Seq<u8>, o: u8, k: int, x: Addr, q: Seq<usize>, t: String)
    ensures
        nanos(Some(d)) == Some(d.nanos as nat), nanos(None) is None, text(Some(t)) == Some(t@), text(None) is None,
        // an ObjectId is its twelve octets
        i.bytes@.len() == 12, number(seq![]) == 0, number(s.push(o)) == number(s) * 256 + o, i@ == number(i.bytes@), id(Some(i)) == Some(i@), id(None) is None,
        a@ == (match a { ServerAddress::Tcp { host, port } => Addr::Tcp { host: host@, port: match port { Some(p) => p as nat, None => 27017 } }, ServerAddress::Unix { path } => Addr::Unix { path: path@ } }),
        c@.time == c.time, c@.increment == c.increment, c@.signature == c.signature@, cluster_time(Some(c)) == Some(c@), cluster_time(None) is None,
        e@ == (sp::Failure {
            cause: match e.kind {
                ErrorKind::StalePrimary => sp::Cause::StalePrimary, ErrorKind::NewerPrimary => sp::Cause::NewerPrimary, ErrorKind::SetNameMismatch => sp::Cause::WrongSetName,
                ErrorKind::InvalidAddress => sp::Cause::BadName, ErrorKind::Internal => sp::Cause::NoBalancer, ErrorKind::Reported(n) => sp::Cause::Reported { error: n as nat },
            },
            topology_version: topology_version(e.topology_version),
        }),
        addrs(v@).contains(x) <==> exists|j: int| 0 <= j < v@.len() && (#[trigger] v@[j])@ == x,
        positions(q).len() == q.len(), 0 <= k < q.len() ==> positions(q)[k] == q[k],
{
    assert(s.push(o).drop_last() =~= s);
    addrs_has(v@, x);
}

/// What the host said between two moments, and that it is the same host.
pub proof fn host_fixed<H: Host>(a: H, b: H, more: Seq<sp::Told>, n: nat)
    ensures
        asked_more(&a, &b) == (b.names() == a.names() && a.told().is_prefix_of(b.told())),
        asked_more(&a, &b) ==> b.told() == a.told() + said(&a, &b),
        only_names(&a, &b, n) == (b.names() == a.names() && b.told() == a.told() && b.questions() <= a.questions() + n),
        b.told() == a.told() + more ==> said(&a, &b) == more,
{
    if asked_more(&a, &b) { assert(b.told() =~= a.told() + said(&a, &b)); }
    if b.told() == a.told() + more { assert(said(&a, &b) =~= more); }
}

/// A reply, whole.
pub proof fn reply_fixed(r: HelloReply, v: Vec<String>, p: Vec<(String, String)>, i: int, t: super::types::TopologyVersion, k: i32)
    ensures ({
        let c = r.command_response;
        let h = r@;
        &&& h.is_writable_primary == c.is_writable_primary && h.is_master == c.is_master && h.hidden == c.hidden && h.secondary == c.secondary
        &&& h.arbiter_only == c.arbiter_only && h.is_replica_set == c.is_replica_set
        &&& h.msg == text(c.msg) && h.set_name == text(c.set_name) && h.me == text(c.me)
        &&& h.hosts == list(c.hosts) && h.passives == list(c.passives) && h.arbiters == list(c.arbiters)
        &&& h.set_version == whole_number(c.set_version) && h.election_id == id(c.election_id)
        &&& h.min_wire_version == whole_number(c.min_wire_version) && h.max_wire_version == whole_number(c.max_wire_version)
        &&& h.last_write == (match c.last_write { Some(x) => Some(x as int), None => None::<int> })
        &&& h.tags == (match c.tags { Some(x) => Some(pairs(x@)), None => None })
        &&& h.topology_version == topology_version(c.topology_version)
        &&& h.session_timeout_minutes == (match c.logical_session_timeout_minutes { Some(x) => Some(x as nat), None => None::<nat> })
        &&& h.cluster_time == cluster_time(r.cluster_time)
    }),
        list(None) is None, list(Some(v)) == Some(texts(v@)), texts(v@).len() == v@.len(), 0 <= i < v@.len() ==> texts(v@)[i] == v@[i]@,
        pairs(p@).len() == p@.len(), 0 <= i < p@.len() ==> pairs(p@)[i] == (p@[i].0@, p@[i].1@),
        whole_number(None) is None, whole_number(Some(k)) == Some(k as int),
        topology_version(None) is None, topology_version(Some(t)) == Some(Version { process: t.process_id@, counter: t.counter as int }),
{
}

/// A server's description, and what makes it well formed. The time of a check that failed is not in the view (spec.md, "Assumptions and
/// omissions").
pub proof fn server_fixed(s: ServerDescription, n: Names, k: ServerType, e: CompatibilityError)
    ensures
        s@ == (Server {
            server_type: s.server_type@,
            answer: match s.reply { Ok(None) => Answer::Nothing, Ok(Some(r)) => Answer::Hello(r@), Err(e) => Answer::Failed(e@) },
            rtt: nanos(s.average_round_trip_time),
            updated: match s.reply { Ok(_) => match s.last_update_time { Some(t) => Some(t as int), None => None }, Err(_) => None },
        }),
        s.ok(n) == ((s@.server_type is Unknown || s@.server_type is LoadBalancer || s@.answer is Hello) && sp::lowered(n, s.address@) == s.address@),
        k@ == (match k {
            ServerType::Standalone => Kind::Standalone, ServerType::Mongos => Kind::Mongos, ServerType::RsPrimary => Kind::RsPrimary, ServerType::RsSecondary => Kind::RsSecondary,
            ServerType::RsArbiter => Kind::RsArbiter, ServerType::RsOther => Kind::RsOther, ServerType::RsGhost => Kind::RsGhost, ServerType::LoadBalancer => Kind::LoadBalancer,
            ServerType::Unknown => Kind::Unknown,
        }),
        e@ == (match e {
            CompatibilityError::ServerTooNew { address, min_wire_version } => sp::Blame { at: address@, reason: sp::Reason::TooNew { min: min_wire_version as int } },
            CompatibilityError::ServerTooOld { address, max_wire_version } => sp::Blame { at: address@, reason: sp::Reason::TooOld { max: max_wire_version as int } },
        }),
        blame(Some(e)) == Some(e@), blame(None) is None,
{
}

/// The description of the topology, and the settings it starts from.
pub proof fn topology_fixed(d: TopologyDescription, old: TopologyDescription, o: ClientOptions, n: Names, a: Addr, i: int, r: Result<(), Error>, c: Cause)
    ensures
        d@.single_seed == d.single_seed, d@.set_name == text(d.set_name), d@.newest == (Tuple { election: id(d.max_election_id), version: whole_number(d.max_set_version) }),
        d@.incompatible == blame(d.compatibility_error), d@.session_timeout == nanos(d.logical_session_timeout), d@.cluster_time == cluster_time(d.cluster_time),
        d@.servers.contains_key(a) == d.servers@.contains_key(a), d.servers@.contains_key(a) ==> d@.servers[a] == d.servers@[a]@,
        views(d.servers@) == d@.servers,
        d.ok(n) == (d.servers.inv() && forall|b: Addr| #[trigger] d.servers@.contains_key(b) ==> d.servers@[b].address@ == b && d.servers@[b].ok(n)),
        d.filed() == (d.servers.inv() && forall|b: Addr| #[trigger] d.servers@.contains_key(b) ==> d.servers@[b].address@ == b),
        d@.topology_type == (match d.topology_type {
            TopologyType::Single => sp::TopologyType::Single, TopologyType::ReplicaSetNoPrimary => sp::TopologyType::ReplicaSetNoPrimary,
            TopologyType::ReplicaSetWithPrimary => sp::TopologyType::ReplicaSetWithPrimary, TopologyType::Sharded => sp::TopologyType::Sharded,
            TopologyType::LoadBalanced => sp::TopologyType::LoadBalanced, TopologyType::Unknown => sp::TopologyType::Unknown,
        }),
        d@.transactions == (match d.transaction_support_status {
            TransactionSupportStatus::Undetermined => sp::Transactions::Undetermined, TransactionSupportStatus::Unsupported => sp::Transactions::Unsupported,
            TransactionSupportStatus::Supported => sp::Transactions::Supported,
        }),
        o@.hosts.len() == o.hosts@.len(), 0 <= i < o.hosts@.len() ==> o@.hosts[i] == o.hosts@[i]@,
        o@.direct_connection == (o.direct_connection == Some(true)), o@.load_balanced == (o.load_balanced == Some(true)), o@.set_name == text(o.repl_set_name),
        d.limits() == (Limits {
            local_threshold: match d.local_threshold { Some(x) => x.nanos as nat, None => 15_000_000 }, heartbeat: match d.heartbeat_freq { Some(x) => x.nanos as nat, None => 10_000_000_000 },
        }),
        heartbeat(d.heartbeat_freq) == d.limits().heartbeat,
        d.same_settings(&old) == (d.local_threshold == old.local_threshold && d.heartbeat_freq == old.heartbeat_freq && d.srv_max_hosts == old.srv_max_hosts),
        d.keeps(&old) == (d.same_settings(&old) && d.compatibility_error == old.compatibility_error),
        stopped(r) == (match r { Ok(_) => None, Err(e) => Some(e@) }), because(None) is None, because(Some(c)) == Some(Failure { cause: c, topology_version: None }),
{
}

/// The entries of a map are its content, whichever order they are in.
pub proof fn map_fixed<V>(m: AddressMap<V>, a: Addr, i: int)
    ensures
        m.inv() == forall|i: int, j: int| 0 <= i < m.entries@.len() && 0 <= j < m.entries@.len() && (#[trigger] m.entries@[i]).0@ == (#[trigger] m.entries@[j]).0@ ==> i == j,
        m.inv() ==> (m@.contains_key(a) <==> exists|j: int| 0 <= j < m.entries@.len() && (#[trigger] m.entries@[j]).0@ == a),
        m.inv() && 0 <= i < m.entries@.len() ==> m@[m.entries@[i].0@] == m.entries@[i].1,
{
    if m.inv() { m.lemma_entries(); }
}

/// What the caller asks of a server.
pub proof fn criteria_fixed<P: Predicate>(p: ReadPreference, f: P, c: SelectionCriteria<P>, a: Addr, s: Server, t: Vec<TagSet>, i: int, v: Vec<ServerAddress>)
    ensures
        p@ == ({
            let (mode, options) = match p {
                ReadPreference::Primary => (Mode::Primary, None), ReadPreference::Secondary { options } => (Mode::Secondary, options),
                ReadPreference::PrimaryPreferred { options } => (Mode::PrimaryPreferred, options), ReadPreference::SecondaryPreferred { options } => (Mode::SecondaryPreferred, options),
                ReadPreference::Nearest { options } => (Mode::Nearest, options),
            };
            match options {
                None => sel::Preference { mode, tag_sets: None, max_staleness: None },
                Some(o) => sel::Preference { mode, tag_sets: match o.tag_sets { Some(v) => Some(sets(v@)), None => None }, max_staleness: match o.max_staleness { Some(d) => Some(d.nanos as nat), None => None } },
            }
        }),
        sets(t@).len() == t@.len(), 0 <= i < t@.len() ==> sets(t@)[i] == pairs(t@[i]@),
        c@ == (match c { SelectionCriteria::ReadPreference(p) => Criteria::Prefers(p@), SelectionCriteria::Predicate(f) => SelectionCriteria::Predicate(f)@ }),
        SelectionCriteria::Predicate(f)@ matches Criteria::Such(g) && g(a, s) == f.says(a, s),
        asked(None::<SelectionCriteria<P>>) == Criteria::Prefers(sel::Preference { mode: Mode::Primary, tag_sets: None, max_staleness: None }), asked(Some(c)) == c@,
        avoided(None) == Set::<Addr>::empty(), avoided(Some(&v)) == addrs(v@), shunned(None) == Set::<Addr>::empty(), shunned(Some(v)) == addrs(v@),
{
}

/// A list of servers, by their descriptions in the topology, and that none is in it twice.
pub proof fn lists_fixed(v: Seq<&ServerDescription>, m: Map<Addr, ServerDescription>, s: Set<Addr>)
    ensures
        lists(v, m, s) == ((forall|i: int| 0 <= i < v.len() ==> s.contains((#[trigger] v[i]).address@) && m.contains_key(v[i].address@) && *v[i] == m[v[i].address@])
            && forall|a: Addr| #[trigger] s.contains(a) ==> exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).address@ == a),
        once(v) == forall|i: int, j: int| 0 <= i < j < v.len() ==> (#[trigger] v[i]).address@ != (#[trigger] v[j]).address@,
{
}

/// Two maxStaleness that the driver refuses: below 90 seconds, and below a check's interval and ten seconds.
pub proof fn staleness_fixed(c: Criteria, l: Limits, n: int)
    ensures
        staleness_ok(c, l) == (match c {
            Criteria::Such(_) => true,
            Criteria::Prefers(p) => match p.max_staleness { None => true, Some(m) => m >= 90_000_000_000 && m >= no_longer((l.heartbeat + 10_000_000_000) as int) },
        }),
        no_longer(n) == (if n <= u128::MAX { n } else { u128::MAX as int }),
{
}

// ---- what the worker records ----

/// What each operation is allowed to do.
pub proof fn operations_fixed(f: Fixed, t: Topology, op: Op, said: Seq<sp::Told>, u: Topology)
    ensures
        does(f, t, op, said, u) == (match op {
            Op::Start { settings } => u == sp::initial(f.names, settings),
            Op::Balancer { at } => sp::updates(f.names, t, at, sp::balancer(), u),
            Op::Hello { at, hello, rtt, updated } => said.contains(sp::Told::Time(updated)) && sp::updates(f.names, t, at, sp::replied(f.names, hello, rtt, updated), u),
            Op::Failed { at, failure } => sp::updates(f.names, t, at, sp::failed_server(failure), u),
            Op::Hosts { hosts } => sp::synced(t, hosts, f.max_hosts, u) && sp::by_lot(t, hosts, f.max_hosts, said, u),
            Op::ClusterTime { time } => u == sp::with_cluster_time(t, Some(time)),
            Op::Look => u == t,
            Op::Select { by, shown, criteria, avoid, servers, choice } => u == t && chooses(f, shown, criteria, avoid, servers, choice),
        }),
{
}

pub proof fn selection_fixed(f: Fixed, t: Topology, c: Criteria, avoid: Set<Addr>, servers: Set<Addr>, x: Choice)
    ensures
        chooses(f, t, c, avoid, servers, x) == (match x {
            Choice::Incompatible(b) => t.incompatible == Some(b),
            Choice::MaxStalenessTooSmall => t.incompatible is None && is_set(t) && !staleness_ok(c, f.limits),
            Choice::Server(a) => t.incompatible is None && (!is_set(t) || staleness_ok(c, f.limits)) && servers.contains(a) && sel::choices(t, avoid, c, f.limits).contains(a),
            Choice::NoServer => t.incompatible is None && (!is_set(t) || staleness_ok(c, f.limits)) && sel::choices(t, avoid, c, f.limits).disjoint(servers),
        }),
{
}

/// The record of the operations: it begins with the start, and each follows from what the one before left. What the host said is in it, in order.
pub proof fn history_fixed(f: Fixed, h: Seq<Done>, k: int, d: Done)
    ensures
        all_done(f, h) == (h.len() > 0 && h[0].op is Start && (forall|k: int| 0 <= k < h.len() ==> does(f, #[trigger] before(h, k), h[k].op, h[k].said, h[k].left))
            && forall|k: int| 0 <= k < h.len() ==> went_by(#[trigger] h.take(k), h[k].op)),
        before(h, k) == (if k > 0 { h[k - 1].left } else {
            Topology {
                topology_type: sp::TopologyType::Unknown, single_seed: false, set_name: None, newest: Tuple { election: None, version: None }, servers: Map::empty(),
                incompatible: None, session_timeout: None, transactions: sp::Transactions::Undetermined, cluster_time: None,
            }
        }),
        all_said(seq![]) == Seq::<sp::Told>::empty(), all_said(h.push(d)) == all_said(h) + d.said,
        names_given(d.op) == (match d.op {
            Op::Start { settings } => settings.hosts.len(), Op::Hello { at, hello, rtt, updated } => sp::names_in(hello), Op::Hosts { hosts } => hosts.len(),
            Op::Balancer { .. } | Op::Failed { .. } | Op::ClusterTime { .. } | Op::Look | Op::Select { .. } => 0,
        }),
        all_questions(seq![]) == 0, all_questions(h.push(d)) == all_questions(h) + sp::most_questions(before(h, h.len() as int), names_given(d.op)),
{
    assert(h.push(d).drop_last() =~= h);
    assert(before(h.push(d), h.len() as int) == before(h, h.len() as int));
}

/// The copies of the description: each is what the description was when it was taken, in order, and a selection names one of them. What the
/// log has of them is whether it was a replica set, and its primaries.
pub proof fn copies_fixed(h: Seq<Done>, d: Done, op: Op, looks: Seq<Look>, s: Seq<Topology>, i: int)
    ensures
        looked(seq![]) == Seq::<Topology>::empty(), looked(h.push(d)) == (if d.op is Look { looked(h).push(d.left) } else { looked(h) }),
        went_by(h, op) == (match op { Op::Select { by, shown, criteria, avoid, servers, choice } => by < looked(h).len() && looked(h)[by as int] == shown, _ => true }),
        saw_all(looks, s) ==> looks.len() == s.len(),
        saw_all(looks, s) && 0 <= i < s.len() ==> looks[i].is_set == is_set(s[i]) && looks[i].primaries == primaries(s[i]),
{
    assert(h.push(d).drop_last() =~= h);
}

/// The action of the model that each operation is.
pub proof fn events_fixed(f: Fixed, t: Topology, op: Op, u: Topology, n: Names, a: Addr, h: Hello, rtt: nat, at: int)
    ensures
        event(f, t, op, u) == (match op {
            Op::Hello { at, hello, rtt, updated } => Some(heard(f.names, t, at, hello, rtt, updated, u)),
            Op::Start { .. } | Op::Balancer { .. } | Op::Failed { .. } | Op::Hosts { .. } | Op::ClusterTime { .. } => Some(forgot(u)),
            Op::Look => Some(Event::Look),
            Op::Select { by, shown, criteria, avoid, servers, choice } => match choice {
                Choice::Server(a) => if criteria == Criteria::Prefers(sel::Preference { mode: Mode::Primary, tag_sets: None, max_staleness: None }) { Some(Event::Write { to: a, by }) } else { Some(Event::Read { to: a }) },
                Choice::NoServer | Choice::Incompatible(_) | Choice::MaxStalenessTooSmall => None,
            },
        }),
        heard(n, t, a, h, rtt, at, u) == (Event::Hear { at: a, hello: h, trusts: trusts(t, a, sp::replied(n, h, rtt, at), h), keeps: primaries(u).dom(), is_set: is_set(u) }),
        forgot(u) == (Event::Forget { keeps: primaries(u).dom(), is_set: is_set(u) }),
        is_set(t) == (t.topology_type is ReplicaSetNoPrimary || t.topology_type is ReplicaSetWithPrimary),
        primaries(t).contains_key(a) == (is_set(t) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary),
        primaries(t).contains_key(a) && t.servers[a].answer == Answer::Hello(h) && claim_of(h) is Some ==> Some(primaries(t)[a]) == claim_of(h),
{
}

/// What a message is as an operation, and the reply it brings.
pub proof fn messages_fixed(n: Names, m: UpdateMessage, op: Op, ms: Seq<UpdateMessage>, a: Addr, h: Hello, d: Duration, u: int)
    ensures
        m.is(n, op) == (match m {
            UpdateMessage::AdvanceClusterTime(to) => op == (Op::ClusterTime { time: to@ }),
            UpdateMessage::ServerUpdate { address, reply, average_rtt } => op is Hello && op == (Op::Hello { at: sp::lowered(n, address@), hello: reply@, rtt: average_rtt.nanos as nat, updated: op->Hello_updated }),
            UpdateMessage::SyncHosts(hosts) => op == (Op::Hosts { hosts: addrs(hosts@) }),
            UpdateMessage::ServerError { address, error } => op == (Op::Failed { at: sp::lowered(n, address@), failure: error@ }),
        }),
        m.ok(n) == (match m { UpdateMessage::SyncHosts(hosts) => forall|i: int| 0 <= i < hosts@.len() ==> sp::lowered(n, (#[trigger] hosts@[i])@) == hosts@[i]@, _ => true }),
        m.brings(n) == (match m { UpdateMessage::ServerUpdate { address, reply, average_rtt } => seq![Msg::Hello { at: sp::lowered(n, address@), hello: reply@ }], _ => seq![] }),
        hello_op(n, a, h, d, u) == (Op::Hello { at: sp::lowered(n, a), hello: h, rtt: d.nanos as nat, updated: u }),
        replies(n, seq![]) == Seq::<Msg>::empty(), replies(n, ms.push(m)) == replies(n, ms) + m.brings(n),
{
    assert(ms.push(m).drop_last() =~= ms);
}

/// What an input of the run is as an operation: what was asked for is what is recorded.
pub proof fn inputs_fixed<T: ServerHandle, P: Predicate>(n: Names, i: Input<T, P>, op: Op, all: Seq<Input<T, P>>, k: int)
    ensures
        i.is(n, op) == (match i {
            Input::Message(m) => m.is(n, op),
            Input::Look => op is Look,
            Input::Select { by, criteria, servers, deprioritized } => op is Select && op->by == by && op->criteria == asked(criteria) && op->avoid == shunned(deprioritized) && op->servers == servers@.dom(),
        }),
        i.ok(n) == (match i { Input::Message(m) => m.ok(n), Input::Look => true, Input::Select { by, criteria, servers, deprioritized } => servers.inv() }),
        // the copies that there are at an input: one for each `Look` before it
        copies(Seq::<Input<T, P>>::empty()) == 0, copies(all.push(i)) == (if i is Look { copies(all) + 1 } else { copies(all) }),
        has_copy(all, k) == (all[k] is Select ==> all[k]->by < copies(all.take(k))),
{
    assert(all.push(i).drop_last() =~= all);
}

/// How the worker starts, and what it is configured with.
pub proof fn start_fixed<H: Host>(host: H, n: Names, o: ClientOptions, h: Seq<Done>)
    ensures
        opened(n, &o, h) == (h[0].op == (Op::Start { settings: o@ }) && if o.load_balanced == Some(true) && o.hosts@.len() > 0 {
            h.len() == 2 && h[1].op == (Op::Balancer { at: sp::lowered(n, o.hosts@[0]@) })
        } else { h.len() == 1 }),
        fixed_of(&host, &o) == (Fixed {
            names: host.names(), max_hosts: match o.srv_max_hosts { Some(m) => m as nat, None => 0 },
            limits: Limits { local_threshold: match o.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 }, heartbeat: match o.heartbeat_freq { Some(d) => d.nanos as nat, None => 10_000_000_000 } },
        }),
{
}

/// The worker's invariant and what one operation owes.
pub proof fn worker_fixed<H: Host>(w: Worker<H>, old: Worker<H>, op: Op)
    ensures
        w.fixed() == (Fixed { names: w.host.names(), limits: w.topology_description.limits(), max_hosts: match w.topology_description.srv_max_hosts { Some(m) => m as nat, None => 0 } }),
        w.state() == (Client {
            is_set: is_set(w.topology_description@), newest: w.topology_description@.newest, primaries: primaries(w.topology_description@), trusted: w.journal.state().trusted,
            looks: w.journal.state().looks, writes: w.journal.state().writes,
        }),
        w.inv() == (w.topology_description.ok(w.host.names()) && sound(w.topology_description@) && w.journal.inv() && w.state() == w.journal.state()
            && all_done(w.fixed(), w.history@@) && w.history@@.last().left == w.topology_description@ && saw_all(w.journal.state().looks, looked(w.history@@))),
        w.inv() ==> shows(w.topology_description@, w.journal.state()),
        shows(w.topology_description@, w.journal.state()) == (w.journal.state().is_set == is_set(w.topology_description@) && w.journal.state().newest == w.topology_description@.newest
            && w.journal.state().primaries == primaries(w.topology_description@)),
        w.did(&old, op) == (w.inv() && asked_more(&old.host, &w.host) && w.fixed() == old.fixed() && w.journal.consts() == old.journal.consts()
            && w.history@@ == old.history@@.push(Done { op, said: said(&old.host, &w.host), left: w.topology_description@ })
            && does(old.fixed(), old.topology_description@, op, said(&old.host, &w.host), w.topology_description@) && went_by(old.history@@, op)
            && w.host.questions() <= old.host.questions() + sp::most_questions(old.topology_description@, names_given(op))
            && match event(old.fixed(), old.topology_description@, op, w.topology_description@) { Some(e) => w.journal.did(old.journal, e), None => w.journal == old.journal }),
{
}

/// The journal: the record of what crossed is what the log says, and each action adds what it took in and sent.
pub proof fn journal_fixed(j: Journal, old: Journal, e: Event, l: Log, x: Entry<S>)
    ensures
        j.inv() ==> j.received@@ == rx(j.log@@) && j.sent@@ == tx(j.log@@) && j.input@@ == j.received@@ && j.output@@ == j.sent@@ && holds(j.state())
            && replay::<S>(j.log@@) == Node::Client(j.state()) && j.log@.start() == Node::Client(client_start()) && j.consts() == j.log@.consts() && j.log@.perm() is None,
        j.did(old, e) == (j.inv() && j.consts() == old.consts() && j.state() == client_after(old.state(), e) && newest_grows(old.state(), j.state())
            && j.received@@ == old.received@@ + gained(e) && j.sent@@ == old.sent@@ + client_sends(e) && log_grows::<S>(old.log@@, j.log@@)),
        rx(l.push(x)) == (match x { Entry::Recv(_, m) => rx(l).push(m), _ => rx(l) }), tx(l.push(x)) == (match x { Entry::Send(_, m) => tx(l).push(m), _ => tx(l) }),
        rx(seq![]) == Seq::<Msg>::empty(), tx(seq![]) == Seq::<Msg>::empty(),
        gained(e) == (match e { Event::Hear { at, hello, trusts, keeps, is_set } => seq![Msg::Hello { at, hello }], _ => seq![] }),
{
    assert(l.push(x).drop_last() =~= l);
}

/// What the caller of a selection got is what is recorded.
pub proof fn results_fixed<'a, T: ServerHandle>(r: Result<Option<SelectedServer<'a, T>>, SelectionError>)
    ensures
        choice_of(r) == (match r {
            Ok(Some(s)) => Choice::Server(s.address@),
            Ok(None) => Choice::NoServer,
            Err(SelectionError::Incompatible(e)) => Choice::Incompatible(e@),
            Err(SelectionError::MaxStalenessTooSmall) => Choice::MaxStalenessTooSmall,
        }),
{
}

// ---- the claim ----

/// The network: a message that is handed in was recorded as sent, a reply goes to the client, and an operation to the member at its address.
pub proof fn network_fixed(g: Replicas, l: Log, m: Msg, k: int, i: int, a: Addr, h: Hello)
    ensures
        Wire.reads(g, i, Entry::<S>::Recv(0, m), m), !Wire.reads(g, i, Entry::<S>::Send(0, m), m),
        0 <= k < l.len() && l[k] == Entry::<S>::Send(0, m) ==> Wire.recorded(g, i, l, m),
        Wire.recorded(g, i, l, m) ==> exists|t: int| 0 <= t < l.len() && #[trigger] l[t] is Send && l[t]->Send_1 == m,
        Wire.dst(g, Msg::Hello { at: a, hello: h }) == 0,
        set_ok(g) && 0 < i < g.addrs.len() && g.addrs[i] == a ==> g.addrs[Wire.dst(g, Msg::Write { to: a })] == a && g.addrs[Wire.dst(g, Msg::Read { to: a })] == a,
        Wire.is_rcv(Entry::<S>::Recv(0, m)), !Wire.is_rcv(Entry::<S>::Send(0, m)), !Wire.at_close(), Wire.rcv_pos(g, l, k) == gx::trig_pos::<S>(l, k),
{
    if 0 <= k < l.len() && l[k] == Entry::<S>::Send(0, m) { assert(carries(l[k], m)); }
    if Wire.recorded(g, i, l, m) { let t = choose|t: int| 0 <= t < l.len() && carries(#[trigger] l[t], m); assert(l[t] is Send && l[t]->Send_1 == m); }
}

/// The runs that the claim is about.
pub proof fn runs_fixed<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int, i: int, ts: Seq<int>, te: Seq<int>, worlds: Seq<World>, last: Client)
    ensures
        client_ok(g, st) == (st.len() > 0 && st[0].inv() && st[0].journal.received@@.len() == 0 && st[0].journal.consts() == (Consts { set: g, me: 0 })
            && forall|k: int| 0 <= k < st.len() - 1 ==> #[trigger] called(st, k)),
        client_run(st, ts, te).logs.len() == st.len(), 0 <= c < st.len() ==> client_run(st, ts, te).logs[c] == st[c].journal.log@@,
        0 <= c < st.len() ==> client_run(st, ts, te).sent[c] == st[c].journal.sent@@ && client_run(st, ts, te).recvd[c] == st[c].journal.received@@,
        client_run(st, ts, te).ts == ts && client_run(st, ts, te).te == te,
        members_ok(g, runs) && 0 < i < runs.len() ==> gx::node_ok::<S, Wire>(Wire, g, i, runs[i])
            && node_cert_from::<S>(Node::Member(member_start()), gx::final_log(runs[i]), Consts { set: g, me: i }),
        members_ok(g, runs) ==> runs.len() == g.addrs.len(),
        called(st, c) == (exists|op: Op| #[trigger] st[c + 1].did(&st[c], op)),
        grew(st, c) == newest_grows(st[c].journal.state(), st[c + 1].journal.state()),
        stepped(g, worlds, c) == (exists|j: int, e: Event| #[trigger] world_step(g, worlds[c], worlds[c + 1], j, e)),
        is_world(g, worlds, last) == (worlds.len() > 0 && worlds[0].nodes == Seq::new(g.addrs.len(), |j: int| start_of(j)) && worlds[0].net == Set::<Msg>::empty()
            && (forall|k: int| 0 <= k < worlds.len() - 1 ==> #[trigger] stepped(g, worlds, k)) && client_in(worlds.last()) == last),
{
}

/// The top theorem with its premises written out: it asks nothing else of a run.
#[verifier::spinoff_prover]
pub proof fn theorem_stated<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int, a: Addr) -> (worlds: Seq<World>)
    requires
        // the replica set: later elections have greater electionIds
        g.addrs.len() > 0, forall|s: nat, t: nat| s < t ==> #[trigger] (g.ids)(s) < #[trigger] (g.ids)(t),
        // the client: the worker started, and each call did one operation (`run_client` shows that the code does this)
        st.len() > 0, st[0].inv(), st[0].journal.received@@.len() == 0, st[0].journal.consts() == (Consts { set: g, me: 0 }),
        forall|k: int, m: int| #![trigger st[k], st[m]] 0 <= k && m == k + 1 && m < st.len() ==> (exists|op: Op| #[trigger] st[m].did(&st[k], op)),
        runs.len() == g.addrs.len(),
        runs[0].logs == Seq::new(st.len(), |k: int| st[k].journal.log@@), runs[0].sent == Seq::new(st.len(), |k: int| st[k].journal.sent@@),
        runs[0].recvd == Seq::new(st.len(), |k: int| st[k].journal.received@@), runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1,
        // the members: they keep the contract of the model's member
        forall|i: int| 0 < i < runs.len() ==> gx::node_ok::<S, Wire>(Wire, g, i, #[trigger] runs[i])
            && node_cert_from::<S>(Node::Member(member_start()), gx::final_log(runs[i]), Consts { set: g, me: i }),
        // the calls of one node do not overlap, and the network delivers only what some node sent to that address
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
        0 <= c < st.len(),
    ensures
        // a behavior of the model, from its start to where the worker is, every state of which is safe
        worlds.len() > 0, worlds[0] == S::dinit(g), client_in(worlds.last()) == st.last().journal.state(),
        forall|k: int| 0 <= k < worlds.len() - 1 ==> #[trigger] stepped(g, worlds, k),
        forall|k: int| 0 <= k < worlds.len() ==> writes_follow_elections(g, #[trigger] worlds[k]) && client_safe(client_in(worlds[k])),
        client_safe(st[c].journal.state()), shows(st[c].topology_description@, st[c].journal.state()),
        // clause 2, on the description itself
        ({
            let t = st[c].topology_description@;
            (t.topology_type is ReplicaSetWithPrimary || t.topology_type is ReplicaSetNoPrimary) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary ==> {
                let k = claim_of(sp::hello_of(t.servers[a])->0)->0;
                (k.modern ==> t.newest == k.tuple) && (!below(k.modern, k.tuple, t.newest) || !k.modern && (!whole(k.tuple) || after_half(st[c].journal.state().trusted)))
            }
        }),
{
    hide(Worker::inv); hide(Worker::did); hide(gx::node_ok); hide(node_cert_from); hide(gx::net_ok); hide(gx::timing_ok); hide(gx::final_log); hide(world_step); hide(writes_follow_elections);
    hide(client_safe); hide(shows); hide(all_done); hide(newest_grows); hide(below); hide(after_half); hide(claim_of); hide(sp::hello_of); hide(stepped);
    assert forall|k: int| 0 <= k < st.len() - 1 implies #[trigger] called(st, k) by { let m = k + 1; let op = choose|op: Op| #[trigger] st[m].did(&st[k], op); }
    assert(client_ok(g, st));
    assert(runs[0] == client_run(st, runs[0].ts, runs[0].te));
    assert(members_ok(g, runs));
    let worlds = theorem_exec_sdam(g, st, runs);
    assert(no_stale_server(st[c], a));
    assert(is_world(g, worlds, st.last().journal.state()));
    assert(client_safe(st[c].journal.state()));
    worlds
}

/// The client alone: what holds whatever the servers and the network do. The one premise is that the worker started and that each call did one
/// operation, which `run_client` shows.
#[verifier::spinoff_prover]
pub proof fn client_stated<H: Host>(g: Replicas, st: Seq<Worker<H>>, c: int, a: Addr)
    requires client_ok(g, st), 0 <= c < st.len(),
    ensures
        all_done(st[0].fixed(), st.last().history@@), st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,
        c < st.len() - 1 ==> newest_grows(st[c].journal.state(), st[c + 1].journal.state()),
        client_safe(st[c].journal.state()), shows(st[c].topology_description@, st[c].journal.state()), no_stale_server(st[c], a),
{
    hide(Worker::inv); hide(client_ok); hide(client_safe); hide(shows); hide(no_stale_server); hide(all_done); hide(newest_grows); hide(grew);
    theorem_client(g, st);
    if c < st.len() - 1 { assert(grew(st, c)); reveal(grew); }
}

/// What it says of the operations: all of them were done, in order, and nothing else. (Apart, to keep the proof small.)
#[verifier::spinoff_prover]
pub proof fn operations_stated<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int)
    requires
        set_ok(g), client_ok(g, st), members_ok(g, runs),
        runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1, runs[0] == client_run(st, runs[0].ts, runs[0].te),
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
        0 <= c < st.len() - 1,
    ensures
        all_done(st[0].fixed(), st.last().history@@), st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,
        newest_grows(st[c].journal.state(), st[c + 1].journal.state()),
{
    hide(Worker::inv); hide(client_ok); hide(members_ok); hide(client_run); hide(set_ok); hide(is_world); hide(gx::net_ok); hide(gx::timing_ok);
    hide(writes_follow_elections); hide(client_safe); hide(shows); hide(no_stale_server); hide(grew); hide(all_done);
    let _ = theorem_exec_sdam(g, st, runs);
    assert(grew(st, c));
    reveal(grew);
}

} // verus!
