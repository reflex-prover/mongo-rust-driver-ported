//! The contracts of the port's public functions, and of the traits that it asks its surroundings to meet, said a second time. The claim
//! runs the functions through `run_client`; this file holds for any caller, and fails if a contract is weakened or a precondition is
//! strengthened there.
use vstd::prelude::*;
use super::exec_bridge::*;
use super::hello::*;
use super::journal::*;
use super::server::*;
use super::server_selection::*;
use super::topology::*;
use super::types::*;
use super::worker::*;
use crate::protocol::ghost_log_core::log_grows;
use crate::protocol::ghost_log_io::{recvd_gains, sent_same};
use crate::protocol::Sdam::elections::{client_can, client_start, Event, Msg};
use crate::protocol::Sdam::hello::{type_of, Addr, Text};
use crate::protocol::Sdam::link::*;
use crate::protocol::Sdam::select as sel;
use crate::protocol::Sdam::system::{Consts, Replicas};
use crate::protocol::Sdam::table::{data_bearing, failed_server, hello_of, invalid_me, listed_servers, lowered, names_parse, new_server, replied, server_incompatible, session_timeout_of, version_of, Answer, Cause, Failure, Names, Server, Told};

/// The specification's names, table and selection together, as the port's files import them.
mod sp {
    pub use crate::protocol::Sdam::select::*;
    pub use crate::protocol::Sdam::table::*;
}

verus! {

// ---- what the port asks of its surroundings ----

pub trait SaidHost {
    spec fn names(&self) -> Names;
    fn to_lowercase(&self, s: &str) -> (r: String)
        ensures r@ == (self.names().lower)(s@), (self.names().lower)(r@) == r@;
    fn parse(&self, s: &str) -> (r: Option<ServerAddress>)
        ensures match r { Some(a) => (self.names().parse)(s@) == Some(a@) && lowered(self.names(), a@) == a@, None => (self.names().parse)(s@) is None };
    spec fn told(&self) -> Seq<Told>;
    fn now(&mut self) -> (r: i64)
        ensures self.names() == old(self).names(), self.told() == old(self).told().push(Told::Time(r as int));
    fn choose_n(&mut self, len: usize, n: usize, Ghost(from): Ghost<Seq<Addr>>) -> (r: Vec<usize>)
        requires from.len() == len,
        ensures
            self.names() == old(self).names(), self.told() == old(self).told().push(Told::Drawn { from, picked: r@.map_values(|i: usize| i as int) }),
            r@.len() == if n <= len { n } else { len },
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] < len,
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> #[trigger] r@[i] != #[trigger] r@[j];
}

/// Whatever keeps what is said here is a `Host`: the port asks for no more.
pub struct AsHost<T>(pub T);
impl<T: SaidHost> Host for AsHost<T> {
    open spec fn names(&self) -> Names { self.0.names() }
    fn to_lowercase(&self, s: &str) -> (r: String) { self.0.to_lowercase(s) }
    fn parse(&self, s: &str) -> (r: Option<ServerAddress>) { self.0.parse(s) }
    open spec fn told(&self) -> Seq<Told> { self.0.told() }
    fn now(&mut self) -> (r: i64) { self.0.now() }
    fn choose_n(&mut self, len: usize, n: usize, Ghost(from): Ghost<Seq<Addr>>) -> (r: Vec<usize>) { self.0.choose_n(len, n, Ghost(from)) }
}

/// Every `Host` keeps it: the port asks for no less.
pub struct FromHost<T>(pub T);
impl<T: Host> SaidHost for FromHost<T> {
    open spec fn names(&self) -> Names { self.0.names() }
    fn to_lowercase(&self, s: &str) -> (r: String) { self.0.to_lowercase(s) }
    fn parse(&self, s: &str) -> (r: Option<ServerAddress>) { self.0.parse(s) }
    open spec fn told(&self) -> Seq<Told> { self.0.told() }
    fn now(&mut self) -> (r: i64) { self.0.now() }
    fn choose_n(&mut self, len: usize, n: usize, Ghost(from): Ghost<Seq<Addr>>) -> (r: Vec<usize>) { self.0.choose_n(len, n, Ghost(from)) }
}

pub trait SaidPredicate {
    spec fn says(&self, a: Addr, s: Server) -> bool;
    fn call(&self, server: &ServerDescription) -> (r: bool)
        ensures r == self.says(server.address@, server@);
}
pub struct AsPredicate<T>(pub T);
impl<T: SaidPredicate> Predicate for AsPredicate<T> {
    open spec fn says(&self, a: Addr, s: Server) -> bool { self.0.says(a, s) }
    fn call(&self, server: &ServerDescription) -> (r: bool) { self.0.call(server) }
}
pub struct FromPredicate<T>(pub T);
impl<T: Predicate> SaidPredicate for FromPredicate<T> {
    open spec fn says(&self, a: Addr, s: Server) -> bool { self.0.says(a, s) }
    fn call(&self, server: &ServerDescription) -> (r: bool) { self.0.call(server) }
}

/// Of the count of operations nothing is asked.
pub trait SaidHandle: Sized {
    fn operation_count(&self) -> u32;
    fn increment_operation_count(&self);
}
pub struct AsHandle<T>(pub T);
impl<T: SaidHandle> ServerHandle for AsHandle<T> {
    fn operation_count(&self) -> u32 { self.0.operation_count() }
    fn increment_operation_count(&self) { self.0.increment_operation_count() }
}

/// A host that keeps the contract exists: names of any sort, all in lower case, none of which parses; and a clock that stands.
pub struct Plain { pub told: Ghost<Seq<Told>> }
impl SaidHost for Plain {
    open spec fn names(&self) -> Names { Names { lower: |s: Text| s, parse: |s: Text| None } }
    fn to_lowercase(&self, s: &str) -> (r: String) { s.to_string() }
    fn parse(&self, s: &str) -> (r: Option<ServerAddress>) { None }
    open spec fn told(&self) -> Seq<Told> { self.told@ }
    fn now(&mut self) -> (r: i64) {
        self.told = Ghost(self.told@.push(Told::Time(0)));
        0
    }
    fn choose_n(&mut self, len: usize, n: usize, Ghost(from): Ghost<Seq<Addr>>) -> (r: Vec<usize>) {
        let k = if n <= len { n } else { len };
        let mut r: Vec<usize> = Vec::new();
        while r.len() < k
            invariant k <= len, r@.len() <= k, forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == i,
            decreases k - r@.len(),
        { r.push(r.len()); }
        self.told = Ghost(self.told@.push(Told::Drawn { from, picked: r@.map_values(|i: usize| i as int) }));
        r
    }
}

// ---- types.rs ----

pub fn clone_text(s: &Option<String>) -> (r: Option<String>)
    ensures text(r) == text(*s),
{
    super::types::clone_text(s)
}

pub fn same_text(a: &Option<String>, b: &Option<String>) -> (r: bool)
    ensures r == (text(*a) == text(*b)),
{
    super::types::same_text(a, b)
}

pub fn duration_from_secs(secs: u64) -> (r: Duration)
    ensures r.nanos == secs * 1_000_000_000,
{
    Duration::from_secs(secs)
}

pub fn duration_from_millis(millis: u64) -> (r: Duration)
    ensures r.nanos == millis * 1_000_000,
{
    Duration::from_millis(millis)
}

pub fn duration_as_millis(x: &Duration) -> (r: u128)
    ensures r == x.nanos / 1_000_000,
{
    x.as_millis()
}

pub fn duration_plus(x: Duration, other: Duration) -> (r: Duration)
    ensures r.nanos == if x.nanos + other.nanos <= u128::MAX { x.nanos + other.nanos } else { u128::MAX as int },
{
    x.plus(other)
}

pub fn object_id_compare(x: &ObjectId, other: &ObjectId) -> (r: (bool, bool))
    ensures r.0 == (x@ < other@), r.1 == (x@ == other@),
{
    x.compare(other)
}

pub fn cluster_time_clone(x: &ClusterTime) -> (r: ClusterTime)
    ensures r@ == x@,
{
    x.clone()
}

pub fn server_address_clone(x: &ServerAddress) -> (r: ServerAddress)
    ensures r@ == x@,
{
    x.clone()
}

pub fn server_address_eq(x: &ServerAddress, other: &ServerAddress) -> (r: bool)
    ensures r == (x@ == other@),
{
    x.eq(other)
}

pub fn contains(addresses: &Vec<ServerAddress>, address: &ServerAddress) -> (r: bool)
    ensures r == addrs(addresses@).contains(address@),
{
    super::types::contains(addresses, address)
}

pub fn error_new(kind: ErrorKind) -> (r: Error)
    ensures r.kind == kind, r.topology_version is None,
{
    Error::new(kind)
}

pub fn address_map_new<V>() -> (r: AddressMap<V>)
    ensures r.inv(), r@ == Map::<Addr, V>::empty(),
{
    AddressMap::new()
}

pub fn address_map_get<'a, V>(x: &'a AddressMap<V>, address: &ServerAddress) -> (r: Option<&'a V>)
    requires x.inv(),
    ensures match r { Some(v) => x@.contains_key(address@) && x@[address@] == *v, None => !x@.contains_key(address@) },
{
    x.get(address)
}

pub fn address_map_insert<V>(x: &mut AddressMap<V>, address: ServerAddress, v: V)
    requires old(x).inv(),
    ensures x.inv(), x@ == old(x)@.insert(address@, v),
{
    x.insert(address, v)
}

pub fn address_map_remove<V>(x: &mut AddressMap<V>, address: &ServerAddress)
    requires old(x).inv(),
    ensures x.inv(), x@ == old(x)@.remove(address@),
{
    x.remove(address)
}

pub fn address_map_addresses<V>(x: &AddressMap<V>) -> (r: Vec<ServerAddress>)
    requires x.inv(),
    ensures addrs(r@) == x@.dom(), forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
        r@.len() == x.entries@.len(),
{
    x.addresses()
}

// ---- hello.rs ----

pub fn hello_command_response_server_type(x: &HelloCommandResponse, Ghost(c): Ghost<Option<ClusterTime>>) -> (r: ServerType)
    ensures r@ == type_of(HelloReply { command_response: *x, cluster_time: c }@),
{
    x.server_type(Ghost(c))
}

pub fn clone_pairs(v: &Vec<(String, String)>) -> (r: Vec<(String, String)>)
    ensures pairs(r@) == pairs(v@),
{
    super::hello::clone_pairs(v)
}

pub fn hello_reply_clone(x: &HelloReply) -> (r: HelloReply)
    ensures r@ == x@,
{
    x.clone()
}

// ---- server.rs ----

pub fn server_type_is_data_bearing(x: ServerType) -> (r: bool)
    ensures r == data_bearing(x@),
{
    x.is_data_bearing()
}

pub fn server_type_is_available(x: ServerType) -> (r: bool)
    ensures r == !(x@ is Unknown),
{
    x.is_available()
}

pub fn server_description_new<H: Host>(host: &H, address: &ServerAddress) -> (r: ServerDescription)
    ensures r@ == new_server(), r.address@ == lowered(host.names(), address@), r.ok(host.names()), r.reply == Ok::<Option<HelloReply>, Error>(None),
{
    ServerDescription::new(host, address)
}

pub fn server_description_new_from_hello_reply<H: Host>(host: &mut H, address: &ServerAddress, reply: HelloReply, average_rtt: Duration) -> (r: ServerDescription)
    ensures
        r@.updated is Some, r@ == replied(old(host).names(), reply@, average_rtt.nanos as nat, r@.updated->0),
        host.names() == old(host).names(), host.told() == old(host).told().push(Told::Time(r@.updated->0)),
        r.address@ == lowered(host.names(), address@), r.ok(host.names()),
{
    ServerDescription::new_from_hello_reply(host, address, reply, average_rtt)
}

pub fn server_description_new_from_error<H: Host>(host: &mut H, address: &ServerAddress, error: Error) -> (r: ServerDescription)
    ensures
        r@ == failed_server(error@), r.address@ == lowered(host.names(), address@), r.ok(host.names()),
        host.names() == old(host).names(), r.last_update_time matches Some(t) && host.told() == old(host).told().push(Told::Time(t as int)),
{
    ServerDescription::new_from_error(host, address, error)
}

pub fn server_description_is_available(x: &ServerDescription) -> (r: bool)
    ensures r == !(x@.server_type is Unknown),
{
    x.is_available()
}

pub fn server_description_compatibility_error_message(x: &ServerDescription) -> (r: Option<CompatibilityError>)
    ensures r is Some == server_incompatible(x@), r matches Some(e) ==> e@.at == x.address@ && sp::is_why(x@, e@.reason),
{
    x.compatibility_error_message()
}

pub fn compatibility_error_clone(x: &CompatibilityError) -> (r: CompatibilityError)
    ensures r@ == x@,
{
    x.clone()
}

pub fn server_description_set_name(x: &ServerDescription) -> (r: Result<Option<String>, Error>)
    ensures match r { Ok(name) => !(x@.answer is Failed) && text(name) == (match hello_of(x@) { Some(h) => h.set_name, None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.set_name()
}

pub fn server_description_known_hosts<H: Host>(x: &ServerDescription, host: &H) -> (r: Result<Vec<ServerAddress>, Error>)
    requires hello_of(x@) is Some,
    ensures match r {
        Ok(v) => names_parse(host.names(), hello_of(x@)->0) && addrs(v@) == listed_servers(host.names(), hello_of(x@)->0)
            && forall|i: int| 0 <= i < v@.len() ==> lowered(host.names(), (#[trigger] v@[i])@) == v@[i]@,
        Err(e) => !names_parse(host.names(), hello_of(x@)->0) && e@ == (Failure { cause: Cause::BadName, topology_version: None }),
    },
{
    x.known_hosts(host)
}

pub fn server_description_invalid_me<H: Host>(x: &ServerDescription, host: &H) -> (r: Result<bool, Error>)
    requires hello_of(x@) is Some,
    ensures match r { Ok(b) => invalid_me(host.names(), x.address@, hello_of(x@)->0) == Some(b), Err(e) => invalid_me(host.names(), x.address@, hello_of(x@)->0) is None && e@ == (Failure { cause: Cause::BadName, topology_version: None }) },
{
    x.invalid_me(host)
}

pub fn server_description_set_version(x: &ServerDescription) -> (r: Result<Option<i32>, Error>)
    ensures match r { Ok(v) => !(x@.answer is Failed) && whole_number(v) == (match hello_of(x@) { Some(h) => h.set_version, None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.set_version()
}

pub fn server_description_election_id(x: &ServerDescription) -> (r: Result<Option<ObjectId>, Error>)
    ensures match r { Ok(v) => !(x@.answer is Failed) && id(v) == (match hello_of(x@) { Some(h) => h.election_id, None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.election_id()
}

pub fn server_description_max_wire_version(x: &ServerDescription) -> (r: Result<Option<i32>, Error>)
    ensures match r { Ok(v) => !(x@.answer is Failed) && whole_number(v) == (match hello_of(x@) { Some(h) => h.max_wire_version, None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.max_wire_version()
}

pub fn server_description_last_write_date(x: &ServerDescription) -> (r: Result<Option<i64>, Error>)
    ensures match r { Ok(v) => !(x@.answer is Failed) && sp::last_write(x@) == (match v { Some(t) => Some(t as int), None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.last_write_date()
}

pub fn server_description_logical_session_timeout(x: &ServerDescription) -> (r: Result<Option<Duration>, Error>)
    ensures match r { Ok(t) => !(x@.answer is Failed) && nanos(t) == session_timeout_of(x@), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.logical_session_timeout()
}

pub fn server_description_cluster_time(x: &ServerDescription) -> (r: Result<Option<ClusterTime>, Error>)
    ensures match r { Ok(c) => !(x@.answer is Failed) && cluster_time(c) == (match hello_of(x@) { Some(h) => h.cluster_time, None => None }), Err(e) => x@.answer == Answer::Failed(e@) },
{
    x.cluster_time()
}

pub fn server_description_topology_version(x: &ServerDescription) -> (r: Option<TopologyVersion>)
    ensures topology_version(r) == version_of(x@),
{
    x.topology_version()
}

pub fn server_description_matches_tag_set(x: &ServerDescription, tag_set: &Vec<(String, String)>) -> (r: bool)
    ensures r == sp::tagged(x@, pairs(tag_set@)),
{
    x.matches_tag_set(tag_set)
}

pub fn server_description_clone(x: &ServerDescription) -> (r: ServerDescription)
    ensures r@ == x@, r.address@ == x.address@, r.server_type == x.server_type,
{
    x.clone()
}

// ---- topology.rs ----

pub fn topology_description_initialize<H: Host>(host: &H, options: &ClientOptions) -> (r: TopologyDescription)
    ensures r@ == sp::initial(host.names(), options@), r.ok(host.names()),
        r.local_threshold == options.local_threshold, r.heartbeat_freq == options.heartbeat_freq, r.srv_max_hosts == options.srv_max_hosts,
{
    TopologyDescription::initialize(host, options)
}

pub fn topology_description_is_replica_set(x: &TopologyDescription) -> (r: bool)
    ensures r == (x@.topology_type is ReplicaSetWithPrimary || x@.topology_type is ReplicaSetNoPrimary),
{
    x.is_replica_set()
}

pub fn topology_description_heartbeat_frequency(x: &TopologyDescription) -> (r: Duration)
    ensures r.nanos == heartbeat(x.heartbeat_freq),
{
    x.heartbeat_frequency()
}

pub fn topology_description_advance_cluster_time(x: &mut TopologyDescription, new: &ClusterTime)
    ensures x@ == sp::with_cluster_time(old(x)@, Some(new@)), x.servers == old(x).servers, x.keeps(old(x)),
{
    x.advance_cluster_time(new)
}

pub fn topology_description_sync_hosts<H: Host>(x: &mut TopologyDescription, host: &mut H, hosts: Vec<ServerAddress>)
    requires
        old(x).ok(old(host).names()),
        forall|i: int| 0 <= i < hosts@.len() ==> lowered(old(host).names(), (#[trigger] hosts@[i])@) == hosts@[i]@,
    ensures
        x.ok(host.names()), x.keeps(old(x)), asked_more(old(host), host),
        sp::synced(old(x)@, addrs(hosts@), match old(x).srv_max_hosts { Some(m) => m as nat, None => 0 }, x@),
        sp::by_lot(old(x)@, addrs(hosts@), match old(x).srv_max_hosts { Some(m) => m as nat, None => 0 }, said(old(host), host), x@),
{
    x.sync_hosts(host, hosts)
}

pub fn topology_description_primary(x: &TopologyDescription) -> (r: Option<&ServerDescription>)
    requires x.servers.inv(),
    ensures match r {
        Some(p) => p@.server_type is RsPrimary && exists|a: Addr| #[trigger] x.servers@.contains_key(a) && x.servers@[a] == *p,
        None => !sp::has_primary(x@),
    },
        r is Some == sp::has_primary(x@),
{
    x.primary()
}

pub fn topology_description_update<H: Host>(x: &mut TopologyDescription, host: &mut H, server_description: ServerDescription) -> (r: Result<(), Error>)
    requires old(x).ok(old(host).names()), server_description.ok(old(host).names()),
    ensures
        x.ok(host.names()), x.same_settings(old(x)), asked_more(old(host), host),
        sp::updates(host.names(), old(x)@, server_description.address@, server_description@, x@),
        sp::updated(host.names(), old(x)@, server_description.address@, server_description@).1 == match r { Ok(_) => None, Err(e) => Some(e@.cause) },
{
    x.update(host, server_description)
}

// ---- server_selection.rs ----

pub fn read_preference_max_staleness(x: &ReadPreference) -> (r: Option<Duration>)
    ensures nanos(r) == x@.max_staleness,
{
    x.max_staleness()
}

pub fn verify_max_staleness(max_staleness: Duration, heartbeat_frequency: Duration) -> (r: bool)
    ensures
        r == (max_staleness.nanos >= 90_000_000_000 && max_staleness.nanos >= no_longer(heartbeat_frequency.nanos + 10_000_000_000)),
{
    super::server_selection::verify_max_staleness(max_staleness, heartbeat_frequency)
}

pub fn topology_description_filter_servers_by_selection_criteria<'a, P: Predicate>(x: &'a TopologyDescription, selection_criteria: &SelectionCriteria<P>, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Vec<&'a ServerDescription>)
    requires x.filed(), sound(x@),
    ensures lists(r@, x.servers@, sp::suitable(x@, avoided(deprioritized), selection_criteria@, x.limits())),
{
    x.filter_servers_by_selection_criteria(selection_criteria, deprioritized)
}

pub fn topology_description_retain_servers_within_latency_window<'a>(x: &'a TopologyDescription, suitable_servers: Vec<&'a ServerDescription>, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
    requires lists(suitable_servers@, x.servers@, among),
    ensures lists(r@, x.servers@, sp::in_window(x@, among, x.limits())),
{
    x.retain_servers_within_latency_window(suitable_servers, Ghost(among))
}

pub fn attempt_to_select_server<'a, H: Host, S: ServerHandle, P: Predicate>(
    host: &mut H, criteria: &SelectionCriteria<P>, topology_description: &TopologyDescription, servers: &'a AddressMap<S>, deprioritized: Option<&Vec<ServerAddress>>,
) -> (r: Result<Option<SelectedServer<'a, S>>, SelectionError>)
    requires topology_description.filed(), sound(topology_description@), servers.inv(),
    ensures asked_more(old(host), host), ({
        let t = topology_description@;
        let limits = topology_description.limits();
        let choices = sp::choices(t, avoided(deprioritized), criteria@, limits);
        match r {
            Err(SelectionError::Incompatible(e)) => t.incompatible == Some(e@),
            Err(SelectionError::MaxStalenessTooSmall) => t.incompatible is None && is_set(t) && !staleness_ok(criteria@, limits),
            Ok(got) => t.incompatible is None && (is_set(t) ==> staleness_ok(criteria@, limits)) && match got {
                Some(s) => choices.contains(s.address@) && servers@.contains_key(s.address@) && servers@[s.address@] == *s.server,
                None => forall|a: Addr| #[trigger] choices.contains(a) ==> !servers@.contains_key(a),
            },
        }
    }),
{
    super::server_selection::attempt_to_select_server(host, criteria, topology_description, servers, deprioritized)
}

// ---- journal.rs ----

pub fn journal_new(Ghost(c): Ghost<Consts>) -> (j: Journal)
    ensures j.inv(), j.state() == client_start(), j.consts() == c, j.log@@.len() == 0, j.received@@ == Seq::<Msg>::empty(), j.sent@@ == Seq::<Msg>::empty(),
{
    Journal::new(Ghost(c))
}

// ---- worker.rs ----

pub fn worker_initialize<H: Host>(host: H, options: &ClientOptions, Ghost(c): Ghost<Consts>) -> (r: Worker<H>)
    ensures
        r.inv(), r.host.names() == host.names(), r.host.told() == host.told() + all_said(r.history@@), r.journal.consts() == c,
        opened(host.names(), options, r.history@@), r.fixed() == fixed_of(&host, options),
        r.journal.received@@ == Seq::<Msg>::empty(), r.journal.sent@@ == Seq::<Msg>::empty(),
{
    Worker::initialize(host, options, Ghost(c))
}

pub fn worker_update_server<H: Host>(x: &mut Worker<H>, address: &ServerAddress, reply: HelloReply, average_rtt: Duration)
    requires old(x).inv(),
    ensures exists|updated: int| x.did(old(x), #[trigger] hello_op(old(x).host.names(), address@, reply@, average_rtt, updated)),
{
    x.update_server(address, reply, average_rtt)
}

pub fn worker_mark_server_as_unknown<H: Host>(x: &mut Worker<H>, address: &ServerAddress, error: Error)
    requires old(x).inv(),
    ensures x.did(old(x), Op::Failed { at: lowered(old(x).host.names(), address@), failure: error@ }),
{
    x.mark_server_as_unknown(address, error)
}

pub fn worker_sync_hosts<H: Host>(x: &mut Worker<H>, hosts: Vec<ServerAddress>)
    requires old(x).inv(), UpdateMessage::SyncHosts(hosts).ok(old(x).host.names()),
    ensures x.did(old(x), Op::Hosts { hosts: addrs(hosts@) }),
{
    x.sync_hosts(hosts)
}

pub fn worker_advance_cluster_time<H: Host>(x: &mut Worker<H>, to: &ClusterTime)
    requires old(x).inv(),
    ensures x.did(old(x), Op::ClusterTime { time: to@ }),
{
    x.advance_cluster_time(to)
}

pub fn worker_handle<H: Host>(x: &mut Worker<H>, message: UpdateMessage)
    requires old(x).inv(), message.ok(old(x).host.names()),
    ensures exists|op: Op| #[trigger] message.is(old(x).host.names(), op) && x.did(old(x), op),
        recvd_gains(old(x).journal.received@@, x.journal.received@@, message.brings(old(x).host.names())), sent_same(old(x).journal.sent@@, x.journal.sent@@),
{
    x.handle(message)
}

pub fn worker_start<H: Host>(x: &mut Worker<H>, messages: Vec<UpdateMessage>)
    requires old(x).inv(), forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).ok(old(x).host.names()),
    ensures
        x.inv(), asked_more(&old(x).host, &x.host), x.fixed() == old(x).fixed(),
        x.host.told() == old(x).host.told() + all_said(x.history@@.skip(old(x).history@@.len() as int)),
        x.history@@.len() == old(x).history@@.len() + messages@.len(),
        old(x).history@@.is_prefix_of(x.history@@),
        forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).is(x.host.names(), x.history@@[old(x).history@@.len() + i].op),
        log_grows(old(x).journal.log@@, x.journal.log@@), sent_same(old(x).journal.sent@@, x.journal.sent@@),
        recvd_gains(old(x).journal.received@@, x.journal.received@@, replies(x.host.names(), messages@)),
{
    x.start(messages)
}

pub fn worker_select_server<'a, H: Host, S: ServerHandle, P: Predicate>(x: &mut Worker<H>, criteria: Option<&SelectionCriteria<P>>, servers: &'a AddressMap<S>, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Result<Option<SelectedServer<'a, S>>, SelectionError>)
    requires old(x).inv(), servers.inv(),
    ensures
        x.topology_description == old(x).topology_description,
        x.did(old(x), Op::Select {
            criteria: match criteria { Some(c) => c@, None => sel::for_write() }, avoid: avoided(deprioritized), servers: servers@.dom(), choice: choice_of(r),
        }),
        r matches Ok(Some(s)) ==> servers@.contains_key(s.address@) && servers@[s.address@] == *s.server,
{
    x.select_server(criteria, servers, deprioritized)
}
// ---- exec_bridge.rs ----

pub fn run_client_says<H: Host, S: ServerHandle, P: Predicate>(host: H, options: &ClientOptions, inputs: Vec<Input<S, P>>, Ghost(g): Ghost<Replicas>)
    -> (r: (Worker<H>, Ghost<Seq<Worker<H>>>))
    requires forall|i: int| 0 <= i < inputs@.len() ==> (#[trigger] inputs@[i]).ok(host.names()),
    ensures
        client_ok(g, r.1@), r.1@.last() == r.0, r.1@.len() == inputs@.len() + 1,
        opened(host.names(), options, r.1@[0].history@@), r.0.fixed() == fixed_of(&host, options),
        forall|i: int| 0 <= i < inputs@.len() ==> (#[trigger] inputs@[i]).is(host.names(), r.1@[i + 1].history@@.last().op),
        r.0.host.told() == host.told() + all_said(r.0.history@@),
{
    run_client(host, options, inputs, Ghost(g))
}

} // verus!
