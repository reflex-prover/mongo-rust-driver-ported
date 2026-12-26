//! How the standard updates the topology description when a server was checked: SDAM, "Updating the TopologyDescription", as a function.
//! The names of the subroutines are the standard's. `source: code` marks what the standard does not say.
use vstd::prelude::*;
use super::elections::*;
use super::hello::*;

verus! {

pub enum TopologyType {
    Single,
    ReplicaSetNoPrimary,
    ReplicaSetWithPrimary,
    Sharded,
    LoadBalanced,
    Unknown,
}

/// Why a server is Unknown.
pub enum Cause {
    /// "primary marked stale due to electionId/setVersion mismatch"
    StalePrimary,
    /// "primary marked stale due to discovery of newer primary"
    NewerPrimary,
    /// A direct connection to a server of another replica set.
    WrongSetName,
    /// Whatever the check reported.
    Other,
}

/// The topologyVersion comes with a command error.
pub struct Failure {
    pub cause: Cause,
    pub topology_version: Option<TopologyVersion>,
}

pub enum Answer {
    /// Not checked yet.
    Nothing,
    /// The last reply, its host names in lower case.
    Hello(Hello),
    Failed(Failure),
}

/// ServerDescription.
pub struct Server {
    pub server_type: ServerType,
    pub answer: Answer,
    /// The average round trip time, in nanoseconds.
    pub rtt: Option<nat>,
    /// lastUpdateTime in milliseconds, of a server that replied.
    pub updated: Option<int>,
}

pub enum Transactions { Undetermined, Unsupported, Supported }

/// TopologyDescription.
pub struct Topology {
    pub topology_type: TopologyType,
    /// "settings.seeds has one seed"
    pub single_seed: bool,
    pub set_name: Option<Text>,
    /// (maxElectionId, maxSetVersion)
    pub newest: Tuple,
    pub servers: Map<Addr, Server>,
    /// "compatible" is false.
    pub incompatible: bool,
    /// logicalSessionTimeoutMinutes, in nanoseconds.
    pub session_timeout: Option<nat>,
    pub transactions: Transactions,
    pub cluster_time: Option<ClusterTime>,
}

/// The host names: how they are put in lower case, and which text names which server.
pub struct Names {
    pub lower: spec_fn(Text) -> Text,
    pub parse: spec_fn(Text) -> Option<Addr>,
}

pub open spec fn client_min_wire_version() -> int { 9 }
pub open spec fn client_max_wire_version() -> int { 29 }

/// "add new default ServerDescription of type "Unknown""
pub open spec fn new_server() -> Server { Server { server_type: ServerType::Unknown, answer: Answer::Nothing, rtt: None, updated: None } }

/// "replace [it] with a default ServerDescription of type "Unknown"", with the reason.
pub open spec fn failed_server(f: Failure) -> Server { Server { server_type: ServerType::Unknown, answer: Answer::Failed(f), rtt: None, updated: None } }

/// The one server of a load-balanced topology, of which nothing is ever heard (`source: code`; Load Balancer Support, "Server Discovery").
pub open spec fn balancer() -> Server { Server { server_type: ServerType::LoadBalancer, answer: Answer::Nothing, rtt: None, updated: None } }

pub open spec fn marked(cause: Cause) -> Server { failed_server(Failure { cause, topology_version: None }) }

pub open spec fn lower_all(n: Names, ts: Option<Seq<Text>>) -> Option<Seq<Text>> {
    match ts { Some(v) => Some(v.map_values(n.lower)), None => None }
}

/// "all hostnames in the hello or legacy hello response's "me", "hosts", "passives", and "arbiters" entries MUST be lower-cased."
pub open spec fn normalized(n: Names, h: Hello) -> Hello {
    Hello {
        hosts: lower_all(n, h.hosts), passives: lower_all(n, h.passives), arbiters: lower_all(n, h.arbiters),
        me: match h.me { Some(t) => Some((n.lower)(t)), None => None }, ..h
    }
}

/// The description of a server that replied.
pub open spec fn replied(n: Names, h: Hello, rtt: nat, updated: int) -> Server {
    Server { server_type: type_of(h), answer: Answer::Hello(normalized(n, h)), rtt: Some(rtt), updated: Some(updated) }
}

pub open spec fn hello_of(s: Server) -> Option<Hello> { match s.answer { Answer::Hello(h) => Some(h), _ => None } }

pub open spec fn version_of(s: Server) -> Option<TopologyVersion> {
    match s.answer { Answer::Nothing => None, Answer::Hello(h) => h.topology_version, Answer::Failed(f) => f.topology_version }
}

/// "topologyVersion Comparison": the new one is older only if both are there, of one process, and its counter is smaller.
pub open spec fn outdated(current: Server, new: Server) -> bool {
    version_of(current) matches Some(a) && version_of(new) matches Some(b) && a.process == b.process && b.counter < a.counter
}

// ---- the actions ----

pub open spec fn put(t: Topology, a: Addr, s: Server) -> Topology { Topology { servers: t.servers.insert(a, s), ..t } }
pub open spec fn remove(t: Topology, a: Addr) -> Topology { Topology { servers: t.servers.remove(a), ..t } }
pub open spec fn typed(t: Topology, k: TopologyType) -> Topology { Topology { topology_type: k, ..t } }

pub open spec fn has_primary(t: Topology) -> bool { exists|a: Addr| #[trigger] t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary }

/// "Set TopologyType to ReplicaSetWithPrimary if there is an RSPrimary in TopologyDescription.servers, otherwise set it to
/// ReplicaSetNoPrimary."
pub open spec fn check_if_has_primary(t: Topology) -> Topology {
    typed(t, if has_primary(t) { TopologyType::ReplicaSetWithPrimary } else { TopologyType::ReplicaSetNoPrimary })
}

pub open spec fn listed(ts: Option<Seq<Text>>) -> Seq<Text> { match ts { Some(v) => v, None => Seq::empty() } }

/// "hosts", "passives", and "arbiters".
pub open spec fn listed_names(h: Hello) -> Seq<Text> { listed(h.hosts) + listed(h.passives) + listed(h.arbiters) }

/// Every one of them names a server.
pub open spec fn names_parse(n: Names, h: Hello) -> bool {
    forall|i: int| 0 <= i < listed_names(h).len() ==> (n.parse)(#[trigger] listed_names(h)[i]) is Some
}

/// The servers that some names name.
pub open spec fn named(n: Names, ts: Seq<Text>) -> Set<Addr>
    decreases ts.len(),
{
    if ts.len() == 0 { Set::empty() } else {
        let rest = named(n, ts.drop_last());
        match (n.parse)(ts.last()) { Some(a) => rest.insert(a), None => rest }
    }
}

pub open spec fn listed_servers(n: Names, h: Hello) -> Set<Addr> { named(n, listed_names(h)) }

/// `named` is what it says.
pub proof fn named_is(n: Names, ts: Seq<Text>, a: Addr)
    ensures named(n, ts).contains(a) <==> exists|i: int| 0 <= i < ts.len() && (n.parse)(#[trigger] ts[i]) == Some(a),
    decreases ts.len(),
{
    if ts.len() > 0 {
        let p = ts.drop_last();
        named_is(n, p, a);
        if named(n, p).contains(a) {
            let i = choose|i: int| 0 <= i < p.len() && (n.parse)(#[trigger] p[i]) == Some(a);
            assert(ts[i] == p[i]);
        }
        if exists|i: int| 0 <= i < ts.len() && (n.parse)(#[trigger] ts[i]) == Some(a) {
            let i = choose|i: int| 0 <= i < ts.len() && (n.parse)(#[trigger] ts[i]) == Some(a);
            if i < p.len() { assert(p[i] == ts[i]); } else { assert(ts[i] == ts.last()); }
        }
        if (n.parse)(ts.last()) == Some(a) { assert(ts[ts.len() - 1] == ts.last()); }
    }
}

/// "if address is not in topologyDescription.servers: add new default ServerDescription of type "Unknown""
pub open spec fn add_new(t: Topology, new: Set<Addr>) -> Topology {
    Topology { servers: Map::new(t.servers.dom().union(new), |a: Addr| if t.servers.contains_key(a) { t.servers[a] } else { new_server() }), ..t }
}

/// "if server.address not in serverDescription's "hosts", "passives", or "arbiters": remove the server"
pub open spec fn keep_only(t: Topology, listed: Set<Addr>) -> Topology {
    Topology { servers: t.servers.restrict(listed), ..t }
}

/// "if server.address != serverDescription.address: if server.type is RSPrimary: [...] replace the server with a default ServerDescription
/// of type "Unknown""
pub open spec fn invalidate_others(t: Topology, a: Addr) -> Topology {
    Topology { servers: t.servers.map_entries(|b: Addr, s: Server| if b != a && s.server_type is RsPrimary { marked(Cause::NewerPrimary) } else { s }), ..t }
}

/// "description.address != description.me". `None` if `me` names no server. A server that does not report `me` is kept (`source: code`).
pub open spec fn invalid_me(n: Names, a: Addr, h: Hello) -> Option<bool> {
    match h.me { None => Some(false), Some(t) => match (n.parse)(t) { Some(b) => Some(a != b), None => None } }
}

// ---- sessions and the cluster time: what the code does ----

pub open spec fn data_bearing(k: ServerType) -> bool {
    k is Standalone || k is RsPrimary || k is RsSecondary || k is Mongos || k is LoadBalancer
}

/// Minutes in nanoseconds; no more seconds than 64 bits hold.
pub open spec fn session_timeout_of(s: Server) -> Option<nat> {
    match hello_of(s) {
        Some(h) => match h.session_timeout_minutes { Some(m) => Some((if m * 60 <= u64::MAX { m * 60 } else { u64::MAX as nat }) * 1_000_000_000), None => None },
        None => None,
    }
}

pub open spec fn no_more(a: Option<nat>, b: Option<nat>) -> bool { match (a, b) { (None, _) => true, (Some(_), None) => false, (Some(x), Some(y)) => x <= y } }

/// The least timeout among the data-bearing servers, where a server without one has the least.
pub open spec fn least_timeout(m: Map<Addr, Server>, r: Option<nat>) -> bool {
    &&& exists|a: Addr| #[trigger] m.contains_key(a) && data_bearing(m[a].server_type) && session_timeout_of(m[a]) == r
    &&& forall|a: Addr| #[trigger] m.contains_key(a) && data_bearing(m[a].server_type) ==> no_more(r, session_timeout_of(m[a]))
}

/// `source: code`. The standard wants the least timeout of the data-bearing servers there are now; the code only ever lowers the one it
/// has (findings.md, F5).
pub open spec fn with_session_timeout(t: Topology, s: Server) -> Topology {
    if !data_bearing(s.server_type) { t } else {
        Topology { session_timeout: match (session_timeout_of(s), t.session_timeout) {
            (None, _) => None,
            (Some(x), Some(c)) => Some(if x < c { x } else { c }),
            (Some(_), None) => choose|r: Option<nat>| least_timeout(t.servers, r),
        }, ..t }
    }
}

/// `source: code`.
pub open spec fn with_transactions(t: Topology, s: Server) -> Topology {
    if !data_bearing(s.server_type) { t } else {
        Topology { transactions: if s.server_type is Standalone || t.session_timeout is None { Transactions::Unsupported } else { Transactions::Supported }, ..t }
    }
}

pub open spec fn later(a: ClusterTime, b: ClusterTime) -> bool { a.time > b.time || a.time == b.time && a.increment > b.increment }

/// Driver Sessions, "Gossipping the cluster time": the greatest one that was seen.
pub open spec fn with_cluster_time(t: Topology, c: Option<ClusterTime>) -> Topology {
    match (c, t.cluster_time) {
        (None, _) => t,
        (Some(new), Some(old)) if !later(new, old) => t,
        (Some(new), _) => Topology { cluster_time: Some(new), ..t },
    }
}

pub open spec fn noted(t: Topology, s: Server) -> Topology {
    with_cluster_time(with_transactions(with_session_timeout(t, s), s), match hello_of(s) { Some(h) => h.cluster_time, None => None })
}

pub proof fn least_timeout_is_one(m: Map<Addr, Server>, r: Option<nat>)
    requires least_timeout(m, r),
    ensures r == choose|r: Option<nat>| least_timeout(m, r),
{
    let q = choose|q: Option<nat>| least_timeout(m, q);
    let a = choose|a: Addr| #[trigger] m.contains_key(a) && data_bearing(m[a].server_type) && session_timeout_of(m[a]) == r;
    let b = choose|b: Addr| #[trigger] m.contains_key(b) && data_bearing(m[b].server_type) && session_timeout_of(m[b]) == q;
    assert(no_more(q, r) && no_more(r, q));
}

/// What a subroutine leaves, and whether it ran to its end. It ends early at a host name that names no server (`source: code`; the
/// standard does not speak of one).
pub type Outcome = (Topology, bool);

pub open spec fn update_rs_from_primary(n: Names, t: Topology, a: Addr, h: Hello) -> Outcome {
    if t.set_name is Some && t.set_name != h.set_name { (check_if_has_primary(remove(t, a)), true) }
    else {
        let t1 = Topology { set_name: h.set_name, ..t };
        let c = Claim { tuple: Tuple { election: h.election_id, version: h.set_version }, modern: h.max_wire_version matches Some(v) && v >= 17 };
        if stale(c, t.newest) { (check_if_has_primary(put(t1, a, marked(Cause::StalePrimary))), true) }
        else {
            let t2 = invalidate_others(Topology { newest: newer(c, t.newest), ..t1 }, a);
            if !names_parse(n, h) { (t2, false) }
            else { (check_if_has_primary(keep_only(add_new(t2, listed_servers(n, h)), listed_servers(n, h))), true) }
        }
    }
}

pub open spec fn update_rs_without_primary(n: Names, t: Topology, a: Addr, h: Hello) -> Outcome {
    if t.set_name is Some && t.set_name != h.set_name { (remove(t, a), true) }
    else {
        let t1 = Topology { set_name: h.set_name, ..t };
        if !names_parse(n, h) { (t1, false) }
        else {
            let t2 = add_new(t1, listed_servers(n, h));
            match invalid_me(n, a, h) { None => (t2, false), Some(true) => (remove(t2, a), true), Some(false) => (t2, true) }
        }
    }
}

pub open spec fn update_rs_with_primary_from_member(n: Names, t: Topology, a: Addr, h: Hello) -> Outcome {
    if t.set_name != h.set_name { (check_if_has_primary(remove(t, a)), true) }
    else {
        match invalid_me(n, a, h) {
            None => (t, false),
            Some(true) => (check_if_has_primary(remove(t, a)), true),
            // "Had this member been the primary?"
            Some(false) => (check_if_has_primary(t), true),
        }
    }
}

pub open spec fn update_unknown_with_standalone(t: Topology, a: Addr) -> Topology {
    if t.single_seed { typed(t, TopologyType::Single) } else { remove(t, a) }
}

/// The table: the topology type against the type of the server that was checked. `h` is its reply.
pub open spec fn acted(n: Names, t: Topology, a: Addr, s: Server) -> Outcome {
    let h = hello_of(s)->0;
    match (t.topology_type, s.server_type) {
        (TopologyType::Single, _) | (TopologyType::LoadBalanced, _) => (t, true),
        (TopologyType::Unknown, ServerType::Unknown) | (TopologyType::Unknown, ServerType::RsGhost) => (t, true),
        (TopologyType::Unknown, ServerType::Standalone) => (update_unknown_with_standalone(t, a), true),
        (TopologyType::Unknown, ServerType::Mongos) => (typed(t, TopologyType::Sharded), true),
        (TopologyType::Unknown, ServerType::RsPrimary) => update_rs_from_primary(n, typed(t, TopologyType::ReplicaSetWithPrimary), a, h),
        (TopologyType::Unknown, ServerType::LoadBalancer) => (t, false),
        (TopologyType::Unknown, _) => update_rs_without_primary(n, typed(t, TopologyType::ReplicaSetNoPrimary), a, h),
        (TopologyType::Sharded, ServerType::Unknown) | (TopologyType::Sharded, ServerType::Mongos) => (t, true),
        (TopologyType::Sharded, _) => (remove(t, a), true),
        (TopologyType::ReplicaSetNoPrimary, ServerType::Unknown) | (TopologyType::ReplicaSetNoPrimary, ServerType::RsGhost) => (t, true),
        (TopologyType::ReplicaSetNoPrimary, ServerType::Standalone) | (TopologyType::ReplicaSetNoPrimary, ServerType::Mongos) => (remove(t, a), true),
        (TopologyType::ReplicaSetNoPrimary, ServerType::RsPrimary) => update_rs_from_primary(n, typed(t, TopologyType::ReplicaSetWithPrimary), a, h),
        (TopologyType::ReplicaSetNoPrimary, ServerType::LoadBalancer) => (t, false),
        (TopologyType::ReplicaSetNoPrimary, _) => update_rs_without_primary(n, t, a, h),
        (TopologyType::ReplicaSetWithPrimary, ServerType::Unknown) | (TopologyType::ReplicaSetWithPrimary, ServerType::RsGhost) => (check_if_has_primary(t), true),
        (TopologyType::ReplicaSetWithPrimary, ServerType::Standalone) | (TopologyType::ReplicaSetWithPrimary, ServerType::Mongos) => (check_if_has_primary(remove(t, a)), true),
        (TopologyType::ReplicaSetWithPrimary, ServerType::RsPrimary) => update_rs_from_primary(n, t, a, h),
        (TopologyType::ReplicaSetWithPrimary, ServerType::LoadBalancer) => (t, false),
        (TopologyType::ReplicaSetWithPrimary, _) => update_rs_with_primary_from_member(n, t, a, h),
    }
}

/// "Checking wire protocol compatibility". A version that is not reported counts as 0.
pub open spec fn server_incompatible(s: Server) -> bool {
    hello_of(s) matches Some(h) && {
        ||| (match h.min_wire_version { Some(v) => v, None => 0 }) > client_max_wire_version()
        ||| (match h.max_wire_version { Some(v) => v, None => 0 }) < client_min_wire_version()
    }
}

pub open spec fn checked(t: Topology) -> Topology {
    Topology { incompatible: exists|a: Addr| #[trigger] t.servers.contains_key(a) && server_incompatible(t.servers[a]), ..t }
}

/// "Verifying setName with TopologyType Single": "If the ServerDescription's setName is null or wrong, the ServerDescription MUST be
/// replaced with a default ServerDescription of type Unknown".
pub open spec fn verified(t: Topology, s: Server) -> Server {
    if t.topology_type is Single && t.set_name is Some && !(s.server_type is Unknown)
        && !(hello_of(s) matches Some(h) && h.set_name == t.set_name) { marked(Cause::WrongSetName) } else { s }
}

/// The whole update with one new ServerDescription, and whether it ran to its end. One that did not leaves `incompatible` as it was
/// (`source: code`).
pub open spec fn updated(n: Names, t: Topology, a: Addr, new: Server) -> Outcome {
    if !t.servers.contains_key(a) || outdated(t.servers[a], new) { (t, true) }
    else {
        let s = verified(t, new);
        let t1 = put(t, a, s);
        if t.topology_type is LoadBalanced { (t1, true) }
        else {
            let r = acted(n, noted(t1, s), a, s);
            if r.1 { (checked(r.0), true) } else { r }
        }
    }
}

// ---- how a topology starts, and how the seed list changes ----

/// The options a client is created with, as far as the topology depends on them.
pub struct Settings {
    pub hosts: Seq<Addr>,
    pub direct_connection: bool,
    pub load_balanced: bool,
    pub set_name: Option<Text>,
}

/// "Initial TopologyType", "Initial setName".
pub open spec fn initial_type(o: Settings) -> TopologyType {
    if o.direct_connection { TopologyType::Single }
    else if o.set_name is Some { TopologyType::ReplicaSetNoPrimary }
    else if o.load_balanced { TopologyType::LoadBalanced }
    else { TopologyType::Unknown }
}

pub open spec fn lowered(n: Names, a: Addr) -> Addr {
    match a { Addr::Tcp { host, port } => Addr::Tcp { host: (n.lower)(host), port }, Addr::Unix { path } => a }
}

/// "The hostname portion of each address MUST be normalized to lower-case."
pub open spec fn initial(n: Names, o: Settings) -> Topology {
    let seeds = o.hosts.map_values(|a: Addr| lowered(n, a)).to_set();
    Topology {
        topology_type: initial_type(o), single_seed: seeds.len() == 1, set_name: o.set_name, newest: nothing(),
        servers: Map::new(seeds, |a: Addr| new_server()), incompatible: false, session_timeout: None,
        transactions: if initial_type(o) is LoadBalanced { Transactions::Supported } else { Transactions::Undetermined }, cluster_time: None,
    }
}

/// Polling SRV Records, "For all verified host names": those that are gone are removed, "Hosts that have not changed, MUST be left alone",
/// and new ones are added as Unknown. With a limit, some new ones may be left out, but only as many as the limit asks.
pub open spec fn synced(t: Topology, hosts: Set<Addr>, max: nat, u: Topology) -> bool {
    let kept = t.servers.dom().intersect(hosts);
    &&& u == (Topology { servers: u.servers, ..t })
    &&& kept.subset_of(u.servers.dom()) && u.servers.dom().subset_of(hosts)
    &&& forall|a: Addr| #[trigger] u.servers.contains_key(a) ==> u.servers[a] == if t.servers.contains_key(a) { t.servers[a] } else { new_server() }
    &&& if max == 0 || hosts.len() <= max { u.servers.dom() == hosts }
        else { u.servers.dom().len() == if kept.len() <= max { max } else { kept.len() } }
}

} // verus!
