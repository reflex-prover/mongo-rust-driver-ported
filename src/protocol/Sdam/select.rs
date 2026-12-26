//! Which servers may be given an operation: the Server Selection specification, "Rules for server selection".
use vstd::prelude::*;
use super::hello::*;
use super::table::*;

verus! {

pub type Tags = Seq<(Text, Text)>;

pub enum Mode { Primary, Secondary, PrimaryPreferred, SecondaryPreferred, Nearest }

/// A read preference. A write is selected as a read of mode Primary is.
pub struct Preference {
    pub mode: Mode,
    pub tag_sets: Option<Seq<Tags>>,
    /// In nanoseconds. Zero is "no maximum".
    pub max_staleness: Option<nat>,
}

/// Times that are settings of the client, in nanoseconds.
pub struct Limits {
    pub local_threshold: nat,
    pub heartbeat: nat,
}

pub open spec fn has(tags: Tags, k: Text, v: Text) -> bool { exists|i: int| 0 <= i < tags.len() && #[trigger] tags[i] == (k, v) }

pub open spec fn has_tag(s: Server, k: Text, v: Text) -> bool { hello_of(s) matches Some(h) && h.tags matches Some(tags) && has(tags, k, v) }

/// "`T` is a subset of `S`". A server without tags has none.
pub open spec fn tagged(s: Server, want: Tags) -> bool {
    forall|i: int| 0 <= i < want.len() ==> has_tag(s, (#[trigger] want[i]).0, want[i].1)
}

pub open spec fn last_write(s: Server) -> Option<int> { match hello_of(s) { Some(h) => h.last_write, None => None } }

/// `S.lastUpdateTime - S.lastWriteDate`, in milliseconds.
pub open spec fn lag(s: Server) -> Option<int> {
    match (s.updated, last_write(s)) { (Some(u), Some(w)) => Some(u - w), _ => None }
}

/// "(S.lastUpdateTime - S.lastWriteDate) - (P.lastUpdateTime - P.lastWriteDate) + heartbeatFrequencyMS"
pub open spec fn staleness_with(s: Server, p: Server, heartbeat_ms: int) -> Option<int> {
    match (lag(s), lag(p)) { (Some(x), Some(y)) => Some(x - y + heartbeat_ms), _ => None }
}

/// "SMax.lastWriteDate - S.lastWriteDate + heartbeatFrequencyMS"
pub open spec fn staleness_without(s: Server, max: int, heartbeat_ms: int) -> Option<int> {
    match last_write(s) { Some(w) => Some(max - w + heartbeat_ms), None => None }
}

/// "the secondary with the greatest lastWriteDate"
pub open spec fn greatest_write(t: Topology, max: int) -> bool {
    &&& exists|a: Addr| #[trigger] t.servers.contains_key(a) && t.servers[a].server_type is RsSecondary && last_write(t.servers[a]) == Some(max)
    &&& forall|a: Addr| #[trigger] t.servers.contains_key(a) && t.servers[a].server_type is RsSecondary && last_write(t.servers[a]) is Some ==> last_write(t.servers[a])->0 <= max
}

pub open spec fn millis(nanos: nat) -> int { (nanos / 1_000_000) as int }

/// A staleness that cannot be computed is no staleness that is allowed.
pub open spec fn at_most(x: Option<int>, max: nat) -> bool { x matches Some(v) && v <= millis(max) }

/// No staler than the read preference allows, judged by the primary, or without one by the secondary that wrote last. `source: code` for the
/// primary itself: "Non-secondary servers [...] have zero staleness", but the code computes one, which fails if it reports no lastWriteDate.
/// `source: code` too if there is no primary and no secondary reports a lastWriteDate: nothing can be compared, and all of them count as fresh.
pub open spec fn fresh(t: Topology, s: Server, limits: Limits, max: nat) -> bool {
    ||| exists|p: Addr| #[trigger] t.servers.contains_key(p) && t.servers[p].server_type is RsPrimary
            && at_most(staleness_with(s, t.servers[p], millis(limits.heartbeat)), max)
    ||| !has_primary(t) && forall|m: int| #[trigger] greatest_write(t, m) ==>
            at_most(staleness_without(s, m, millis(limits.heartbeat)), max)
}

/// What an operation asks for. `Such` is the user's own test of a server.
pub enum Criteria {
    Prefers(Preference),
    Such(spec_fn(Addr, Server) -> bool),
}

/// "Write operations": "only an available primary is suitable for write operations", as for a read of mode Primary.
pub open spec fn for_write() -> Criteria { Criteria::Prefers(Preference { mode: Mode::Primary, tag_sets: None, max_staleness: None }) }

pub open spec fn fresh_enough(t: Topology, among: Set<Addr>, p: Preference, limits: Limits) -> Set<Addr> {
    match p.max_staleness { Some(max) if max > 0 => among.filter(|a: Addr| fresh(t, t.servers[a], limits, max)), _ => among }
}

/// "tag sets are tried in order until a tag set matches at least one candidate server".
pub open spec fn first_tagged(t: Topology, among: Set<Addr>, sets: Seq<Tags>) -> Set<Addr>
    decreases sets.len(),
{
    if sets.len() == 0 { Set::empty() } else {
        let hit = among.filter(|a: Addr| tagged(t.servers[a], sets[0]));
        if hit.len() > 0 { hit } else { first_tagged(t, among, sets.skip(1)) }
    }
}

/// "Filter the suitable servers": by `maxStalenessSeconds` first, then by `tag_sets`.
pub open spec fn eligible(t: Topology, among: Set<Addr>, p: Preference, limits: Limits) -> Set<Addr> {
    let f = fresh_enough(t, among, p, limits);
    match p.tag_sets { Some(sets) if sets.len() > 0 => first_tagged(t, f, sets), _ => f }
}

pub open spec fn of_type(t: Topology, among: Set<Addr>, k: ServerType) -> Set<Addr> { among.filter(|a: Addr| t.servers[a].server_type == k) }

/// The members of a replica set that a read preference allows.
pub open spec fn members(t: Topology, among: Set<Addr>, p: Preference, limits: Limits) -> Set<Addr> {
    let primary = of_type(t, among, ServerType::RsPrimary);
    let secondaries = eligible(t, of_type(t, among, ServerType::RsSecondary), p, limits);
    match p.mode {
        Mode::Primary => primary,
        Mode::Secondary => secondaries,
        Mode::PrimaryPreferred => if primary.len() > 0 { primary } else { secondaries },
        Mode::SecondaryPreferred => if secondaries.len() > 0 { secondaries } else { primary },
        Mode::Nearest => eligible(t, among.filter(|a: Addr| t.servers[a].server_type is RsPrimary || t.servers[a].server_type is RsSecondary), p, limits),
    }
}

/// The suitable servers among `among`, for each topology type.
pub open spec fn suitable_among(t: Topology, among: Set<Addr>, c: Criteria, limits: Limits) -> Set<Addr> {
    match c {
        Criteria::Prefers(p) => match t.topology_type {
            TopologyType::Unknown => Set::empty(),
            TopologyType::Single | TopologyType::LoadBalanced => among,
            TopologyType::Sharded => of_type(t, among, ServerType::Mongos),
            TopologyType::ReplicaSetWithPrimary | TopologyType::ReplicaSetNoPrimary => members(t, among, p, limits),
        },
        // `source: code`: only data-bearing servers are shown to the user's test, except in a direct connection.
        Criteria::Such(f) => among.filter(|a: Addr| (t.topology_type is Single || data_bearing(t.servers[a].server_type)) && f(a, t.servers[a])),
    }
}

/// "Filter out any deprioritized server addresses. [...] If there are no suitable servers, perform the previous step again without
/// filtering out deprioritized servers."
pub open spec fn suitable(t: Topology, avoid: Set<Addr>, c: Criteria, limits: Limits) -> Set<Addr> {
    let first = suitable_among(t, t.servers.dom().difference(avoid), c, limits);
    if first.len() > 0 { first } else { suitable_among(t, t.servers.dom(), c, limits) }
}

/// "A ≤ RTT ≤ B", with A the shortest round trip time of a suitable server and B = A + localThresholdMS. A load balancer has none.
pub open spec fn in_window(t: Topology, among: Set<Addr>, limits: Limits) -> Set<Addr> {
    among.filter(|a: Addr| match t.servers[a].rtt {
        None => t.servers[a].server_type is LoadBalancer,
        Some(r) => forall|b: Addr| #[trigger] among.contains(b) && t.servers[b].rtt is Some ==> r <= t.servers[b].rtt->0 + limits.local_threshold,
    })
}

/// The servers an operation may be given.
pub open spec fn choices(t: Topology, avoid: Set<Addr>, c: Criteria, limits: Limits) -> Set<Addr> {
    in_window(t, suitable(t, avoid, c, limits), limits)
}

/// "Write operations": in a replica set the primary, in a sharded cluster a mongos, in the other topologies the one server there is.
pub proof fn writes_go_to_the_primary(t: Topology, avoid: Set<Addr>, limits: Limits, a: Addr)
    requires choices(t, avoid, for_write(), limits).contains(a),
    ensures
        t.servers.contains_key(a), !(t.topology_type is Unknown),
        t.topology_type is ReplicaSetWithPrimary || t.topology_type is ReplicaSetNoPrimary ==> t.servers[a].server_type is RsPrimary,
        t.topology_type is Sharded ==> t.servers[a].server_type is Mongos,
{
}

/// "maxStalenessSeconds * 1000 >= heartbeatFrequencyMS + idleWritePeriodMS" and "maxStalenessSeconds >= smallestMaxStalenessSeconds"
pub open spec fn staleness_allowed(p: Preference, limits: Limits) -> bool {
    p.max_staleness matches Some(m) ==> m >= 90_000_000_000 && m >= limits.heartbeat + 10_000_000_000
}

} // verus!
