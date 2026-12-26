//! Server selection. Adapted from the MongoDB Rust driver, and changed: driver/src/sdam/description/topology/server_selection.rs,
//! `SelectionCriteria` and `ReadPreference` of driver/src/selection_criteria.rs, and `verify_max_staleness` of
//! driver/src/sdam/description/topology.rs.
use vstd::prelude::*;
use crate::protocol::Sdam::hello::Addr;
use crate::protocol::Sdam::link::{is_set, sound};
use crate::protocol::Sdam::select as sp;
use crate::protocol::Sdam::select::{Criteria, Limits, Mode, Preference, Tags};
use crate::protocol::Sdam::table::{data_bearing, has_primary, Server, Topology};
use super::hello::*;
use super::server::*;
use super::topology::*;
use super::types::*;

verus! {

pub const DEFAULT_LOCAL_THRESHOLD_MILLIS: u64 = 15;
pub const IDLE_WRITE_PERIOD_SECS: u64 = 10;

pub type TagSet = Vec<(String, String)>;

/// `ReadPreferenceOptions`, without the obsolete `hedge`.
pub struct ReadPreferenceOptions {
    pub tag_sets: Option<Vec<TagSet>>,
    pub max_staleness: Option<Duration>,
}

pub enum ReadPreference {
    Primary,
    Secondary { options: Option<ReadPreferenceOptions> },
    PrimaryPreferred { options: Option<ReadPreferenceOptions> },
    SecondaryPreferred { options: Option<ReadPreferenceOptions> },
    Nearest { options: Option<ReadPreferenceOptions> },
}

pub open spec fn sets(v: Seq<TagSet>) -> Seq<Tags> { v.map_values(|s: TagSet| pairs(s@)) }

impl ReadPreference {
    pub open spec fn options_spec(&self) -> Option<ReadPreferenceOptions> {
        match self {
            ReadPreference::Primary => None,
            ReadPreference::Secondary { options } | ReadPreference::PrimaryPreferred { options }
            | ReadPreference::SecondaryPreferred { options } | ReadPreference::Nearest { options } => *options,
        }
    }

    pub open spec fn view(&self) -> Preference {
        Preference {
            mode: match self {
                ReadPreference::Primary => Mode::Primary,
                ReadPreference::Secondary { .. } => Mode::Secondary,
                ReadPreference::PrimaryPreferred { .. } => Mode::PrimaryPreferred,
                ReadPreference::SecondaryPreferred { .. } => Mode::SecondaryPreferred,
                ReadPreference::Nearest { .. } => Mode::Nearest,
            },
            tag_sets: match self.options_spec() { Some(o) => match o.tag_sets { Some(t) => Some(sets(t@)), None => None }, None => None },
            max_staleness: match self.options_spec() { Some(o) => nanos(o.max_staleness), None => None },
        }
    }

    // [port, T3]
    fn options(&self) -> (r: Option<&ReadPreferenceOptions>)
        ensures match r { Some(o) => self.options_spec() == Some(*o), None => self.options_spec() is None },
    {
        match self {
            ReadPreference::Primary => None,
            ReadPreference::Secondary { options } | ReadPreference::PrimaryPreferred { options }
            | ReadPreference::SecondaryPreferred { options } | ReadPreference::Nearest { options } => options.as_ref(),
        }
    }

    // [port, T3]
    pub fn max_staleness(&self) -> (r: Option<Duration>)
        ensures nanos(r) == self@.max_staleness,
    {
        match self.options() { Some(o) => o.max_staleness, None => None }
    }
}

/// The user's own test of a server.
pub trait Predicate {
    spec fn says(&self, a: Addr, s: Server) -> bool;
    fn call(&self, server: &ServerDescription) -> (r: bool)
        ensures r == self.says(server.address@, server@);
}

pub enum SelectionCriteria<P: Predicate> {
    ReadPreference(ReadPreference),
    Predicate(P),
}

impl<P: Predicate> SelectionCriteria<P> {
    pub open spec fn view(&self) -> Criteria {
        match self {
            SelectionCriteria::ReadPreference(p) => Criteria::Prefers(p@),
            SelectionCriteria::Predicate(f) => Criteria::Such(|a: Addr, s: Server| f.says(a, s)),
        }
    }
}

/// `sdam::Server`, as far as selection sees it.
pub trait ServerHandle: Sized {
    fn operation_count(&self) -> u32;
    fn increment_operation_count(&self);
}

/// `SelectedServer`. Its `Drop`, which counts the operation down, is not ported.
pub struct SelectedServer<'a, S: ServerHandle> {
    pub server: &'a S,
    /// The address it is filed under.
    pub address: Ghost<Addr>,
}

impl<'a, S: ServerHandle> SelectedServer<'a, S> {
    // [port, T3] [port, T6]
    fn new(server: &'a S, Ghost(address): Ghost<Addr>) -> (r: Self)
        ensures r.server == server, r.address@ == address,
    {
        server.increment_operation_count();
        SelectedServer { server, address: Ghost(address) }
    }
}

pub enum SelectionError {
    /// The compatibility error of the topology.
    Incompatible(CompatibilityError),
    MaxStalenessTooSmall,
}

/// `v` lists the servers of `s`, by their descriptions in `m`.
pub open spec fn lists(v: Seq<&ServerDescription>, m: Map<Addr, ServerDescription>, s: Set<Addr>) -> bool {
    &&& forall|i: int| 0 <= i < v.len() ==> s.contains((#[trigger] v[i]).address@) && m.contains_key(v[i].address@) && *v[i] == m[v[i].address@]
    &&& forall|a: Addr| #[trigger] s.contains(a) ==> exists|i: int| 0 <= i < v.len() && (#[trigger] v[i]).address@ == a
}

/// No server is in the list twice.
pub open spec fn once(v: Seq<&ServerDescription>) -> bool { forall|i: int, j: int| 0 <= i < j < v.len() ==> (#[trigger] v[i]).address@ != (#[trigger] v[j]).address@ }

/// A list that is picked from another, in its order, at the positions `at`.
spec fn picked_at(at: Seq<int>, len: int, end: int) -> bool {
    at.len() == len && (forall|k: int| 0 <= k < len ==> 0 <= #[trigger] at[k] < end) && forall|a: int, b: int| 0 <= a < b < len ==> #[trigger] at[a] < #[trigger] at[b]
}

proof fn still_once(from: Seq<Addr>, r: Seq<&ServerDescription>, at: Seq<int>)
    requires picked_at(at, r.len() as int, from.len() as int), forall|k: int| 0 <= k < r.len() ==> r[k].address@ == from[#[trigger] at[k]], from.no_duplicates(),
    ensures once(r),
{
    assert forall|a: int, b: int| 0 <= a < b < r.len() implies (#[trigger] r[a]).address@ != (#[trigger] r[b]).address@ by { assert(at[a] < at[b]); }
}

proof fn lists_empty(v: Seq<&ServerDescription>, m: Map<Addr, ServerDescription>, s: Set<Addr>)
    requires lists(v, m, s),
    ensures v.len() == 0 <==> s.len() == 0, v.len() == 0 <==> s == Set::<Addr>::empty(),
{
    if v.len() == 0 {
        assert(s =~= Set::<Addr>::empty()) by {
            assert forall|a: Addr| !(#[trigger] s.contains(a)) by { if s.contains(a) { let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i]).address@ == a; } }
        }
    } else {
        assert(s.contains(v[0].address@));
        if s.len() == 0 { s.lemma_len0_is_empty(); }
    }
}

/// `servers.filter(keep)`.
// [port, T1]
fn filter<'a, F: Fn(&'a ServerDescription) -> bool>(
    servers: &Vec<&'a ServerDescription>, keep: F, Ghost(m): Ghost<Map<Addr, ServerDescription>>, Ghost(s): Ghost<Set<Addr>>, Ghost(p): Ghost<spec_fn(Addr) -> bool>,
) -> (r: Vec<&'a ServerDescription>)
    requires
        lists(servers@, m, s),
        forall|d: &'a ServerDescription| m.contains_key(d.address@) && *d == m[d.address@] ==> #[trigger] keep.requires((d,)),
        forall|d: &'a ServerDescription, b: bool| m.contains_key(d.address@) && *d == m[d.address@] && s.contains(d.address@) && #[trigger] keep.ensures((d,), b) ==> b == p(d.address@),
    ensures lists(r@, m, s.filter(p)), once(servers@) ==> once(r@),
{
    let mut r: Vec<&'a ServerDescription> = Vec::new();
    let ghost mut at: Seq<int> = seq![];
    let mut i: usize = 0;
    while i < servers.len()
        invariant
            i <= servers@.len(), lists(servers@, m, s),
            forall|d: &'a ServerDescription| m.contains_key(d.address@) && *d == m[d.address@] ==> #[trigger] keep.requires((d,)),
            forall|d: &'a ServerDescription, b: bool| m.contains_key(d.address@) && *d == m[d.address@] && s.contains(d.address@) && #[trigger] keep.ensures((d,), b) ==> b == p(d.address@),
            forall|j: int| 0 <= j < r@.len() ==> s.contains((#[trigger] r@[j]).address@) && p(r@[j].address@) && m.contains_key(r@[j].address@) && *r@[j] == m[r@[j].address@],
            forall|j: int| 0 <= j < i && p((#[trigger] servers@[j]).address@) ==> exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == servers@[j].address@,
            picked_at(at, r@.len() as int, i as int), forall|k: int| 0 <= k < r@.len() ==> r@[k] == servers@[#[trigger] at[k]],
        decreases servers@.len() - i,
    {
        let d: &'a ServerDescription = servers[i];
        proof { assert(servers@[i as int] == d); }
        let ghost r0 = r@;
        if keep(d) {
            r.push(d);
            proof {
                assert(r@[r0.len() as int] == d);
                at = at.push(i as int);
            }
        }
        proof {
            assert forall|j: int| 0 <= j < i + 1 && p((#[trigger] servers@[j]).address@) implies exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == servers@[j].address@ by {
                if j < i { let k = choose|k: int| 0 <= k < r0.len() && (#[trigger] r0[k]).address@ == servers@[j].address@; assert(r@[k] == r0[k]); }
            }
        }
        i += 1;
    }
    proof {
        assert forall|a: Addr| #[trigger] s.filter(p).contains(a) implies exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == a by {
            let j = choose|j: int| 0 <= j < servers@.len() && (#[trigger] servers@[j]).address@ == a;
            assert(p(servers@[j].address@));
        }
        if once(servers@) { still_once(servers@.map_values(|d: &'a ServerDescription| d.address@), r@, at); }
    }
    r
}

pub open spec fn avoided(d: Option<&Vec<ServerAddress>>) -> Set<Addr> { match d { Some(v) => addrs(v@), None => Set::empty() } }

/// "invalid max_staleness value: must be at least {} seconds".
// [port, T3] [port, T5] [port, T6]
pub fn verify_max_staleness(max_staleness: Duration, heartbeat_frequency: Duration) -> (r: bool)
    ensures
        r == (max_staleness.nanos >= 90_000_000_000 && max_staleness.nanos >= no_longer(heartbeat_frequency.nanos + 10_000_000_000)),
{
    let ninety = Duration::from_secs(90);
    let sum = heartbeat_frequency.plus(Duration::from_secs(IDLE_WRITE_PERIOD_SECS));
    let smallest_max_staleness = if ninety.nanos >= sum.nanos { ninety } else { sum };
    max_staleness.nanos >= smallest_max_staleness.nanos
}

/// A sum that no `Duration` holds counts as the longest one.
pub open spec fn no_longer(n: int) -> int { if n <= u128::MAX { n } else { u128::MAX as int } }

/// The read preference asks for no staleness below the least that is allowed. `staleness_allowed` of the standard, but for sums that no
/// `Duration` holds.
pub open spec fn staleness_ok(c: Criteria, limits: Limits) -> bool {
    c matches Criteria::Prefers(p) ==> (p.max_staleness matches Some(m) ==> m >= 90_000_000_000 && m >= no_longer(limits.heartbeat as int + 10_000_000_000))
}

impl TopologyDescription {
    pub open spec fn limits(&self) -> Limits {
        Limits { local_threshold: match self.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 }, heartbeat: heartbeat(self.heartbeat_freq) }
    }

    /// `filter_servers_by_selection_criteria`.
    // [port, T1] [port, T2]
    pub fn filter_servers_by_selection_criteria<'a, P: Predicate>(&'a self, selection_criteria: &SelectionCriteria<P>, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(), sound(self@),
        ensures lists(r@, self.servers@, sp::suitable(self@, avoided(deprioritized), selection_criteria@, self.limits())), once(r@),
    {
        let servers_matching_criteria = self.filter_servers_by_selection_criteria_inner(selection_criteria, deprioritized);
        let ghost all = self@.servers.dom();
        let ghost first = sp::suitable_among(self@, all.difference(avoided(deprioritized)), selection_criteria@, self.limits());
        proof { lists_empty(servers_matching_criteria@, self.servers@, first); }
        let some_deprioritized = match deprioritized { Some(d) => d.len() > 0, None => false };
        if servers_matching_criteria.len() == 0 && some_deprioritized {
            proof { assert(all.difference(avoided(None)) =~= all); }
            return self.filter_servers_by_selection_criteria_inner(selection_criteria, None);
        }
        proof {
            if servers_matching_criteria.len() == 0 {
                assert(avoided(deprioritized) =~= Set::<Addr>::empty()) by { assert forall|a: Addr| !(#[trigger] avoided(deprioritized).contains(a)) by { if let Some(d) = deprioritized { addrs_has(d@, a); } } }
                assert(all.difference(avoided(deprioritized)) =~= all);
            }
        }
        servers_matching_criteria
    }

    /// Every server is filed under its own address.
    pub open spec fn filed(&self) -> bool { self.servers.inv() && forall|a: Addr| #[trigger] self.servers@.contains_key(a) ==> self.servers@[a].address@ == a }

    /// The servers that are not deprioritized.
    // [port, T1] [port, T2] [port, T6]
    fn prioritized<'a>(&'a self, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(),
        ensures lists(r@, self.servers@, self@.servers.dom().difference(avoided(deprioritized))), once(r@),
    {
        let mut r: Vec<&'a ServerDescription> = Vec::new();
        let ghost mut at: Seq<int> = seq![];
        let mut i: usize = 0;
        let ghost es = self.servers.entries@;
        let ghost avoid = avoided(deprioritized);
        proof { self.servers.lemma_entries(); }
        while i < self.servers.entries.len()
            invariant
                i <= es.len(), es == self.servers.entries@, self.filed(), avoid == avoided(deprioritized),
                forall|j: int| 0 <= j < es.len() ==> self.servers@.contains_key((#[trigger] es[j]).0@) && self.servers@[es[j].0@] == es[j].1,
                forall|j: int| 0 <= j < r@.len() ==> self.servers@.contains_key((#[trigger] r@[j]).address@) && !avoid.contains(r@[j].address@) && *r@[j] == self.servers@[r@[j].address@],
                forall|j: int| 0 <= j < i && !avoid.contains((#[trigger] es[j]).0@) ==> exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == es[j].0@,
                picked_at(at, r@.len() as int, i as int), forall|k: int| 0 <= k < r@.len() ==> r@[k].address@ == es[#[trigger] at[k]].0@,
            decreases es.len() - i,
        {
            let ghost r0 = r@;
            let entry = &self.servers.entries[i];
            proof { assert(es[i as int] == *entry); assert(self.servers@.contains_key(entry.0@)); assert(entry.1.address@ == entry.0@); }
            let skip = match deprioritized { Some(d) => contains(d, &entry.0), None => false };
            if !skip {
                r.push(&entry.1);
                proof {
                    assert(r@[r0.len() as int].address@ == es[i as int].0@);
                    at = at.push(i as int);
                }
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 && !avoid.contains((#[trigger] es[j]).0@) implies exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == es[j].0@ by {
                    if j < i { let k = choose|k: int| 0 <= k < r0.len() && (#[trigger] r0[k]).address@ == es[j].0@; assert(r@[k] == r0[k]); }
                }
            }
            i += 1;
        }
        proof {
            self.servers.lemma_entries();
            still_once(es.map_values(|e: (ServerAddress, ServerDescription)| e.0@), r@, at);
            let s = self@.servers.dom().difference(avoid);
            assert forall|a: Addr| #[trigger] s.contains(a) implies exists|k: int| 0 <= k < r@.len() && (#[trigger] r@[k]).address@ == a by {
                assert(self.servers@.contains_key(a));
                let j = choose|j: int| 0 <= j < es.len() && (#[trigger] es[j]).0@ == a;
                assert(!avoid.contains(es[j].0@));
            }
        }
        r
    }

    // [port, T1] [port, T2]
    fn filter_servers_by_selection_criteria_inner<'a, P: Predicate>(&'a self, selection_criteria: &SelectionCriteria<P>, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(), sound(self@),
        ensures lists(r@, self.servers@, sp::suitable_among(self@, self@.servers.dom().difference(avoided(deprioritized)), selection_criteria@, self.limits())), once(r@),
    {
        let prioritized = self.prioritized(deprioritized);
        let ghost m = self.servers@;
        let ghost t = self@;
        let ghost among = t.servers.dom().difference(avoided(deprioritized));
        match selection_criteria {
            SelectionCriteria::ReadPreference(read_preference) => match self.topology_type {
                TopologyType::Unknown => Vec::new(),
                TopologyType::Single | TopologyType::LoadBalanced => prioritized,
                TopologyType::Sharded => self.of_type(&prioritized, ServerType::Mongos, Ghost(among)),
                TopologyType::ReplicaSetWithPrimary | TopologyType::ReplicaSetNoPrimary => self.filter_servers_in_replica_set(&prioritized, read_preference, Ghost(among)),
            },
            SelectionCriteria::Predicate(predicate) => {
                let ghost p = |a: Addr| (t.topology_type is Single || data_bearing(t.servers[a].server_type)) && predicate.says(a, t.servers[a]);
                let single = matches!(self.topology_type, TopologyType::Single);
                // If we're direct-connected or connected to a standalone, ignore whether the
                // single server in the topology is data-bearing.
                let r = filter(&prioritized, |s: &'a ServerDescription| -> (b: bool)
                    ensures b == ((single || data_bearing(s@.server_type)) && predicate.says(s.address@, s@))
                    { (single || s.server_type.is_data_bearing()) && predicate.call(s) }, Ghost(m), Ghost(among), Ghost(p));
                proof { assert(among.filter(p) =~= sp::suitable_among(t, among, selection_criteria@, self.limits())); }
                r
            }
        }
    }

    /// `filter(|sd| sd.server_type == server_type)`.
    // [port, T1] [port, T6]
    fn of_type<'a>(&'a self, servers: &Vec<&'a ServerDescription>, server_type: ServerType, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires lists(servers@, self.servers@, among),
        ensures lists(r@, self.servers@, sp::of_type(self@, among, server_type@)), once(servers@) ==> once(r@),
    {
        let ghost t = self@;
        filter(servers, |s: &'a ServerDescription| -> (b: bool)
            ensures b == (s@.server_type == server_type@)
            { same_type(s.server_type, server_type) }, Ghost(self.servers@), Ghost(among), Ghost(|a: Addr| t.servers[a].server_type == server_type@))
    }

    // [port, T1]
    fn filter_servers_in_replica_set<'a>(&'a self, servers: &Vec<&'a ServerDescription>, read_preference: &ReadPreference, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(), sound(self@), is_set(self@), lists(servers@, self.servers@, among),
        ensures lists(r@, self.servers@, sp::members(self@, among, read_preference@, self.limits())), once(servers@) ==> once(r@),
    {
        let ghost t = self@;
        let ghost m = self.servers@;
        let ghost secondary = sp::of_type(t, among, ServerType::RsSecondary@);
        let ghost eligible = sp::eligible(t, secondary, read_preference@, self.limits());
        match read_preference {
            ReadPreference::Primary => self.of_type(servers, ServerType::RsPrimary, Ghost(among)),
            ReadPreference::Secondary { .. } => {
                let secondaries = self.of_type(servers, ServerType::RsSecondary, Ghost(among));
                self.filter_servers_with_read_preference(secondaries, read_preference, Ghost(secondary))
            }
            ReadPreference::PrimaryPreferred { .. } => {
                let primary = self.of_type(servers, ServerType::RsPrimary, Ghost(among));
                proof { lists_empty(primary@, m, sp::of_type(t, among, ServerType::RsPrimary@)); }
                if primary.len() > 0 {
                    primary
                } else {
                    let secondaries = self.of_type(servers, ServerType::RsSecondary, Ghost(among));
                    self.filter_servers_with_read_preference(secondaries, read_preference, Ghost(secondary))
                }
            }
            ReadPreference::SecondaryPreferred { .. } => {
                let secondaries = self.of_type(servers, ServerType::RsSecondary, Ghost(among));
                let secondaries = self.filter_servers_with_read_preference(secondaries, read_preference, Ghost(secondary));
                proof { lists_empty(secondaries@, m, eligible); }
                if secondaries.len() > 0 {
                    secondaries
                } else {
                    self.of_type(servers, ServerType::RsPrimary, Ghost(among))
                }
            }
            ReadPreference::Nearest { .. } => {
                let ghost p = |a: Addr| t.servers[a].server_type is RsPrimary || t.servers[a].server_type is RsSecondary;
                let both = filter(servers, |s: &'a ServerDescription| -> (b: bool)
                    ensures b == (s@.server_type is RsPrimary || s@.server_type is RsSecondary)
                    { matches!(s.server_type, ServerType::RsPrimary | ServerType::RsSecondary) }, Ghost(m), Ghost(among), Ghost(p));
                self.filter_servers_with_read_preference(both, read_preference, Ghost(among.filter(p)))
            }
        }
    }

    /// `filter_servers_with_read_preference`, on servers that already have one of the types it asks for.
    // [port, T1] [port, T6]
    fn filter_servers_with_read_preference<'a>(&'a self, servers: Vec<&'a ServerDescription>, read_preference: &ReadPreference, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(), sound(self@), is_set(self@), lists(servers@, self.servers@, among),
        ensures lists(r@, self.servers@, sp::eligible(self@, among, read_preference@, self.limits())), once(servers@) ==> once(r@),
    {
        let mut servers = servers;
        if let Some(max_staleness) = read_preference.max_staleness() {
            // According to the spec, max staleness <= 0 is the same as no max staleness.
            if max_staleness.nanos > 0 {
                servers = self.filter_servers_by_max_staleness(&servers, max_staleness, Ghost(among));
            }
        }
        let ghost f = sp::fresh_enough(self@, among, read_preference@, self.limits());
        if let Some(options) = read_preference.options() {
            if let Some(tag_sets) = &options.tag_sets {
                return self.filter_servers_by_tag_sets(servers, tag_sets, Ghost(f));
            }
        }
        servers
    }

    // [port, T1] [port, T6]
    fn filter_servers_by_tag_sets<'a>(&'a self, servers: Vec<&'a ServerDescription>, tag_sets: &Vec<TagSet>, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires lists(servers@, self.servers@, among),
        ensures lists(r@, self.servers@, if tag_sets@.len() > 0 { sp::first_tagged(self@, among, sets(tag_sets@)) } else { among }), once(servers@) ==> once(r@),
    {
        if tag_sets.len() == 0 {
            return servers;
        }
        let ghost t = self@;
        let ghost all = sets(tag_sets@);
        let mut i: usize = 0;
        proof { assert(all.skip(0) =~= all); }
        while i < tag_sets.len()
            invariant
                i <= tag_sets@.len(), all == sets(tag_sets@), t == self@, lists(servers@, self.servers@, among),
                sp::first_tagged(t, among, all) == sp::first_tagged(t, among, all.skip(i as int)),
            decreases tag_sets@.len() - i,
        {
            let tag_set = &tag_sets[i];
            let ghost want = pairs(tag_set@);
            let ghost p = |a: Addr| sp::tagged(t.servers[a], want);
            proof { assert(all.skip(i as int)[0] == want); assert(all.skip(i as int).skip(1) =~= all.skip(i + 1)); }
            let hit = filter(&servers, |s: &'a ServerDescription| -> (b: bool)
                ensures b == sp::tagged(s@, pairs(tag_set@))
                { s.matches_tag_set(tag_set) }, Ghost(self.servers@), Ghost(among), Ghost(p));
            proof {
                lists_empty(hit@, self.servers@, among.filter(p));
                assert(among.filter(p) =~= among.filter(|a: Addr| sp::tagged(t.servers[a], all.skip(i as int)[0])));
            }
            if hit.len() > 0 {
                return hit;
            }
            i += 1;
        }
        proof { assert(all.skip(i as int).len() == 0); }
        Vec::new()
    }

    // [port, T1] [port, T6]
    fn filter_servers_by_max_staleness<'a>(&'a self, servers: &Vec<&'a ServerDescription>, max_staleness: Duration, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires self.filed(), sound(self@), is_set(self@), lists(servers@, self.servers@, among), max_staleness.nanos > 0,
        ensures lists(r@, self.servers@, among.filter(|a: Addr| sp::fresh(self@, self@.servers[a], self.limits(), max_staleness.nanos as nat))), once(servers@) ==> once(r@),
    {
        let ghost t = self@;
        let ghost m = self.servers@;
        let ghost limits = self.limits();
        let ghost max = max_staleness.nanos as nat;
        let ghost p = |a: Addr| sp::fresh(t, t.servers[a], limits, max);
        // [fix F4] 128-bit arithmetic: a server may report any 64-bit lastWriteDate
        let max_staleness_ms = max_staleness.as_millis() as i128;
        let heartbeat_frequency = self.heartbeat_frequency().as_millis() as i128;
        let r = match self.primary() {
            Some(primary) => {
                let ghost at = choose|a: Addr| #[trigger] m.contains_key(a) && m[a] == *primary;
                proof {
                    assert(t.servers.contains_key(at));
                    assert forall|a: Addr| #[trigger] p(a) == sp::at_most(sp::staleness_with(t.servers[a], primary@, sp::millis(limits.heartbeat)), max) by {
                        assert(has_primary(t));
                        if p(a) {
                            let q = choose|q: Addr| #[trigger] t.servers.contains_key(q) && t.servers[q].server_type is RsPrimary && sp::at_most(sp::staleness_with(t.servers[a], t.servers[q], sp::millis(limits.heartbeat)), max);
                            assert(q == at);
                        }
                    }
                }
                let primary_lag = lag(primary);
                filter(servers, |s: &'a ServerDescription| -> (b: bool)
                    ensures b == sp::at_most(sp::staleness_with(s@, primary@, sp::millis(limits.heartbeat)), max)
                    {
                        match (lag(s), primary_lag) { (Some(x), Some(y)) => x - y + heartbeat_frequency <= max_staleness_ms, _ => false }
                    }, Ghost(m), Ghost(among), Ghost(p))
            }
            None => {
                let max_write_date = self.max_write_date();
                match max_write_date {
                    None => {
                        proof { assert(among.filter(p) =~= among); }
                        servers.clone()
                    }
                    Some(max_write_date) => {
                        proof {
                            assert forall|a: Addr| #[trigger] p(a) == sp::at_most(sp::staleness_without(t.servers[a], max_write_date as int, sp::millis(limits.heartbeat)), max) by {
                                assert(sp::greatest_write(t, max_write_date as int));
                                assert(forall|x: int| #[trigger] sp::greatest_write(t, x) ==> x == max_write_date);
                            }
                        }
                        filter(servers, |s: &'a ServerDescription| -> (b: bool)
                            ensures b == sp::at_most(sp::staleness_without(s@, max_write_date as int, sp::millis(limits.heartbeat)), max)
                            {
                                match s.last_write_date() { Ok(Some(w)) => max_write_date as i128 - w as i128 + heartbeat_frequency <= max_staleness_ms, _ => false }
                            }, Ghost(m), Ghost(among), Ghost(p))
                    }
                }
            }
        };
        proof { assert(among.filter(p) =~= among.filter(|a: Addr| sp::fresh(self@, self@.servers[a], self.limits(), max_staleness.nanos as nat))); }
        r
    }

    /// The greatest last write date of a secondary.
    // [port, T1] [port, T6]
    fn max_write_date(&self) -> (r: Option<i64>)
        requires self.filed(),
        ensures match r { Some(x) => sp::greatest_write(self@, x as int), None => forall|x: int| !#[trigger] sp::greatest_write(self@, x) },
    {
        let mut best: Option<i64> = None;
        let mut i: usize = 0;
        let ghost es = self.servers.entries@;
        let ghost t = self@;
        while i < self.servers.entries.len()
            invariant
                i <= es.len(), es == self.servers.entries@,
                match best {
                    None => forall|j: int| 0 <= j < i && (#[trigger] es[j]).1@.server_type is RsSecondary ==> sp::last_write(es[j].1@) is None,
                    Some(x) => {
                        &&& exists|j: int| 0 <= j < i && (#[trigger] es[j]).1@.server_type is RsSecondary && sp::last_write(es[j].1@) == Some(x as int)
                        &&& forall|j: int| 0 <= j < i && (#[trigger] es[j]).1@.server_type is RsSecondary && sp::last_write(es[j].1@) is Some ==> sp::last_write(es[j].1@)->0 <= x
                    },
                },
            decreases es.len() - i,
        {
            let server = &self.servers.entries[i].1;
            proof { assert(es[i as int].1 == *server); }
            if matches!(server.server_type, ServerType::RsSecondary) {
                if let Ok(Some(w)) = server.last_write_date() {
                    best = match best { None => Some(w), Some(x) => Some(if w > x { w } else { x }) };
                }
            }
            i += 1;
        }
        proof {
            self.servers.lemma_entries();
            assert forall|a: Addr| #[trigger] t.servers.contains_key(a) implies exists|j: int| 0 <= j < es.len() && (#[trigger] es[j]).0@ == a && es[j].1@ == t.servers[a] by {
                assert(self.servers@.contains_key(a));
                let j = choose|j: int| 0 <= j < es.len() && (#[trigger] es[j]).0@ == a;
                assert(es[j].1@ == t.servers[a]);
            }
            if let Some(x) = best {
                let j = choose|j: int| 0 <= j < i && (#[trigger] es[j]).1@.server_type is RsSecondary && sp::last_write(es[j].1@) == Some(x as int);
                assert(t.servers.contains_key(es[j].0@));
            }
        }
        best
    }

    /// `retain_servers_within_latency_window`.
    // [port, T1] [port, T3]
    #[verifier::spinoff_prover]
    pub fn retain_servers_within_latency_window<'a>(&'a self, suitable_servers: Vec<&'a ServerDescription>, Ghost(among): Ghost<Set<Addr>>) -> (r: Vec<&'a ServerDescription>)
        requires lists(suitable_servers@, self.servers@, among),
        ensures lists(r@, self.servers@, sp::in_window(self@, among, self.limits())), once(suitable_servers@) ==> once(r@),
    {
        let ghost t = self@;
        let ghost m = self.servers@;
        let ghost limits = self.limits();
        let ghost v = suitable_servers@;
        let mut shortest_average_rtt: Option<Duration> = None;
        let mut i: usize = 0;
        while i < suitable_servers.len()
            invariant
                i <= v.len(), v == suitable_servers@,
                match shortest_average_rtt {
                    None => forall|j: int| 0 <= j < i ==> (#[trigger] v[j])@.rtt is None,
                    Some(x) => {
                        &&& exists|j: int| 0 <= j < i && (#[trigger] v[j])@.rtt == Some(x.nanos as nat)
                        &&& forall|j: int| 0 <= j < i && (#[trigger] v[j])@.rtt is Some ==> x.nanos <= v[j]@.rtt->0
                    },
                },
            decreases v.len() - i,
        {
            let server_desc = suitable_servers[i];
            proof { assert(v[i as int] == server_desc); }
            if let Some(curr) = server_desc.average_round_trip_time {
                shortest_average_rtt = match shortest_average_rtt { None => Some(curr), Some(prev) => Some(if prev.nanos <= curr.nanos { prev } else { curr }) };
            }
            i += 1;
        }

        let local_threshold = match self.local_threshold { Some(d) => d, None => Duration::from_millis(DEFAULT_LOCAL_THRESHOLD_MILLIS) };
        let max_rtt_within_window = match shortest_average_rtt { Some(rtt) => rtt.plus(local_threshold), None => Duration::MAX };

        let ghost p = |a: Addr| match t.servers[a].rtt {
            None => t.servers[a].server_type is LoadBalancer,
            Some(r) => forall|b: Addr| #[trigger] among.contains(b) && t.servers[b].rtt is Some ==> r <= t.servers[b].rtt->0 + limits.local_threshold,
        };
        proof {
            assert forall|a: Addr| among.contains(a) && (#[trigger] t.servers[a]).rtt is Some implies p(a) == (t.servers[a].rtt->0 <= max_rtt_within_window.nanos) by {
                let j = choose|j: int| 0 <= j < v.len() && (#[trigger] v[j]).address@ == a;
                assert(v[j]@ == t.servers[a]);
                let x = shortest_average_rtt->0;
                let k = choose|k: int| 0 <= k < v.len() && (#[trigger] v[k])@.rtt == Some(x.nanos as nat);
                assert(among.contains(v[k].address@) && t.servers[v[k].address@] == v[k]@);
                if t.servers[a].rtt->0 <= max_rtt_within_window.nanos {
                    assert forall|b: Addr| #[trigger] among.contains(b) && t.servers[b].rtt is Some implies t.servers[a].rtt->0 <= t.servers[b].rtt->0 + limits.local_threshold by {
                        let q = choose|q: int| 0 <= q < v.len() && (#[trigger] v[q]).address@ == b;
                        assert(v[q]@ == t.servers[b]);
                    }
                }
            }
        }
        let r = filter(&suitable_servers, |s: &'a ServerDescription| -> (b: bool)
            ensures b == match s@.rtt { Some(x) => x <= max_rtt_within_window.nanos, None => s@.server_type is LoadBalancer }
            {
                match s.average_round_trip_time {
                    Some(server_rtt) => server_rtt.nanos <= max_rtt_within_window.nanos,
                    // SDAM isn't performed with a load balanced topology, so the load balancer won't
                    // have an RTT. Instead, we just select it.
                    None => matches!(s.server_type, ServerType::LoadBalancer),
                }
            }, Ghost(m), Ghost(among), Ghost(p));
        proof { assert(among.filter(p) =~= sp::in_window(t, among, limits)); }
        r
    }
}

/// `last_update_time - last_write_date`, in milliseconds. [fix F4] In 128 bits.
// [port, T6]
fn lag(server: &ServerDescription) -> (r: Option<i128>)
    ensures match r { Some(x) => sp::lag(server@) == Some(x as int) && -0x1_0000_0000_0000_0000 < x < 0x1_0000_0000_0000_0000, None => sp::lag(server@) is None },
{
    match (server.last_update_time, server.last_write_date()) { (Some(u), Ok(Some(w))) => Some(u as i128 - w as i128), _ => None }
}

// [port, T6]
fn same_type(a: ServerType, b: ServerType) -> (r: bool)
    ensures r == (a@ == b@),
{
    match (a, b) {
        (ServerType::Standalone, ServerType::Standalone) | (ServerType::Mongos, ServerType::Mongos) | (ServerType::RsPrimary, ServerType::RsPrimary)
        | (ServerType::RsSecondary, ServerType::RsSecondary) | (ServerType::RsArbiter, ServerType::RsArbiter) | (ServerType::RsOther, ServerType::RsOther)
        | (ServerType::RsGhost, ServerType::RsGhost) | (ServerType::LoadBalancer, ServerType::LoadBalancer) | (ServerType::Unknown, ServerType::Unknown) => true,
        _ => false,
    }
}

/// `attempt_to_select_server`.
// [port, T1] [port, T2] [port, T4] [port, T5]
pub fn attempt_to_select_server<'a, H: Host, S: ServerHandle, P: Predicate>(
    host: &mut H, criteria: &SelectionCriteria<P>, topology_description: &TopologyDescription, servers: &'a AddressMap<S>, deprioritized: Option<&Vec<ServerAddress>>,
) -> (r: Result<Option<SelectedServer<'a, S>>, SelectionError>)
    requires topology_description.filed(), sound(topology_description@), servers.inv(),
    ensures asked_more(old(host), host), host.questions() <= old(host).questions() + 1, ({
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
    if let Some(error) = &topology_description.compatibility_error {
        return Err(SelectionError::Incompatible(error.clone()));
    }
    if topology_description.is_replica_set() {
        if let SelectionCriteria::ReadPreference(read_preference) = criteria {
            if let Some(max_staleness) = read_preference.max_staleness() {
                if !verify_max_staleness(max_staleness, topology_description.heartbeat_frequency()) { return Err(SelectionError::MaxStalenessTooSmall); }
            }
        }
    }

    let ghost suitable = sp::suitable(topology_description@, avoided(deprioritized), criteria@, topology_description.limits());
    let ghost choices = sp::choices(topology_description@, avoided(deprioritized), criteria@, topology_description.limits());
    let servers_matching_criteria = topology_description.filter_servers_by_selection_criteria(criteria, deprioritized);
    let in_window = topology_description.retain_servers_within_latency_window(servers_matching_criteria, Ghost(suitable));

    let mut in_window_servers: Vec<(&'a S, Ghost<Addr>)> = Vec::new();
    let mut i: usize = 0;
    let ghost v = in_window@;
    while i < in_window.len()
        invariant
            i <= v.len(), v == in_window@, servers.inv(), lists(v, topology_description.servers@, choices),
            forall|j: int| 0 <= j < in_window_servers@.len() ==> choices.contains((#[trigger] in_window_servers@[j]).1@)
                && servers@.contains_key(in_window_servers@[j].1@) && servers@[in_window_servers@[j].1@] == *in_window_servers@[j].0,
            in_window_servers@.len() == 0 ==> forall|j: int| 0 <= j < i ==> !servers@.contains_key((#[trigger] v[j]).address@),
        decreases v.len() - i,
    {
        proof { assert(choices.contains(v[i as int].address@)); }
        if let Some(server) = servers.get(&in_window[i].address) {
            in_window_servers.push((server, Ghost(v[i as int].address@)));
        }
        i += 1;
    }

    if in_window_servers.len() == 0 {
        proof {
            assert forall|a: Addr| #[trigger] choices.contains(a) implies !servers@.contains_key(a) by {
                let j = choose|j: int| 0 <= j < v.len() && (#[trigger] v[j]).address@ == a;
            }
        }
        return Ok(None);
    }
    let selected = if in_window_servers.len() < 2 {
        0
    } else {
        let two = host.choose_n(in_window_servers.len(), 2, Ghost(in_window_servers@.map_values(|s: (&'a S, Ghost<Addr>)| s.1@)));
        let x = two[0];
        let y = two[1];
        if in_window_servers[y].0.operation_count() < in_window_servers[x].0.operation_count() { y } else { x }
    };
    let ghost picked = in_window_servers@[selected as int];
    let s = in_window_servers[selected];
    Ok(Some(SelectedServer::new(s.0, Ghost(picked.1@))))
}

} // verus!
