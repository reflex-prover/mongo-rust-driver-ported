//! The port against the unmodified driver (through access.rs) on random histories, and against the specification's own test files.
//!
//! After every step the two descriptions must be equal, field by field. They may differ only where one of the port's fixes applies, which
//! `fixed` decides from upstream's own state and the step, without looking at the port. Then the history ends, and the fix is counted.
//! Every fix that can show up here must have shown up.
//!
//! SDAM_CASES: histories (default 20000). SDAM_SEED.
use mongodb::reflex_access as up;
use sdam_port::ports::sdam as port;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use up::{address_name, Address, Criteria, Description, Hello, Options, Step, Upstream};
use vstd::prelude::{Ghost, Seq};

use port::hello::{HelloCommandResponse, HelloReply, ServerType};
use port::server::{CompatibilityError, ServerDescription};
use port::server_selection::{Predicate, ReadPreference, ReadPreferenceOptions, SelectionCriteria, SelectionError, ServerHandle};
use port::topology::{ClientOptions, TopologyDescription, TopologyType, TransactionSupportStatus};
use port::types::{AddressMap, ClusterTime, Duration, Error, ErrorKind, Host, ObjectId, ServerAddress, TopologyVersion};
use port::worker::{UpdateMessage, Worker};

// ---- random choices

struct Rng(u64);
impl Rng {
    /// Well mixed from two numbers (splitmix64).
    fn of(seed: u64, i: u64) -> Rng {
        let mut z = seed.wrapping_add(i.wrapping_add(1).wrapping_mul(0x9E3779B97F4A7C15));
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        Rng((z ^ (z >> 31)) | 1)
    }
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
    fn one_in(&mut self, n: u64) -> bool { self.below(n) == 0 }
    fn pick<T: Clone>(&mut self, v: &[T]) -> T { v[self.below(v.len() as u64) as usize].clone() }
}

// ---- the host

struct Surroundings { now: Cell<i64>, random: Cell<u64> }
impl Host for Surroundings {
    // specification functions: never called
    fn names(&self) -> sdam_port::protocol::Sdam::table::Names { unreachable!() }
    fn told(&self) -> Seq<sdam_port::protocol::Sdam::table::Told> { unreachable!() }
    fn questions(&self) -> vstd::prelude::nat { unreachable!() }
    fn to_lowercase(&mut self, s: &str) -> String { s.to_lowercase() }
    fn parse(&mut self, s: &str) -> Option<ServerAddress> { up::parse(s).map(|a| address(&a)) }
    fn now(&mut self) -> i64 { self.now.get() }
    fn choose_n(&mut self, len: usize, n: usize, _: Ghost<Seq<sdam_port::protocol::Sdam::hello::Addr>>) -> Vec<usize> {
        let mut r = Rng(self.random.get());
        let mut all: Vec<usize> = (0..len).collect();
        let mut out = vec![];
        while out.len() < n && !all.is_empty() { let i = r.below(all.len() as u64) as usize; out.push(all.swap_remove(i)); }
        self.random.set(r.next() | 1);
        out
    }
}

// ---- between the two

fn address(a: &Address) -> ServerAddress {
    match a { Address::Tcp(h, p) => ServerAddress::Tcp { host: h.clone(), port: *p }, Address::Unix(p) => ServerAddress::Unix { path: p.clone() } }
}
fn name(a: &ServerAddress) -> String {
    match a { ServerAddress::Tcp { host, port } => address_name(&Address::Tcp(host.clone(), *port)), ServerAddress::Unix { path } => address_name(&Address::Unix(path.clone())) }
}
fn version(v: &up::Version) -> TopologyVersion { TopologyVersion { process_id: ObjectId { bytes: v.0 }, counter: v.1 } }
fn version_back(v: &TopologyVersion) -> up::Version { (v.process_id.bytes, v.counter) }
fn time(t: &(u32, u32, Vec<u8>)) -> ClusterTime { ClusterTime { time: t.0, increment: t.1, signature: t.2.clone() } }
fn time_back(t: &ClusterTime) -> (u32, u32, Vec<u8>) { (t.time, t.increment, t.signature.clone()) }

fn reply(h: &Hello) -> HelloReply {
    HelloReply {
        cluster_time: h.cluster_time.as_ref().map(time),
        command_response: HelloCommandResponse {
            is_writable_primary: h.is_writable_primary, is_master: h.is_master, hosts: h.hosts.clone(), passives: h.passives.clone(), arbiters: h.arbiters.clone(),
            msg: h.msg.clone(), me: h.me.clone(), set_name: h.set_name.clone(), set_version: h.set_version, election_id: h.election_id.map(|bytes| ObjectId { bytes }),
            secondary: h.secondary, arbiter_only: h.arbiter_only, hidden: h.hidden, is_replica_set: h.is_replica_set, logical_session_timeout_minutes: h.timeout_minutes,
            last_write: h.last_write, min_wire_version: h.min_wire, max_wire_version: h.max_wire, tags: h.tags.clone().map(|t| t.into_iter().collect()),
            topology_version: h.version.as_ref().map(version),
        },
    }
}
fn hello_back(r: &HelloReply) -> Hello {
    let c = &r.command_response;
    Hello {
        is_writable_primary: c.is_writable_primary, is_master: c.is_master, hosts: c.hosts.clone(), passives: c.passives.clone(), arbiters: c.arbiters.clone(),
        msg: c.msg.clone(), me: c.me.clone(), set_name: c.set_name.clone(), set_version: c.set_version, election_id: c.election_id.as_ref().map(|i| i.bytes),
        secondary: c.secondary, arbiter_only: c.arbiter_only, hidden: c.hidden, is_replica_set: c.is_replica_set, timeout_minutes: c.logical_session_timeout_minutes,
        last_write: c.last_write, min_wire: c.min_wire_version, max_wire: c.max_wire_version, tags: c.tags.clone().map(|t| t.into_iter().collect()),
        version: c.topology_version.as_ref().map(version_back), cluster_time: r.cluster_time.as_ref().map(time_back),
    }
}

fn type_name(t: ServerType) -> &'static str {
    match t {
        ServerType::Standalone => "Standalone", ServerType::Mongos => "Mongos", ServerType::RsPrimary => "RSPrimary", ServerType::RsSecondary => "RSSecondary",
        ServerType::RsArbiter => "RSArbiter", ServerType::RsOther => "RSOther", ServerType::RsGhost => "RSGhost", ServerType::LoadBalancer => "LoadBalancer",
        ServerType::Unknown => "Unknown",
    }
}
fn type_named(s: &str) -> ServerType {
    match s {
        "Standalone" => ServerType::Standalone, "Mongos" => ServerType::Mongos, "RSPrimary" => ServerType::RsPrimary, "RSSecondary" => ServerType::RsSecondary,
        "RSArbiter" => ServerType::RsArbiter, "RSOther" => ServerType::RsOther, "RSGhost" => ServerType::RsGhost, "LoadBalancer" => ServerType::LoadBalancer,
        // the specification's name for an Unknown server that some primary listed as `primary`
        "Unknown" | "PossiblePrimary" => ServerType::Unknown,
        s => panic!("server type {s}"),
    }
}
fn topology_name(t: TopologyType) -> &'static str {
    match t {
        TopologyType::Single => "Single", TopologyType::ReplicaSetNoPrimary => "ReplicaSetNoPrimary", TopologyType::ReplicaSetWithPrimary => "ReplicaSetWithPrimary",
        TopologyType::Sharded => "Sharded", TopologyType::LoadBalanced => "LoadBalanced", TopologyType::Unknown => "Unknown",
    }
}
fn topology_named(s: &str) -> TopologyType {
    match s {
        "Single" => TopologyType::Single, "ReplicaSetNoPrimary" => TopologyType::ReplicaSetNoPrimary, "ReplicaSetWithPrimary" => TopologyType::ReplicaSetWithPrimary,
        "Sharded" => TopologyType::Sharded, "LoadBalanced" => TopologyType::LoadBalanced, "Unknown" => TopologyType::Unknown,
        s => panic!("topology type {s}"),
    }
}
fn kind_name(k: ErrorKind) -> String {
    if let ErrorKind::Reported(n) = k { return format!("Reported {n}"); }
    match k {
        ErrorKind::StalePrimary => "StalePrimary", ErrorKind::NewerPrimary => "NewerPrimary", ErrorKind::SetNameMismatch => "SetNameMismatch",
        ErrorKind::InvalidAddress => "InvalidAddress", ErrorKind::Internal => "Internal", ErrorKind::Reported(_) => unreachable!(),
    }.into()
}

/// The driver's message with the port's facts.
fn blame(e: &CompatibilityError) -> String {
    let shown = |a: &ServerAddress| up::shown(&match a { ServerAddress::Tcp { host, port } => Address::Tcp(host.clone(), *port), ServerAddress::Unix { path } => Address::Unix(path.clone()) });
    match e {
        CompatibilityError::ServerTooNew { address, min_wire_version } =>
            format!("Server at {} requires wire version {min_wire_version}, but this version of the MongoDB Rust driver only supports up to 29", shown(address)),
        CompatibilityError::ServerTooOld { address, max_wire_version } =>
            format!("Server at {} reports wire version {max_wire_version}, but this version of the MongoDB Rust driver requires at least 9 (MongoDB 4.4).", shown(address)),
    }
}

fn describe(d: &TopologyDescription) -> Description {
    let mut servers = BTreeMap::new();
    for (a, s) in &d.servers.entries {
        let hello = match &s.reply { Ok(Some(r)) => Some(hello_back(r)), _ => None };
        let old = servers.insert(name(a), up::Server {
            address: name(&s.address),
            server_type: type_name(s.server_type).into(),
            rtt_nanos: s.average_round_trip_time.as_ref().map(|t| t.nanos),
            updated: s.last_update_time.map(|t| if hello.is_some() { t } else { 0 }),
            hello,
            error: s.reply.as_ref().err().map(|e| (kind_name(e.kind), e.topology_version.as_ref().map(version_back))),
        });
        assert!(old.is_none(), "an address twice");
    }
    Description {
        topology_type: topology_name(d.topology_type).into(),
        single_seed: d.single_seed,
        set_name: d.set_name.clone(),
        max_set_version: d.max_set_version,
        max_election_id: d.max_election_id.as_ref().map(|i| i.bytes),
        incompatible: d.compatibility_error.as_ref().map(blame),
        timeout_nanos: d.logical_session_timeout.as_ref().map(|t| t.nanos),
        transactions: match d.transaction_support_status {
            TransactionSupportStatus::Undetermined => "Undetermined", TransactionSupportStatus::Unsupported => "Unsupported", TransactionSupportStatus::Supported => "Supported",
        }.into(),
        cluster_time: d.cluster_time.as_ref().map(time_back),
        servers,
    }
}

fn millis(m: u64) -> Duration { Duration { nanos: m as u128 * 1_000_000 } }

fn client_options(o: &Options) -> ClientOptions {
    ClientOptions {
        hosts: o.hosts.iter().map(address).collect(), direct_connection: o.direct, load_balanced: o.balanced, repl_set_name: o.set_name.clone(),
        local_threshold: o.threshold_millis.map(millis), heartbeat_freq: o.heartbeat_millis.map(millis), srv_max_hosts: o.max_hosts,
    }
}

struct Slower(u128);
impl Predicate for Slower {
    // specification functions: never called
    fn says(&self, _: sdam_port::protocol::Sdam::hello::Addr, _: sdam_port::protocol::Sdam::table::Server) -> bool { unreachable!() }
    fn call(&self, s: &ServerDescription) -> bool { s.average_round_trip_time.as_ref().is_some_and(|r| r.nanos > self.0) }
}

fn criteria(c: &Criteria) -> SelectionCriteria<Slower> {
    match c {
        Criteria::Prefers { mode, tag_sets, max_staleness_millis, options } => {
            let options = options.then(|| ReadPreferenceOptions {
                tag_sets: tag_sets.clone().map(|s| s.into_iter().map(|t| t.into_iter().collect()).collect()),
                max_staleness: max_staleness_millis.map(millis),
            });
            SelectionCriteria::ReadPreference(match mode {
                0 => ReadPreference::Primary, 1 => ReadPreference::Secondary { options }, 2 => ReadPreference::PrimaryPreferred { options },
                3 => ReadPreference::SecondaryPreferred { options }, _ => ReadPreference::Nearest { options },
            })
        }
        Criteria::Slower(n) => SelectionCriteria::Predicate(Slower(*n as u128)),
    }
}

/// A connection pool: its server, and the operations that use it.
struct Pool { at: String, count: Cell<u32> }
impl ServerHandle for Pool {
    fn operation_count(&self) -> u32 { self.count.get() }
    fn increment_operation_count(&self) { self.count.set(self.count.get() + 1) }
}

// ---- where a fix applies

fn is_primary(h: &Hello) -> bool { up::server_type(h) == "RSPrimary" }

/// What the rule for wire version 17 on, and the one before, make of a primary: stale, or else the new (electionId, setVersion).
type Newest = (Option<[u8; 12]>, Option<i32>);
fn modern(h: &Hello, max: Newest) -> Option<Newest> {
    let new = (h.election_id, h.set_version);
    if new < max { None } else { Some(new) }
}
fn legacy(h: &Hello, max: Newest) -> Option<Newest> {
    if let (Some(v), Some(e), (Some(me), Some(mv))) = (h.set_version, h.election_id, max) {
        if (v, e) < (mv, me) { return None; }
    }
    let election = if h.set_version.is_some() && h.election_id.is_some() { h.election_id } else { max.0 };
    Some((election, h.set_version.max(max.1)))
}

/// The fix that applies to this step from upstream's state `d`, and what else it says of the port's result.
fn fixed(d: &Description, s: &Step) -> Vec<&'static str> {
    let mut out = vec![];
    let Step::Hello { at, hello: h, .. } = s else { return out };
    let at = lower(at);
    if h.is_master == Some(true) && h.is_writable_primary == Some(false) { out.push("F7"); }
    if h.max_wire >= Some(17) && is_primary(h) && modern(h, (d.max_election_id, d.max_set_version)) != legacy(h, (d.max_election_id, d.max_set_version)) { out.push("F1"); }
    if d.topology_type == "ReplicaSetWithPrimary"
        && d.servers.contains_key(&at) && d.servers.iter().all(|(a, s)| *a == at || s.server_type != "RSPrimary")
        && ["RSSecondary", "RSArbiter", "RSOther"].contains(&&*up::server_type(h)) { out.push("F2"); }
    out
}

fn lower(a: &Address) -> String { match a { Address::Tcp(h, p) => address_name(&Address::Tcp(h.to_lowercase(), *p)), a => address_name(a) } }

// ---- the histories

fn some<T>(r: &mut Rng, of: u64, f: impl FnOnce(&mut Rng) -> T) -> Option<T> { if r.one_in(of) { None } else { Some(f(r)) } }

const HOSTS: [&str; 5] = ["a:1", "b:1", "c", "d:1", "[::1]:5"];
fn host(r: &mut Rng) -> String {
    match r.below(60) {
        0 => r.pick(&["", ":", "x:0", "[::1", "a:1:2"]).into(),
        1..=5 => r.pick(&HOSTS).to_uppercase(),
        6 => "c:27017".into(),
        7 => "/tmp/M.sock".into(),
        _ => r.pick(&HOSTS).into(),
    }
}
fn hosts(r: &mut Rng) -> Vec<String> {
    if r.one_in(3) { return HOSTS.iter().map(|s| s.to_string()).collect(); }
    let n = r.below(5);
    (0..n).map(|_| host(r)).collect()
}
fn election(r: &mut Rng) -> [u8; 12] { let mut e = [0; 12]; e[r.pick(&[0, 7, 11])] = r.pick(&[1, 2, 200]); e }
fn topology_version(r: &mut Rng) -> up::Version { let mut p = [0; 12]; p[0] = r.below(2) as u8; (p, r.below(4) as i64) }
fn cluster_time(r: &mut Rng) -> (u32, u32, Vec<u8>) { (r.below(4) as u32, r.below(4) as u32, vec![r.below(3) as u8]) }
fn tags(r: &mut Rng) -> BTreeMap<String, String> {
    let mut t = BTreeMap::new();
    if r.one_in(2) { t.insert("dc".into(), r.pick(&["ny", "sf"]).into()); }
    if r.one_in(2) { t.insert("disk".into(), r.pick(&["ssd", "hdd"]).into()); }
    t
}

/// A reply. `steady`: one that a member of a healthy replica set gives; it takes a history far.
fn hello(r: &mut Rng, at: &Address, steady: bool) -> Hello {
    let role = r.below(if steady { 5 } else { 12 });
    let mut h = Hello { min_wire: Some(r.pick(&[0, 9])), max_wire: Some(r.pick(&[9, 13, 17, 21, 25])), ..Default::default() };
    let member = |h: &mut Hello, r: &mut Rng| {
        h.set_name = Some("rs".into());
        h.set_version = some(r, 6, |r| r.below(3) as i32 + 1);
        h.hosts = Some(HOSTS.iter().map(|s| s.to_string()).collect());
        if let (Address::Tcp(host, port), false) = (at, r.one_in(12)) { h.me = Some(format!("{}:{}", if host.contains(':') { format!("[{host}]") } else { host.clone() }, port.unwrap_or(27017))); }
    };
    match role {
        0 | 1 => { member(&mut h, r); h.is_writable_primary = Some(true); h.election_id = some(r, 6, election); }
        2 | 3 => { member(&mut h, r); h.is_writable_primary = Some(false); h.secondary = Some(true); }
        4 => { member(&mut h, r); h.arbiter_only = Some(true); }
        5 => { h.msg = Some("isdbgrid".into()); }
        6 => { h.is_writable_primary = Some(true); }
        7 => { h.is_replica_set = Some(true); }
        _ => {
            h.is_writable_primary = some(r, 2, |r| r.one_in(2));
            h.is_master = some(r, 2, |r| r.one_in(2));
            h.hosts = some(r, 4, hosts);
            h.passives = some(r, 2, hosts);
            h.arbiters = some(r, 2, hosts);
            h.msg = some(r, 6, |r| r.pick(&["isdbgrid", "other"]).into()).filter(|m: &String| m == "other" || r.one_in(5));
            h.me = some(r, 2, host);
            h.set_name = some(r, 8, |r| r.pick(&["rs", "rs", "rs", "other"]).into());
            h.set_version = some(r, 3, |r| r.below(3) as i32 + 1);
            h.election_id = some(r, 3, election);
            h.secondary = some(r, 2, |r| r.one_in(2));
            h.arbiter_only = some(r, 2, |r| r.one_in(2));
            h.hidden = some(r, 2, |r| r.one_in(3));
            h.is_replica_set = some(r, 2, |r| r.one_in(2));
            h.min_wire = some(r, 5, |r| r.pick(&[0, 9, 29, 30]));
            h.max_wire = some(r, 5, |r| r.pick(&[0, 8, 9, 16, 17, 25]));
        }
    }
    if r.one_in(15) { h.set_name = h.set_name.map(|_| "other".into()); }
    if r.one_in(10) { h.passives = Some(hosts(r)); }
    h.timeout_minutes = some(r, 4, |r| r.pick(&[0, 1, 30, 31, u64::MAX / 60]));
    h.last_write = some(r, 5, |r| 1_000_000 + r.below(300) as i64 * 1000);
    h.tags = some(r, 4, tags);
    h.version = some(r, 2, topology_version);
    h.cluster_time = some(r, 2, cluster_time);
    h
}

fn seeds(r: &mut Rng) -> Vec<Address> {
    let n = r.below(5) + 1;
    (0..n).map(|_| {
        let mut a = up::parse(&r.pick(&HOSTS)).unwrap();
        if let Address::Tcp(h, _) = &mut a { if r.one_in(60) { *h = h.to_uppercase(); } }
        a
    }).collect()
}

fn options(r: &mut Rng) -> Options {
    let balanced = r.one_in(20);
    Options {
        hosts: if balanced || r.one_in(6) { vec![up::parse("a:1").unwrap()] } else { seeds(r) },
        direct: some(r, 2, |r| r.one_in(8)),
        balanced: if balanced { Some(true) } else { some(r, 2, |_| false) },
        set_name: if r.one_in(2) { Some("rs".into()) } else { None },
        threshold_millis: some(r, 2, |r| r.pick(&[0, 5, 1000])),
        heartbeat_millis: some(r, 2, |r| r.pick(&[500, 10_000, 100_000])),
        max_hosts: some(r, 2, |r| r.below(5) as u32),
    }
}

fn step(r: &mut Rng, steady: bool) -> Step {
    let mut at = up::parse(&r.pick(&HOSTS)).unwrap();
    if let Address::Tcp(h, _) = &mut at { if r.one_in(10) { *h = h.to_uppercase(); } }
    match r.below(20) {
        0 | 1 => Step::Failed { at, error: r.below(1000), version: some(r, 2, topology_version) },
        2 => Step::Sync((0..r.below(6)).map(|_| up::parse(&r.pick(&["a:1", "b:1", "c", "d:1", "e:1", "f:1"])).unwrap()).collect()),
        3 => { let (t, i, s) = cluster_time(r); Step::Time(t, i, s) }
        _ => Step::Hello { hello: hello(r, &at, steady), at, rtt_nanos: r.pick(&[0, 1_000_000, 5_000_000, 6_000_000, 16_000_000, 2_000_000_000]), now: 1_000_000 + r.below(300) as i64 * 1000 },
    }
}

fn selection(r: &mut Rng) -> Criteria {
    if r.one_in(8) { return Criteria::Slower(r.pick(&[0, 5_000_000])); }
    Criteria::Prefers {
        mode: r.below(5) as u8,
        tag_sets: some(r, 2, |r| (0..r.below(4)).map(|_| tags(r)).collect()),
        max_staleness_millis: some(r, 2, |r| r.pick(&[0, 0, 89_999, 90_000, 109_999, 110_000, 200_000, 400_000])),
        options: !r.one_in(4),
    }
}

fn message(s: &Step) -> UpdateMessage {
    match s {
        Step::Hello { at, hello, rtt_nanos, .. } => UpdateMessage::ServerUpdate { address: address(at), reply: reply(hello), average_rtt: Duration { nanos: *rtt_nanos as u128 } },
        Step::Failed { at, error, version: v } => UpdateMessage::ServerError { address: address(at), error: Error { kind: ErrorKind::Reported(*error), topology_version: v.as_ref().map(version) } },
        Step::Sync(hosts) => UpdateMessage::SyncHosts(hosts.iter().map(address).collect()),
        Step::Time(t, i, s) => UpdateMessage::AdvanceClusterTime(ClusterTime { time: *t, increment: *i, signature: s.clone() }),
    }
}

#[derive(Default)]
struct Counts { steps: u64, selections: u64, late: u64, behind: u64, nonempty: u64, random: u64, blames: u64, seen: BTreeMap<String, u64>, fixes: BTreeMap<&'static str, u64> }

fn history(r: &mut Rng, n: &mut Counts) {
    let o = options(r);
    let host = Surroundings { now: Cell::new(0), random: Cell::new(r.next() | 1) };
    let mut p = Worker::initialize(host, &client_options(&o), Ghost::assume_new());
    let mut u = Upstream::new(&o);
    let mut d = u.describe();
    if describe(&p.topology_description) != d {
        assert!(o.hosts.iter().any(|a| address_name(a) != lower(a)), "start: {o:?}\nport {:?}\nupstream {d:?}", describe(&p.topology_description));
        *n.fixes.entry("F6").or_default() += 1;
        return;
    }
    let steady = r.one_in(2);
    // the copies of the description that operations have taken and not used yet, the port's and the driver's, and how many steps ago
    let mut held: Vec<(TopologyDescription, Upstream, u64)> = Vec::new();
    for _ in 0..r.below(16) + 4 {
        let s = step(r, steady);
        if let Step::Hello { now, .. } = &s { p.host.now.set(*now); }
        let fixes = fixed(&d, &s);
        u.step(&s);
        p.handle(message(&s));
        let (before, x) = (d, describe(&p.topology_description));
        d = u.describe();
        n.steps += 1;
        if let (Step::Sync(hosts), Some(m)) = (&s, o.max_hosts) {
            // which of the new hosts are taken is chosen at random: any two choices of the same number of them will do
            let (a, b): (BTreeSet<_>, BTreeSet<_>) = (x.servers.keys().collect(), d.servers.keys().collect());
            if a != b {
                let listed: BTreeSet<String> = hosts.iter().map(address_name).collect();
                let kept: BTreeSet<&String> = before.servers.keys().filter(|k| listed.contains(*k)).collect();
                assert!(m > 0 && a.len() == b.len() && a.len() == (m as usize).max(kept.len()) && kept.is_subset(&a) && kept.is_subset(&b) && a.iter().all(|k| listed.contains(*k)), "{o:?}\n{s:?}\nport {x:?}\nupstream {d:?}");
                n.random += 1;
                return;
            }
        }
        if x.incompatible != d.incompatible && x == (Description { incompatible: x.incompatible.clone(), ..d.clone() }) {
            // which of several servers the error names depends on the order of a hash map: any of them will do
            let all = u.blames();
            assert!(all.len() > 1 && [&x, &d].iter().all(|d| d.incompatible.as_ref().is_some_and(|m| all.contains(m))), "{o:?}\n{s:?}\nport {x:?}\nupstream {d:?}");
            n.blames += 1;
            return;
        }
        if x != d {
            assert!(!fixes.is_empty(), "{o:?}\n{s:?}\nbefore {before:?}\nport {x:?}\nupstream {d:?}");
            if fixes == ["F2"] { assert!(x == Description { topology_type: "ReplicaSetNoPrimary".into(), incompatible: x.incompatible.clone(), ..d.clone() }, "F2 changes more"); }
            for f in fixes { *n.fixes.entry(f).or_default() += 1; }
            return;
        }
        *n.seen.entry(d.topology_type.clone()).or_default() += 1;
        for s in d.servers.values() { *n.seen.entry(s.server_type.clone()).or_default() += 1; }
        if d.incompatible.is_some() { *n.seen.entry("incompatible".into()).or_default() += 1; }

        // each operation takes its copy and chooses by it, now or some steps later, as `Client::select_server` may beside the worker
        held.push((p.observe_latest(), u.clone(), n.steps));
        while let Some(i) = (0..held.len()).find(|_| r.one_in(2)) {
            let (copy, theirs, since) = held.swap_remove(i);
            if since < n.steps { n.late += 1; }
            if describe(&copy) != d { n.behind += 1; }
            select(r, n, &o, &mut p, &copy, &theirs);
        }
    }
}

/// One attempt by the copy `d`. The port's worker may have gone on since; `u` is the driver's description as it was then.
fn select(r: &mut Rng, n: &mut Counts, o: &Options, p: &mut Worker<Surroundings>, d: &TopologyDescription, u: &Upstream) {
    assert_eq!(describe(d), u.describe(), "a copy changed");
    let c = selection(r);
    let avoid: Option<Vec<Address>> = some(r, 2, |r| (0..r.below(3)).map(|_| up::parse(&r.pick(&HOSTS)).unwrap()).collect());
    let theirs = avoid.as_ref().map(|v| v.iter().map(address).collect::<Vec<_>>());
    let (window, said) = u.select(&c, avoid.as_ref());
    let k = criteria(&c);
    let found = d.filter_servers_by_selection_criteria(&k, theirs.as_ref());
    let mine: BTreeSet<String> = d.retain_servers_within_latency_window(found, Ghost::assume_new()).iter().map(|s| name(&s.address)).collect();
    assert_eq!(mine, window, "{o:?}\n{c:?} {avoid:?}\n{:?}", describe(d));
    let mut pools: AddressMap<Pool> = AddressMap::new();
    for (a, _) in &d.servers.entries { if !r.one_in(6) { pools.insert(a.clone(), Pool { at: name(a), count: Cell::new(r.below(3) as u32) }); } }
    let counts: BTreeMap<String, u32> = pools.entries.iter().map(|(_, q)| (q.at.clone(), q.count.get())).collect();
    let usable = window.iter().filter(|a| counts.contains_key(*a)).count();
    let k = match &c { Criteria::Prefers { mode: 0, .. } if r.one_in(2) => None, _ => Some(&k) };
    match p.select_server(d, Ghost::assume_new(), k, &pools, theirs.as_ref()) {
        Err(SelectionError::Incompatible(e)) => assert_eq!(said, format!("Incompatible: {}", blame(&e))),
        Err(SelectionError::MaxStalenessTooSmall) => assert_eq!(said, "MaxStalenessTooSmall"),
        Ok(None) => assert!(said == "NoServer" && usable == 0),
        Ok(Some(s)) => {
            assert!(said == "NoServer" && window.contains(&s.server.at) && s.server.count.get() == counts[&s.server.at] + 1);
            // of two that were drawn, the one with fewer operations: never the busiest alone
            if usable > 1 { assert!(window.iter().any(|a| *a != s.server.at && counts.get(a).is_some_and(|x| *x >= counts[&s.server.at]))); }
            n.nonempty += 1;
        }
    }
    n.selections += 1;
}

// ---- the specification's own test files

mod spec_tests;

// ---- the host contract

/// `Host`'s contract, on the functions that stand behind it: lower case is lower case, and a parsed address is in lower case.
fn host_contract(r: &mut Rng) {
    let all: Vec<char> = (0..=0x10FFFF).filter_map(char::from_u32).collect();
    for c in &all { let l = c.to_string().to_lowercase(); assert_eq!(l.to_lowercase(), l, "{c:?}"); }
    let odd: Vec<char> = "ΑΣσς İIıi̇ẞßǅ.-:[]%aZ09".chars().collect();
    let mut parsed = 0;
    for _ in 0..200_000 {
        let s: String = (0..r.below(8)).map(|_| if r.one_in(9) { r.pick(&all) } else { r.pick(&odd) }).collect();
        let l = s.to_lowercase();
        assert_eq!(l.to_lowercase(), l, "{s:?}");
        if let Some(a) = up::parse(&s) { assert_eq!(address_name(&a), lower(&a), "{s:?}"); parsed += 1; }
    }
    assert!(parsed > 10_000, "{parsed}");
    let mut h = Surroundings { now: Cell::new(0), random: Cell::new(7) };
    let positions = |v: &Vec<usize>, len: usize, n: usize| v.len() == n.min(len) && v.iter().all(|i| *i < len) && v.iter().collect::<BTreeSet<_>>().len() == v.len();
    for len in 0..12 { for n in 0..14 { for _ in 0..100 { assert!(positions(&up::choose_n(len, n), len, n) && positions(&h.choose_n(len, n, Ghost::assume_new()), len, n)); } } }
    println!("host contract: every character, 200000 strings, {parsed} addresses, 16800 random choices");
}

fn number(name: &str, default: u64) -> u64 { std::env::var(name).ok().map_or(default, |s| s.parse().unwrap()) }

fn main() {
    let seed = number("SDAM_SEED", 1);
    host_contract(&mut Rng::of(seed, u64::MAX - 1));
    spec_tests::run();
    let cases = number("SDAM_CASES", 20_000);
    let mut n = Counts::default();
    // a history that the driver's own random choice of hosts ends early leaves the others as they are
    for i in 0..cases { history(&mut Rng::of(seed, i), &mut n); }
    println!("{cases} histories: {} steps, {} selections, {} of them with a server, {} after more steps, {} by a copy that was no longer the description, {} ended by a random choice of hosts, {} by the choice of the server to blame", n.steps, n.selections, n.nonempty, n.late, n.behind, n.random, n.blames);
    println!("seen: {:?}", n.seen);
    println!("ended by a fix: {:?}", n.fixes);
    assert!(n.behind > 0, "every copy was the newest");
    for f in ["F1", "F2", "F6", "F7"] { assert!(n.fixes.contains_key(f), "{f} never showed up"); }
    for t in ["Single", "ReplicaSetNoPrimary", "ReplicaSetWithPrimary", "Sharded", "LoadBalanced", "Unknown", "Standalone", "Mongos", "RSPrimary", "RSSecondary", "RSArbiter", "RSOther", "RSGhost", "LoadBalancer", "incompatible"] {
        assert!(n.seen.contains_key(t), "{t} never showed up");
    }
    println!("ok");
}
