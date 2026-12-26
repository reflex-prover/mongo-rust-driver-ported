//! Appended to a copy of the unmodified driver (scripts/sdam/upstream.sh): plain-data wrappers around `TopologyDescription`, whose
//! functions are private to the crate. No function of the driver is changed or replaced.
#![allow(missing_docs, unreachable_pub, clippy::all)]
use std::{collections::{BTreeMap, BTreeSet, HashMap, HashSet}, sync::Arc, time::Duration};

use crate::{
    bson::{doc, oid::ObjectId, DateTime, RawDocumentBuf, Timestamp},
    client::ClusterTime,
    error::{CommandError, Error, ErrorKind},
    hello::{HelloCommandResponse, HelloReply, LastWrite},
    options::{ClientOptions, ServerAddress},
    selection_criteria::{ReadPreference, ReadPreferenceOptions, SelectionCriteria},
};
use super::{
    description::{
        server::{ServerDescription, ServerType, TopologyVersion},
        topology::{server_selection::attempt_to_select_server, TopologyDescription},
    },
    ServerInfo,
    Topology,
};

#[derive(Clone, Debug, PartialEq)]
pub enum Address { Tcp(String, Option<u16>), Unix(String) }

pub type Version = ([u8; 12], i64);

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Hello {
    pub is_writable_primary: Option<bool>,
    pub is_master: Option<bool>,
    pub hosts: Option<Vec<String>>,
    pub passives: Option<Vec<String>>,
    pub arbiters: Option<Vec<String>>,
    pub msg: Option<String>,
    pub me: Option<String>,
    pub set_name: Option<String>,
    pub set_version: Option<i32>,
    pub election_id: Option<[u8; 12]>,
    pub secondary: Option<bool>,
    pub arbiter_only: Option<bool>,
    pub hidden: Option<bool>,
    pub is_replica_set: Option<bool>,
    pub timeout_minutes: Option<u64>,
    pub last_write: Option<i64>,
    pub min_wire: Option<i32>,
    pub max_wire: Option<i32>,
    pub tags: Option<BTreeMap<String, String>>,
    pub version: Option<Version>,
    pub cluster_time: Option<(u32, u32, Vec<u8>)>,
}

#[derive(Clone, Debug)]
pub enum Step {
    Hello { at: Address, hello: Hello, rtt_nanos: u64, now: i64 },
    /// With a topology version it is a command error, as in the driver. The number is in the error's text.
    Failed { at: Address, error: u64, version: Option<Version> },
    Sync(Vec<Address>),
    Time(u32, u32, Vec<u8>),
}

#[derive(Clone, Debug, Default)]
pub struct Options {
    pub hosts: Vec<Address>,
    pub direct: Option<bool>,
    pub balanced: Option<bool>,
    pub set_name: Option<String>,
    pub threshold_millis: Option<u64>,
    pub heartbeat_millis: Option<u64>,
    pub max_hosts: Option<u32>,
}

#[derive(Clone, Debug)]
pub enum Criteria {
    Prefers { mode: u8, tag_sets: Option<Vec<BTreeMap<String, String>>>, max_staleness_millis: Option<u64>, options: bool },
    /// Servers that answer slower than this.
    Slower(u64),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Description {
    pub topology_type: String,
    pub single_seed: bool,
    pub set_name: Option<String>,
    pub max_set_version: Option<i32>,
    pub max_election_id: Option<[u8; 12]>,
    /// The compatibility error: the message that the application gets.
    pub incompatible: Option<String>,
    pub timeout_nanos: Option<u128>,
    pub transactions: String,
    pub cluster_time: Option<(u32, u32, Vec<u8>)>,
    pub servers: BTreeMap<String, Server>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Server {
    pub address: String,
    pub server_type: String,
    pub rtt_nanos: Option<u128>,
    pub updated: Option<i64>,
    pub hello: Option<Hello>,
    pub error: Option<(String, Option<Version>)>,
}

pub fn address_name(a: &Address) -> String {
    match a { Address::Tcp(h, p) => format!("tcp {h} {}", p.unwrap_or(27017)), Address::Unix(p) => format!("unix {p}") }
}

fn to(a: &Address) -> ServerAddress {
    match a { Address::Tcp(host, port) => ServerAddress::Tcp { host: host.clone(), port: *port }, Address::Unix(path) => ServerAddress::Unix { path: path.into() } }
}

fn from(a: &ServerAddress) -> Address {
    match a { ServerAddress::Tcp { host, port } => Address::Tcp(host.clone(), *port), ServerAddress::Unix { path } => Address::Unix(path.to_str().unwrap().into()) }
}

/// An address as the driver's messages show it.
pub fn shown(a: &Address) -> String { to(a).to_string() }

/// `choose_n`, on the positions of a list.
pub fn choose_n(len: usize, n: usize) -> Vec<usize> { super::description::topology::choose_n(&(0..len).collect::<Vec<_>>(), n).copied().collect() }

/// `ServerAddress::parse`.
pub fn parse(s: &str) -> Option<Address> { ServerAddress::parse(s).ok().map(|a| from(&a)) }

fn version(v: &Version) -> TopologyVersion { TopologyVersion { process_id: ObjectId::from_bytes(v.0), counter: v.1 } }
fn version_back(v: TopologyVersion) -> Version { (v.process_id.bytes(), v.counter) }
fn cluster_time(t: u32, i: u32, s: &[u8]) -> ClusterTime {
    ClusterTime { cluster_time: Timestamp { time: t, increment: i }, signature: doc! { "s": s.iter().map(|b| *b as i32).collect::<Vec<i32>>() } }
}
fn cluster_time_back(c: &ClusterTime) -> (u32, u32, Vec<u8>) {
    (c.cluster_time.time, c.cluster_time.increment, c.signature.get_array("s").unwrap().iter().map(|b| b.as_i32().unwrap() as u8).collect())
}

fn reply(at: &Address, h: &Hello) -> HelloReply {
    HelloReply {
        server_address: to(at),
        raw_command_response: RawDocumentBuf::new(),
        cluster_time: h.cluster_time.as_ref().map(|(t, i, s)| cluster_time(*t, *i, s)),
        command_response: HelloCommandResponse {
            is_writable_primary: h.is_writable_primary,
            is_master: h.is_master,
            hosts: h.hosts.clone(),
            passives: h.passives.clone(),
            arbiters: h.arbiters.clone(),
            msg: h.msg.clone(),
            me: h.me.clone(),
            set_name: h.set_name.clone(),
            set_version: h.set_version,
            election_id: h.election_id.map(ObjectId::from_bytes),
            secondary: h.secondary,
            arbiter_only: h.arbiter_only,
            hidden: h.hidden,
            is_replica_set: h.is_replica_set,
            logical_session_timeout_minutes: h.timeout_minutes,
            last_write: h.last_write.map(|t| LastWrite { last_write_date: DateTime::from_millis(t) }),
            min_wire_version: h.min_wire,
            max_wire_version: h.max_wire,
            tags: h.tags.clone().map(|t| t.into_iter().collect()),
            topology_version: h.version.as_ref().map(version),
            ..Default::default()
        },
    }
}

fn hello_back(r: &HelloReply) -> Hello {
    let c = &r.command_response;
    Hello {
        is_writable_primary: c.is_writable_primary,
        is_master: c.is_master,
        hosts: c.hosts.clone(),
        passives: c.passives.clone(),
        arbiters: c.arbiters.clone(),
        msg: c.msg.clone(),
        me: c.me.clone(),
        set_name: c.set_name.clone(),
        set_version: c.set_version,
        election_id: c.election_id.map(|i| i.bytes()),
        secondary: c.secondary,
        arbiter_only: c.arbiter_only,
        hidden: c.hidden,
        is_replica_set: c.is_replica_set,
        timeout_minutes: c.logical_session_timeout_minutes,
        last_write: c.last_write.as_ref().map(|w| w.last_write_date.timestamp_millis()),
        min_wire: c.min_wire_version,
        max_wire: c.max_wire_version,
        tags: c.tags.clone().map(|t| t.into_iter().collect()),
        version: c.topology_version.map(version_back),
        cluster_time: r.cluster_time.as_ref().map(cluster_time_back),
    }
}

/// What the message of an error says, in the port's words.
fn error_kind(e: &Error) -> String {
    let m = e.to_string();
    for (part, kind) in [
        ("primary marked stale due to electionId/setVersion mismatch", "StalePrimary"),
        ("primary marked stale due to discovery of newer primary", "NewerPrimary"),
        ("Connection string replicaSet name", "SetNameMismatch"),
    ] {
        if m.contains(part) { return kind.into(); }
    }
    format!("Reported {}", m.split("check ").nth(1).unwrap().split(' ').next().unwrap())
}

fn error(n: u64, v: &Option<Version>) -> Error {
    match v {
        None => Error::from(ErrorKind::Io(Arc::new(std::io::Error::other(format!("connection closed in check {n} of the server"))))),
        Some(v) => {
            let reply = doc! { "code": 91, "codeName": "ShutdownInProgress", "errmsg": format!("shutting down in check {n} of the server"), "topologyVersion": { "processId": ObjectId::from_bytes(v.0), "counter": v.1 } };
            Error::from(ErrorKind::Command(crate::bson::deserialize_from_document::<CommandError>(reply).unwrap()))
        }
    }
}

/// `ServerType` of a reply.
pub fn server_type(h: &Hello) -> String { reply(&Address::Unix("x".into()), h).command_response.server_type().to_string() }

#[derive(Clone)]
pub struct Upstream(TopologyDescription);

fn client_options(o: &Options) -> ClientOptions {
    let mut options = ClientOptions::default();
    options.hosts = o.hosts.iter().map(to).collect();
    options.direct_connection = o.direct;
    options.load_balanced = o.balanced;
    options.repl_set_name = o.set_name.clone();
    options.local_threshold = o.threshold_millis.map(Duration::from_millis);
    options.heartbeat_freq = o.heartbeat_millis.map(Duration::from_millis);
    options.srv_max_hosts = o.max_hosts;
    options
}

/// Two operations that ask for the primary, on the driver's own `Topology`: its worker, its channel and its pools. The first takes its copy
/// of the state after the reply `old`, the second after the reply `new`, each as `Client::select_server` does. Then the second chooses its
/// server, and after it the first. The servers they got, in this order. (Nobody is at the addresses: once each monitor has found that out,
/// it waits for the heartbeat interval, which has to be long.)
pub fn two_operations(o: &Options, old: (&Address, &Hello), new: (&Address, &Hello)) -> [String; 2] {
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
    let done = async {
        let topology = Topology::new(client_options(o)).unwrap();
        let look = || topology.watcher().clone().observe_latest();
        while look().description.servers.len() < o.hosts.len() || look().description.servers.values().any(|s| s.reply.is_ok()) {
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        let heard = |(at, hello): (&Address, &Hello)| ServerDescription::new_from_hello_reply(to(at), reply(at, hello), Duration::from_millis(1));
        assert!(topology.updater().update(heard(old)).await);
        let first = look();
        assert!(topology.updater().update(heard(new)).await);
        let second = look();
        let given = [second, first].map(|state| {
            let criteria = SelectionCriteria::ReadPreference(ReadPreference::Primary);
            let server = attempt_to_select_server(&criteria, &state.description, &state.servers(), None).unwrap().expect("a server");
            address_name(&from(&server.address))
        });
        topology.shutdown().await;
        given
    };
    runtime.block_on(async { tokio::time::timeout(Duration::from_secs(60), done).await }).expect("in time")
}

impl Upstream {
    pub fn new(o: &Options) -> Self {
        let options = client_options(o);
        let mut d = TopologyDescription::default();
        d.initialize(&options);
        // what `TopologyWorker::initialize` does next
        if o.balanced == Some(true) {
            let base = ServerDescription::new(&options.hosts[0]);
            let _ = d.update(ServerDescription { server_type: ServerType::LoadBalancer, average_round_trip_time: None, ..base });
        }
        Upstream(d)
    }

    /// One update message, as `TopologyWorker` applies it: the result of `update` is ignored. True if it was an error.
    pub fn step(&mut self, s: &Step) -> bool {
        match s {
            Step::Hello { at, hello, rtt_nanos, now } => {
                let mut sd = ServerDescription::new_from_hello_reply(to(at), reply(at, hello), Duration::from_nanos(*rtt_nanos));
                sd.last_update_time = Some(DateTime::from_millis(*now));
                self.0.update(sd).is_err()
            }
            Step::Failed { at, error: n, version } => self.0.update(ServerDescription::new_from_error(to(at), error(*n, version))).is_err(),
            Step::Sync(hosts) => { self.0.sync_hosts(hosts.iter().map(to).collect()); false }
            Step::Time(t, i, s) => { self.0.advance_cluster_time(&cluster_time(*t, *i, s)); false }
        }
    }

    pub fn describe(&self) -> Description {
        let d = &self.0;
        Description {
            topology_type: d.topology_type.to_string(),
            single_seed: d.single_seed,
            set_name: d.set_name.clone(),
            max_set_version: d.max_set_version,
            max_election_id: d.max_election_id.map(|i| i.bytes()),
            incompatible: d.compatibility_error.clone(),
            timeout_nanos: d.logical_session_timeout.map(|t| t.as_nanos()),
            transactions: format!("{:?}", d.transaction_support_status),
            cluster_time: d.cluster_time.as_ref().map(cluster_time_back),
            servers: d.servers.iter().map(|(a, s)| {
                let hello = match &s.reply { Ok(Some(r)) => Some(hello_back(r)), _ => None };
                (address_name(&from(a)), Server {
                    address: address_name(&from(&s.address)),
                    server_type: s.server_type.to_string(),
                    rtt_nanos: s.average_round_trip_time.map(|t| t.as_nanos()),
                    // of an error only that there is a time: the driver takes it from the system's clock
                    updated: s.last_update_time.map(|t| if hello.is_some() { t.timestamp_millis() } else { 0 }),
                    hello,
                    error: s.reply.as_ref().err().map(|e| (error_kind(e), e.topology_version().map(version_back))),
                })
            }).collect(),
        }
    }

    fn criteria(c: &Criteria) -> SelectionCriteria {
        match c {
            Criteria::Prefers { mode, tag_sets, max_staleness_millis, options } => {
                let options = options.then(|| {
                    let mut o = ReadPreferenceOptions::default();
                    o.tag_sets = tag_sets.clone().map(|s| s.into_iter().map(|t| t.into_iter().collect::<HashMap<_, _>>()).collect());
                    o.max_staleness = max_staleness_millis.map(Duration::from_millis);
                    o
                });
                SelectionCriteria::ReadPreference(match mode {
                    0 => ReadPreference::Primary,
                    1 => ReadPreference::Secondary { options },
                    2 => ReadPreference::PrimaryPreferred { options },
                    3 => ReadPreference::SecondaryPreferred { options },
                    _ => ReadPreference::Nearest { options },
                })
            }
            Criteria::Slower(nanos) => {
                let nanos = *nanos;
                SelectionCriteria::Predicate(Arc::new(move |s: &ServerInfo| s.average_round_trip_time().is_some_and(|r| r > Duration::from_nanos(nanos))))
            }
        }
    }

    /// What `compatibility_error_message` says of each server that is there: the topology's error is one of them.
    pub fn blames(&self) -> BTreeSet<String> { self.0.servers.values().filter_map(|s| s.compatibility_error_message()).collect() }

    /// The servers in the latency window, and what `attempt_to_select_server` says with no connection pool: an error, or no server.
    pub fn select(&self, c: &Criteria, avoid: Option<&Vec<Address>>) -> (BTreeSet<String>, String) {
        let criteria = Self::criteria(c);
        let avoid: Option<HashSet<ServerAddress>> = avoid.map(|v| v.iter().map(to).collect());
        let mut v = self.0.filter_servers_by_selection_criteria(&criteria, avoid.as_ref());
        self.0.retain_servers_within_latency_window(&mut v);
        let said = match attempt_to_select_server(&criteria, &self.0, &HashMap::new(), avoid.as_ref()) {
            Ok(None) => "NoServer".to_string(),
            Ok(Some(_)) => unreachable!(),
            Err(e) if e.to_string().contains("max_staleness") => "MaxStalenessTooSmall".to_string(),
            Err(e) => match &*e.kind { ErrorKind::ServerSelection { message } => format!("Incompatible: {message}"), k => panic!("{k}") },
        };
        (v.iter().map(|s| address_name(&from(&s.address))).collect(), said)
    }
}
