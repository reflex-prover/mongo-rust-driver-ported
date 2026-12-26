//! The specification's own test files (third_party/specifications/source), against the port and, for the monitoring ones, the driver.
use super::*;
use serde_json::Value;
use std::path::{Path, PathBuf};

fn files(dir: &str) -> Vec<(PathBuf, Value)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../third_party/specifications/source").join(dir);
    let (mut out, mut dirs) = (vec![], vec![root]);
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() { dirs.push(p); } else if p.extension().is_some_and(|x| x == "json") { let v = serde_json::from_slice(&std::fs::read(&p).unwrap()).unwrap(); out.push((p, v)); }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

fn number(v: &Value) -> i64 {
    match v { Value::Object(o) => o.values().next().unwrap().as_str().unwrap().parse().unwrap(), v => v.as_i64().unwrap() }
}
fn bytes(v: &Value) -> [u8; 12] {
    let s = v["$oid"].as_str().unwrap();
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}
fn string(v: &Value) -> Option<String> { v.as_str().map(|s| s.into()) }
fn strings(v: &Value) -> Option<Vec<String>> { v.as_array().map(|v| v.iter().map(|s| s.as_str().unwrap().into()).collect()) }
fn pairs(v: &Value) -> BTreeMap<String, String> { v.as_object().unwrap().iter().map(|(k, v)| (k.clone(), v.as_str().unwrap().into())).collect() }

fn hello(h: &Value) -> Hello {
    Hello {
        is_writable_primary: h["isWritablePrimary"].as_bool(), is_master: h["ismaster"].as_bool(), hosts: strings(&h["hosts"]), passives: strings(&h["passives"]), arbiters: strings(&h["arbiters"]),
        msg: string(&h["msg"]), me: string(&h["me"]), set_name: string(&h["setName"]), set_version: h["setVersion"].as_i64().map(|v| v as i32), election_id: h.get("electionId").map(bytes),
        secondary: h["secondary"].as_bool(), arbiter_only: h["arbiterOnly"].as_bool(), hidden: h["hidden"].as_bool(), is_replica_set: h["isreplicaset"].as_bool(),
        timeout_minutes: h["logicalSessionTimeoutMinutes"].as_u64(), last_write: None, min_wire: h["minWireVersion"].as_i64().map(|v| v as i32), max_wire: h["maxWireVersion"].as_i64().map(|v| v as i32),
        tags: None, version: h.get("topologyVersion").filter(|v| !v.is_null()).map(|v| (bytes(&v["processId"]), number(&v["counter"]))), cluster_time: None,
    }
}

fn options(uri: &str) -> Options {
    let (hosts, rest) = uri.strip_prefix("mongodb://").unwrap().split_once('/').unwrap_or((uri.strip_prefix("mongodb://").unwrap(), ""));
    let mut o = Options { hosts: hosts.split(',').map(|h| up::parse(h).unwrap()).collect(), ..Default::default() };
    for (k, v) in rest.trim_start_matches('?').split('&').filter_map(|p| p.split_once('=')) {
        match k { "replicaSet" => o.set_name = Some(v.into()), "directConnection" => o.direct = Some(v == "true"), "loadBalanced" => o.balanced = Some(v == "true"), k => panic!("option {k}") }
    }
    o
}

/// What of the outcome the description does not show.
fn wrong(d: &Description, o: &Value) -> Vec<String> {
    let mut out = vec![];
    let mut check = |what: String, a: Value, b: &Value| if a != *b { out.push(format!("{what}: {a}, not {b}")); };
    let id = |i: Option<[u8; 12]>| i.map_or(Value::Null, |i| serde_json::json!({ "$oid": i.iter().map(|b| format!("{b:02x}")).collect::<String>() }));
    check("topologyType".into(), d.topology_type.clone().into(), &o["topologyType"]);
    check("setName".into(), d.set_name.clone().into(), &o["setName"]);
    if let Some(t) = o.get("logicalSessionTimeoutMinutes") { check("logicalSessionTimeoutMinutes".into(), d.timeout_nanos.map(|t| (t / 60_000_000_000) as u64).into(), t); }
    if let Some(v) = o.get("maxSetVersion") { check("maxSetVersion".into(), d.max_set_version.into(), v); }
    if let Some(v) = o.get("maxElectionId") { check("maxElectionId".into(), id(d.max_election_id), v); }
    if let Some(v) = o.get("compatible") { check("compatible".into(), d.incompatible.is_none().into(), v); }
    let servers = o["servers"].as_object().unwrap();
    check("servers".into(), d.servers.len().into(), &servers.len().into());
    for (a, s) in servers {
        let Some(x) = d.servers.get(&address_name(&up::parse(a).unwrap())) else { out.push(format!("{a} is not there")); continue };
        let mut check = |what: &str, v: Value| if let Some(w) = s.get(what) { if v != *w { out.push(format!("{a} {what}: {v}, not {w}")); } };
        let h = x.hello.clone().unwrap_or_default();
        let type_wanted = if s["type"] == "PossiblePrimary" { "Unknown".into() } else { s["type"].clone() };
        if type_wanted != *x.server_type { check("type", x.server_type.clone().into()); }
        check("setName", h.set_name.into());
        check("setVersion", h.set_version.into());
        check("electionId", id(h.election_id));
        check("logicalSessionTimeoutMinutes", h.timeout_minutes.into());
        check("minWireVersion", h.min_wire.into());
        check("maxWireVersion", h.max_wire.into());
    }
    out
}

fn monitoring() {
    let (mut run, mut phases) = (0, 0);
    let (mut port_wrong, mut up_wrong, mut skipped) = (BTreeMap::new(), BTreeMap::new(), 0);
    for dir in ["rs", "sharded", "single", "load-balanced", "errors"] {
        for (path, t) in files(&format!("server-discovery-and-monitoring/tests/{dir}")) {
            let file = path.file_stem().unwrap().to_str().unwrap().to_string();
            // errors of operations are not in the port (spec.md, "Assumptions and omissions")
            if t["phases"].as_array().unwrap().iter().any(|p| p.get("applicationErrors").is_some()) { skipped += 1; continue; }
            let o = options(t["uri"].as_str().unwrap());
            let mut p = Worker::initialize(Surroundings { now: Cell::new(0), random: Cell::new(1) }, &client_options(&o), Ghost::assume_new());
            let mut u = Upstream::new(&o);
            for phase in t["phases"].as_array().unwrap() {
                for r in phase["responses"].as_array().map_or(&[][..], |v| v) {
                    let at = up::parse(r[0].as_str().unwrap()).unwrap();
                    // an empty reply stands for a network error; one that is not ok is an error too (`into_hello_reply`, cmap/conn/command.rs:328)
                    let s = if r[1]["ok"].as_f64() != Some(1.0) { Step::Failed { at, error: 0, version: hello(&r[1]).version } } else { Step::Hello { at, hello: hello(&r[1]), rtt_nanos: 0, now: 0 } };
                    u.step(&s);
                    p.handle(message(&s));
                }
                for w in wrong(&describe(&p.topology_description), &phase["outcome"]) { port_wrong.entry(file.clone()).or_insert(w); }
                for w in wrong(&u.describe(), &phase["outcome"]) { up_wrong.entry(file.clone()).or_insert(w); }
                phases += 1;
            }
            run += 1;
        }
    }
    println!("server-discovery-and-monitoring: {run} files, {phases} phases; {skipped} files with errors of operations not run");
    println!("  the driver fails: {up_wrong:#?}");
    assert!(port_wrong.is_empty(), "the port fails: {port_wrong:#?}");
    assert!(run >= 80);
}

fn selection() {
    let (mut run, mut validated) = (0, 0);
    let mut all = files("server-selection/tests/server_selection");
    all.extend(files("max-staleness/tests"));
    for (path, t) in all {
        let file = path.display();
        let td = &t["topology_description"];
        let mut servers = AddressMap::new();
        for s in td["servers"].as_array().unwrap() {
            let a = address(&up::parse(s["address"].as_str().unwrap()).unwrap());
            let kind = s["type"].as_str().unwrap();
            let h = Hello {
                tags: s.get("tags").map(pairs), last_write: s.get("lastWrite").map(|w| number(&w["lastWriteDate"])), max_wire: s["maxWireVersion"].as_i64().map(|v| v as i32),
                ..Default::default()
            };
            servers.insert(a.clone(), ServerDescription {
                address: a, server_type: type_named(kind), last_update_time: s["lastUpdateTime"].as_i64(),
                average_round_trip_time: s["avg_rtt_ms"].as_f64().map(|m| Duration { nanos: (m * 1e6) as u128 }),
                reply: Ok(if ["Unknown", "PossiblePrimary", "LoadBalancer"].contains(&kind) { None } else { Some(reply(&h)) }),
            });
        }
        let d = TopologyDescription {
            single_seed: servers.entries.len() == 1, topology_type: topology_named(td["type"].as_str().unwrap()), set_name: None, max_set_version: None, max_election_id: None,
            compatibility_error: None, logical_session_timeout: None, transaction_support_status: TransactionSupportStatus::Undetermined, cluster_time: None, local_threshold: None,
            heartbeat_freq: t["heartbeatFrequencyMS"].as_u64().map(millis), servers, srv_max_hosts: None,
        };
        let rp = &t["read_preference"];
        let mode = match rp["mode"].as_str() { _ if t["operation"] == "write" => 0, None | Some("Primary") => 0, Some("Secondary") => 1, Some("PrimaryPreferred") => 2, Some("SecondaryPreferred") => 3, Some("Nearest") => 4, m => panic!("mode {m:?}") };
        let staleness = rp["maxStalenessSeconds"].as_f64().filter(|s| *s >= 0.0).map(|s| (s * 1000.0) as u64);
        let tag_sets = rp["tag_sets"].as_array().map(|v| v.iter().map(pairs).collect::<Vec<_>>());
        if t["error"] == true && mode == 0 {
            // a mode Primary with maxStaleness: the driver rejects it when it reads the options
            assert!(staleness.is_some() || rp["maxStalenessSeconds"].is_number());
            validated += 1;
            continue;
        }
        let k = criteria(&Criteria::Prefers { mode, tag_sets, max_staleness_millis: staleness, options: true });
        let avoid = t["deprioritized_servers"].as_array().map(|v| v.iter().map(|s| address(&up::parse(s["address"].as_str().unwrap()).unwrap())).collect::<Vec<_>>());
        let mut pools: AddressMap<Pool> = AddressMap::new();
        for (a, _) in &d.servers.entries { pools.insert(a.clone(), Pool { at: name(a), count: Cell::new(0) }); }
        let names = |v: &Value| -> BTreeSet<String> { v.as_array().unwrap().iter().map(|s| address_name(&up::parse(s["address"].as_str().unwrap()).unwrap())).collect() };
        let mut host = Surroundings { now: Cell::new(0), random: Cell::new(5) };
        let r = port::server_selection::attempt_to_select_server(&mut host, &k, &d, &pools, avoid.as_ref());
        if t["error"] == true {
            assert!(matches!(r, Err(SelectionError::MaxStalenessTooSmall)), "{file}");
        } else {
            let found = d.filter_servers_by_selection_criteria(&k, avoid.as_ref());
            assert_eq!(found.iter().map(|s| name(&s.address)).collect::<BTreeSet<_>>(), names(&t["suitable_servers"]), "{file}: suitable");
            let window: BTreeSet<String> = d.retain_servers_within_latency_window(found, Ghost::assume_new()).iter().map(|s| name(&s.address)).collect();
            assert_eq!(window, names(&t["in_latency_window"]), "{file}: in the window");
            match r { Ok(Some(s)) => assert!(window.contains(&s.server.at), "{file}"), Ok(None) => assert!(window.is_empty(), "{file}"), Err(_) => panic!("{file}: an error") }
        }
        run += 1;
    }
    println!("server-selection and max-staleness: {run} files, {validated} not run (options that the driver rejects)");
    assert!(run >= 110);
}

pub fn run() { monitoring(); selection(); }
