//! What the unmodified driver does with a failed check, an outdated reply, a server that comes back, and each finding of
//! docs/ghost-log/sdam/findings.md. Nothing here uses the port.
use mongodb::reflex_access::{parse, server_type, two_operations, Address, Criteria, Description, Hello, Options, Step, Upstream};
use std::panic::catch_unwind;

const PRIMARY: Criteria = Criteria::Prefers { mode: 0, tag_sets: None, max_staleness_millis: None, options: false };

fn at(s: &str) -> Address { parse(s).unwrap() }
fn id(n: u8) -> Option<[u8; 12]> { let mut e = [0; 12]; e[11] = n; Some(e) }
fn set(hosts: &str) -> Upstream { Upstream::new(&Options { hosts: hosts.split(',').map(at).collect(), set_name: Some("rs".into()), ..Default::default() }) }
fn member(hosts: &str) -> Hello {
    Hello { hosts: Some(hosts.split(',').map(|h| h.to_string()).collect()), set_name: Some("rs".into()), min_wire: Some(0), max_wire: Some(21), ..Default::default() }
}
fn primary(hosts: &str, election: Option<[u8; 12]>, version: i32) -> Hello { Hello { is_writable_primary: Some(true), election_id: election, set_version: Some(version), ..member(hosts) } }
fn secondary(hosts: &str) -> Hello { Hello { is_writable_primary: Some(false), secondary: Some(true), ..member(hosts) } }
fn hears(u: &mut Upstream, a: &str, hello: Hello) -> Description { u.step(&Step::Hello { at: at(a), hello, rtt_nanos: 1_000_000, now: 1_000_000 }); u.describe() }
fn fails(u: &mut Upstream, a: &str, version: Option<([u8; 12], i64)>) -> Description { u.step(&Step::Failed { at: at(a), error: 0, version }); u.describe() }
fn kind<'a>(d: &'a Description, a: &str) -> &'a str { &d.servers[&format!("tcp {a} 27017")].server_type }
fn chosen(u: &Upstream) -> Vec<String> { u.select(&PRIMARY, None).0.into_iter().collect() }

// ---- recovery paths

fn failed_check() {
    let mut u = set("a,b");
    hears(&mut u, "a", primary("a,b", id(1), 1));
    let d = fails(&mut u, "a", None);
    assert!(kind(&d, "a") == "Unknown" && d.topology_type == "ReplicaSetNoPrimary" && chosen(&u).is_empty());
    assert!(d.max_election_id == id(1), "the greatest electionId outlives the error");
    let d = hears(&mut u, "a", primary("a,b", id(1), 1));
    assert!(kind(&d, "a") == "RSPrimary" && chosen(&u) == ["tcp a 27017"]);
}

fn old_primary_comes_back() {
    let mut u = set("a,b");
    hears(&mut u, "a", primary("a,b", id(1), 1));
    let d = hears(&mut u, "b", primary("a,b", id(2), 1));
    assert!(kind(&d, "a") == "Unknown" && d.servers["tcp a 27017"].error.as_ref().unwrap().0 == "NewerPrimary");
    let d = hears(&mut u, "a", primary("a,b", id(1), 1));
    assert!(d.servers["tcp a 27017"].error.as_ref().unwrap().0 == "StalePrimary" && chosen(&u) == ["tcp b 27017"]);
}

fn outdated_reply_or_error() {
    let mut u = set("a,b");
    let v = |n| Some(([7; 12], n));
    let before = hears(&mut u, "a", Hello { version: v(5), ..primary("a,b", id(1), 1) });
    assert_eq!(hears(&mut u, "a", Hello { version: v(4), ..secondary("a,b") }), before);
    assert_eq!(fails(&mut u, "a", v(4)), before);
    assert_eq!(kind(&fails(&mut u, "a", Some(([8; 12], 0))), "a"), "Unknown", "of another process: not comparable");
}

fn name_that_does_not_parse() {
    let mut u = set("a,b");
    hears(&mut u, "b", primary("a,b", id(1), 1));
    let failed = u.step(&Step::Hello { at: at("a"), hello: primary("a,x:0", id(2), 1), rtt_nanos: 0, now: 0 });
    let d = u.describe();
    // the rest of the update is not done, and what was done stays: b is no primary any more, no host was added or removed
    assert!(failed && kind(&d, "a") == "RSPrimary" && kind(&d, "b") == "Unknown" && d.max_election_id == id(2) && d.servers.len() == 2);
}

fn not_a_known_server() {
    let mut u = set("a,b");
    let before = u.describe();
    assert_eq!(hears(&mut u, "c", primary("a,b,c", id(1), 1)), before);
}

fn incompatible() {
    let mut u = set("a,b");
    hears(&mut u, "a", Hello { max_wire: Some(8), ..primary("a,b", id(1), 1) });
    let said = u.select(&PRIMARY, None).1;
    assert!(said.starts_with("Incompatible: Server at a:27017 reports wire version 8, "), "{said}");
    hears(&mut u, "a", primary("a,b", id(1), 1));
    assert_eq!(chosen(&u), ["tcp a 27017"]);
}

/// An operation goes by the copy of the description that it took. Meanwhile the client has heard of the primary of a later election, and
/// another operation has been given that one. The first still gets the primary of the earlier election. No finding: the standard has it so.
fn late_selection() {
    let (a, b) = (at("127.0.0.1:1"), at("127.0.0.1:2"));
    let hosts = "127.0.0.1:1,127.0.0.1:2";
    let o = Options { hosts: vec![a.clone(), b.clone()], set_name: Some("rs".into()), heartbeat_millis: Some(3_600_000), ..Default::default() };
    let given = two_operations(&o, (&a, &primary(hosts, id(1), 1)), (&b, &primary(hosts, id(2), 1)));
    assert_eq!(given, ["tcp 127.0.0.1 2", "tcp 127.0.0.1 1"]);
}

// ---- findings

/// A set of version 6.0: setVersion does not grow with elections (a reconfiguration can be rolled back). The driver keeps the old primary.
fn f1() {
    let mut u = set("a,b");
    hears(&mut u, "a", primary("a,b", id(1), 2));
    let d = hears(&mut u, "b", primary("a,b", id(2), 1));
    assert!(kind(&d, "b") == "Unknown" && kind(&d, "a") == "RSPrimary", "the primary of election 2 is refused");
    assert_eq!(chosen(&u), ["tcp a 27017"], "writes go to the primary of election 1");
}

/// The only primary steps down: the topology goes on saying that it has one, and does not take in the members that the others list.
fn f2() {
    let mut u = set("a,b");
    hears(&mut u, "a", primary("a,b", id(1), 1));
    let d = hears(&mut u, "a", secondary("a,b"));
    assert!(d.topology_type == "ReplicaSetWithPrimary" && d.servers.values().all(|s| s.server_type != "RSPrimary"));
    let d = hears(&mut u, "b", secondary("a,b,c"));
    assert!(!d.servers.contains_key("tcp c 27017"), "a new member that a secondary lists is not found");
}

/// `timeout * 60` does not fit: a panic with overflow checks, a session timeout of 44 seconds without.
fn f3() {
    let r = quiet(|| { let mut u = set("a"); hears(&mut u, "a", Hello { timeout_minutes: Some(u64::MAX / 60 + 1), ..primary("a", id(1), 1) }) });
    if cfg!(debug_assertions) { assert!(r.is_err()); } else { assert_eq!(r.unwrap().timeout_nanos, Some(44_000_000_000)); }
}

/// Dates at the ends of 64 bits: a panic with overflow checks, a server of any staleness that counts as fresh without.
fn f4() {
    let r = quiet(|| {
        let mut u = set("a,b");
        hears(&mut u, "a", Hello { last_write: Some(i64::MIN), ..secondary("a,b") });
        hears(&mut u, "b", Hello { last_write: Some(1_000_000), ..secondary("a,b") });
        u.select(&Criteria::Prefers { mode: 1, tag_sets: None, max_staleness_millis: Some(90_000), options: true }, None).0
    });
    if cfg!(debug_assertions) { assert!(r.is_err()); } else { assert!(r.unwrap().contains("tcp a 27017")); }
}

/// A server's timeout goes up, and the topology's does not.
fn f5() {
    let mut u = set("a");
    hears(&mut u, "a", Hello { timeout_minutes: Some(1), ..primary("a", id(1), 1) });
    let d = hears(&mut u, "a", Hello { timeout_minutes: Some(30), ..primary("a", id(1), 1) });
    assert_eq!(d.timeout_nanos, Some(60_000_000_000));
}

/// A seed `ServerAddress::Tcp` with a capital letter: no reply ever finds it.
fn f6() {
    let mut u = Upstream::new(&Options { hosts: vec![Address::Tcp("A".into(), None)], direct: Some(true), ..Default::default() });
    let d = u.step(&Step::Hello { at: Address::Tcp("A".into(), None), hello: primary("a", id(1), 1), rtt_nanos: 0, now: 0 });
    assert!(!d && kind(&u.describe(), "A") == "Unknown" && chosen(&u).is_empty());
}

/// `isWritablePrimary: false` and a stray `ismaster: true`.
fn f7() {
    assert_eq!(server_type(&Hello { is_master: Some(true), ..secondary("a") }), "RSPrimary");
}

fn quiet<T>(f: impl FnOnce() -> T + std::panic::UnwindSafe) -> std::thread::Result<T> {
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let r = catch_unwind(f);
    std::panic::set_hook(hook);
    r
}

fn main() {
    let all: [(&str, fn()); 14] = [
        ("a check fails, and the server comes back", failed_check), ("a replaced primary comes back", old_primary_comes_back),
        ("a reply or an error older than the last", outdated_reply_or_error), ("a host name that does not parse", name_that_does_not_parse),
        ("a reply of a server that was removed", not_a_known_server), ("a server too old, then not", incompatible),
        ("an operation that chooses by an older copy of the description", late_selection),
        ("F1", f1), ("F2", f2), ("F3", f3), ("F4", f4), ("F5", f5), ("F6", f6), ("F7", f7),
    ];
    for (name, f) in all { f(); println!("the driver, {}: {name}: as described", if cfg!(debug_assertions) { "debug" } else { "release" }); }
    println!("ok");
}
