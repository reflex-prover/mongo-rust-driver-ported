//! The model. Members of a replica set win elections, one term after another, and answer `hello` with the electionId of the
//! election they won and the version of their configuration. Replies may arrive late, twice or never. The client remembers the
//! newest (electionId, setVersion) it trusted, and holds at most one server to be the primary. An operation looks at what the client
//! believes, and is sent later, by what it saw then: a write only to the server that was held to be the primary. Meanwhile the client
//! may have heard more, and other operations may have looked and been sent.
//! Source: SDAM, "Using electionId and setVersion to detect stale primaries".
use vstd::prelude::*;
use super::hello::*;

verus! {

/// (electionId, setVersion). A part that was not reported is `None`, "always considered less than" any other.
pub struct Tuple {
    pub election: Option<Id>,
    pub version: Option<int>,
}

/// A server says that it is the primary. `modern`: its maxWireVersion is at least 17, MongoDB 6.0.
pub struct Claim {
    pub tuple: Tuple,
    pub modern: bool,
}

pub open spec fn older_election(a: Option<Id>, b: Option<Id>) -> bool {
    match (a, b) { (_, None) => false, (None, Some(_)) => true, (Some(x), Some(y)) => x < y }
}

pub open spec fn lower_version(a: Option<int>, b: Option<int>) -> bool {
    match (a, b) { (_, None) => false, (None, Some(_)) => true, (Some(x), Some(y)) => x < y }
}

/// The version-appropriate order. "Server versions 6.0 and beyond MUST order the tuple by `electionId` then `setVersion`"; before
/// that, "ordering the tuple by `setVersion` before the `electionId`".
pub open spec fn below(modern: bool, a: Tuple, b: Tuple) -> bool {
    if modern {
        older_election(a.election, b.election) || a.election == b.election && lower_version(a.version, b.version)
    } else {
        lower_version(a.version, b.version) || a.version == b.version && older_election(a.election, b.election)
    }
}

pub open spec fn whole(t: Tuple) -> bool { t.election is Some && t.version is Some }

/// The claim is a stale primary's. Before 6.0 the two are compared only if neither lacks a part.
pub open spec fn stale(c: Claim, newest: Tuple) -> bool {
    below(c.modern, c.tuple, newest) && (c.modern || whole(c.tuple) && whole(newest))
}

/// The newest tuple once a claim is trusted. Before 6.0 the version only grows, and the electionId is taken only with a version.
pub open spec fn newer(c: Claim, newest: Tuple) -> Tuple {
    if c.modern { c.tuple } else {
        Tuple {
            election: if whole(c.tuple) { c.tuple.election } else { newest.election },
            version: if lower_version(newest.version, c.tuple.version) { c.tuple.version } else { newest.version },
        }
    }
}

/// What the reply claims, if it is a primary's.
pub open spec fn claim_of(h: Hello) -> Option<Claim> {
    if type_of(h) is RsPrimary {
        Some(Claim {
            tuple: Tuple { election: h.election_id, version: h.set_version },
            modern: h.max_wire_version matches Some(v) && v >= 17,
        })
    } else { None }
}

// ---- the client ----

/// What an operation saw when it looked: whether the deployment was known to be a replica set, and the servers held to be the primary.
/// `heard`: how many claims had been trusted before.
pub struct Look {
    pub is_set: bool,
    pub primaries: Map<Addr, Claim>,
    pub heard: nat,
}

/// A write that was sent to `to`, by the look number `by`. That look held `to` to be the primary, by `claim`, and had `heard` claims before it.
pub struct Write {
    pub to: Addr,
    pub by: nat,
    pub claim: Claim,
    pub heard: nat,
}

pub struct Client {
    /// The deployment is known to be a replica set.
    pub is_set: bool,
    /// (maxElectionId, maxSetVersion).
    pub newest: Tuple,
    /// The servers held to be the primary, each by its claim.
    pub primaries: Map<Addr, Claim>,
    /// Every claim that was trusted, in order.
    pub trusted: Seq<Claim>,
    /// Every look of an operation, in order.
    pub looks: Seq<Look>,
    /// The writes to the replica set, in the order in which they were sent.
    pub writes: Seq<Write>,
}

pub open spec fn nothing() -> Tuple { Tuple { election: None, version: None } }

pub open spec fn client_start() -> Client {
    Client { is_set: false, newest: nothing(), primaries: Map::empty(), trusted: Seq::empty(), looks: Seq::empty(), writes: Seq::empty() }
}

// ---- a member ----

pub struct Member {
    /// The terms of the elections it won, in order.
    pub terms: Seq<nat>,
    /// It has not stepped down since.
    pub leads: bool,
    /// The version of its configuration.
    pub config: int,
}

pub open spec fn member_start() -> Member { Member { terms: Seq::empty(), leads: false, config: 0 } }

/// The term of the last election it won.
pub open spec fn term(m: Member) -> nat { if m.terms.len() == 0 { 0 } else { m.terms.last() } }

pub enum Event {
    /// The client takes in a reply. It trusts the claim in it or not, and still holds the servers in `keeps` to be what they were.
    Hear { at: Addr, hello: Hello, trusts: bool, keeps: Set<Addr>, is_set: bool },
    /// The client learns something else: a check failed, or the list of servers changed.
    Forget { keeps: Set<Addr>, is_set: bool },
    /// An operation looks at what the client believes, to choose a server by it.
    Look,
    /// The client sends a write, by what the look number `by` saw. Anything may have happened since.
    Write { to: Addr, by: nat },
    /// The client sends a read. Reads are not restricted.
    Read { to: Addr },
    /// A member wins an election, in a term after every election it won before.
    Win { term: nat, config: int },
    /// A member that leads changes the configuration.
    Reconfigure { config: int },
    /// A member steps down, and takes over whatever configuration the new primary has.
    Follow { config: int },
    /// A member answers a check.
    Answer { at: Addr, hello: Hello },
}

pub enum Msg {
    Hello { at: Addr, hello: Hello },
    Write { to: Addr },
    Read { to: Addr },
}

/// The electionId of each term. "the electionId is guaranteed monotonic" from MongoDB 3.2.1 on.
pub type Ids = spec_fn(nat) -> Id;

pub open spec fn client_can(s: Client, e: Event) -> bool {
    match e {
        Event::Hear { at, hello, trusts, keeps, is_set } => {
            &&& s.is_set ==> is_set
            &&& trusts ==> is_set && claim_of(hello) is Some && !stale(claim_of(hello)->0, s.newest)
        },
        Event::Forget { keeps, is_set } => s.is_set ==> is_set,
        Event::Look => true,
        Event::Write { to, by } => by < s.looks.len() && (s.looks[by as int].is_set ==> s.looks[by as int].primaries.contains_key(to)),
        Event::Read { to } => true,
        _ => false,
    }
}

/// What there is to see now.
pub open spec fn look_of(s: Client) -> Look { Look { is_set: s.is_set, primaries: s.primaries, heard: s.trusted.len() } }

pub open spec fn client_after(s: Client, e: Event) -> Client {
    match e {
        Event::Hear { at, hello, trusts, keeps, is_set } => if trusts {
            // the primary before this one is no longer held to be one
            let c = claim_of(hello)->0;
            Client { is_set, newest: newer(c, s.newest), primaries: Map::empty().insert(at, c).restrict(keeps), trusted: s.trusted.push(c), ..s }
        } else {
            Client { is_set, primaries: s.primaries.restrict(keeps), ..s }
        },
        Event::Forget { keeps, is_set } => Client { is_set, primaries: s.primaries.restrict(keeps), ..s },
        Event::Look => Client { looks: s.looks.push(look_of(s)), ..s },
        Event::Write { to, by } => {
            let l = s.looks[by as int];
            if l.is_set { Client { writes: s.writes.push(Write { to, by, claim: l.primaries[to], heard: l.heard }), ..s } } else { s }
        },
        _ => s,
    }
}

pub open spec fn client_sends(e: Event) -> Seq<Msg> {
    match e {
        Event::Write { to, by } => seq![Msg::Write { to }],
        Event::Read { to } => seq![Msg::Read { to }],
        _ => seq![],
    }
}

/// The reply tells what the member is: a primary, in the election it won last and with its configuration, or none.
pub open spec fn tells(ids: Ids, m: Member, h: Hello) -> bool {
    claim_of(h) matches Some(c) ==> m.leads && c.tuple == (Tuple { election: Some(ids(term(m))), version: Some(m.config) })
}

pub open spec fn member_can(ids: Ids, m: Member, e: Event) -> bool {
    match e {
        Event::Win { term: new, config } => new > term(m),
        Event::Reconfigure { config } => m.leads && config > m.config,
        Event::Follow { config } => true,
        Event::Answer { at, hello } => tells(ids, m, hello),
        _ => false,
    }
}

pub open spec fn member_after(m: Member, e: Event) -> Member {
    match e {
        Event::Win { term, config } => Member { terms: m.terms.push(term), leads: true, config },
        Event::Reconfigure { config } => Member { config, ..m },
        Event::Follow { config } => Member { leads: false, config, ..m },
        _ => m,
    }
}

pub open spec fn member_sends(e: Event) -> Seq<Msg> {
    match e { Event::Answer { at, hello } => seq![Msg::Hello { at, hello }], _ => seq![] }
}

// ---- what the client guarantees, whatever the replies say ----

/// The newest tuple after a run of trusted claims.
pub open spec fn newest_of(cs: Seq<Claim>) -> Tuple
    decreases cs.len(),
{
    if cs.len() == 0 { nothing() } else { newer(cs.last(), newest_of(cs.drop_last())) }
}

/// None of the claims was stale when it was trusted.
pub open spec fn in_order(cs: Seq<Claim>) -> bool
    decreases cs.len(),
{
    cs.len() == 0 || in_order(cs.drop_last()) && !stale(cs.last(), newest_of(cs.drop_last()))
}

/// Some primary reported a setVersion without an electionId.
pub open spec fn half_told(cs: Seq<Claim>) -> bool {
    exists|k: int| 0 <= k < cs.len() && (#[trigger] cs[k]).tuple.version is Some && cs[k].tuple.election is None
}

pub open spec fn all_modern(cs: Seq<Claim>) -> bool { forall|k: int| 0 <= k < cs.len() ==> (#[trigger] cs[k]).modern }
pub open spec fn all_before(cs: Seq<Claim>) -> bool { forall|k: int| 0 <= k < cs.len() ==> !(#[trigger] cs[k]).modern && whole(cs[k].tuple) }

pub open spec fn holds(s: Client) -> bool {
    &&& s.newest == newest_of(s.trusted)
    &&& in_order(s.trusted)
    &&& forall|a: Addr| #[trigger] s.primaries.contains_key(a) ==> s.is_set && s.trusted.len() > 0 && s.primaries[a] == s.trusted.last()
    &&& forall|a: Addr, b: Addr| #[trigger] s.primaries.contains_key(a) && #[trigger] s.primaries.contains_key(b) ==> a == b
    &&& forall|i: int| 0 <= i < s.looks.len() ==> look_ok(s, #[trigger] s.looks[i])
    &&& forall|i: int| 0 <= i < s.writes.len() ==> #[trigger] by_look(s, i)
    &&& looks_in_order(s)
}

/// What a look saw was so when it looked.
pub open spec fn look_ok(s: Client, l: Look) -> bool {
    &&& l.heard <= s.trusted.len()
    &&& forall|a: Addr| #[trigger] l.primaries.contains_key(a) ==> l.is_set && l.heard > 0 && l.primaries[a] == s.trusted[l.heard - 1]
}

/// Write `i` went to a server that its look held to be the primary, by the last claim that had been trusted then.
pub open spec fn by_look(s: Client, i: int) -> bool {
    let w = s.writes[i];
    let l = s.looks[w.by as int];
    &&& w.by < s.looks.len() && l.is_set && l.primaries.contains_key(w.to) && w.claim == l.primaries[w.to] && w.heard == l.heard
    &&& 0 < w.heard <= s.trusted.len() && w.claim == s.trusted[w.heard - 1]
}

/// A later look had heard at least as much.
pub open spec fn looks_in_order(s: Client) -> bool {
    forall|i: int, j: int| 0 <= i <= j < s.looks.len() ==> (#[trigger] s.looks[i]).heard <= (#[trigger] s.looks[j]).heard
}

/// Clause 1: one step. The newest tuple does not go down, in the order of the primary that changed it.
pub open spec fn newest_grows(s: Client, t: Client) -> bool {
    &&& s.trusted.is_prefix_of(t.trusted) && t.trusted.len() <= s.trusted.len() + 1
    &&& t.trusted.len() == s.trusted.len() ==> t.newest == s.newest
    &&& t.trusted.len() > s.trusted.len() ==> !below(t.trusted.last().modern, t.newest, s.newest)
}

/// Clause 2: no server whose tuple is below the newest is held to be the primary. Before 6.0 the standard trusts a primary after one
/// that reported a setVersion without an electionId, whatever its own setVersion; that is the exception.
pub open spec fn no_stale_primary(s: Client) -> bool {
    forall|a: Addr| #[trigger] s.primaries.contains_key(a) ==> {
        let c = s.primaries[a];
        &&& c.modern ==> s.newest == c.tuple
        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && (!whole(c.tuple) || half_told(s.trusted))
        &&& !c.modern && whole(c.tuple) && !half_told(s.trusted) ==> s.newest == c.tuple
    }
}

/// Clause 3: a write went to the server held to be the primary when its operation looked, by the last claim trusted until then, and none
/// that had been trusted until then was newer. The order is the one all of them share; in a mixed set there is none. Of a claim trusted
/// between the look and the write this says nothing: the write may then go to an older election's primary.
pub open spec fn no_older_write(s: Client) -> bool {
    forall|i: int, k: int| 0 <= i < s.writes.len() && 0 <= k < (#[trigger] s.writes[i]).heard ==> {
        let w = s.writes[i];
        let before = s.trusted.take(w.heard as int);
        &&& all_modern(before) ==> !below(true, w.claim.tuple, (#[trigger] s.trusted[k]).tuple)
        &&& all_before(before) ==> !below(false, w.claim.tuple, s.trusted[k].tuple)
    }
}

/// Every write went by a look, to the server that was held to be the primary then.
pub open spec fn writes_by_looks(s: Client) -> bool { looks_in_order(s) && forall|i: int| 0 <= i < s.writes.len() ==> #[trigger] by_look(s, i) }

pub open spec fn client_safe(s: Client) -> bool { no_stale_primary(s) && no_older_write(s) && writes_by_looks(s) }

pub proof fn holds_at_start()
    ensures holds(client_start()),
{
}

proof fn in_order_before(cs: Seq<Claim>, n: int)
    requires in_order(cs), 0 <= n <= cs.len(),
    ensures in_order(cs.take(n)),
    decreases cs.len(),
{
    if n == cs.len() { assert(cs.take(n) =~= cs); }
    else { assert(cs.take(n) =~= cs.drop_last().take(n)); in_order_before(cs.drop_last(), n); }
}

pub proof fn holds_step(s: Client, e: Event)
    requires holds(s), client_can(s, e),
    ensures holds(client_after(s, e)), newest_grows(s, client_after(s, e)),
{
    let t = client_after(s, e);
    if let Event::Hear { at, hello, trusts, keeps, is_set } = e {
        if trusts {
            let c = claim_of(hello)->0;
            assert(t.trusted.drop_last() =~= s.trusted);
            assert(s.trusted.is_prefix_of(t.trusted));
        }
    }
    assert forall|i: int| 0 <= i < t.looks.len() implies look_ok(t, #[trigger] t.looks[i]) by {
        if i < s.looks.len() { assert(look_ok(s, s.looks[i])); }
    }
    assert forall|i: int| 0 <= i < t.writes.len() implies #[trigger] by_look(t, i) by {
        if i < s.writes.len() { assert(by_look(s, i)); } else { assert(look_ok(s, s.looks[t.writes[i].by as int])); }
    }
}

proof fn not_below_chain(modern: bool, a: Tuple, b: Tuple, c: Tuple)
    requires !below(modern, a, b), !below(modern, b, c),
    ensures !below(modern, a, c),
{
}

/// The newest tuple is never below any claim trusted before, if all share an order.
proof fn newest_is_newest(cs: Seq<Claim>, k: int, modern: bool)
    requires
        0 <= k < cs.len(), in_order(cs),
        forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i]).modern == modern && (modern || whole(cs[i].tuple)),
    ensures
        newest_of(cs) == cs.last().tuple,
        !below(modern, cs.last().tuple, cs[k].tuple),
    decreases cs.len(),
{
    let p = cs.drop_last();
    let n = cs.len() - 1;
    let c = cs[n];
    assert(!stale(c, newest_of(p)));
    if n > 0 {
        newest_is_newest(p, if k < n { k } else { 0 }, modern);
        assert(p.last() == cs[n - 1]);
        assert(!below(modern, c.tuple, p.last().tuple));
        if k < n { not_below_chain(modern, c.tuple, p.last().tuple, cs[k].tuple); }
    }
}

proof fn newest_is_last(cs: Seq<Claim>)
    requires cs.len() > 0, !cs.last().modern, whole(cs.last().tuple), !half_told(cs), !stale(cs.last(), newest_of(cs.drop_last())),
    ensures newest_of(cs) == cs.last().tuple,
{
    let p = cs.drop_last();
    assert(!half_told(p)) by {
        if half_told(p) { let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).tuple.version is Some && p[k].tuple.election is None; assert(cs[k] == p[k]); }
    }
    version_with_election(p);
}

/// Without half a tuple among the claims, there is a setVersion only with an electionId.
proof fn version_with_election(cs: Seq<Claim>)
    requires !half_told(cs),
    ensures newest_of(cs).version is Some ==> newest_of(cs).election is Some,
    decreases cs.len(),
{
    if cs.len() > 0 {
        let p = cs.drop_last();
        assert(!half_told(p)) by {
            if half_told(p) { let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).tuple.version is Some && p[k].tuple.election is None; assert(cs[k] == p[k]); }
        }
        version_with_election(p);
        assert(cs[cs.len() - 1] == cs.last());
    }
}

pub proof fn holds_is_safe(s: Client)
    requires holds(s),
    ensures client_safe(s),
{
    assert forall|a: Addr| #[trigger] s.primaries.contains_key(a) implies ({
        let c = s.primaries[a];
        &&& c.modern ==> s.newest == c.tuple
        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && (!whole(c.tuple) || half_told(s.trusted))
        &&& !c.modern && whole(c.tuple) && !half_told(s.trusted) ==> s.newest == c.tuple
    }) by {
        let cs = s.trusted;
        let c = cs.last();
        if !c.modern && whole(c.tuple) && !half_told(cs) { newest_is_last(cs); }
    }
    assert forall|i: int, k: int| 0 <= i < s.writes.len() && 0 <= k < (#[trigger] s.writes[i]).heard implies ({
        let w = s.writes[i];
        let before = s.trusted.take(w.heard as int);
        &&& all_modern(before) ==> !below(true, w.claim.tuple, (#[trigger] s.trusted[k]).tuple)
        &&& all_before(before) ==> !below(false, w.claim.tuple, s.trusted[k].tuple)
    }) by {
        let w = s.writes[i];
        assert(by_look(s, i));
        let cs = s.trusted.take(w.heard as int);
        if all_modern(cs) || all_before(cs) {
            in_order_before(s.trusted, w.heard as int);
            assert(all_modern(cs) && all_before(cs) ==> cs.len() == 0) by { if cs.len() > 0 { assert(cs[0] == cs[0]); } }
            newest_is_newest(cs, k, all_modern(cs));
            assert(cs.last() == s.trusted[w.heard - 1]);
            assert(cs[k] == s.trusted[k]);
            assert(cs[cs.len() - 1] == cs.last());
        }
    }
}

/// What clause 3 leaves open, as a run. An operation looks while A is held to be the primary. The client then trusts B, the primary of a
/// later election, and another operation looks and writes to B. After that the first one writes, by what it saw: to A. All servers are from
/// 6.0 on, every reply was true when it was given, and the client has done nothing that it may not.
pub proof fn late_write(a: Addr, b: Addr, ha: Hello, hb: Hello, all: Set<Addr>) -> (run: Seq<Client>)
    requires
        a != b, all.contains(a), all.contains(b), claim_of(ha) is Some, claim_of(hb) is Some, claim_of(ha)->0.modern, claim_of(hb)->0.modern,
        older_election(claim_of(ha)->0.tuple.election, claim_of(hb)->0.tuple.election),
    ensures ({
        let events = late_events(a, b, ha, hb, all);
        &&& run.len() == 7 && run[0] == client_start()
        &&& forall|k: int| 0 <= k < 6 ==> client_can(#[trigger] run[k], events[k]) && run[k + 1] == client_after(run[k], events[k])
        &&& run[6].trusted == seq![claim_of(ha)->0, claim_of(hb)->0]
        // first the write to B, then the one to A, whose operation had heard of A only
        &&& run[6].writes.len() == 2 && run[6].writes[0].to == b && run[6].writes[1].to == a && run[6].writes[1].heard == 1
        &&& client_safe(run[6])
    }),
{
    let events = late_events(a, b, ha, hb, all);
    let s1 = client_after(client_start(), events[0]);
    let s2 = client_after(s1, events[1]);
    let s3 = client_after(s2, events[2]);
    let s4 = client_after(s3, events[3]);
    let s5 = client_after(s4, events[4]);
    let s6 = client_after(s5, events[5]);
    holds_at_start();
    holds_step(client_start(), events[0]);
    assert(s1.primaries.contains_key(a));
    holds_step(s1, events[1]);
    assert(s2.looks[0].primaries == s1.primaries);
    holds_step(s2, events[2]);
    assert(s3.primaries.contains_key(b));
    holds_step(s3, events[3]);
    assert(s4.looks[1].primaries == s3.primaries && s4.looks[0] == s2.looks[0]);
    holds_step(s4, events[4]);
    holds_step(s5, events[5]);
    holds_is_safe(s6);
    assert(s6.trusted =~= seq![claim_of(ha)->0, claim_of(hb)->0]);
    seq![client_start(), s1, s2, s3, s4, s5, s6]
}

pub open spec fn late_events(a: Addr, b: Addr, ha: Hello, hb: Hello, all: Set<Addr>) -> Seq<Event> {
    seq![
        Event::Hear { at: a, hello: ha, trusts: true, keeps: all, is_set: true }, Event::Look,
        Event::Hear { at: b, hello: hb, trusts: true, keeps: all, is_set: true }, Event::Look, Event::Write { to: b, by: 1 },
        Event::Write { to: a, by: 0 },
    ]
}

} // verus!
