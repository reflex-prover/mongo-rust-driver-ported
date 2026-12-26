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

/// When the last claim was trusted, the newest tuple was a setVersion without an electionId.
pub open spec fn after_half(cs: Seq<Claim>) -> bool {
    cs.len() > 0 && newest_of(cs.drop_last()).version is Some && newest_of(cs.drop_last()).election is None
}

/// From claim `k` on, until `heard` claims had been trusted, all are of one kind, and so share an order: from 6.0 on, or from before.
pub open spec fn one_kind(cs: Seq<Claim>, k: int, heard: int) -> bool { forall|j: int| k <= j < heard ==> (#[trigger] cs[j]).modern == cs[k].modern }

/// The standard compares the claim with others: before 6.0 it does not if half of the tuple is missing.
pub open spec fn compared(c: Claim) -> bool { c.modern || whole(c.tuple) }

/// With claim `j` the client goes back to an older election: a primary from before 6.0 reported a greater setVersion and an older electionId
/// than the primary before it. There setVersion goes first, so the standard trusts it.
pub open spec fn goes_back(cs: Seq<Claim>, j: int) -> bool {
    !cs[j].modern && lower_version(cs[j - 1].tuple.version, cs[j].tuple.version) && older_election(cs[j].tuple.election, cs[j - 1].tuple.election)
}

/// Since claim `k`, until `heard` claims had been trusted, there was no such claim.
pub open spec fn settled(cs: Seq<Claim>, k: int, heard: int) -> bool { forall|j: int| k < j < heard ==> !#[trigger] goes_back(cs, j) }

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

/// Clause 2: no server whose tuple is below the newest is held to be the primary. Before 6.0 the standard compares nothing if half a tuple
/// is missing: it trusts a primary that reports half of one, and any primary while a setVersion without an electionId is the newest that is
/// known. These two are the exception, and `half_tuples` has a run with both.
pub open spec fn no_stale_primary(s: Client) -> bool {
    forall|a: Addr| #[trigger] s.primaries.contains_key(a) ==> {
        let c = s.primaries[a];
        &&& c.modern ==> s.newest == c.tuple
        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && (!whole(c.tuple) || after_half(s.trusted))
        &&& !c.modern && whole(c.tuple) && !after_half(s.trusted) ==> s.newest == c.tuple
    }
}

/// Clause 3: a write went to the server held to be the primary when its operation looked, by the last claim trusted until then. Take a claim
/// that was trusted until then.
/// - The write's claim is not below it, in the order that they share, if none of the other kind was trusted since.
/// - The write's claim has no older electionId, whatever the kinds, if since then no primary from before 6.0 reported a greater setVersion
///   and an older electionId than the one before it. `reconfigured_write` is a run where one did, and the write goes to that one.
/// Before 6.0 half a tuple is compared with nothing. Of a claim trusted between the look and the write this says nothing: the write may then
/// go to an older election's primary (`late_write`).
pub open spec fn no_older_write(s: Client) -> bool {
    forall|i: int, k: int| 0 <= i < s.writes.len() && 0 <= k < (#[trigger] s.writes[i]).heard ==> {
        let c = #[trigger] s.trusted[k];
        let x = s.writes[i].claim;
        let heard = s.writes[i].heard as int;
        &&& one_kind(s.trusted, k, heard) && compared(c) && compared(x) ==> !below(c.modern, x.tuple, c.tuple)
        &&& settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) ==> !older_election(x.tuple.election, c.tuple.election)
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

/// The newest tuple, and the last claim, are not below a claim after which none of the other kind was trusted. Before 6.0 a primary that
/// reports half a tuple is trusted unseen, but it does not take back what is known.
proof fn newest_is_newest(cs: Seq<Claim>, k: int)
    requires 0 <= k < cs.len(), in_order(cs), one_kind(cs, k, cs.len() as int), compared(cs[k]),
    ensures
        cs[k].modern || whole(newest_of(cs)),
        !below(cs[k].modern, newest_of(cs), cs[k].tuple),
        compared(cs.last()) ==> !below(cs[k].modern, cs.last().tuple, cs[k].tuple),
    decreases cs.len(),
{
    let p = cs.drop_last();
    let n = cs.len() - 1;
    let c = cs[n];
    let modern = cs[k].modern;
    assert(c.modern == modern);
    assert(!stale(c, newest_of(p)));
    if k < n {
        assert forall|j: int| k <= j < p.len() implies (#[trigger] p[j]).modern == p[k].modern by { assert(p[j] == cs[j]); }
        assert(p[k] == cs[k]);
        newest_is_newest(p, k);
        if compared(c) { not_below_chain(modern, c.tuple, newest_of(p), cs[k].tuple); }
    }
}

/// The newest tuple, and the last claim, have no older electionId than a claim since which the client did not go back.
proof fn newest_election(cs: Seq<Claim>, k: int)
    requires 0 <= k < cs.len(), in_order(cs), settled(cs, k, cs.len() as int), forall|j: int| k <= j < cs.len() ==> compared(#[trigger] cs[j]),
    ensures
        !older_election(newest_of(cs).election, cs[k].tuple.election),
        !older_election(cs.last().tuple.election, cs[k].tuple.election),
        !lower_version(newest_of(cs).version, cs.last().tuple.version),
    decreases cs.len(),
{
    let p = cs.drop_last();
    let n = cs.len() - 1;
    let c = cs[n];
    assert(compared(c) && !stale(c, newest_of(p)));
    if k < n {
        assert forall|j: int| k < j < p.len() implies !#[trigger] goes_back(p, j) by { assert(!goes_back(cs, j)); assert(p[j] == cs[j] && p[j - 1] == cs[j - 1]); }
        assert forall|j: int| k <= j < p.len() implies compared(#[trigger] p[j]) by { assert(p[j] == cs[j]); }
        newest_election(p, k);
        assert(p[k] == cs[k] && p.last() == cs[n - 1]);
        assert(!goes_back(cs, n));
    }
}

/// The claims that had been trusted when the operation of write `i` looked.
proof fn heard_by(s: Client, i: int) -> (cs: Seq<Claim>)
    requires holds(s), 0 <= i < s.writes.len(),
    ensures
        cs.len() == s.writes[i].heard, 0 < cs.len() <= s.trusted.len(), in_order(cs), cs.last() == s.writes[i].claim,
        forall|j: int| 0 <= j < cs.len() ==> #[trigger] cs[j] == s.trusted[j],
{
    assert(by_look(s, i));
    in_order_before(s.trusted, s.writes[i].heard as int);
    s.trusted.take(s.writes[i].heard as int)
}

proof fn not_below(s: Client, i: int, k: int)
    requires
        holds(s), 0 <= i < s.writes.len(), 0 <= k < s.writes[i].heard, one_kind(s.trusted, k, s.writes[i].heard as int), compared(s.trusted[k]), compared(s.writes[i].claim),
    ensures !below(s.trusted[k].modern, s.writes[i].claim.tuple, s.trusted[k].tuple),
{
    let cs = heard_by(s, i);
    assert forall|j: int| k <= j < cs.len() implies (#[trigger] cs[j]).modern == cs[k].modern by { assert(cs[j] == s.trusted[j]); }
    newest_is_newest(cs, k);
}

proof fn not_older(s: Client, i: int, k: int)
    requires
        holds(s), 0 <= i < s.writes.len(), 0 <= k < s.writes[i].heard, settled(s.trusted, k, s.writes[i].heard as int),
        forall|j: int| k <= j < s.writes[i].heard ==> compared(#[trigger] s.trusted[j]),
    ensures !older_election(s.writes[i].claim.tuple.election, s.trusted[k].tuple.election),
{
    let cs = heard_by(s, i);
    assert forall|j: int| k < j < cs.len() implies !#[trigger] goes_back(cs, j) by { assert(!goes_back(s.trusted, j)); assert(cs[j] == s.trusted[j] && cs[j - 1] == s.trusted[j - 1]); }
    assert forall|j: int| k <= j < cs.len() implies compared(#[trigger] cs[j]) by { assert(compared(s.trusted[j])); }
    newest_election(cs, k);
}

/// Clause 3, of any state in which the invariant holds.
proof fn no_older(s: Client)
    requires holds(s),
    ensures no_older_write(s),
{
    hide(holds); hide(one_kind); hide(settled); hide(below); hide(older_election); hide(compared);
    assert forall|i: int, k: int| 0 <= i < s.writes.len() && 0 <= k < (#[trigger] s.writes[i]).heard implies ({
        let c = #[trigger] s.trusted[k];
        let x = s.writes[i].claim;
        let heard = s.writes[i].heard as int;
        &&& one_kind(s.trusted, k, heard) && compared(c) && compared(x) ==> !below(c.modern, x.tuple, c.tuple)
        &&& settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) ==> !older_election(x.tuple.election, c.tuple.election)
    }) by {
        let heard = s.writes[i].heard as int;
        if one_kind(s.trusted, k, heard) && compared(s.trusted[k]) && compared(s.writes[i].claim) { not_below(s, i, k); }
        if settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) { not_older(s, i, k); }
    }
}

pub proof fn holds_is_safe(s: Client)
    requires holds(s),
    ensures client_safe(s),
{
    assert forall|a: Addr| #[trigger] s.primaries.contains_key(a) implies ({
        let c = s.primaries[a];
        &&& c.modern ==> s.newest == c.tuple
        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && (!whole(c.tuple) || after_half(s.trusted))
        &&& !c.modern && whole(c.tuple) && !after_half(s.trusted) ==> s.newest == c.tuple
    }) by {
        assert(s.primaries[a] == s.trusted.last() && !stale(s.trusted.last(), newest_of(s.trusted.drop_last())));
    }
    no_older(s);
}

/// What clause 3 leaves out, as a run. The client trusts B, of any version, and writes to it. Then A, from before 6.0, reports an older election and
/// a greater setVersion. For A's version setVersion goes first, so the client trusts A and writes to it.
pub proof fn reconfigured_write(a: Addr, b: Addr, ha: Hello, hb: Hello, all: Set<Addr>) -> (run: Seq<Client>)
    requires
        a != b, all.contains(a), all.contains(b), claim_of(ha) is Some, claim_of(hb) is Some, !claim_of(ha)->0.modern,
        older_election(claim_of(ha)->0.tuple.election, claim_of(hb)->0.tuple.election),
        lower_version(claim_of(hb)->0.tuple.version, claim_of(ha)->0.tuple.version),
    ensures ({
        let events = reconfigured_events(a, b, ha, hb, all);
        &&& run.len() == 7 && run[0] == client_start()
        &&& forall|k: int| 0 <= k < 6 ==> client_can(#[trigger] run[k], events[k]) && run[k + 1] == client_after(run[k], events[k])
        // first the write to B, then the one to A, whose operation had heard of both
        &&& run[6].writes.len() == 2 && run[6].writes[0].to == b && run[6].writes[1].to == a && run[6].writes[1].heard == 2
        &&& client_safe(run[6])
    }),
{
    let events = reconfigured_events(a, b, ha, hb, all);
    let s1 = client_after(client_start(), events[0]);
    let s2 = client_after(s1, events[1]);
    let s3 = client_after(s2, events[2]);
    let s4 = client_after(s3, events[3]);
    let s5 = client_after(s4, events[4]);
    let s6 = client_after(s5, events[5]);
    holds_at_start();
    holds_step(client_start(), events[0]);
    assert(s1.primaries.contains_key(b));
    holds_step(s1, events[1]);
    assert(s2.looks[0].primaries == s1.primaries);
    holds_step(s2, events[2]);
    holds_step(s3, events[3]);
    assert(s4.primaries.contains_key(a));
    holds_step(s4, events[4]);
    assert(s5.looks[1].primaries == s4.primaries);
    holds_step(s5, events[5]);
    holds_is_safe(s6);
    seq![client_start(), s1, s2, s3, s4, s5, s6]
}

pub open spec fn reconfigured_events(a: Addr, b: Addr, ha: Hello, hb: Hello, all: Set<Addr>) -> Seq<Event> {
    seq![
        Event::Hear { at: b, hello: hb, trusts: true, keeps: all, is_set: true }, Event::Look, Event::Write { to: b, by: 0 },
        Event::Hear { at: a, hello: ha, trusts: true, keeps: all, is_set: true }, Event::Look, Event::Write { to: a, by: 1 },
    ]
}

/// The exception of clause 2, as a run of servers from before 6.0. C reports a setVersion alone. The client then trusts A, whose setVersion is
/// lower, and C again, which still reports half a tuple. Each time the primary is below the newest tuple.
pub proof fn half_tuples(a: Addr, c: Addr, ha: Hello, hc: Hello, all: Set<Addr>) -> (run: Seq<Client>)
    requires
        a != c, all.contains(a), all.contains(c), claim_of(ha) is Some, claim_of(hc) is Some, !claim_of(ha)->0.modern, !claim_of(hc)->0.modern,
        whole(claim_of(ha)->0.tuple), claim_of(hc)->0.tuple.election is None, lower_version(claim_of(ha)->0.tuple.version, claim_of(hc)->0.tuple.version),
    ensures ({
        let events = half_events(a, c, ha, hc, all);
        &&& run.len() == 4 && run[0] == client_start()
        &&& forall|k: int| 0 <= k < 3 ==> client_can(#[trigger] run[k], events[k]) && run[k + 1] == client_after(run[k], events[k])
        &&& run[2].primaries.contains_key(a) && below(false, run[2].primaries[a].tuple, run[2].newest)
        &&& run[3].primaries.contains_key(c) && below(false, run[3].primaries[c].tuple, run[3].newest)
    }),
{
    let events = half_events(a, c, ha, hc, all);
    let s1 = client_after(client_start(), events[0]);
    let s2 = client_after(s1, events[1]);
    let s3 = client_after(s2, events[2]);
    seq![client_start(), s1, s2, s3]
}

pub open spec fn half_events(a: Addr, c: Addr, ha: Hello, hc: Hello, all: Set<Addr>) -> Seq<Event> {
    seq![
        Event::Hear { at: c, hello: hc, trusts: true, keeps: all, is_set: true }, Event::Hear { at: a, hello: ha, trusts: true, keeps: all, is_set: true },
        Event::Hear { at: c, hello: hc, trusts: true, keeps: all, is_set: true },
    ]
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
