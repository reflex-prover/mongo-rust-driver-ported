//! The model. Members of a replica set win elections, one term after another, and answer `hello` with the electionId of the
//! election they won and the version of their configuration. Replies may arrive late, twice or never. The client remembers the
//! newest (electionId, setVersion) it trusted, holds at most one server to be the primary, and sends writes only there.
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

/// A write that was sent to `to`, held to be the primary by its claim. `heard`: how many claims had been trusted before.
pub struct Write {
    pub to: Addr,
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
    /// The writes to the replica set, in order.
    pub writes: Seq<Write>,
}

pub open spec fn nothing() -> Tuple { Tuple { election: None, version: None } }

pub open spec fn client_start() -> Client {
    Client { is_set: false, newest: nothing(), primaries: Map::empty(), trusted: Seq::empty(), writes: Seq::empty() }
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
    /// The client sends a write.
    Write { to: Addr },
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
        Event::Write { to } => s.is_set ==> s.primaries.contains_key(to),
        Event::Read { to } => true,
        _ => false,
    }
}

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
        Event::Write { to } => if s.is_set {
            Client { writes: s.writes.push(Write { to, claim: s.primaries[to], heard: s.trusted.len() }), ..s }
        } else { s },
        _ => s,
    }
}

pub open spec fn client_sends(e: Event) -> Seq<Msg> {
    match e {
        Event::Write { to } => seq![Msg::Write { to }],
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
    &&& forall|i: int| 0 <= i < s.writes.len() ==> 0 < (#[trigger] s.writes[i]).heard <= s.trusted.len() && s.writes[i].claim == s.trusted[s.writes[i].heard - 1]
    &&& forall|i: int, j: int| 0 <= i <= j < s.writes.len() ==> (#[trigger] s.writes[i]).heard <= (#[trigger] s.writes[j]).heard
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

/// Clause 3: a write went to the server held to be the primary by the last claim trusted, and none that had been trusted before was
/// newer. The order is the one all of them share; in a mixed set there is none.
pub open spec fn no_older_write(s: Client) -> bool {
    forall|i: int, k: int| 0 <= i < s.writes.len() && 0 <= k < (#[trigger] s.writes[i]).heard ==> {
        let w = s.writes[i];
        let before = s.trusted.take(w.heard as int);
        &&& all_modern(before) ==> !below(true, w.claim.tuple, (#[trigger] s.trusted[k]).tuple)
        &&& all_before(before) ==> !below(false, w.claim.tuple, s.trusted[k].tuple)
    }
}

pub open spec fn client_safe(s: Client) -> bool { no_stale_primary(s) && no_older_write(s) }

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

} // verus!
