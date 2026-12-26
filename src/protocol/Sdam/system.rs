//! The client and the members together, over a network that delays, repeats and reorders. One protocol: node 0 is the client, the
//! others are the members of the replica set.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_compose::{lemma_boundaries_adjacent, lemma_seg_facts, node_cert_from, nsegs, seg_hi, seg_label, seg_lo, seg_post_from, seg_pre_from, seg_sent, seg_trig, ComposeProtocol};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_run::RunProtocol;
use super::elections::*;
use super::hello::*;

verus! {

pub enum Node { Client(Client), Member(Member) }

/// The replica set: where each member is reached (the entry of node 0 is not used), and the electionId of each term.
pub struct Replicas {
    pub addrs: Seq<Addr>,
    pub ids: Ids,
}

pub struct Consts {
    pub set: Replicas,
    pub me: int,
}

pub struct S;

pub open spec fn can(c: Consts, s: Node, e: Event) -> bool {
    match s {
        Node::Client(x) => client_can(x, e),
        Node::Member(m) => member_can(c.set.ids, m, e) && (e matches Event::Answer { at, hello } ==> 0 <= c.me < c.set.addrs.len() && at == c.set.addrs[c.me]),
    }
}

pub open spec fn after(s: Node, e: Event) -> Node {
    match s { Node::Client(x) => Node::Client(client_after(x, e)), Node::Member(m) => Node::Member(member_after(m, e)) }
}

pub open spec fn sends(s: Node, e: Event) -> Seq<Msg> {
    match s { Node::Client(x) => client_sends(e), Node::Member(m) => member_sends(e) }
}

/// What starts an action: a reply, or nothing from outside. The index of a log entry is not used: a message names its addresses.
pub open spec fn trigger_of(e: Event) -> Entry<S> {
    match e { Event::Hear { at, hello, .. } => Entry::Recv(0, Msg::Hello { at, hello }), _ => Entry::Tick }
}

impl LogProtocol for S {
    type State = Node;
    type Field = ();
    type Value = Node;
    type Label = Event;
    type Msg = Msg;
    type Consts = Consts;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }
    open spec fn init() -> Node { Node::Client(client_start()) }
    open spec fn apply(s: Node, f: (), v: Node) -> Node { v }
    open spec fn enabled(s: Node, e: Entry<S>) -> bool { true }
    open spec fn action_holds(label: Event, s: Node, s_: Node, c: Consts, sent: Seq<Msg>) -> bool {
        can(c, s, label) && s_ == after(s, label) && sent == sends(s, label)
    }
    open spec fn init_ok(s: Node, c: Consts) -> bool { s == Self::init() }
    open spec fn next(s: Node, s_: Node, c: Consts) -> bool { exists|e: Event| #[trigger] can(c, s, e) && s_ == after(s, e) }
    proof fn lemma_init_ok(c: Consts) {}
    proof fn lemma_action_next(label: Event, s: Node, s_: Node, c: Consts, sent: Seq<Msg>) {}
}

impl LocalInv for S {
    open spec fn label_compatible(label: Event, trigger: Option<Entry<S>>) -> bool { trigger == Some(trigger_of(label)) }
    open spec fn dst_ok(label: Event, trigger: Option<Entry<S>>, dst: int) -> bool { dst == 0 }
}

pub struct World {
    pub nodes: Seq<Node>,
    /// Every message that was ever sent. Any of them may arrive, at any time, again and again.
    pub net: Set<Msg>,
}

pub open spec fn client_in(w: World) -> Client { w.nodes[0]->Client_0 }
pub open spec fn member_in(w: World, i: int) -> Member { w.nodes[i]->Member_0 }

pub open spec fn start_of(i: int) -> Node { if i == 0 { Node::Client(client_start()) } else { Node::Member(member_start()) } }

/// Node `i` takes the action `e`.
pub open spec fn world_step(g: Replicas, w: World, v: World, i: int, e: Event) -> bool {
    &&& 0 <= i < w.nodes.len()
    &&& can(Consts { set: g, me: i }, w.nodes[i], e)
    &&& e matches Event::Hear { at, hello, .. } ==> w.net.contains(Msg::Hello { at, hello })
    &&& v.nodes == w.nodes.update(i, after(w.nodes[i], e))
    &&& v.net == w.net.union(sends(w.nodes[i], e).to_set())
}

/// The member at `at` won the election of `term`, and the claim is that election's, with the version of some configuration.
pub open spec fn won(g: Replicas, w: World, at: Addr, c: Claim, term: nat) -> bool {
    &&& c.tuple.election == Some((g.ids)(term)) && c.tuple.version is Some
    &&& exists|i: int| 0 < i < w.nodes.len() && #[trigger] g.addrs[i] == at && member_in(w, i).terms.contains(term)
}

/// Someone did.
pub open spec fn backed(g: Replicas, w: World, c: Claim) -> bool { exists|at: Addr| #[trigger] won_by(g, w, at, c) }

pub open spec fn won_by(g: Replicas, w: World, at: Addr, c: Claim) -> bool { exists|term: nat| #[trigger] won(g, w, at, c, term) }

pub open spec fn world_ok(g: Replicas, w: World) -> bool {
    &&& w.nodes.len() == g.addrs.len()
    &&& w.nodes[0] is Client && holds(client_in(w))
    &&& forall|i: int| 0 < i < w.nodes.len() ==> #[trigger] w.nodes[i] is Member && (member_in(w, i).leads ==> member_in(w, i).terms.len() > 0)
    &&& forall|at: Addr, hello: Hello| #[trigger] w.net.contains(Msg::Hello { at, hello }) && claim_of(hello) is Some ==> won_by(g, w, at, claim_of(hello)->0)
    &&& forall|k: int| 0 <= k < client_in(w).trusted.len() ==> backed(g, w, #[trigger] client_in(w).trusted[k])
    &&& forall|a: Addr| #[trigger] client_in(w).primaries.contains_key(a) ==> won_by(g, w, a, client_in(w).primaries[a])
    &&& forall|i: int| 0 <= i < client_in(w).looks.len() ==> look_won(g, w, #[trigger] client_in(w).looks[i])
    &&& forall|i: int| 0 <= i < client_in(w).writes.len() ==> won_by(g, w, (#[trigger] client_in(w).writes[i]).to, client_in(w).writes[i].claim)
}

/// The primaries that a look saw had won their elections.
pub open spec fn look_won(g: Replicas, w: World, l: Look) -> bool { forall|a: Addr| #[trigger] l.primaries.contains_key(a) ==> won_by(g, w, a, l.primaries[a]) }

/// Later elections have greater electionIds: "the electionId is guaranteed monotonic without relying on any clock synchronization" (from
/// MongoDB 3.2.1 on).
pub open spec fn set_ok(g: Replicas) -> bool {
    g.addrs.len() > 0 && forall|s: nat, t: nat| s < t ==> #[trigger] (g.ids)(s) < #[trigger] (g.ids)(t)
}

/// What a write tells about elections: it went to a member that won the election of some term. Take a claim that had been trusted when its
/// operation looked. It was of no later term, if the client did not go back since (`settled`): no primary from before 6.0 reported a greater
/// setVersion and an older electionId than the one before it. And if a write went by such a claim, by an operation that had heard no more when
/// it looked (so by any that looked before), it did not go to the winner of a later election.
pub open spec fn writes_follow_elections(g: Replicas, w: World) -> bool {
    let c = client_in(w);
    forall|j: int| #![trigger c.writes[j]] 0 <= j < c.writes.len() ==> exists|t: nat| {
        &&& #[trigger] won(g, w, c.writes[j].to, c.writes[j].claim, t)
        &&& forall|k: int, s: nat| 0 <= k < c.writes[j].heard && settled(c.trusted, k, c.writes[j].heard as int) && (#[trigger] c.trusted[k]).tuple.election == Some(#[trigger] (g.ids)(s)) ==> s <= t
        &&& forall|i: int, s: nat| 0 <= i < c.writes.len() && c.writes[i].heard <= c.writes[j].heard && settled(c.trusted, c.writes[i].heard - 1, c.writes[j].heard as int)
                && #[trigger] won(g, w, c.writes[i].to, c.writes[i].claim, s) ==> s <= t
    }
}

proof fn ids_order(g: Replicas, s: nat, t: nat)
    requires set_ok(g), (g.ids)(s) <= (g.ids)(t),
    ensures s <= t,
{
    if t < s { assert((g.ids)(t) < (g.ids)(s)); }
}

pub proof fn world_is_safe(g: Replicas, w: World)
    requires set_ok(g), world_ok(g, w),
    ensures client_safe(client_in(w)), writes_follow_elections(g, w),
{
    let c = client_in(w);
    holds_is_safe(c);
    assert forall|j: int| #![trigger c.writes[j]] 0 <= j < c.writes.len() implies exists|t: nat| {
        &&& #[trigger] won(g, w, c.writes[j].to, c.writes[j].claim, t)
        &&& forall|k: int, s: nat| 0 <= k < c.writes[j].heard && settled(c.trusted, k, c.writes[j].heard as int) && (#[trigger] c.trusted[k]).tuple.election == Some(#[trigger] (g.ids)(s)) ==> s <= t
        &&& forall|i: int, s: nat| 0 <= i < c.writes.len() && c.writes[i].heard <= c.writes[j].heard && settled(c.trusted, c.writes[i].heard - 1, c.writes[j].heard as int)
                && #[trigger] won(g, w, c.writes[i].to, c.writes[i].claim, s) ==> s <= t
    } by {
        let x = c.writes[j];
        assert(by_look(c, j));
        assert(won_by(g, w, x.to, x.claim));
        let t = choose|t: nat| #[trigger] won(g, w, x.to, x.claim, t);
        // a member that tells the truth reports both halves of its tuple
        assert forall|k: int| 0 <= k < x.heard implies compared(#[trigger] c.trusted[k]) by { assert(backed(g, w, c.trusted[k])); }
        assert forall|k: int, s: nat| 0 <= k < x.heard && settled(c.trusted, k, x.heard as int) && (#[trigger] c.trusted[k]).tuple.election == Some(#[trigger] (g.ids)(s)) implies s <= t by {
            assert(!older_election(x.claim.tuple.election, c.trusted[k].tuple.election));
            ids_order(g, s, t);
        }
        assert forall|i: int, s: nat| 0 <= i < c.writes.len() && c.writes[i].heard <= x.heard && settled(c.trusted, c.writes[i].heard - 1, x.heard as int)
            && #[trigger] won(g, w, c.writes[i].to, c.writes[i].claim, s) implies s <= t by {
            let k = c.writes[i].heard - 1;
            assert(by_look(c, i));
            assert(c.trusted[k] == c.writes[i].claim);
            assert(c.trusted[k].tuple.election == Some((g.ids)(s)));
        }
    }
}

proof fn won_stays(g: Replicas, w: World, v: World, i: int, e: Event, at: Addr, c: Claim)
    requires world_ok(g, w), world_step(g, w, v, i, e), won_by(g, w, at, c),
    ensures won_by(g, v, at, c),
{
    let t = choose|t: nat| #[trigger] won(g, w, at, c, t);
    let j = choose|j: int| 0 < j < w.nodes.len() && #[trigger] g.addrs[j] == at && member_in(w, j).terms.contains(t);
    if i == j {
        if let Event::Win { term, config } = e {
            let k = choose|k: int| 0 <= k < member_in(w, j).terms.len() && member_in(w, j).terms[k] == t;
            assert(member_in(v, j).terms[k] == t);
        }
    }
    assert(member_in(v, j).terms.contains(t));
    assert(won(g, v, at, c, t));
}

pub proof fn world_starts(g: Replicas)
    requires set_ok(g),
    ensures world_ok(g, World { nodes: Seq::new(g.addrs.len(), |i: int| start_of(i)), net: Set::empty() }),
{
}

spec fn net_ok(g: Replicas, w: World) -> bool {
    forall|at: Addr, hello: Hello| #[trigger] w.net.contains(Msg::Hello { at, hello }) && claim_of(hello) is Some ==> won_by(g, w, at, claim_of(hello)->0)
}

proof fn net_keeps(g: Replicas, w: World, v: World, i: int, e: Event)
    requires world_ok(g, w), world_step(g, w, v, i, e),
    ensures net_ok(g, v),
{
    assert forall|at: Addr, hello: Hello| #[trigger] v.net.contains(Msg::Hello { at, hello }) && claim_of(hello) is Some implies won_by(g, v, at, claim_of(hello)->0) by {
        let m = Msg::Hello { at, hello };
        if w.net.contains(m) { won_stays(g, w, v, i, e, at, claim_of(hello)->0); }
        else {
            assert(sends(w.nodes[i], e).contains(m));
            assert(e == (Event::Answer { at, hello }));
            let n = member_in(w, i);
            assert(w.nodes[i] is Member);
            assert(n.terms[n.terms.len() - 1] == term(n));
            assert(member_in(v, i) == n);
            assert(g.addrs[i] == at);
            assert(won(g, v, at, claim_of(hello)->0, term(n)));
        }
    }
}

proof fn look_stays(g: Replicas, w: World, v: World, i: int, e: Event, l: Look)
    requires world_ok(g, w), world_step(g, w, v, i, e), look_won(g, w, l),
    ensures look_won(g, v, l),
{
    hide(won_by);
    assert forall|a: Addr| #[trigger] l.primaries.contains_key(a) implies won_by(g, v, a, l.primaries[a]) by { won_stays(g, w, v, i, e, a, l.primaries[a]); }
}

/// What the client learned and did in the step is backed by an election, as everything before was.
proof fn client_keeps(g: Replicas, w: World, v: World, i: int, e: Event)
    requires world_ok(g, w), world_step(g, w, v, i, e), i == 0,
    ensures
        forall|k: int| 0 <= k < client_in(v).trusted.len() ==> backed(g, v, #[trigger] client_in(v).trusted[k]),
        forall|a: Addr| #[trigger] client_in(v).primaries.contains_key(a) ==> won_by(g, v, a, client_in(v).primaries[a]),
        forall|j: int| 0 <= j < client_in(v).writes.len() ==> won_by(g, v, (#[trigger] client_in(v).writes[j]).to, client_in(v).writes[j].claim),
        forall|j: int| 0 <= j < client_in(v).looks.len() ==> look_won(g, v, #[trigger] client_in(v).looks[j]),
{
    hide(won_by);
    let c = client_in(w);
    let d = client_in(v);
    assert(v.nodes[0] == after(w.nodes[0], e));
    assert(d == client_after(c, e));
    if let Event::Hear { at, hello, trusts, .. } = e {
        if trusts {
            assert(w.net.contains(Msg::Hello { at, hello }));
            won_stays(g, w, v, i, e, at, claim_of(hello)->0);
        }
    }
    assert forall|k: int| 0 <= k < d.trusted.len() implies backed(g, v, #[trigger] d.trusted[k]) by {
        if k < c.trusted.len() {
            let at = choose|at: Addr| #[trigger] won_by(g, w, at, c.trusted[k]);
            assert(d.trusted[k] == c.trusted[k]);
            won_stays(g, w, v, i, e, at, c.trusted[k]);
        }
    }
    assert forall|a: Addr| #[trigger] d.primaries.contains_key(a) implies won_by(g, v, a, d.primaries[a]) by {
        if c.primaries.contains_key(a) && c.primaries[a] == d.primaries[a] { won_stays(g, w, v, i, e, a, c.primaries[a]); }
    }
    assert forall|j: int| 0 <= j < d.writes.len() implies won_by(g, v, (#[trigger] d.writes[j]).to, d.writes[j].claim) by {
        if j < c.writes.len() { assert(d.writes[j] == c.writes[j]); won_stays(g, w, v, i, e, c.writes[j].to, c.writes[j].claim); }
        else {
            let l = c.looks[d.writes[j].by as int];
            assert(look_won(g, w, l) && l.primaries.contains_key(d.writes[j].to));
            won_stays(g, w, v, i, e, d.writes[j].to, d.writes[j].claim);
        }
    }
    assert forall|j: int| 0 <= j < d.looks.len() implies look_won(g, v, #[trigger] d.looks[j]) by {
        if j < c.looks.len() { assert(d.looks[j] == c.looks[j]); }
        else { assert(look_won(g, w, d.looks[j])) by { assert(d.looks[j].primaries == c.primaries); } }
        look_stays(g, w, v, i, e, d.looks[j]);
    }
}

proof fn client_stays(g: Replicas, w: World, v: World, i: int, e: Event)
    requires world_ok(g, w), world_step(g, w, v, i, e), i != 0,
    ensures
        client_in(v) == client_in(w),
        forall|k: int| 0 <= k < client_in(v).trusted.len() ==> backed(g, v, #[trigger] client_in(v).trusted[k]),
        forall|a: Addr| #[trigger] client_in(v).primaries.contains_key(a) ==> won_by(g, v, a, client_in(v).primaries[a]),
        forall|j: int| 0 <= j < client_in(v).writes.len() ==> won_by(g, v, (#[trigger] client_in(v).writes[j]).to, client_in(v).writes[j].claim),
        forall|j: int| 0 <= j < client_in(v).looks.len() ==> look_won(g, v, #[trigger] client_in(v).looks[j]),
{
    hide(won_by);
    let c = client_in(w);
    assert(v.nodes[0] == w.nodes[0]);
    assert forall|k: int| 0 <= k < c.trusted.len() implies backed(g, v, #[trigger] c.trusted[k]) by {
        let at = choose|at: Addr| #[trigger] won_by(g, w, at, c.trusted[k]);
        won_stays(g, w, v, i, e, at, c.trusted[k]);
    }
    assert forall|a: Addr| #[trigger] c.primaries.contains_key(a) implies won_by(g, v, a, c.primaries[a]) by { won_stays(g, w, v, i, e, a, c.primaries[a]); }
    assert forall|j: int| 0 <= j < c.writes.len() implies won_by(g, v, (#[trigger] c.writes[j]).to, c.writes[j].claim) by { won_stays(g, w, v, i, e, c.writes[j].to, c.writes[j].claim); }
    assert forall|j: int| 0 <= j < c.looks.len() implies look_won(g, v, #[trigger] c.looks[j]) by { look_stays(g, w, v, i, e, c.looks[j]); }
}

proof fn nodes_keep(g: Replicas, w: World, v: World, i: int, e: Event)
    requires world_ok(g, w), world_step(g, w, v, i, e),
    ensures
        v.nodes.len() == g.addrs.len(), v.nodes[0] is Client && holds(client_in(v)),
        forall|j: int| 0 < j < v.nodes.len() ==> #[trigger] v.nodes[j] is Member && (member_in(v, j).leads ==> member_in(v, j).terms.len() > 0),
{
    hide(won_by); hide(holds);
    assert(v.nodes[i] == after(w.nodes[i], e));
    if i == 0 { holds_step(client_in(w), e); }
    assert forall|j: int| 0 < j < v.nodes.len() implies #[trigger] v.nodes[j] is Member && (member_in(v, j).leads ==> member_in(v, j).terms.len() > 0) by {
        assert(w.nodes[j] is Member);
        if j != i { assert(v.nodes[j] == w.nodes[j]); }
    }
}

pub proof fn world_keeps(g: Replicas, w: World, v: World, i: int, e: Event)
    requires set_ok(g), world_ok(g, w), world_step(g, w, v, i, e),
    ensures world_ok(g, v),
{
    hide(won_by); hide(holds); hide(claim_of);
    nodes_keep(g, w, v, i, e);
    net_keeps(g, w, v, i, e);
    if i == 0 { client_keeps(g, w, v, i, e); } else { client_stays(g, w, v, i, e); }
}

pub open spec fn consumed_of(log: Seq<Entry<S>>, k: int) -> Option<Msg> {
    match seg_trig::<S>(log, k) { Some(Entry::Recv(_, m)) => Some(m), _ => None }
}

impl ComposeProtocol for S {
    type Cfg = Replicas;
    type DState = World;

    open spec fn n(cfg: Replicas) -> int { cfg.addrs.len() as int }
    open spec fn cfg_ok(cfg: Replicas) -> bool { set_ok(cfg) }
    open spec fn consts(cfg: Replicas, i: int) -> Consts { Consts { set: cfg, me: i } }
    open spec fn init_of(cfg: Replicas, i: int) -> Node { start_of(i) }
    open spec fn node_of(ds: World, i: int) -> Node { ds.nodes[i] }
    open spec fn dinit(cfg: Replicas) -> World { World { nodes: Seq::new(cfg.addrs.len(), |i: int| start_of(i)), net: Set::empty() } }
    open spec fn dstep(cfg: Replicas, ds: World, i: int, log: Seq<Entry<S>>, k: int) -> World {
        World { nodes: ds.nodes.update(i, seg_post_from::<S>(start_of(i), log, k)), net: ds.net.union(seg_sent::<S>(log, k).to_set()) }
    }
    open spec fn dnext(cfg: Replicas, ds: World, ds_: World) -> bool { exists|i: int, e: Event| #[trigger] world_step(cfg, ds, ds_, i, e) }
    open spec fn dinv(cfg: Replicas, ds: World) -> bool { world_ok(cfg, ds) }
    open spec fn admits(cfg: Replicas, ds: World, i: int, log: Seq<Entry<S>>, k: int) -> bool { consumed_of(log, k) matches Some(m) ==> ds.net.contains(m) }

    proof fn lemma_init(cfg: Replicas) { world_starts(cfg); }

    proof fn lemma_step(cfg: Replicas, ds: World, i: int, log: Seq<Entry<S>>, k: int) {
        lemma_seg_facts::<S>(start_of(i), log, Consts { set: cfg, me: i }, k);
        let e = seg_label::<S>(log, k);
        let ds_ = Self::dstep(cfg, ds, i, log, k);
        assert(world_step(cfg, ds, ds_, i, e));
        world_keeps(cfg, ds, ds_, i, e);
    }
}

impl RunProtocol for S {
    type Pkt = Msg;

    open spec fn consumed(cfg: Replicas, i: int, log: Seq<Entry<S>>, k: int) -> Option<Msg> { consumed_of(log, k) }
    open spec fn emits(cfg: Replicas, j: int, log: Seq<Entry<S>>, k: int, p: Msg) -> bool { seg_sent::<S>(log, k).contains(p) }
    open spec fn in_net(cfg: Replicas, ds: World, p: Msg) -> bool { ds.net.contains(p) }
    open spec fn node_scope(cfg: Replicas, i: int, log: Seq<Entry<S>>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: Replicas, ds: World, j: int, log: Seq<Entry<S>>, k: int, p: Msg) { assert(seg_sent::<S>(log, k).to_set().contains(p)); }
    proof fn lemma_in_net_kept(cfg: Replicas, ds: World, j: int, log: Seq<Entry<S>>, k: int, p: Msg) {}
    proof fn lemma_admits(cfg: Replicas, ds: World, i: int, log: Seq<Entry<S>>, k: int) {}
}

} // verus!
