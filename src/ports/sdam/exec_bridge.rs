//! The top theorem. A run of the ported worker, call by call, and of the members of the replica set, over a network that loses, delays,
//! repeats and reorders messages, is a behavior of the model (src/protocol/Sdam/system.rs).
use vstd::prelude::*;
use crate::protocol::ghost_log_compose::{behavior_of, causal, certs_ok, count, ds_at, ds_props, lemma_boundaries_adjacent, lemma_ds_at_props, node_cert_from, nsegs, sched_ok, seg_hi, seg_lo, ComposeProtocol};
use crate::protocol::ghost_log_core::{boundaries, fully_closed, is_mark, lemma_boundaries_basic, lemma_log_grows_refl, replay, Entry};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::Sdam::elections::*;
use crate::protocol::Sdam::hello::{Addr, Hello};
use crate::protocol::Sdam::link::{is_set, no_stale_primary_in, shows};
use crate::protocol::Sdam::select::{for_write, Criteria};
use crate::protocol::Sdam::system::*;
use crate::protocol::Sdam::table::{hello_of, Names, Told};
use super::journal::*;
use super::server_selection::{Predicate, SelectionCriteria, ServerHandle};
use super::topology::{ClientOptions, TopologyDescription};
use super::types::{addrs, asked_more, said, AddressMap, Host, ServerAddress};
use super::worker::*;

verus! {

broadcast use gx::group_grows;

pub open spec fn carries(e: Entry<S>, w: Msg) -> bool { e matches Entry::Send(_, m) && m == w }

/// The messages that cross the driver's boundary are the model's.
pub struct Wire;

impl ExecBridge<S> for Wire {
    type Wire = Msg;

    open spec fn reads(&self, cfg: Replicas, i: int, e: Entry<S>, w: Msg) -> bool { e matches Entry::Recv(_, m) && m == w }
    open spec fn recorded(&self, cfg: Replicas, j: int, l: Log, w: Msg) -> bool { exists|t: int| 0 <= t < l.len() && carries(#[trigger] l[t], w) }
    /// A reply goes to the client, an operation to the member at its address.
    open spec fn dst(&self, cfg: Replicas, w: Msg) -> int {
        match w {
            Msg::Hello { .. } => 0,
            Msg::Write { to } | Msg::Read { to } => if exists|i: int| 0 < i < cfg.addrs.len() && #[trigger] cfg.addrs[i] == to { choose|i: int| 0 < i < cfg.addrs.len() && #[trigger] cfg.addrs[i] == to } else { -1 },
        }
    }
    open spec fn is_rcv(&self, e: Entry<S>) -> bool { e is Recv }
    open spec fn rcv_pos(&self, cfg: Replicas, log: Log, k: int) -> int { gx::trig_pos::<S>(log, k) }
    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: Replicas, i: int, log: Log, k: int) {
        lemma_boundaries_adjacent::<S>(log, k);
        gx::lemma_opener_pos::<S>(log, seg_hi::<S>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: Replicas, i: int, li: Log, k: int, j: int, lj: Log, h: int, w: Msg) {
        lemma_boundaries_adjacent::<S>(li, k);
        gx::lemma_opener_pos::<S>(li, seg_hi::<S>(li, k) - 1);
        assert(S::consumed(cfg, i, li, k) == Some(w));
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && carries(#[trigger] lh[t], w);
        assert(lj[t] == lh[t]);
        let k1 = gx::lemma_seg_containing::<S>(lj, t);
        lemma_boundaries_adjacent::<S>(lj, k1);
        gx::lemma_send_between::<S>(lj, seg_lo::<S>(lj, k1), seg_hi::<S>(lj, k1), t);
        assert(S::emits(cfg, j, lj, k1, S::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<S>(lj) && seg_lo::<S>(lj, k1) <= t < seg_hi::<S>(lj, k1) && t < h && !is_mark::<S>(lj[t])
            && S::emits(cfg, j, lj, k1, S::consumed(cfg, i, li, k)->Some_0));
    }
}

/// The client's run: `st[c]` is the worker before its call `c`, and the last one is the worker at the end.
pub open spec fn client_run<H: Host>(st: Seq<Worker<H>>, ts: Seq<int>, te: Seq<int>) -> NodeRun<S, Msg> {
    NodeRun {
        logs: Seq::new(st.len(), |c: int| st[c].journal.log@@),
        sent: Seq::new(st.len(), |c: int| st[c].journal.sent@@),
        recvd: Seq::new(st.len(), |c: int| st[c].journal.received@@),
        ts,
        te,
    }
}

/// One call of the worker did one operation.
pub open spec fn call<H: Host>(a: Worker<H>, b: Worker<H>) -> bool { exists|op: Op| #[trigger] b.did(&a, op) }

/// Call `c` of a run did one operation.
pub open spec fn called<H: Host>(st: Seq<Worker<H>>, c: int) -> bool { call(st[c], st[c + 1]) }

/// Clause 1 at call `c`.
pub open spec fn grew<H: Host>(st: Seq<Worker<H>>, c: int) -> bool { newest_grows(st[c].journal.state(), st[c + 1].journal.state()) }

/// What the worker's own code guarantees over a run: it started, and then each call did one operation.
pub open spec fn client_ok<H: Host>(g: Replicas, st: Seq<Worker<H>>) -> bool {
    &&& st.len() > 0
    &&& st[0].inv() && st[0].journal.received@@.len() == 0 && st[0].journal.consts() == (Consts { set: g, me: 0 })
    &&& forall|c: int| 0 <= c < st.len() - 1 ==> #[trigger] called(st, c)
}

proof fn kept<H: Host>(g: Replicas, st: Seq<Worker<H>>, c: int)
    requires client_ok(g, st), 0 <= c < st.len(),
    ensures st[c].inv(), st[c].journal.consts() == (Consts { set: g, me: 0 }), st[c].fixed() == st[0].fixed(), st[0].history@@.is_prefix_of(st[c].history@@),
        st[c].history@@.len() == st[0].history@@.len() + c,
        c < st.len() - 1 ==> called(st, c),
    decreases c,
{
    if c > 0 {
        kept(g, st, c - 1);
        assert(called(st, c - 1));
    }
}

/// What reaches the client: a message on the worker's channel, or an operation that needs a server. An operation takes a copy of the
/// description (`Look`), and later chooses by the copy number `by` (`Select`). Messages and other operations may come in between, a copy
/// may be used again or never, and later copies may be used first.
pub enum Input<S: ServerHandle, P: Predicate> {
    Message(UpdateMessage),
    Look,
    Select { by: usize, criteria: Option<SelectionCriteria<P>>, servers: AddressMap<S>, deprioritized: Option<Vec<ServerAddress>> },
}

impl<S: ServerHandle, P: Predicate> Input<S, P> {
    pub open spec fn ok(&self, n: Names) -> bool {
        match self { Input::Message(m) => m.ok(n), Input::Look => true, Input::Select { servers, .. } => servers.inv() }
    }

    /// `op` is this input, done.
    pub open spec fn is(&self, n: Names, op: Op) -> bool {
        match self {
            Input::Message(m) => m.is(n, op),
            Input::Look => op is Look,
            Input::Select { by, criteria, servers, deprioritized } => op matches Op::Select { by: b, shown, criteria: c, avoid, servers: pools, choice }
                && b == by && c == asked(*criteria)
                && avoid == shunned(*deprioritized) && pools == servers@.dom(),
        }
    }
}

/// How many copies were taken.
pub open spec fn copies<S: ServerHandle, P: Predicate>(inputs: Seq<Input<S, P>>) -> nat
    decreases inputs.len(),
{
    if inputs.len() == 0 { 0 } else { copies(inputs.drop_last()) + if inputs.last() is Look { 1nat } else { 0 } }
}

/// The caller can only choose by a copy that it has taken.
pub open spec fn has_copy<S: ServerHandle, P: Predicate>(inputs: Seq<Input<S, P>>, i: int) -> bool { inputs[i] matches Input::Select { by, .. } ==> by < copies(inputs.take(i)) }

/// The criteria of an operation. Without any it asks for the primary.
pub open spec fn asked<P: Predicate>(c: Option<SelectionCriteria<P>>) -> Criteria { match c { Some(c) => c@, None => for_write() } }

pub open spec fn shunned(d: Option<Vec<ServerAddress>>) -> Set<Addr> { match d { Some(v) => addrs(v@), None => Set::empty() } }

/// What one operation leaves in the history and on the host's record.
proof fn one_done<H: Host>(a: Worker<H>, b: Worker<H>, op: Op)
    requires a.inv(), b.did(&a, op),
    ensures
        b.inv(), asked_more(&a.host, &b.host), b.fixed() == a.fixed(), call(a, b), b.history@@.last().op == op,
        b.host.told() == a.host.told() + b.history@@.last().said, b.history@@.drop_last() == a.history@@, b.history@@.len() == a.history@@.len() + 1,
        b.host.questions() + all_questions(a.history@@) <= a.host.questions() + all_questions(b.history@@),
{
    hide(Worker::inv); hide(does); hide(event); hide(Worker::fixed);
    history_ends_here(a);
    one_more_asked(a, b, op);
    assert(b.history@@.drop_last() =~= a.history@@);
    assert(b.host.told() =~= a.host.told() + said(&a.host, &b.host));
}

/// The copies that the operations hold are those that the worker gave them.
pub open spec fn all_held<H: Host>(w: Worker<H>, held: Seq<TopologyDescription>) -> bool {
    &&& looked(w.history@@).len() == held.len()
    &&& forall|i: int| 0 <= i < held.len() ==> w.gave(&#[trigger] held[i], i as nat)
}

/// They stay so in the next operation.
proof fn still_held<H: Host>(a: Worker<H>, b: Worker<H>, op: Op, held: Seq<TopologyDescription>)
    requires b.did(&a, op), all_held(a, held),
    ensures !(op is Look) ==> all_held(b, held), forall|d: TopologyDescription| op is Look && #[trigger] b.gave(&d, held.len()) ==> all_held(b, held.push(d)),
{
    hide(Worker::inv); hide(does); hide(event); hide(Worker::fixed); hide(went_by);
    one_look_more(a.history@@, b.history@@.last());
    assert(b.history@@ =~= a.history@@.push(b.history@@.last()));
    assert forall|i: int| 0 <= i < held.len() implies b.gave(&#[trigger] held[i], i as nat) by { still_gave(a, b, op, held[i], i as nat); }
}

/// One input: a message is handled, an operation takes a copy, or it is given a server or none.
fn done<H: Host, S: ServerHandle, P: Predicate>(w: &mut Worker<H>, held: &mut Vec<TopologyDescription>, input: Input<S, P>)
    requires old(w).inv(), input.ok(old(w).host.names()), all_held(*old(w), old(held)@), input matches Input::Select { by, .. } ==> by < old(held)@.len(),
    ensures
        all_held(*w, held@), held@.len() == old(held)@.len() + if input is Look { 1nat } else { 0 },
        w.inv(), asked_more(&old(w).host, &w.host), w.fixed() == old(w).fixed(), call(*old(w), *w), input.is(w.host.names(), w.history@@.last().op),
        w.host.told() == old(w).host.told() + w.history@@.last().said, w.history@@.drop_last() == old(w).history@@, w.history@@.len() == old(w).history@@.len() + 1,
        w.host.questions() + all_questions(old(w).history@@) <= old(w).host.questions() + all_questions(w.history@@),
{
    hide(Worker::did); hide(Worker::inv); hide(Worker::gave); hide(all_held);
    let ghost n = w.host.names();
    let ghost was = *w;
    match input {
        Input::Message(m) => {
            let ghost m0 = m;
            w.handle(m);
            proof {
                let op = choose|op: Op| #[trigger] m0.is(n, op) && w.did(&was, op);
                one_done(was, *w, op);
                still_held(was, *w, op, held@);
            }
        }
        Input::Look => {
            proof { all_are_held(*w, held@); }
            let ghost before = held@;
            let state = w.observe_latest();
            held.push(state);
            proof {
                one_done(was, *w, Op::Look);
                still_held(was, *w, Op::Look, before);
            }
        }
        Input::Select { by, criteria, servers, deprioritized } => {
            proof { all_are_held(*w, held@); }
            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());
            proof {
                let op = Op::Select { by: by as nat, shown: held@[by as int]@, criteria: asked(criteria), avoid: shunned(deprioritized), servers: servers@.dom(), choice: choice_of(r) };
                assert(w.did(&was, op));
                one_done(was, *w, op);
                still_held(was, *w, op, held@);
            }
        }
    }
}

proof fn all_are_held<H: Host>(w: Worker<H>, held: Seq<TopologyDescription>)
    requires all_held(w, held),
    ensures looked(w.history@@).len() == held.len(), forall|i: int| 0 <= i < held.len() ==> w.gave(&#[trigger] held[i], i as nat),
{
}

proof fn one_worker<H: Host>(g: Replicas, w: Worker<H>)
    requires w.inv(), w.journal.received@@.len() == 0, w.journal.consts() == (Consts { set: g, me: 0 }),
    ensures client_ok(g, seq![w]),
{
}

proof fn one_more<H: Host>(g: Replicas, st: Seq<Worker<H>>, w: Worker<H>)
    requires client_ok(g, st), call(st.last(), w),
    ensures client_ok(g, st.push(w)),
{
    let t = st.push(w);
    assert forall|c: int| 0 <= c < t.len() - 1 implies #[trigger] called(t, c) by { if c < st.len() - 1 { assert(called(st, c)); } }
}

/// None is held at the start.
proof fn none_held<H: Host>(n: Names, o: &ClientOptions, w: Worker<H>)
    requires opened(n, o, w.history@@),
    ensures all_held(w, seq![]),
{
    let h = w.history@@;
    reveal_with_fuel(looked, 3);
}

/// The client, run: it starts, and does whatever comes, in order. `st` is the worker before each call and after the last. So `client_ok`
/// is what the code does and no premise, and nothing that came was dropped. All that the host said is in the history, at the operation
/// during which it said it, and the host was asked no more often than the operations are allowed to.
#[verifier::spinoff_prover]
pub fn run_client<H: Host, S: ServerHandle, P: Predicate>(host: H, options: &ClientOptions, inputs: Vec<Input<S, P>>, Ghost(g): Ghost<Replicas>)
    -> (r: (Worker<H>, Ghost<Seq<Worker<H>>>))
    requires forall|i: int| 0 <= i < inputs@.len() ==> (#[trigger] inputs@[i]).ok(host.names()), forall|i: int| 0 <= i < inputs@.len() ==> #[trigger] has_copy(inputs@, i),
    ensures
        client_ok(g, r.1@), r.1@.last() == r.0, r.1@.len() == inputs@.len() + 1,
        opened(host.names(), options, r.1@[0].history@@), r.0.fixed() == fixed_of(&host, options),
        forall|i: int| 0 <= i < inputs@.len() ==> (#[trigger] inputs@[i]).is(host.names(), r.1@[i + 1].history@@.last().op),
        r.0.host.told() == host.told() + all_said(r.0.history@@), r.0.host.questions() <= host.questions() + all_questions(r.0.history@@),
{
    hide(Worker::inv);
    hide(call);
    hide(client_ok);
    hide(Input::is);
    hide(all_held);
    let mut inputs = inputs;
    let ghost all = inputs@;
    let ghost n = host.names();
    let ghost t0 = host.told();
    let ghost q0 = host.questions();
    let mut w = Worker::initialize(host, options, Ghost(Consts { set: g, me: 0 }));
    let ghost mut st = seq![w];
    let ghost first = w;
    let mut held: Vec<TopologyDescription> = Vec::new();
    proof {
        one_worker(g, w);
        none_held(n, options, w);
        assert(held@ =~= seq![]);
        assert(all.take(0) =~= seq![]);
    }
    let mut left = inputs.len();
    inputs.reverse();
    while left > 0
        invariant
            left == inputs@.len(), left <= all.len(), w.host.names() == n, w.inv(), client_ok(g, st), st.last() == w, st.len() == all.len() - left + 1, st[0] == first,
            w.fixed() == first.fixed(), w.host.told() == t0 + all_said(w.history@@), w.host.questions() <= q0 + all_questions(w.history@@),
            forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).ok(n), forall|i: int| 0 <= i < all.len() ==> #[trigger] has_copy(all, i),
            all_held(w, held@), held@.len() == copies(all.take(all.len() - left)),
            forall|i: int| 0 <= i < left ==> #[trigger] inputs@[i] == all[all.len() - 1 - i],
            forall|i: int| 0 <= i < all.len() - left ==> (#[trigger] all[i]).is(n, st[i + 1].history@@.last().op),
        decreases left,
    {
        let ghost before = st;
        let ghost k = all.len() - left;
        if let Some(input) = inputs.pop() {
            proof { assert(input == all[k] && has_copy(all, k)); }
            let ghost w0 = w;
            done(&mut w, &mut held, input);
            proof {
                assert(all.take(k + 1).drop_last() =~= all.take(k) && all.take(k + 1).last() == input);
                assert(w.host.told() =~= t0 + all_said(w.history@@));
                one_more(g, before, w);
                st = before.push(w);
                assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] all[i]).is(n, st[i + 1].history@@.last().op) by { if i < k { assert(st[i + 1] == before[i + 1]); } }
            }
        }
        left -= 1;
    }
    (w, Ghost(st))
}

/// The client alone, whatever the replies say: no premise on the servers or the network.
#[verifier::spinoff_prover]
pub proof fn theorem_client<H: Host>(g: Replicas, st: Seq<Worker<H>>)
    requires client_ok(g, st),
    ensures
        // every operation was done as the standard's table and rules say, in order
        all_done(st[0].fixed(), st.last().history@@),
        st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,
        // clause 1, at every call
        forall|c: int| 0 <= c < st.len() - 1 ==> #[trigger] grew(st, c),
        // clauses 2 and 3, at every call
        forall|c: int| 0 <= c < st.len() ==> client_safe(#[trigger] st[c].journal.state()) && shows(st[c].topology_description@, st[c].journal.state()),
        forall|c: int, a: Addr| 0 <= c < st.len() ==> #[trigger] no_stale_server(st[c], a),
{
    hide(Worker::inv); hide(call); hide(all_done); hide(newest_grows); hide(client_safe); hide(shows); hide(no_stale_server); hide(holds);
    kept(g, st, st.len() - 1);
    worker_is_safe(st.last());
    assert forall|c: int| 0 <= c < st.len() - 1 implies #[trigger] grew(st, c) by {
        kept(g, st, c);
        call_grows(st[c], st[c + 1]);
    }
    assert forall|c: int| 0 <= c < st.len() implies client_safe(#[trigger] st[c].journal.state()) && shows(st[c].topology_description@, st[c].journal.state()) by {
        kept(g, st, c);
        worker_is_safe(st[c]);
    }
    assert forall|c: int, a: Addr| 0 <= c < st.len() implies #[trigger] no_stale_server(st[c], a) by {
        kept(g, st, c);
        worker_is_safe(st[c]);
        server_is_not_stale(st[c], a);
    }
}

proof fn call_grows<H: Host>(a: Worker<H>, b: Worker<H>)
    requires call(a, b),
    ensures newest_grows(a.journal.state(), b.journal.state()),
{
}

#[verifier::spinoff_prover]
proof fn worker_is_safe<H: Host>(w: Worker<H>)
    requires w.inv(),
    ensures client_safe(w.journal.state()), shows(w.topology_description@, w.journal.state()), holds(w.journal.state()), all_done(w.fixed(), w.history@@),
{
    holds_is_safe(w.journal.state());
}

#[verifier::spinoff_prover]
proof fn server_is_not_stale<H: Host>(w: Worker<H>, a: Addr)
    requires shows(w.topology_description@, w.journal.state()), holds(w.journal.state()),
    ensures no_stale_server(w, a),
{
    let t = w.topology_description@;
    if is_set(t) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary { no_stale_primary_in(t, w.journal.state(), a); }
}

/// Clause 2 on the description: a server of a replica set that it calls RSPrimary is not below (maxElectionId, maxSetVersion), but for the
/// corner before 6.0 that `no_stale_primary` names.
pub open spec fn no_stale_server<H: Host>(w: Worker<H>, a: Addr) -> bool {
    let t = w.topology_description@;
    is_set(t) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary ==> {
        let k = claim_of(hello_of(t.servers[a])->0)->0;
        &&& k.modern ==> t.newest == k.tuple
        &&& !below(k.modern, k.tuple, t.newest) || !k.modern && (!whole(k.tuple) || after_half(w.journal.state().trusted))
    }
}

proof fn client_node_ok<H: Host>(g: Replicas, st: Seq<Worker<H>>, ts: Seq<int>, te: Seq<int>)
    requires client_ok(g, st), ts.len() == st.len() - 1, te.len() == ts.len(),
    ensures gx::node_ok::<S, Wire>(Wire, g, 0, client_run(st, ts, te)),
{
    let r = client_run(st, ts, te);
    assert(gx::shape_ok(r));
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        assert(called(st, c));
        let op = choose|op: Op| #[trigger] st[c + 1].did(&st[c], op);
        lemma_log_grows_refl::<S>(st[c].journal.log@@);
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<S, Wire>(Wire, g, 0, r, c) by {
        kept(g, st, c);
        let j = st[c].journal;
        let l = j.log@@;
        assert(r.logs[c] == l && r.sent[c] == j.sent@@ && r.recvd[c] == j.received@@);
        assert forall|u: int| 0 <= u < j.sent@@.len() implies Wire.recorded(g, 0, l, #[trigger] j.sent@@[u]) by {
            gx::lemma_picks_from(l, handed(), u);
            let q = choose|q: int| 0 <= q < l.len() && handed()(#[trigger] l[q]) == Some(tx(l)[u]);
            assert(carries(l[q], tx(l)[u]));
        }
        assert forall|q: int| 0 <= q < l.len() && Wire.is_rcv(#[trigger] l[q]) implies exists|t: int| 0 <= t < j.received@@.len() && Wire.reads(g, 0, l[q], #[trigger] j.received@@[t]) by {
            gx::lemma_picks_has(l, taken(), q);
            let t = choose|t: int| 0 <= t < rx(l).len() && #[trigger] rx(l)[t] == taken()(l[q])->Some_0;
            assert(Wire.reads(g, 0, l[q], j.received@@[t]));
        }
    }
}

/// The members' part: each is a contract node (docs/ghost-log/sdam/host-contract.md). Its log is certified against the model's member:
/// it wins elections in later and later terms, and answers with the electionId of the election it won last.
pub open spec fn members_ok(g: Replicas, runs: Seq<NodeRun<S, Msg>>) -> bool {
    &&& runs.len() == g.addrs.len()
    &&& forall|i: int| 0 < i < runs.len() ==> gx::node_ok::<S, Wire>(Wire, g, i, #[trigger] runs[i])
            && node_cert_from::<S>(Node::Member(member_start()), gx::final_log(runs[i]), Consts { set: g, me: i })
}

/// World `k` takes one step of the model to the next.
pub open spec fn stepped(g: Replicas, worlds: Seq<World>, k: int) -> bool { S::dnext(g, worlds[k], worlds[k + 1]) }

/// What the run is an instance of: a behavior of the model, which starts at the start, takes one step after another, and in which the client
/// ends as the worker did.
pub open spec fn is_world(g: Replicas, worlds: Seq<World>, last: Client) -> bool {
    &&& worlds.len() > 0
    &&& worlds[0] == S::dinit(g)
    &&& forall|k: int| 0 <= k < worlds.len() - 1 ==> #[trigger] stepped(g, worlds, k)
    &&& client_in(worlds.last()) == last
}

/// The run of the client and the members. Premises: P1 (`timing_ok`: a node's calls do not overlap; an operation's look and its choice are
/// two calls, and others may come in between), P2 and P3 (`net_ok`: what is handed in
/// was handed out before, by some node, and is addressed to the one that gets it), the members' contracts (`members_ok`), and electionIds
/// that grow with the term (`set_ok`).
#[verifier::spinoff_prover]
pub proof fn theorem_exec_sdam<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>) -> (worlds: Seq<World>)
    requires
        set_ok(g),
        client_ok(g, st),
        members_ok(g, runs),
        runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1, runs[0] == client_run(st, runs[0].ts, runs[0].te),
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
    ensures
        is_world(g, worlds, st.last().journal.state()),
        // at every step of it: clause 3 in terms of elections, and clauses 2 and 3 in terms of tuples
        forall|k: int| 0 <= k < worlds.len() ==> writes_follow_elections(g, #[trigger] worlds[k]) && client_safe(client_in(worlds[k])),
        // what holds of the worker alone (`theorem_client`)
        all_done(st[0].fixed(), st.last().history@@),
        st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,
        forall|c: int| 0 <= c < st.len() - 1 ==> #[trigger] grew(st, c),
        forall|c: int| 0 <= c < st.len() ==> client_safe(#[trigger] st[c].journal.state()) && shows(st[c].topology_description@, st[c].journal.state()),
        forall|c: int, a: Addr| 0 <= c < st.len() ==> #[trigger] no_stale_server(st[c], a),
{
    hide(Worker::inv); hide(client_ok); hide(members_ok); hide(client_run); hide(set_ok); hide(is_world); hide(gx::net_ok); hide(gx::timing_ok);
    hide(writes_follow_elections); hide(client_safe); hide(shows); hide(no_stale_server); hide(grew); hide(all_done);
    theorem_client(g, st);
    run_is_a_world(g, st, runs)
}

/// The run is a behavior of the model, and every world of it is safe.
#[verifier::spinoff_prover]
proof fn run_is_a_world<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>) -> (worlds: Seq<World>)
    requires
        set_ok(g), client_ok(g, st), members_ok(g, runs),
        runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1, runs[0] == client_run(st, runs[0].ts, runs[0].te),
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
    ensures
        is_world(g, worlds, st.last().journal.state()),
        forall|k: int| 0 <= k < worlds.len() ==> writes_follow_elections(g, #[trigger] worlds[k]) && client_safe(client_in(worlds[k])),
{
    hide(Worker::inv); hide(client_ok); hide(members_ok); hide(client_run); hide(gx::net_ok); hide(gx::timing_ok); hide(gx::exec_ok); hide(gx::finals); hide(certs_ok); hide(causal); hide(sched_ok);
    hide(writes_follow_elections); hide(client_safe); hide(world_step); hide(count); hide(nsegs); hide(replay); hide(ds_at); hide(fully_closed);
    let logs = gx::finals(runs);
    certified(g, st, runs);
    let sched = gx::theorem_exec_run::<S, Wire>(Wire, g, runs);
    let worlds = behavior_of::<S>(g, logs, sched);
    assert forall|k: int| 0 <= k < worlds.len() implies writes_follow_elections(g, #[trigger] worlds[k]) && client_safe(client_in(worlds[k])) by {
        world_at(g, logs, sched, k);
    }
    assert forall|k: int| 0 <= k < worlds.len() - 1 implies #[trigger] stepped(g, worlds, k) by { assert(worlds[k] == behavior_of::<S>(g, logs, sched)[k]); }
    assert(count(sched, 0, sched.len() as int) == nsegs::<S>(logs[0]));
    world_at_end(g, logs, sched);
    assert(worlds.last() == worlds[sched.len() as int]);
    worlds
}

/// The runs are what the composition theorem asks for.
proof fn certified<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>)
    requires
        set_ok(g), client_ok(g, st), members_ok(g, runs),
        runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1, runs[0] == client_run(st, runs[0].ts, runs[0].te),
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
    ensures
        certs_ok::<S>(g, gx::finals(runs)), gx::exec_ok::<S, Wire>(Wire, g, runs),
        gx::finals(runs)[0] == st.last().journal.log@@, fully_closed::<S>(gx::finals(runs)[0]), st.last().journal.inv(),
{
    let logs = gx::finals(runs);
    kept(g, st, st.len() - 1);
    client_node_ok(g, st, runs[0].ts, runs[0].te);
    assert(gx::final_log(runs[0]) == st.last().journal.log@@);
    assert forall|i: int| 0 <= i < S::n(g) implies node_cert_from::<S>(S::init_of(g, i), #[trigger] logs[i], S::consts(g, i)) by {
        assert(logs[i] == gx::final_log(runs[i]));
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<S, Wire>(Wire, g, i, #[trigger] runs[i]) by {}
}

/// Every world of the run is safe.
#[verifier::spinoff_prover]
proof fn world_at(g: Replicas, logs: Seq<Log>, sched: Seq<int>, k: int)
    requires certs_ok::<S>(g, logs), sched_ok::<S>(g, logs, sched), causal::<S>(g, logs, sched), 0 <= k <= sched.len(), set_ok(g),
    ensures writes_follow_elections(g, ds_at::<S>(g, logs, sched, k)), client_safe(client_in(ds_at::<S>(g, logs, sched, k))),
{
    hide(writes_follow_elections); hide(client_safe); hide(world_ok); hide(certs_ok); hide(causal); hide(sched_ok);
    lemma_ds_at_props::<S>(g, logs, sched, k);
    world_is_safe(g, ds_at::<S>(g, logs, sched, k));
}

/// The last world has the client's whole log behind it.
proof fn world_at_end(g: Replicas, logs: Seq<Log>, sched: Seq<int>)
    requires
        certs_ok::<S>(g, logs), sched_ok::<S>(g, logs, sched), causal::<S>(g, logs, sched), g.addrs.len() > 0,
        count(sched, 0, sched.len() as int) == nsegs::<S>(logs[0]), fully_closed::<S>(logs[0]),
    ensures ds_at::<S>(g, logs, sched, sched.len() as int).nodes[0] == replay::<S>(logs[0]),
{
    let n = sched.len() as int;
    last_props(g, logs, sched);
    whole_log(logs[0]);
    assert(S::node_of(ds_at::<S>(g, logs, sched, n), 0) == replay::<S>(logs[0]));
}

proof fn last_props(g: Replicas, logs: Seq<Log>, sched: Seq<int>)
    requires certs_ok::<S>(g, logs), sched_ok::<S>(g, logs, sched), causal::<S>(g, logs, sched),
    ensures ds_props::<S>(g, logs, sched, sched.len() as int, ds_at::<S>(g, logs, sched, sched.len() as int)),
{
    lemma_ds_at_props::<S>(g, logs, sched, sched.len() as int);
}

/// The last segment of a closed log ends where the log does.
proof fn whole_log(l: Log)
    requires fully_closed::<S>(l),
    ensures replay::<S>(l.take(seg_lo::<S>(l, nsegs::<S>(l)))) == replay::<S>(l),
{
    lemma_boundaries_basic::<S>(l);
    crate::protocol::ghost_log_core::lemma_replay_over_marks::<S>(l, boundaries::<S>(l).last(), l.len() as int);
    assert(l.take(l.len() as int) =~= l);
}

} // verus!
