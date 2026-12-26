//! The ghost journal of the client: the replies it took in, and the operations it sent. Each action is recorded whole, where its message
//! crosses the boundary of the driver.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_exec::picks;
use crate::protocol::ghost_log_handle::{GHist, GLog, apply_all};
use crate::protocol::ghost_log_io::{recvd_gains, sent_gains, IoRec};
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::Sdam::elections::*;
use crate::protocol::Sdam::system::{after, can, trigger_of, Consts, Node, S as P};

verus! {

pub type Log = Seq<Entry<P>>;

pub open spec fn taken() -> spec_fn(Entry<P>) -> Option<Msg> { |e: Entry<P>| match e { Entry::Recv(_, m) => Some(m), _ => None } }
pub open spec fn handed() -> spec_fn(Entry<P>) -> Option<Msg> { |e: Entry<P>| match e { Entry::Send(_, m) => Some(m), _ => None } }

/// The replies the log says were taken in.
pub open spec fn rx(l: Log) -> Seq<Msg> { picks(l, taken()) }
/// The operations the log says were sent.
pub open spec fn tx(l: Log) -> Seq<Msg> { picks(l, handed()) }

pub struct Journal {
    pub log: Tracked<GLog<P>>,
    pub received: Tracked<GHist<Msg>>,
    pub sent: Tracked<GHist<Msg>>,
    pub input: Tracked<IoRec<Msg>>,
    pub output: Tracked<IoRec<Msg>>,
}

/// What an action adds to the receive record.
pub open spec fn gained(e: Event) -> Seq<Msg> { match e { Event::Hear { at, hello, .. } => seq![Msg::Hello { at, hello }], _ => seq![] } }

impl Journal {
    pub open spec fn state(&self) -> Client { replay::<P>(self.log@@)->Client_0 }
    pub open spec fn consts(&self) -> Consts { self.log@.consts() }

    pub open spec fn io_ok(&self) -> bool {
        &&& self.received@@ == rx(self.log@@)
        &&& self.input@@ == self.received@@
        &&& self.sent@@ == tx(self.log@@)
        &&& self.output@@ == self.sent@@
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.log@.start() == Node::Client(client_start())
        &&& replay::<P>(self.log@@) is Client
        &&& log_inv::<P>(self.log@@, self.consts())
        &&& valid::<P>(self.log@@)
        &&& wf::<P>(self.log@@)
        &&& routed::<P>(self.log@@)
        &&& self.io_ok()
        &&& fully_closed::<P>(self.log@@)
        &&& self.log@.perm() is None
        &&& holds(self.state())
    }

    /// The one action `e` was recorded, with what it took in and sent.
    pub open spec fn did(&self, old: Journal, e: Event) -> bool {
        &&& self.inv() && self.consts() == old.consts()
        &&& self.state() == client_after(old.state(), e)
        &&& newest_grows(old.state(), self.state())
        &&& recvd_gains(old.received@@, self.received@@, gained(e))
        &&& sent_gains(old.sent@@, self.sent@@, client_sends(e))
        &&& log_grows::<P>(old.log@@, self.log@@)
    }

    pub fn new(Ghost(c): Ghost<Consts>) -> (j: Self)
        ensures j.inv(), j.state() == client_start(), j.consts() == c, j.log@@.len() == 0, j.received@@ == Seq::<Msg>::empty(), j.sent@@ == Seq::<Msg>::empty(),
    {
        let tracked log = GLog::<P>::new(c);
        proof {
            GLog::<P>::lemma_spec_of(seq![], c);
            log.lemma_ok();
            holds_at_start();
            lemma_routed_empty::<P>();
        }
        let tracked received: GHist<Msg> = GHist::new(seq![]);
        let tracked sent: GHist<Msg> = GHist::new(seq![]);
        let tracked input = IoRec::<Msg>::new();
        let tracked output = IoRec::<Msg>::new();
        Journal { log: Tracked(log), received: Tracked(received), sent: Tracked(sent), input: Tracked(input), output: Tracked(output) }
    }

    /// A reply was handed to the driver.
    pub(super) fn hear(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).inv(), client_can(old(self).state(), e), e is Hear,
        ensures self.did(*old(self), e),
    { self.record_action(Ghost(e)); }

    /// The driver hands out the server that it chose for an operation.
    pub(super) fn hand_out(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).inv(), client_can(old(self).state(), e), e is Write || e is Read,
        ensures self.did(*old(self), e),
    { self.record_action(Ghost(e)); }

    /// Something happened inside the driver, or an operation looked. Nothing crosses.
    pub(super) fn note(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).inv(), client_can(old(self).state(), e), e is Forget || e is Look,
        ensures self.did(*old(self), e), self.received@@ == old(self).received@@, self.sent@@ == old(self).sent@@,
    {
        self.record_action(Ghost(e));
        proof { assert(self.received@@ =~= old(self).received@@ && self.sent@@ =~= old(self).sent@@); }
    }

    /// Records the action `e`.
    fn record_action(&mut self, Ghost(e): Ghost<Event>)
        requires old(self).inv(), client_can(old(self).state(), e),
        ensures self.did(*old(self), e),
    {
        proof {
            let s = self.state();
            holds_step(s, e);
            record(self.log.borrow_mut(), self.received.borrow_mut(), self.sent.borrow_mut(), e);
            if gained(e).len() > 0 { self.input.borrow_mut().cross(gained(e)); } else { assert(old(self).received@@ + gained(e) =~= old(self).received@@); }
            if client_sends(e).len() > 0 { self.output.borrow_mut().cross(client_sends(e)); } else { assert(old(self).sent@@ + client_sends(e) =~= old(self).sent@@); }
        }
    }
}

proof fn projections(l: Log, x: Entry<P>)
    ensures
        rx(l.push(x)) == match x { Entry::Recv(_, m) => rx(l).push(m), _ => rx(l) },
        tx(l.push(x)) == match x { Entry::Send(_, m) => tx(l).push(m), _ => tx(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// One action, whole: its permission first, then its write, its message if it has one, and the close.
proof fn record(tracked g: &mut GLog<P>, tracked received: &mut GHist<Msg>, tracked sent: &mut GHist<Msg>, e: Event)
    requires
        old(g).start() == P::init(), old(g).perm() is None, fully_closed::<P>(old(g)@), valid::<P>(old(g)@), routed::<P>(old(g)@),
        old(received)@ == rx(old(g)@), old(sent)@ == tx(old(g)@),
        replay::<P>(old(g)@) is Client, client_can(replay::<P>(old(g)@)->Client_0, e),
    ensures
        g.start() == P::init(), g.consts() == old(g).consts(), g.perm() is None, fully_closed::<P>(g@), valid::<P>(g@),
        log_inv::<P>(g@, g.consts()), wf::<P>(g@), routed::<P>(g@),
        replay::<P>(g@) == Node::Client(client_after(replay::<P>(old(g)@)->Client_0, e)),
        received@ == rx(g@), sent@ == tx(g@),
        received@ == old(received)@ + gained(e),
        sent@ == old(sent)@ + client_sends(e),
        log_grows::<P>(old(g)@, g@),
{
    g.lemma_ok();
    let l = g@;
    let s = replay::<P>(l);
    let t = after(s, e);
    let x = trigger_of(e);
    let out = client_sends(e);
    let perm = Perm::<P> { label: e, post: t, sends: out };
    let w = seq![((), t)];
    assert(can(g.consts(), s, e));
    assert(apply_all::<P>(s, w) == t) by {
        reveal_with_fuel(apply_all, 2);
        assert(w.drop_first() =~= seq![]);
    }

    lemma_seg_open::<P>(l, x, g.consts());
    lemma_log_grows_push::<P>(l, x);
    lemma_valid_push::<P>(l, x);
    lemma_routed_push_non_close::<P>(l, x);
    projections(l, x);
    g.open_with(x, perm, w);
    if let Event::Hear { at, hello, .. } = e { received.push(Msg::Hello { at, hello }); }
    assert(received@ =~= old(received)@ + gained(e));

    let l1 = g@;
    let set = Entry::<P>::Set((), t);
    lemma_seg_set::<P>(l1, (), t, g.consts());
    lemma_log_grows_push::<P>(l1, set);
    lemma_log_grows_trans::<P>(l, l1, l1.push(set));
    lemma_valid_push::<P>(l1, set);
    lemma_routed_push_non_close::<P>(l1, set);
    projections(l1, set);
    g.set_next((), t);
    assert(w.drop_first() =~= seq![]);
    let l2 = g@;

    if out.len() > 0 {
        let m = out[0];
        let msg = Entry::<P>::Send(0, m);
        lemma_seg_send::<P>(l2, 0, m, g.consts());
        lemma_log_grows_push::<P>(l2, msg);
        lemma_log_grows_trans::<P>(l, l2, l2.push(msg));
        lemma_valid_push::<P>(l2, msg);
        lemma_routed_push_non_close::<P>(l2, msg);
        projections(l2, msg);
        assert(perm.sends.take(0) =~= seq![]);
        g.send(0, m);
        sent.push(m);
    }
    assert(sent@ =~= old(sent)@ + out);

    let l3 = g@;
    let close = Entry::<P>::Close(e);
    assert(seg_sends::<P>(l3) =~= perm.sends);
    lemma_log_grows_push::<P>(l3, close);
    lemma_log_grows_trans::<P>(l, l3, l3.push(close));
    lemma_valid_push::<P>(l3, close);
    assert(seg_dsts_ok::<P>(l3, e)) by {
        lemma_no_close_after_last_boundary::<P>(l3);
        assert(last_boundary::<P>(l3) == last_boundary::<P>(l) && last_boundary::<P>(l) == l.len());
        assert forall|k: int| last_boundary::<P>(l3) <= k < l3.len() && (#[trigger] l3[k]) is Send implies
            P::dst_ok(e, group_trigger::<P>(l3, l3.len() as int), l3[k]->Send_0) by {
            assert(l3[l.len() as int] == x && l3[l.len() as int + 1] == set);
        }
    }
    lemma_routed_push_close::<P>(l3, e);
    projections(l3, close);
    lemma_replay_push_passive::<P>(l3, close);
    g.lemma_owed();
    g.close_done();
    g.lemma_ok();
}

} // verus!
