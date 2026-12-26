//! The operations on the topology, one at a time. Adapted from the MongoDB Rust driver, and changed: `TopologyWorker` of
//! driver/src/sdam/topology.rs, as far as it changes the topology description, and `select_server` of driver/src/client.rs, one attempt. An
//! attempt is two operations, as upstream's: it takes a copy of the description, and later chooses a server by that copy. Messages may be
//! handled in between, and other attempts may take their copies and choose. Each operation is recorded with the description it left.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{lemma_log_grows_refl, lemma_log_grows_trans, log_grows};
use crate::protocol::ghost_log_handle::GHist;
use crate::protocol::ghost_log_io::{recvd_gains, sent_same};
use crate::protocol::Sdam::elections::{Client, Event, Look, Msg};
use crate::protocol::Sdam::hello::{Addr, ClusterTime as SpecClusterTime, Hello};
use crate::protocol::Sdam::link::*;
use crate::protocol::Sdam::select as sel;
use crate::protocol::Sdam::select::{Criteria, Limits};
use crate::protocol::Sdam::system::Consts;
use crate::protocol::Sdam::table as sp;
use crate::protocol::Sdam::table::{lowered, Blame, Failure, Names, Settings, Told, Topology};
use super::hello::*;
use super::journal::*;
use super::server::*;
use super::server_selection::*;
use super::topology::*;
use super::types::*;

verus! {

/// What a selection came to.
pub enum Choice {
    Server(Addr),
    /// None is suitable now. Upstream waits for the next description and tries again.
    NoServer,
    /// The driver cannot talk to this server.
    Incompatible(Blame),
    MaxStalenessTooSmall,
}

/// One operation, as it reached the worker.
pub enum Op {
    /// The client starts with these settings.
    Start { settings: Settings },
    /// The one server of a load-balanced topology is there.
    Balancer { at: Addr },
    /// A check of `at` succeeded with this reply, and the clock was read at `updated`.
    Hello { at: Addr, hello: Hello, rtt: nat, updated: int },
    /// A check of `at` failed, or an operation did with an error that says that the server is not what it was.
    Failed { at: Addr, failure: Failure },
    /// The seed list was resolved again.
    Hosts { hosts: Set<Addr> },
    ClusterTime { time: SpecClusterTime },
    /// A copy of the description was taken, to choose a server by.
    Look,
    /// A server was asked for, by the copy number `by`, which is `shown`. `servers`: those that the driver has a connection pool for.
    Select { by: nat, shown: Topology, criteria: Criteria, avoid: Set<Addr>, servers: Set<Addr>, choice: Choice },
}

/// An operation that was done.
pub struct Done {
    pub op: Op,
    /// What the host said while it was done: the readings of the clock, and the random choices.
    pub said: Seq<Told>,
    /// The description that it left.
    pub left: Topology,
}

/// What no operation changes.
pub struct Fixed {
    pub names: Names,
    pub limits: Limits,
    pub max_hosts: nat,
}

/// The operation `op`, during which the host said `said`, is allowed to turn the description `t` into `u`, with the result it names.
pub open spec fn does(f: Fixed, t: Topology, op: Op, said: Seq<Told>, u: Topology) -> bool {
    match op {
        Op::Start { settings } => u == sp::initial(f.names, settings),
        Op::Balancer { at } => sp::updates(f.names, t, at, sp::balancer(), u),
        Op::Hello { at, hello, rtt, updated } => said.contains(Told::Time(updated)) && sp::updates(f.names, t, at, sp::replied(f.names, hello, rtt, updated), u),
        Op::Failed { at, failure } => sp::updates(f.names, t, at, sp::failed_server(failure), u),
        Op::Hosts { hosts } => sp::synced(t, hosts, f.max_hosts, u) && sp::by_lot(t, hosts, f.max_hosts, said, u),
        Op::ClusterTime { time } => u == sp::with_cluster_time(t, Some(time)),
        Op::Look => u == t,
        Op::Select { by, shown, criteria, avoid, servers, choice } => u == t && chooses(f, shown, criteria, avoid, servers, choice),
    }
}

/// The copies that were taken, in order: each is the description as it was then.
pub open spec fn looked(h: Seq<Done>) -> Seq<Topology>
    decreases h.len(),
{
    if h.len() == 0 { seq![] } else if h.last().op is Look { looked(h.drop_last()).push(h.last().left) } else { looked(h.drop_last()) }
}

/// A selection after the operations `h` goes by a copy that was taken in them.
pub open spec fn went_by(h: Seq<Done>, op: Op) -> bool { op matches Op::Select { by, shown, .. } ==> by < looked(h).len() && looked(h)[by as int] == shown }

/// The looks in the log are these copies.
pub open spec fn saw_all(looks: Seq<Look>, copies: Seq<Topology>) -> bool {
    looks.len() == copies.len() && forall|i: int| 0 <= i < looks.len() ==> saw(#[trigger] looks[i], copies[i])
}

pub open spec fn chooses(f: Fixed, t: Topology, criteria: Criteria, avoid: Set<Addr>, servers: Set<Addr>, choice: Choice) -> bool {
    let choices = sel::choices(t, avoid, criteria, f.limits);
    match choice {
        Choice::Incompatible(b) => t.incompatible == Some(b),
        Choice::MaxStalenessTooSmall => t.incompatible is None && is_set(t) && !staleness_ok(criteria, f.limits),
        Choice::Server(a) => t.incompatible is None && (is_set(t) ==> staleness_ok(criteria, f.limits)) && choices.contains(a) && servers.contains(a),
        Choice::NoServer => t.incompatible is None && (is_set(t) ==> staleness_ok(criteria, f.limits)) && choices.disjoint(servers),
    }
}

/// The action of the model that an operation is, if it is one. A selection that chose no server is none. An operation that asks for the
/// primary is a write to the model. The driver's writes do, but for an aggregation that ends in `$out` or `$merge` and a command of the
/// user's own, which go by the read preference they are given.
pub open spec fn event(f: Fixed, t: Topology, op: Op, u: Topology) -> Option<Event> {
    match op {
        Op::Hello { at, hello, rtt, updated } => Some(heard(f.names, t, at, hello, rtt, updated, u)),
        Op::Look => Some(Event::Look),
        Op::Select { by, criteria, choice, .. } => match choice {
            Choice::Server(a) => Some(if criteria == sel::for_write() { Event::Write { to: a, by } } else { Event::Read { to: a } }),
            _ => None,
        },
        _ => Some(forgot(u)),
    }
}

pub open spec fn all_done(f: Fixed, h: Seq<Done>) -> bool {
    &&& h.len() > 0 && h[0].op is Start
    &&& forall|k: int| 0 <= k < h.len() ==> does(f, #[trigger] before(h, k), h[k].op, h[k].said, h[k].left)
    &&& forall|k: int| 0 <= k < h.len() ==> went_by(#[trigger] h.take(k), h[k].op)
}

/// The description that operation `k` found.
pub open spec fn before(h: Seq<Done>, k: int) -> Topology { if k <= 0 { nowhere() } else { h[k - 1].left } }

/// What the host said during all of them.
pub open spec fn all_said(h: Seq<Done>) -> Seq<Told>
    decreases h.len(),
{
    if h.len() == 0 { seq![] } else { all_said(h.drop_last()) + h.last().said }
}

/// How many host names come with an operation.
pub open spec fn names_given(op: Op) -> nat {
    match op {
        Op::Start { settings } => settings.hosts.len(),
        Op::Hello { hello, .. } => sp::names_in(hello),
        Op::Hosts { hosts } => hosts.len(),
        Op::Balancer { .. } | Op::Failed { .. } | Op::ClusterTime { .. } | Op::Look | Op::Select { .. } => 0,
    }
}

/// How often the host may have been asked for anything during all of them.
pub open spec fn all_questions(h: Seq<Done>) -> nat
    decreases h.len(),
{
    if h.len() == 0 { 0 } else { all_questions(h.drop_last()) + sp::most_questions(before(h, h.len() - 1), names_given(h.last().op)) }
}

pub open spec fn nowhere() -> Topology {
    Topology {
        topology_type: sp::TopologyType::Unknown, single_seed: false, set_name: None, newest: crate::protocol::Sdam::elections::nothing(), servers: Map::empty(),
        incompatible: None, session_timeout: None, transactions: sp::Transactions::Undetermined, cluster_time: None,
    }
}

pub struct Worker<H: Host> {
    pub host: H,
    pub topology_description: TopologyDescription,
    pub journal: Journal,
    /// Every operation, with what the host said during it and the description it left.
    pub history: Tracked<GHist<Done>>,
}

/// An update message to the worker (`UpdateMessage`).
pub enum UpdateMessage {
    AdvanceClusterTime(ClusterTime),
    /// The monitor's `ServerDescription::new_from_hello_reply`.
    ServerUpdate { address: ServerAddress, reply: HelloReply, average_rtt: Duration },
    SyncHosts(Vec<ServerAddress>),
    /// `mark_server_as_unknown`: for a `MonitorError`, and for the `ApplicationError`s that upstream does not ignore.
    ServerError { address: ServerAddress, error: Error },
}

impl UpdateMessage {
    /// The host names of a resolved seed list are in lower case.
    pub open spec fn ok(&self, n: Names) -> bool {
        self matches UpdateMessage::SyncHosts(hosts) ==> forall|i: int| 0 <= i < hosts@.len() ==> lowered(n, (#[trigger] hosts@[i])@) == hosts@[i]@
    }

    /// The reply that this message brings, if it is one.
    pub open spec fn brings(&self, n: Names) -> Seq<Msg> {
        match self { UpdateMessage::ServerUpdate { address, reply, .. } => seq![Msg::Hello { at: lowered(n, address@), hello: reply@ }], _ => seq![] }
    }

    /// `op` is this message, taken in at some time.
    pub open spec fn is(&self, n: Names, op: Op) -> bool {
        match self {
            UpdateMessage::AdvanceClusterTime(to) => op == (Op::ClusterTime { time: to@ }),
            UpdateMessage::ServerUpdate { address, reply, average_rtt } =>
                op matches Op::Hello { at, hello, rtt, updated } && at == lowered(n, address@) && hello == reply@ && rtt == average_rtt.nanos,
            UpdateMessage::SyncHosts(hosts) => op == (Op::Hosts { hosts: addrs(hosts@) }),
            UpdateMessage::ServerError { address, error } => op == (Op::Failed { at: lowered(n, address@), failure: error@ }),
        }
    }
}

/// The replies among the messages, in order.
pub open spec fn replies(n: Names, messages: Seq<UpdateMessage>) -> Seq<Msg>
    decreases messages.len(),
{
    if messages.len() == 0 { seq![] } else { replies(n, messages.drop_last()) + messages.last().brings(n) }
}

impl<H: Host> Worker<H> {
    pub open spec fn fixed(&self) -> Fixed {
        Fixed {
            names: self.host.names(), limits: self.topology_description.limits(),
            max_hosts: match self.topology_description.srv_max_hosts { Some(m) => m as nat, None => 0 },
        }
    }

    /// The state of the model's client, read off the code.
    pub open spec fn state(&self) -> Client {
        Client {
            is_set: is_set(self.topology_description@), // [code]
            newest: self.topology_description@.newest, // [code]
            primaries: primaries(self.topology_description@), // [code]
            trusted: self.journal.state().trusted, // [replay]
            looks: self.journal.state().looks, // [replay]
            writes: self.journal.state().writes, // [replay]
        }
    }

    /// StateMatch: the state read off the code is the state that the log replays to. Three parts of it are the log's alone, because the
    /// worker keeps none of them:
    /// - `trusted`: every claim that was believed. when: always. relation: the greatest of them is `newest`, which the code has.
    /// - `looks`: what each copy of the description that was taken shows. when: always. relation: `saw_all`, on the history. The copies are with the operations.
    /// - `writes`: every operation that asked for the primary and got a server. when: always. relation: each got one that was in the `primaries` of its look.
    pub open spec fn state_match(&self) -> bool { self.state() == self.journal.state() }

    pub open spec fn inv(&self) -> bool {
        &&& self.topology_description.ok(self.host.names())
        &&& sound(self.topology_description@)
        &&& self.journal.inv()
        &&& self.state_match()
        &&& all_done(self.fixed(), self.history@@)
        &&& self.history@@.last().left == self.topology_description@
        &&& saw_all(self.journal.state().looks, looked(self.history@@))
    }

    /// `d` is the copy number `by`.
    pub open spec fn gave(&self, d: &TopologyDescription, by: nat) -> bool {
        &&& by < looked(self.history@@).len() && looked(self.history@@)[by as int] == d@
        &&& d.filed() && sound(d@) && d.limits() == self.topology_description.limits()
    }

    /// The operation `op` was done, whole, and nothing else.
    pub open spec fn did(&self, old: &Self, op: Op) -> bool {
        &&& self.inv() && asked_more(&old.host, &self.host) && self.fixed() == old.fixed() && self.journal.consts() == old.journal.consts()
        &&& self.history@@ == old.history@@.push(Done { op, said: said(&old.host, &self.host), left: self.topology_description@ })
        &&& does(old.fixed(), old.topology_description@, op, said(&old.host, &self.host), self.topology_description@) && went_by(old.history@@, op)
        &&& self.host.questions() <= old.host.questions() + sp::most_questions(old.topology_description@, names_given(op))
        &&& match event(old.fixed(), old.topology_description@, op, self.topology_description@) {
            Some(e) => self.journal.did(old.journal, e),
            None => self.journal == old.journal,
        }
    }

    /// The end of every operation: it is recorded with the description that it left.
    // [port, T8]
    fn close(&mut self, Ghost(was): Ghost<Self>, Ghost(op): Ghost<Op>)
        requires
            was.inv(), asked_more(&was.host, &old(self).host), old(self).fixed() == was.fixed(), old(self).history == was.history,
            old(self).topology_description.ok(was.host.names()), sound(old(self).topology_description@), old(self).journal.inv(), old(self).state_match(),
            old(self).journal.consts() == was.journal.consts(),
            does(was.fixed(), was.topology_description@, op, said(&was.host, &old(self).host), old(self).topology_description@), went_by(was.history@@, op),
            old(self).host.questions() <= was.host.questions() + sp::most_questions(was.topology_description@, names_given(op)),
            !(op is Start),
            match event(was.fixed(), was.topology_description@, op, old(self).topology_description@) {
                Some(e) => old(self).journal.did(was.journal, e),
                None => old(self).journal == was.journal,
            },
        ensures self.did(&was, op), self.topology_description == old(self).topology_description, self.journal == old(self).journal, self.host == old(self).host,
    {
        proof {
            let done = Done { op, said: said(&was.host, &self.host), left: self.topology_description@ };
            self.history.borrow_mut().push(done);
            lemma_longer(self.fixed(), was.history@@, done);
            one_look_more(was.history@@, done);
        }
    }

    /// `initialize`.
    // [port, T4] [port, T7]
    pub fn initialize(host: H, options: &ClientOptions, Ghost(c): Ghost<Consts>) -> (r: Self)
        ensures
            r.inv(), r.host.names() == host.names(), r.host.told() == host.told() + all_said(r.history@@), r.journal.consts() == c,
            r.host.questions() <= host.questions() + all_questions(r.history@@),
            opened(host.names(), options, r.history@@), r.fixed() == fixed_of(&host, options),
            r.journal.received@@ == Seq::<Msg>::empty(), r.journal.sent@@ == Seq::<Msg>::empty(),
    {
        let ghost given = host;
        let mut host = host;
        let topology_description = TopologyDescription::initialize(&mut host, options);
        let mut journal = Journal::new(Ghost(c));
        let ghost u = topology_description@;
        proof { starts(host.names(), options@); }
        journal.note(Ghost(forgot(u)));
        let ghost first = Done { op: Op::Start { settings: options@ }, said: seq![], left: u };
        let tracked history: GHist<Done> = GHist::new(seq![first]);
        let mut r = Worker { host, topology_description, journal, history: Tracked(history) };
        proof {
            assert(r.journal.received@@ =~= Seq::<Msg>::empty() && r.journal.sent@@ =~= Seq::<Msg>::empty());
            assert(before(r.history@@, 0) == nowhere());
            one_look_more(seq![], first);
            assert(seq![].push(first) =~= seq![first]);
            one_said(first);
            assert(r.host.told() =~= given.told() + all_said(r.history@@));
            assert(seq![first].drop_last() =~= seq![]);
            assert(all_questions(seq![]) == 0);
        }

        if matches!(options.load_balanced, Some(true)) && options.hosts.len() > 0 {
            let ghost was = r;
            let mut base = ServerDescription::new(&mut r.host, &options.hosts[0]);
            base.server_type = ServerType::LoadBalancer;
            let ghost at = base.address@;
            let _ = r.topology_description.update(&mut r.host, base);
            proof { balancer_is_forgotten(r.host.names(), was.topology_description@, at, r.topology_description@, was.journal.state()); }
            r.journal.note(Ghost(forgot(r.topology_description@)));
            r.close(Ghost(was), Ghost(Op::Balancer { at }));
            proof {
                assert(r.journal.received@@ =~= Seq::<Msg>::empty() && r.journal.sent@@ =~= Seq::<Msg>::empty());
                assert(r.history@@.drop_last() =~= was.history@@);
                one_more_said(given.told(), was, r);
                one_more_asked(was, r, Op::Balancer { at });
            }
        }
        r
    }

    /// `update_server` with the description that a monitor makes of a reply.
    // [port, T4] [port, T6] [port, T7]
    pub fn update_server(&mut self, address: &ServerAddress, reply: HelloReply, average_rtt: Duration)
        requires old(self).inv(),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),
            exists|updated: int| self.did(old(self), #[trigger] hello_op(old(self).host.names(), address@, reply@, average_rtt, updated)),
    {
        let ghost was = *self;
        let ghost hello = reply@;
        let sd = ServerDescription::new_from_hello_reply(&mut self.host, address, reply, average_rtt);
        let ghost updated = sd@.updated->0;
        let ghost at = sd.address@;
        let ghost first = self.host.told();
        let _ = self.topology_description.update(&mut self.host, sd);
        proof {
            sp::as_many_names(self.host.names(), hello);
            let n = was.host.told().len() as int;
            assert(first[n] == Told::Time(updated) && self.host.told()[n] == first[n]);
            assert(said(&was.host, &self.host)[0] == Told::Time(updated));
            hello_is_heard(self.host.names(), was.topology_description@, at, hello, average_rtt.nanos as nat, updated, self.topology_description@, was.journal.state());
        }
        self.journal.hear(Ghost(heard(self.host.names(), was.topology_description@, at, hello, average_rtt.nanos as nat, updated, self.topology_description@)));
        self.close(Ghost(was), Ghost(hello_op(was.host.names(), address@, hello, average_rtt, updated)));
    }

    /// `mark_server_as_unknown`.
    // [port, T4] [port, T7]
    pub fn mark_server_as_unknown(&mut self, address: &ServerAddress, error: Error)
        requires old(self).inv(),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),
            self.did(old(self), Op::Failed { at: lowered(old(self).host.names(), address@), failure: error@ }),
    {
        let ghost was = *self;
        let description = ServerDescription::new_from_error(&mut self.host, address, error);
        let ghost at = description.address@;
        let _ = self.topology_description.update(&mut self.host, description);
        proof { failure_is_forgotten(self.host.names(), was.topology_description@, at, error@, self.topology_description@, was.journal.state()); }
        self.journal.note(Ghost(forgot(self.topology_description@)));
        self.close(Ghost(was), Ghost(Op::Failed { at, failure: error@ }));
    }

    /// `sync_hosts`.
    // [port, T7]
    pub fn sync_hosts(&mut self, hosts: Vec<ServerAddress>)
        requires old(self).inv(), UpdateMessage::SyncHosts(hosts).ok(old(self).host.names()),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),
            self.did(old(self), Op::Hosts { hosts: addrs(hosts@) }),
    {
        let ghost was = *self;
        let ghost wanted = addrs(hosts@);
        self.topology_description.sync_hosts(&mut self.host, hosts);
        proof { sync_is_forgotten(was.topology_description@, wanted, was.fixed().max_hosts, self.topology_description@, was.journal.state()); }
        self.journal.note(Ghost(forgot(self.topology_description@)));
        self.close(Ghost(was), Ghost(Op::Hosts { hosts: wanted }));
    }

    /// `advance_cluster_time`.
    // [port, T7]
    pub fn advance_cluster_time(&mut self, to: &ClusterTime)
        requires old(self).inv(),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),
            self.did(old(self), Op::ClusterTime { time: to@ }),
    {
        let ghost was = *self;
        self.topology_description.advance_cluster_time(to);
        proof { time_is_forgotten(was.topology_description@, to@, was.journal.state()); }
        self.journal.note(Ghost(forgot(self.topology_description@)));
        self.close(Ghost(was), Ghost(Op::ClusterTime { time: to@ }));
    }

    /// The body of the loop in `start`: one message.
    // [port, T6] [port, T7]
    pub fn handle(&mut self, message: UpdateMessage)
        requires old(self).inv(), message.ok(old(self).host.names()),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),
            exists|op: Op| #[trigger] message.is(old(self).host.names(), op) && self.did(old(self), op),
            recvd_gains(old(self).journal.received@@, self.journal.received@@, message.brings(old(self).host.names())), sent_same(old(self).journal.sent@@, self.journal.sent@@),
    {
        let ghost n = self.host.names();
        let ghost m = message;
        match message {
            UpdateMessage::AdvanceClusterTime(to) => {
                self.advance_cluster_time(&to);
                proof { assert(m.is(n, Op::ClusterTime { time: to@ })); }
            }
            UpdateMessage::SyncHosts(hosts) => {
                self.sync_hosts(hosts);
                proof { assert(m.is(n, Op::Hosts { hosts: addrs(hosts@) })); }
            }
            UpdateMessage::ServerUpdate { address, reply, average_rtt } => {
                self.update_server(&address, reply, average_rtt);
                proof {
                    let updated = choose|updated: int| self.did(old(self), #[trigger] hello_op(n, address@, reply@, average_rtt, updated));
                    assert(m.is(n, hello_op(n, address@, reply@, average_rtt, updated)));
                }
            }
            UpdateMessage::ServerError { address, error } => {
                self.mark_server_as_unknown(&address, error);
                proof { assert(m.is(n, Op::Failed { at: lowered(n, address@), failure: error@ })); }
            }
        }
    }

    /// The loop in `start`, over the messages that arrive: each is handled, in order, and none is dropped.
    // [port, T1] [port, T7]
    #[verifier::spinoff_prover]
    pub fn start(&mut self, messages: Vec<UpdateMessage>)
        requires old(self).inv(), forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).ok(old(self).host.names()),
        ensures
            self.inv(), asked_more(&old(self).host, &self.host), self.fixed() == old(self).fixed(),
            self.history@@.len() == old(self).history@@.len() + messages@.len(),
            self.host.told() == old(self).host.told() + all_said(self.history@@.skip(old(self).history@@.len() as int)),
            self.host.questions() + all_questions(old(self).history@@) <= old(self).host.questions() + all_questions(self.history@@),
            old(self).history@@.is_prefix_of(self.history@@),
            forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).is(self.host.names(), self.history@@[old(self).history@@.len() + i].op),
            log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
            recvd_gains(old(self).journal.received@@, self.journal.received@@, replies(self.host.names(), messages@)),
    {
        hide(does); hide(event);
        let mut messages = messages;
        let ghost all = messages@;
        let ghost n = self.host.names();
        let ghost h0 = self.history@@;
        let mut left = messages.len();
        messages.reverse();
        proof {
            lemma_log_grows_refl(self.journal.log@@);
            assert(self.journal.received@@ =~= old(self).journal.received@@ + replies(n, all.take(0)));
            assert(h0.skip(h0.len() as int) =~= seq![]);
            assert(self.host.told() =~= old(self).host.told() + all_said(h0.skip(h0.len() as int)));
        }
        while left > 0
            invariant
                left == messages@.len(), left <= all.len(), self.inv(), asked_more(&old(self).host, &self.host), self.fixed() == old(self).fixed(), n == self.host.names(),
                forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).ok(n),
                forall|i: int| 0 <= i < left ==> #[trigger] messages@[i] == all[all.len() - 1 - i],
                self.history@@.len() == h0.len() + (all.len() - left), h0.is_prefix_of(self.history@@), h0 == old(self).history@@,
                self.host.told() == old(self).host.told() + all_said(self.history@@.skip(h0.len() as int)),
                self.host.questions() + all_questions(h0) <= old(self).host.questions() + all_questions(self.history@@),
                forall|i: int| 0 <= i < all.len() - left ==> (#[trigger] all[i]).is(n, self.history@@[h0.len() + i].op),
                log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
                self.journal.received@@ == old(self).journal.received@@ + replies(n, all.take(all.len() - left)),
            decreases left,
        {
            let ghost before = *self;
            let ghost k = all.len() - left;
            if let Some(message) = messages.pop() {
                proof { assert(message == all[k]); }
                self.handle(message);
                proof {
                    let op = choose|op: Op| #[trigger] message.is(n, op) && self.did(&before, op);
                    lemma_log_grows_trans(old(self).journal.log@@, before.journal.log@@, self.journal.log@@);
                    assert(all.take(k + 1).drop_last() =~= all.take(k) && all.take(k + 1).last() == message);
                    assert(self.journal.received@@ =~= old(self).journal.received@@ + replies(n, all.take(k + 1)));
                    assert(self.history@@[h0.len() + k].op == op);
                    assert(self.history@@.drop_last() =~= before.history@@);
                    more_said(old(self).host.told(), h0.len() as int, before, *self);
                    assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] all[i]).is(n, self.history@@[h0.len() + i].op) by {
                        if i < k { assert(self.history@@[h0.len() + i] == before.history@@[h0.len() + i]); }
                    }
                }
            }
            left -= 1;
        }
        proof { assert(all.take(all.len() as int) =~= all); }
    }

    /// `TopologyWatcher::observe_latest`: a copy of the description, for an operation to choose a server by.
    // [port, T6] [port, T7]
    pub fn observe_latest(&mut self) -> (r: TopologyDescription)
        requires old(self).inv(),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@), self.did(old(self), Op::Look),
            r@ == self.topology_description@, self.gave(&r, looked(old(self).history@@).len()), self.topology_description == old(self).topology_description,
    {
        let ghost was = *self;
        let r = self.topology_description.clone();
        self.journal.note(Ghost(Event::Look));
        proof { assert(said(&was.host, &self.host) =~= seq![]); }
        self.close(Ghost(was), Ghost(Op::Look));
        r
    }

    /// One attempt of `select_server`, by the copy `state` that the operation took before. It reads nothing else of the worker's. Without
    /// criteria the operation asks for the primary: that is how a write comes.
    // [port, T6] [port, T7]
    pub fn select_server<'a, S: ServerHandle, P: Predicate>(&mut self, state: &TopologyDescription, Ghost(by): Ghost<nat>, criteria: Option<&SelectionCriteria<P>>, servers: &'a AddressMap<S>, deprioritized: Option<&Vec<ServerAddress>>) -> (r: Result<Option<SelectedServer<'a, S>>, SelectionError>)
        requires old(self).inv(), old(self).gave(state, by), servers.inv(),
        ensures
            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@), self.topology_description == old(self).topology_description,
            self.did(old(self), Op::Select {
                by, shown: state@, criteria: match criteria { Some(c) => c@, None => sel::for_write() }, avoid: avoided(deprioritized), servers: servers@.dom(), choice: choice_of(r),
            }),
            r matches Ok(Some(s)) ==> servers@.contains_key(s.address@) && servers@[s.address@] == *s.server,
    {
        let ghost was = *self;
        let ghost t = state@;
        let default = SelectionCriteria::ReadPreference(ReadPreference::Primary);
        let used = match criteria { Some(c) => c, None => &default };
        proof { assert(default@ == sel::for_write()); }
        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);
        let ghost op = Op::Select { by, shown: t, criteria: used@, avoid: avoided(deprioritized), servers: servers@.dom(), choice: choice_of(r) };
        proof {
            assert(does(was.fixed(), was.topology_description@, op, said(&was.host, &self.host), was.topology_description@));
            lemma_log_grows_refl(was.journal.log@@);
        }
        if let Ok(Some(selected)) = &r {
            let ghost a = selected.address@;
            let ghost e = if used@ == sel::for_write() { Event::Write { to: a, by } } else { Event::Read { to: a } };
            proof { if used@ == sel::for_write() { write_is_allowed(t, avoided(deprioritized), was.fixed().limits, a, was.journal.state(), by); } }
            self.journal.hand_out(Ghost(e));
        }
        self.close(Ghost(was), Ghost(op));
        r
    }
}

pub open spec fn choice_of<'a, S: ServerHandle>(r: Result<Option<SelectedServer<'a, S>>, SelectionError>) -> Choice {
    match r {
        Ok(Some(s)) => Choice::Server(s.address@),
        Ok(None) => Choice::NoServer,
        Err(SelectionError::Incompatible(e)) => Choice::Incompatible(e@),
        Err(SelectionError::MaxStalenessTooSmall) => Choice::MaxStalenessTooSmall,
    }
}

/// The operations of the start: the settings, and in a load-balanced topology its one server.
pub open spec fn opened(n: Names, o: &ClientOptions, h: Seq<Done>) -> bool {
    &&& h.len() == if o.load_balanced == Some(true) && o.hosts@.len() > 0 { 2nat } else { 1 }
    &&& h[0].op == (Op::Start { settings: o@ })
    &&& h.len() == 2 ==> h[1].op == (Op::Balancer { at: lowered(n, o.hosts@[0]@) })
}

pub open spec fn hello_op(n: Names, a: Addr, hello: Hello, rtt: Duration, updated: int) -> Op { Op::Hello { at: lowered(n, a), hello, rtt: rtt.nanos as nat, updated } }

pub open spec fn fixed_of<H: Host>(host: &H, o: &ClientOptions) -> Fixed {
    Fixed {
        names: host.names(),
        limits: Limits { local_threshold: match o.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 }, heartbeat: heartbeat(o.heartbeat_freq) },
        max_hosts: match o.srv_max_hosts { Some(m) => m as nat, None => 0 },
    }
}

proof fn one_said(d: Done)
    ensures all_said(seq![d]) == d.said,
{
    assert(seq![d].drop_last() =~= seq![]);
    assert(all_said(seq![]) =~= seq![]);
    assert(all_said(seq![d]) =~= d.said);
}

/// What the host said since `h0` operations were done, and what it says during one more.
proof fn more_said<H: Host>(t0: Seq<Told>, h0: int, a: Worker<H>, b: Worker<H>)
    requires
        0 <= h0 <= a.history@@.len(), asked_more(&a.host, &b.host), a.host.told() == t0 + all_said(a.history@@.skip(h0)),
        b.history@@.len() == a.history@@.len() + 1, b.history@@.drop_last() == a.history@@, b.history@@.last().said == said(&a.host, &b.host),
    ensures b.host.told() == t0 + all_said(b.history@@.skip(h0)),
{
    assert(b.history@@.skip(h0).drop_last() =~= a.history@@.skip(h0));
    assert(b.host.told() =~= a.host.told() + said(&a.host, &b.host));
    assert(b.host.told() =~= t0 + all_said(b.history@@.skip(h0)));
}

proof fn one_more_said<H: Host>(t0: Seq<Told>, a: Worker<H>, b: Worker<H>)
    requires
        asked_more(&a.host, &b.host), a.host.told() == t0 + all_said(a.history@@),
        b.history@@.len() == a.history@@.len() + 1, b.history@@.drop_last() == a.history@@, b.history@@.last().said == said(&a.host, &b.host),
    ensures b.host.told() == t0 + all_said(b.history@@),
{
    assert(a.history@@.skip(0) =~= a.history@@ && b.history@@.skip(0) =~= b.history@@);
    more_said(t0, 0, a, b);
}

/// The history ends with the description that there is.
pub proof fn history_ends_here<H: Host>(w: Worker<H>)
    requires w.inv(),
    ensures w.history@@.len() > 0, w.history@@.last().left == w.topology_description@,
{
}

/// One operation more may have asked as often as it is allowed to.
pub proof fn one_more_asked<H: Host>(a: Worker<H>, b: Worker<H>, op: Op)
    requires b.did(&a, op), a.history@@.len() > 0, a.history@@.last().left == a.topology_description@,
    ensures b.host.questions() + all_questions(a.history@@) <= a.host.questions() + all_questions(b.history@@),
{
    let h = b.history@@;
    assert(h.drop_last() =~= a.history@@);
    assert(before(h, h.len() - 1) == a.topology_description@);
}

proof fn lemma_longer(f: Fixed, h: Seq<Done>, d: Done)
    requires all_done(f, h), does(f, h.last().left, d.op, d.said, d.left), went_by(h, d.op),
    ensures all_done(f, h.push(d)),
{
    let g = h.push(d);
    assert forall|k: int| 0 <= k < g.len() implies does(f, #[trigger] before(g, k), g[k].op, g[k].said, g[k].left) by {
        if k < h.len() { assert(before(g, k) == before(h, k)); assert(g[k] == h[k]); }
    }
    assert forall|k: int| 0 <= k < g.len() implies went_by(#[trigger] g.take(k), g[k].op) by {
        if k < h.len() { assert(g.take(k) =~= h.take(k)); assert(g[k] == h[k]); } else { assert(g.take(k) =~= h); }
    }
}

/// The copies after one operation more.
pub proof fn one_look_more(h: Seq<Done>, d: Done)
    ensures looked(h.push(d)) == if d.op is Look { looked(h).push(d.left) } else { looked(h) }, looked(h).is_prefix_of(looked(h.push(d))),
{
    assert(h.push(d).drop_last() =~= h);
}

/// A copy that was given stays that copy.
pub proof fn still_gave<H: Host>(a: Worker<H>, b: Worker<H>, op: Op, d: TopologyDescription, by: nat)
    requires b.did(&a, op), a.gave(&d, by),
    ensures b.gave(&d, by),
{
    one_look_more(a.history@@, b.history@@.last());
    assert(b.history@@ =~= a.history@@.push(b.history@@.last()));
    assert(b.fixed().limits == a.fixed().limits);
}

} // verus!
