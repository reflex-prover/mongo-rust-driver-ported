//! What each definition of this directory that the claim uses means, said a second time. If one of them changes, a lemma here fails, so
//! a view cannot be changed along with the code unseen. The specification's own definitions are not repeated, but for those of link.rs
//! that tie the standard's table to the model.
use vstd::prelude::*;
use super::exec_bridge::*;
use super::hello::*;
use super::journal::*;
use super::server::*;
use super::server_selection::*;
use super::topology::*;
use super::types::*;
use super::worker::*;
use crate::protocol::ghost_log_compose::{node_cert_from, ComposeProtocol};
use crate::protocol::ghost_log_core::{log_grows, replay, Entry};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::Sdam::elections::*;
use crate::protocol::Sdam::hello::{Addr, Hello, ServerType as Kind, TopologyVersion as Version};
use crate::protocol::Sdam::link::*;
use crate::protocol::Sdam::select as sel;
use crate::protocol::Sdam::select::{Criteria, Limits, Mode};
use crate::protocol::Sdam::system::*;
use crate::protocol::Sdam::table as sp;
use crate::protocol::Sdam::table::{Answer, Names, Server, Topology};

verus! {

// ---- what the code's values mean ----

/// The values, field by field: nothing that arrived is left out of its view.
pub proof fn values_fixed(d: Duration, i: ObjectId, a: ServerAddress, c: ClusterTime, e: Error, v: Vec<ServerAddress>, s: Seq<u8>, o: u8, k: int, x: Addr)
    ensures
        nanos(Some(d)) == Some(d.nanos as nat), nanos(None) is None,
        number(seq![]) == 0, number(s.push(o)) == number(s) * 256 + o, i@ == number(i.bytes@), id(Some(i)) == Some(i@), id(None) is None,
        a@ == (match a { ServerAddress::Tcp { host, port } => Addr::Tcp { host: host@, port: match port { Some(p) => p as nat, None => 27017 } }, ServerAddress::Unix { path } => Addr::Unix { path: path@ } }),
        c@.time == c.time, c@.increment == c.increment, c@.signature == c.signature@, cluster_time(Some(c)) == Some(c@), cluster_time(None) is None,
        e@ == (sp::Failure { cause: e@.cause, topology_version: topology_version(e.topology_version) }),
        e@.cause == (match e.kind {
            ErrorKind::StalePrimary => sp::Cause::StalePrimary, ErrorKind::NewerPrimary => sp::Cause::NewerPrimary, ErrorKind::SetNameMismatch => sp::Cause::WrongSetName,
            ErrorKind::InvalidAddress | ErrorKind::Internal | ErrorKind::Reported => sp::Cause::Other,
        }),
        addrs(v@).contains(x) <==> exists|j: int| 0 <= j < v@.len() && (#[trigger] v@[j])@ == x,
{
    assert(s.push(o).drop_last() =~= s);
    addrs_has(v@, x);
}

/// A reply, whole.
pub proof fn reply_fixed(r: HelloReply, v: Vec<String>, p: Vec<(String, String)>, i: int, t: super::types::TopologyVersion)
    ensures ({
        let c = r.command_response;
        let h = r@;
        &&& h.is_writable_primary == c.is_writable_primary && h.is_master == c.is_master && h.hidden == c.hidden && h.secondary == c.secondary
        &&& h.arbiter_only == c.arbiter_only && h.is_replica_set == c.is_replica_set
        &&& h.msg == text(c.msg) && h.set_name == text(c.set_name) && h.me == text(c.me)
        &&& h.hosts == list(c.hosts) && h.passives == list(c.passives) && h.arbiters == list(c.arbiters)
        &&& h.set_version == whole_number(c.set_version) && h.election_id == id(c.election_id)
        &&& h.min_wire_version == whole_number(c.min_wire_version) && h.max_wire_version == whole_number(c.max_wire_version)
        &&& h.last_write == (match c.last_write { Some(x) => Some(x as int), None => None::<int> })
        &&& h.tags == (match c.tags { Some(x) => Some(pairs(x@)), None => None })
        &&& h.topology_version == topology_version(c.topology_version)
        &&& h.session_timeout_minutes == (match c.logical_session_timeout_minutes { Some(x) => Some(x as nat), None => None::<nat> })
        &&& h.cluster_time == cluster_time(r.cluster_time)
    }),
        list(None) is None, list(Some(v)) matches Some(s) && s.len() == v@.len() && (0 <= i < v@.len() ==> s[i] == v@[i]@),
        pairs(p@).len() == p@.len(), 0 <= i < p@.len() ==> pairs(p@)[i] == (p@[i].0@, p@[i].1@),
        text(None) is None, 0 <= i < v@.len() ==> text(Some(v@[i])) == Some(v@[i]@),
        whole_number(None) is None, whole_number(Some(i as i32)) == Some((i as i32) as int),
        topology_version(None) is None, topology_version(Some(t)) == Some(Version { process: t.process_id@, counter: t.counter as int }),
{
}

/// A server's description, and what makes it well formed.
pub proof fn server_fixed(s: ServerDescription, n: Names)
    ensures
        s@.server_type == s.server_type@,
        s@.answer == (match s.reply { Ok(None) => Answer::Nothing, Ok(Some(r)) => Answer::Hello(r@), Err(e) => Answer::Failed(e@) }),
        s@.rtt == nanos(s.average_round_trip_time),
        (s.reply matches Ok(Some(_))) ==> s@.updated == (match s.last_update_time { Some(t) => Some(t as int), None => None::<int> }),
        !(s.reply matches Ok(Some(_))) ==> s@.updated is None,
        s.ok(n) == ((s@.server_type is Unknown || s@.server_type is LoadBalancer || s@.answer is Hello) && sp::lowered(n, s.address@) == s.address@),
        ServerType::Standalone@ is Standalone, ServerType::Mongos@ is Mongos, ServerType::RsPrimary@ is RsPrimary, ServerType::RsSecondary@ is RsSecondary,
        ServerType::RsArbiter@ is RsArbiter, ServerType::RsOther@ is RsOther, ServerType::RsGhost@ is RsGhost, ServerType::LoadBalancer@ is LoadBalancer,
        ServerType::Unknown@ is Unknown,
{
}

/// The description of the topology, and the settings it starts from.
pub proof fn topology_fixed(d: TopologyDescription, o: ClientOptions, n: Names, a: Addr, i: int)
    ensures
        d@.single_seed == d.single_seed, d@.set_name == text(d.set_name), d@.newest == (Tuple { election: id(d.max_election_id), version: whole_number(d.max_set_version) }),
        d@.incompatible == d.compatibility_error is Some, d@.session_timeout == nanos(d.logical_session_timeout), d@.cluster_time == cluster_time(d.cluster_time),
        d@.servers.contains_key(a) == d.servers@.contains_key(a), d.servers@.contains_key(a) ==> d@.servers[a] == d.servers@[a]@,
        d.ok(n) == (d.servers.inv() && forall|b: Addr| #[trigger] d.servers@.contains_key(b) ==> d.servers@[b].address@ == b && d.servers@[b].ok(n)),
        d@.topology_type == (match d.topology_type {
            TopologyType::Single => sp::TopologyType::Single, TopologyType::ReplicaSetNoPrimary => sp::TopologyType::ReplicaSetNoPrimary,
            TopologyType::ReplicaSetWithPrimary => sp::TopologyType::ReplicaSetWithPrimary, TopologyType::Sharded => sp::TopologyType::Sharded,
            TopologyType::LoadBalanced => sp::TopologyType::LoadBalanced, TopologyType::Unknown => sp::TopologyType::Unknown,
        }),
        d@.transactions == (match d.transaction_support_status {
            TransactionSupportStatus::Undetermined => sp::Transactions::Undetermined, TransactionSupportStatus::Unsupported => sp::Transactions::Unsupported,
            TransactionSupportStatus::Supported => sp::Transactions::Supported,
        }),
        o@.hosts.len() == o.hosts@.len(), 0 <= i < o.hosts@.len() ==> o@.hosts[i] == o.hosts@[i]@,
        o@.direct_connection == (o.direct_connection == Some(true)), o@.load_balanced == (o.load_balanced == Some(true)), o@.set_name == text(o.repl_set_name),
        d.limits().local_threshold == (match d.local_threshold { Some(x) => x.nanos as nat, None => 15_000_000 }),
        d.limits().heartbeat == (match d.heartbeat_freq { Some(x) => x.nanos as nat, None => 10_000_000_000 }),
{
}

/// What an update leaves alone, and which error it may record.
pub proof fn errors_fixed(d: TopologyDescription, old: TopologyDescription, s: Server, e: CompatibilityError, t: Topology)
    ensures
        d.same_settings(&old) == (d.local_threshold == old.local_threshold && d.heartbeat_freq == old.heartbeat_freq && d.srv_max_hosts == old.srv_max_hosts),
        d.keeps(&old) == (d.same_settings(&old) && d.compatibility_error == old.compatibility_error),
        blamed(t, Some(e)) == exists|a: Addr| #[trigger] t.servers.contains_key(a) && is_why(t.servers[a], e),
        is_why(s, e) ==> s.answer is Hello && match e {
            CompatibilityError::ServerTooNew { min_wire_version } => s.answer->Hello_0.min_wire_version == Some(min_wire_version as int) && min_wire_version > 29,
            CompatibilityError::ServerTooOld { max_wire_version } => max_wire_version < 9 && (s.answer->Hello_0.max_wire_version == Some(max_wire_version as int)
                || s.answer->Hello_0.max_wire_version is None && max_wire_version == 0),
        },
{
}

/// The entries of a map are its content, whichever order they are in.
pub proof fn map_fixed<V>(m: AddressMap<V>, a: Addr, i: int)
    requires m.inv(),
    ensures
        m@.contains_key(a) <==> exists|j: int| 0 <= j < m.entries@.len() && (#[trigger] m.entries@[j]).0@ == a,
        0 <= i < m.entries@.len() ==> m@[m.entries@[i].0@] == m.entries@[i].1,
{
    m.lemma_entries();
}

/// What the caller asks of a server.
pub proof fn criteria_fixed<P: Predicate>(p: ReadPreference, o: ReadPreferenceOptions, f: P, a: Addr, s: Server, t: Vec<TagSet>, i: int, d: Option<Vec<ServerAddress>>)
    ensures
        ReadPreference::Primary@ == (sel::Preference { mode: Mode::Primary, tag_sets: None, max_staleness: None }),
        p@.mode == (match p {
            ReadPreference::Primary => Mode::Primary, ReadPreference::Secondary { .. } => Mode::Secondary, ReadPreference::PrimaryPreferred { .. } => Mode::PrimaryPreferred,
            ReadPreference::SecondaryPreferred { .. } => Mode::SecondaryPreferred, ReadPreference::Nearest { .. } => Mode::Nearest,
        }),
        (p matches ReadPreference::Secondary { options } && options == Some(o)) || (p matches ReadPreference::PrimaryPreferred { options } && options == Some(o))
            || (p matches ReadPreference::SecondaryPreferred { options } && options == Some(o)) || (p matches ReadPreference::Nearest { options } && options == Some(o))
            ==> p@.max_staleness == nanos(o.max_staleness) && p@.tag_sets == (match o.tag_sets { Some(v) => Some(sets(v@)), None => None }),
        sets(t@).len() == t@.len(), 0 <= i < t@.len() ==> sets(t@)[i] == pairs(t@[i]@),
        SelectionCriteria::<P>::ReadPreference(p)@ == Criteria::Prefers(p@),
        SelectionCriteria::Predicate(f)@ matches Criteria::Such(g) && g(a, s) == f.says(a, s),
        asked(None::<SelectionCriteria<P>>) == Criteria::Prefers(ReadPreference::Primary@), asked(Some(SelectionCriteria::Predicate(f))) == SelectionCriteria::Predicate(f)@,
        shunned(d) == avoided(match d { Some(v) => Some(&v), None => None }), avoided(None) == Set::<Addr>::empty(), shunned(d) == (match d { Some(v) => addrs(v@), None => Set::empty() }),
{
}

/// Two maxStaleness that the driver refuses: below 90 seconds, and below a check's interval and ten seconds.
pub proof fn staleness_fixed(c: Criteria, l: Limits, n: int)
    ensures
        c is Such ==> staleness_ok(c, l),
        c matches Criteria::Prefers(p) ==> (p.max_staleness is None ==> staleness_ok(c, l))
            && (p.max_staleness matches Some(m) ==> l.heartbeat + 10_000_000_000 <= u128::MAX ==> staleness_ok(c, l) == (m >= 90_000_000_000 && m >= l.heartbeat + 10_000_000_000)),
        no_longer(n) == (if n <= u128::MAX { n } else { u128::MAX as int }),
{
}

// ---- what the worker records ----

/// What each operation is allowed to do.
pub proof fn operations_fixed(f: Fixed, t: Topology, u: Topology, s: sp::Settings, a: Addr, h: Hello, rtt: nat, at: int, e: sp::Failure, hosts: Set<Addr>, c: crate::protocol::Sdam::hello::ClusterTime)
    ensures
        does(f, t, Op::Start { settings: s }, u) == (u == sp::initial(f.names, s)),
        does(f, t, Op::Balancer { at: a }, u) == (u == sp::updated(f.names, t, a, sp::balancer()).0),
        does(f, t, Op::Hello { at: a, hello: h, rtt, updated: at }, u) == ((f.clock)(at) && u == sp::updated(f.names, t, a, sp::replied(f.names, h, rtt, at)).0),
        does(f, t, Op::Failed { at: a, failure: e }, u) == (u == sp::updated(f.names, t, a, sp::failed_server(e)).0),
        does(f, t, Op::Hosts { hosts }, u) == sp::synced(t, hosts, f.max_hosts, u),
        does(f, t, Op::ClusterTime { time: c }, u) == (u == sp::with_cluster_time(t, Some(c))),
{
}

pub proof fn selection_fixed(f: Fixed, t: Topology, u: Topology, c: Criteria, avoid: Set<Addr>, servers: Set<Addr>, x: Choice, a: Addr)
    ensures
        does(f, t, Op::Select { criteria: c, avoid, servers, choice: x }, u) == (u == t && chooses(f, t, c, avoid, servers, x)),
        chooses(f, t, c, avoid, servers, Choice::Incompatible) == t.incompatible,
        chooses(f, t, c, avoid, servers, Choice::MaxStalenessTooSmall) == (!t.incompatible && is_set(t) && !staleness_ok(c, f.limits)),
        chooses(f, t, c, avoid, servers, Choice::Server(a)) == (!t.incompatible && (!is_set(t) || staleness_ok(c, f.limits)) && servers.contains(a) && sel::choices(t, avoid, c, f.limits).contains(a)),
        chooses(f, t, c, avoid, servers, Choice::NoServer) ==> !t.incompatible && (!is_set(t) || staleness_ok(c, f.limits)) && !(servers.contains(a) && sel::choices(t, avoid, c, f.limits).contains(a)),
{
}

/// The record of the operations: it begins with the start, and each follows from what the one before left.
pub proof fn history_fixed(f: Fixed, h: Seq<(Op, Topology)>, k: int)
    requires all_done(f, h), 0 <= k < h.len(),
    ensures h[0].0 is Start, k == 0 ==> does(f, nowhere(), h[0].0, h[0].1), k > 0 ==> does(f, h[k - 1].1, h[k].0, h[k].1),
{
    assert(does(f, before(h, k), h[k].0, h[k].1));
}

/// The action of the model that each operation is.
pub proof fn events_fixed(f: Fixed, t: Topology, u: Topology, a: Addr, h: Hello, rtt: nat, at: int, e: sp::Failure, c: Criteria, avoid: Set<Addr>, servers: Set<Addr>)
    ensures
        event(f, t, Op::Hello { at: a, hello: h, rtt, updated: at }, u) == Some(heard(f.names, t, a, h, rtt, at)),
        event(f, t, Op::Failed { at: a, failure: e }, u) == Some(forgot(u)),
        event(f, t, Op::Hosts { hosts: servers }, u) == Some(forgot(u)),
        event(f, t, Op::Select { criteria: sel::for_write(), avoid, servers, choice: Choice::Server(a) }, u) == Some(Event::Write { to: a }),
        c != sel::for_write() ==> event(f, t, Op::Select { criteria: c, avoid, servers, choice: Choice::Server(a) }, u) == Some(Event::Read { to: a }),
        event(f, t, Op::Select { criteria: c, avoid, servers, choice: Choice::NoServer }, u) is None,
        event(f, t, Op::Select { criteria: c, avoid, servers, choice: Choice::Incompatible }, u) is None,
        event(f, t, Op::Select { criteria: c, avoid, servers, choice: Choice::MaxStalenessTooSmall }, u) is None,
        ({
            let new = sp::replied(f.names, h, rtt, at);
            let v = sp::updated(f.names, t, a, new).0;
            heard(f.names, t, a, h, rtt, at) == (Event::Hear { at: a, hello: h, trusts: trusts(t, a, new, h), keeps: primaries(v).dom(), is_set: is_set(v) })
        }),
        forgot(u) == (Event::Forget { keeps: primaries(u).dom(), is_set: is_set(u) }),
        is_set(t) == (t.topology_type is ReplicaSetNoPrimary || t.topology_type is ReplicaSetWithPrimary),
        primaries(t).contains_key(a) == (is_set(t) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary),
        primaries(t).contains_key(a) && t.servers[a].answer == Answer::Hello(h) && claim_of(h) is Some ==> Some(primaries(t)[a]) == claim_of(h),
{
}

/// What a message is as an operation, and the reply it brings.
pub proof fn messages_fixed(n: Names, m: UpdateMessage, op: Op, ms: Seq<UpdateMessage>)
    ensures
        m matches UpdateMessage::ServerUpdate { address, reply, average_rtt } ==> m.ok(n) && m.brings(n) == seq![Msg::Hello { at: sp::lowered(n, address@), hello: reply@ }]
            && (m.is(n, op) == exists|updated: int| op == #[trigger] hello_op(n, address@, reply@, average_rtt, updated)),
        m matches UpdateMessage::ServerError { address, error } ==> m.ok(n) && m.brings(n).len() == 0 && m.is(n, op) == (op == (Op::Failed { at: sp::lowered(n, address@), failure: error@ })),
        m matches UpdateMessage::SyncHosts(hosts) ==> m.brings(n).len() == 0 && m.is(n, op) == (op == (Op::Hosts { hosts: addrs(hosts@) }))
            && (m.ok(n) == forall|i: int| 0 <= i < hosts@.len() ==> sp::lowered(n, (#[trigger] hosts@[i])@) == hosts@[i]@),
        m matches UpdateMessage::AdvanceClusterTime(to) ==> m.ok(n) && m.brings(n).len() == 0 && m.is(n, op) == (op == (Op::ClusterTime { time: to@ })),
        replies(n, seq![]) == Seq::<Msg>::empty(), replies(n, ms.push(m)) == replies(n, ms) + m.brings(n),
{
    assert(ms.push(m).drop_last() =~= ms);
    if let UpdateMessage::ServerUpdate { address, reply, average_rtt } = m {
        if m.is(n, op) { assert(op == hello_op(n, address@, reply@, average_rtt, op->Hello_updated)); }
    }
}

/// How the worker starts, and what it is configured with.
pub proof fn start_fixed<H: Host>(host: H, o: ClientOptions, h: Seq<(Op, Topology)>)
    ensures
        opened(host.names(), &o, h) == (h[0].0 == (Op::Start { settings: o@ }) && if o.load_balanced == Some(true) && o.hosts@.len() > 0 {
            h.len() == 2 && h[1].0 == (Op::Balancer { at: sp::lowered(host.names(), o.hosts@[0]@) })
        } else { h.len() == 1 }),
        fixed_of(&host, &o) == (Fixed {
            names: host.names(), clock: host.clock(), max_hosts: match o.srv_max_hosts { Some(m) => m as nat, None => 0 },
            limits: Limits { local_threshold: match o.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 }, heartbeat: match o.heartbeat_freq { Some(d) => d.nanos as nat, None => 10_000_000_000 } },
        }),
{
}

/// The worker's invariant and what one operation owes.
pub proof fn worker_fixed<H: Host>(w: Worker<H>, old: Worker<H>, op: Op)
    ensures
        w.fixed() == (Fixed { names: w.host.names(), limits: w.topology_description.limits(), max_hosts: match w.topology_description.srv_max_hosts { Some(m) => m as nat, None => 0 }, clock: w.host.clock() }),
        w.inv() ==> w.topology_description.ok(w.host.names()) && w.journal.inv() && all_done(w.fixed(), w.history@@) && w.history@@.last().1 == w.topology_description@
            && shows(w.topology_description@, w.journal.state()),
        shows(w.topology_description@, w.journal.state()) == (w.journal.state().is_set == is_set(w.topology_description@) && w.journal.state().newest == w.topology_description@.newest
            && w.journal.state().primaries == primaries(w.topology_description@)),
        w.did(&old, op) ==> w.inv() && w.host == old.host && w.fixed() == old.fixed() && w.history@@ == old.history@@.push((op, w.topology_description@))
            && does(old.fixed(), old.topology_description@, op, w.topology_description@)
            && (event(old.fixed(), old.topology_description@, op, w.topology_description@) matches Some(e) ==> w.journal.did(old.journal, e))
            && (event(old.fixed(), old.topology_description@, op, w.topology_description@) is None ==> w.journal == old.journal),
{
}

/// The journal: the record of what crossed is what the log says, and each action adds what it took in and sent.
pub proof fn journal_fixed(j: Journal, old: Journal, e: Event, l: Log, m: Msg, a: Addr, h: Hello)
    ensures
        j.inv() ==> j.received@@ == rx(j.log@@) && j.sent@@ == tx(j.log@@) && holds(j.state()) && replay::<S>(j.log@@) == Node::Client(j.state()),
        j.did(old, e) ==> j.inv() && j.consts() == old.consts() && j.state() == client_after(old.state(), e) && newest_grows(old.state(), j.state())
            && j.received@@ == old.received@@ + gained(e) && j.sent@@ == old.sent@@ + client_sends(e) && log_grows::<S>(old.log@@, j.log@@),
        rx(l.push(Entry::Recv(0, m))) == rx(l).push(m), tx(l.push(Entry::Send(0, m))) == tx(l).push(m), rx(l.push(Entry::Send(0, m))) == rx(l), tx(l.push(Entry::Recv(0, m))) == tx(l),
        rx(seq![]) == Seq::<Msg>::empty(), tx(seq![]) == Seq::<Msg>::empty(),
        e is Hear ==> gained(e) == seq![Msg::Hello { at: e->Hear_at, hello: e->Hear_hello }], !(e is Hear) ==> gained(e).len() == 0,
{
    assert(l.push(Entry::Recv(0, m)).drop_last() =~= l);
    assert(l.push(Entry::Send(0, m)).drop_last() =~= l);
}

/// What the caller of a selection got is what is recorded.
pub proof fn results_fixed<'a, T: ServerHandle>(s: SelectedServer<'a, T>)
    ensures
        choice_of(Ok::<Option<SelectedServer<'a, T>>, SelectionError>(Some(s))) == Choice::Server(s.address@),
        choice_of(Ok::<Option<SelectedServer<'a, T>>, SelectionError>(None)) == Choice::NoServer,
        choice_of(Err::<Option<SelectedServer<'a, T>>, SelectionError>(SelectionError::Incompatible)) == Choice::Incompatible,
        choice_of(Err::<Option<SelectedServer<'a, T>>, SelectionError>(SelectionError::MaxStalenessTooSmall)) == Choice::MaxStalenessTooSmall,
{
}

// ---- the claim ----

/// The network: a message that is handed in was recorded as sent, a reply goes to the client, and an operation to the member at its address.
pub proof fn network_fixed(g: Replicas, l: Log, m: Msg, k: int, i: int, a: Addr, h: Hello)
    ensures
        Wire.reads(g, i, Entry::<S>::Recv(0, m), m), !Wire.reads(g, i, Entry::<S>::Send(0, m), m),
        0 <= k < l.len() && l[k] == Entry::<S>::Send(0, m) ==> Wire.recorded(g, i, l, m),
        Wire.recorded(g, i, l, m) ==> exists|t: int| 0 <= t < l.len() && #[trigger] l[t] is Send && l[t]->Send_1 == m,
        Wire.dst(g, Msg::Hello { at: a, hello: h }) == 0,
        set_ok(g) && 0 < i < g.addrs.len() && g.addrs[i] == a ==> g.addrs[Wire.dst(g, Msg::Write { to: a })] == a && g.addrs[Wire.dst(g, Msg::Read { to: a })] == a,
        Wire.is_rcv(Entry::<S>::Recv(0, m)), !Wire.at_close(),
{
    if 0 <= k < l.len() && l[k] == Entry::<S>::Send(0, m) { assert(carries(l[k], m)); }
    if Wire.recorded(g, i, l, m) { let t = choose|t: int| 0 <= t < l.len() && carries(#[trigger] l[t], m); assert(l[t] is Send && l[t]->Send_1 == m); }
}

/// The runs that the claim is about.
pub proof fn runs_fixed<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int, i: int, ts: Seq<int>, te: Seq<int>, worlds: Seq<World>, last: Client)
    ensures
        client_ok(g, st) ==> st.len() > 0 && st[0].inv() && st[0].journal.received@@.len() == 0 && (0 <= c < st.len() - 1 ==> exists|op: Op| #[trigger] st[c + 1].did(&st[c], op)),
        client_run(st, ts, te).logs.len() == st.len(), 0 <= c < st.len() ==> client_run(st, ts, te).logs[c] == st[c].journal.log@@,
        0 <= c < st.len() ==> client_run(st, ts, te).sent[c] == st[c].journal.sent@@ && client_run(st, ts, te).recvd[c] == st[c].journal.received@@,
        client_run(st, ts, te).ts == ts && client_run(st, ts, te).te == te,
        members_ok(g, runs) && 0 < i < runs.len() ==> gx::node_ok::<S, Wire>(Wire, g, i, runs[i])
            && node_cert_from::<S>(Node::Member(member_start()), gx::final_log(runs[i]), Consts { set: g, me: i }),
        members_ok(g, runs) ==> runs.len() == g.addrs.len(),
        called(st, c) == (exists|op: Op| #[trigger] st[c + 1].did(&st[c], op)),
        grew(st, c) == newest_grows(st[c].journal.state(), st[c + 1].journal.state()),
        stepped(g, worlds, c) == (exists|j: int, e: Event| #[trigger] world_step(g, worlds[c], worlds[c + 1], j, e)),
        is_world(g, worlds, last) == (worlds.len() > 0 && worlds[0].nodes == Seq::new(g.addrs.len(), |j: int| start_of(j)) && worlds[0].net == Set::<Msg>::empty()
            && (forall|k: int| 0 <= k < worlds.len() - 1 ==> #[trigger] stepped(g, worlds, k)) && client_in(worlds.last()) == last),
{
    if client_ok(g, st) && 0 <= c < st.len() - 1 { assert(called(st, c)); }
}

/// The top theorem with its premises written out: it asks nothing else of a run.
#[verifier::spinoff_prover]
pub proof fn theorem_stated<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int, a: Addr) -> (worlds: Seq<World>)
    requires
        // the replica set: later elections have greater electionIds
        g.addrs.len() > 0, forall|s: nat, t: nat| s < t ==> #[trigger] (g.ids)(s) < #[trigger] (g.ids)(t),
        // the client: the worker started, and each call did one operation (`run_client` shows that the code does this)
        st.len() > 0, st[0].inv(), st[0].journal.received@@.len() == 0, st[0].journal.consts() == (Consts { set: g, me: 0 }),
        forall|k: int, m: int| #![trigger st[k], st[m]] 0 <= k && m == k + 1 && m < st.len() ==> (exists|op: Op| #[trigger] st[m].did(&st[k], op)),
        runs.len() == g.addrs.len(),
        runs[0].logs == Seq::new(st.len(), |k: int| st[k].journal.log@@), runs[0].sent == Seq::new(st.len(), |k: int| st[k].journal.sent@@),
        runs[0].recvd == Seq::new(st.len(), |k: int| st[k].journal.received@@), runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1,
        // the members: they keep the contract of the model's member
        forall|i: int| 0 < i < runs.len() ==> gx::node_ok::<S, Wire>(Wire, g, i, #[trigger] runs[i])
            && node_cert_from::<S>(Node::Member(member_start()), gx::final_log(runs[i]), Consts { set: g, me: i }),
        // the calls of one node do not overlap, and the network delivers only what some node sent to that address
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
        0 <= c < st.len(),
    ensures
        worlds.len() > 0, client_in(worlds.last()) == st.last().journal.state(), writes_follow_elections(g, worlds.last()),
        client_safe(st[c].journal.state()), shows(st[c].topology_description@, st[c].journal.state()),
        // clause 2, on the description itself
        ({
            let t = st[c].topology_description@;
            (t.topology_type is ReplicaSetWithPrimary || t.topology_type is ReplicaSetNoPrimary) && t.servers.contains_key(a) && t.servers[a].server_type is RsPrimary ==> {
                let k = claim_of(sp::hello_of(t.servers[a])->0)->0;
                (k.modern ==> t.newest == k.tuple) && (!below(k.modern, k.tuple, t.newest) || !k.modern && (!whole(k.tuple) || half_told(st[c].journal.state().trusted)))
            }
        }),
{
    hide(Worker::inv); hide(Worker::did); hide(gx::node_ok); hide(node_cert_from); hide(gx::net_ok); hide(gx::timing_ok); hide(gx::final_log); hide(world_step); hide(writes_follow_elections);
    hide(client_safe); hide(shows); hide(all_done); hide(newest_grows); hide(below); hide(half_told); hide(claim_of); hide(sp::hello_of);
    assert forall|k: int| 0 <= k < st.len() - 1 implies #[trigger] called(st, k) by { let m = k + 1; let op = choose|op: Op| #[trigger] st[m].did(&st[k], op); }
    assert(client_ok(g, st));
    assert(runs[0] == client_run(st, runs[0].ts, runs[0].te));
    assert(members_ok(g, runs));
    let worlds = theorem_exec_sdam(g, st, runs);
    assert(no_stale_server(st[c], a));
    assert(writes_follow_elections(g, worlds[worlds.len() - 1]));
    assert(client_safe(st[c].journal.state()));
    worlds
}

/// What it says of the operations: all of them were done, in order, and nothing else. (Apart, to keep the proof small.)
#[verifier::spinoff_prover]
pub proof fn operations_stated<H: Host>(g: Replicas, st: Seq<Worker<H>>, runs: Seq<NodeRun<S, Msg>>, c: int)
    requires
        set_ok(g), client_ok(g, st), members_ok(g, runs),
        runs[0].ts.len() == st.len() - 1, runs[0].te.len() == st.len() - 1, runs[0] == client_run(st, runs[0].ts, runs[0].te),
        forall|i: int| 0 <= i < runs.len() ==> gx::timing_ok(#[trigger] runs[i]),
        gx::net_ok::<S, Wire>(Wire, g, runs),
        0 <= c < st.len() - 1,
    ensures
        all_done(st[0].fixed(), st.last().history@@), st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,
        newest_grows(st[c].journal.state(), st[c + 1].journal.state()),
{
    hide(Worker::inv); hide(client_ok); hide(members_ok); hide(client_run); hide(set_ok); hide(is_world); hide(gx::net_ok); hide(gx::timing_ok);
    hide(writes_follow_elections); hide(client_safe); hide(shows); hide(no_stale_server); hide(grew); hide(all_done);
    let _ = theorem_exec_sdam(g, st, runs);
    assert(grew(st, c));
    reveal(grew);
}

} // verus!
