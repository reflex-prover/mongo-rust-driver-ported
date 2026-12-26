//! The standard's table implements the model's client: what the table does with a reply is one step `Hear`, with a failed check or a new
//! seed list one step `Forget`, and a server that the selection rules allow for a write is held to be the primary.
use vstd::prelude::*;
use super::elections::*;
use super::hello::*;
use super::select::*;
use super::table::*;

verus! {

pub open spec fn is_set(t: Topology) -> bool { t.topology_type is ReplicaSetWithPrimary || t.topology_type is ReplicaSetNoPrimary }

/// The servers that the description calls RSPrimary, each with its claim.
pub open spec fn primaries(t: Topology) -> Map<Addr, Claim> {
    if is_set(t) { Map::new(of_type(t, t.servers.dom(), ServerType::RsPrimary), |a: Addr| claim_of(hello_of(t.servers[a])->0)->0) } else { Map::empty() }
}

/// The description is what the client believes.
pub open spec fn shows(t: Topology, c: Client) -> bool {
    c.is_set == is_set(t) && c.newest == t.newest && c.primaries == primaries(t)
}

pub open spec fn says_so(s: Server) -> bool { s.server_type is RsPrimary ==> (hello_of(s) matches Some(h) && type_of(h) is RsPrimary) }

pub open spec fn all_say_so(t: Topology) -> bool { forall|a: Addr| #[trigger] t.servers.contains_key(a) ==> says_so(t.servers[a]) }

/// Every RSPrimary said that it is one; there is at most one in a replica set, and none in a topology that is not known.
pub open spec fn sound(t: Topology) -> bool {
    &&& all_say_so(t)
    &&& forall|a: Addr, b: Addr| is_set(t) && #[trigger] t.servers.contains_key(a) && #[trigger] t.servers.contains_key(b)
            && t.servers[a].server_type is RsPrimary && t.servers[b].server_type is RsPrimary ==> a == b
    &&& t.topology_type is Unknown ==> !has_primary(t)
}

/// The claim in a reply is trusted.
pub open spec fn trusts(t: Topology, a: Addr, new: Server, h: Hello) -> bool {
    &&& t.servers.contains_key(a) && !outdated(t.servers[a], new)
    &&& is_set(t) || t.topology_type is Unknown
    &&& type_of(h) is RsPrimary && (t.set_name is None || t.set_name == h.set_name)
    &&& !stale(claim_of(h)->0, t.newest)
}

/// The description was `t`, and is `u` after the reply.
pub open spec fn heard(n: Names, t: Topology, a: Addr, h: Hello, rtt: nat, at_time: int, u: Topology) -> Event {
    Event::Hear { at: a, hello: h, trusts: trusts(t, a, replied(n, h, rtt, at_time), h), keeps: primaries(u).dom(), is_set: is_set(u) }
}

pub open spec fn forgot(u: Topology) -> Event { Event::Forget { keeps: primaries(u).dom(), is_set: is_set(u) } }

/// The primaries of `u` are among those of `t`, and are what they were. (A direct connection to a primary calls it RSPrimary too.)
spec fn fewer(t: Topology, u: Topology) -> bool {
    is_set(u) || u.topology_type is Unknown ==> forall|b: Addr| #[trigger] u.servers.contains_key(b) && u.servers[b].server_type is RsPrimary ==> t.servers.contains_key(b) && t.servers[b] == u.servers[b]
}

/// A step that trusts nothing.
proof fn forgets(t: Topology, u: Topology)
    requires sound(t), all_say_so(u), fewer(t, u), u.newest == t.newest, is_set(t) ==> is_set(u), is_set(u) ==> is_set(t) || t.topology_type is Unknown, u.topology_type is Unknown ==> t.topology_type is Unknown,
    ensures sound(u), primaries(t).restrict(primaries(u).dom()) == primaries(u),
{
    if is_set(u) && !is_set(t) {
        assert forall|b: Addr| !(#[trigger] primaries(u).contains_key(b)) by {
            if primaries(u).contains_key(b) { assert(u.servers.contains_key(b)); assert(t.servers.contains_key(b)); }
        }
    }
    assert forall|b: Addr| #[trigger] primaries(u).contains_key(b) implies primaries(t).contains_key(b) && primaries(t)[b] == primaries(u)[b] by {
        assert(u.servers.contains_key(b));
    }
    assert(primaries(t).restrict(primaries(u).dom()) =~= primaries(u));
}

/// The model does not speak of the compatibility error.
proof fn same_but_blame(v: Topology, u: Topology)
    requires u == (Topology { incompatible: u.incompatible, ..v }),
    ensures primaries(u) == primaries(v), is_set(u) == is_set(v), sound(v) ==> sound(u), forall|c: Client| shows(v, c) ==> #[trigger] shows(u, c),
{
    assert(primaries(u) =~= primaries(v));
}

pub proof fn hello_is_heard(n: Names, t: Topology, a: Addr, h: Hello, rtt: nat, at_time: int, u: Topology, c: Client)
    requires sound(t), shows(t, c), updates(n, t, a, replied(n, h, rtt, at_time), u),
    ensures ({
        let e = heard(n, t, a, h, rtt, at_time, u);
        client_can(c, e) && shows(u, client_after(c, e)) && sound(u)
    }),
{
    hide(checked);
    let v = updated(n, t, a, replied(n, h, rtt, at_time)).0;
    table_is_heard(n, t, a, h, rtt, at_time, c);
    same_but_blame(v, u);
}

proof fn table_is_heard(n: Names, t: Topology, a: Addr, h: Hello, rtt: nat, at_time: int, c: Client)
    requires sound(t), shows(t, c),
    ensures ({
        let u = updated(n, t, a, replied(n, h, rtt, at_time)).0;
        let e = heard(n, t, a, h, rtt, at_time, u);
        client_can(c, e) && shows(u, client_after(c, e)) && sound(u)
    }),
{
    let new = replied(n, h, rtt, at_time);
    let u = updated(n, t, a, new).0;
    if trusts(t, a, new, h) {
        let g = normalized(n, h);
        assert(claim_of(g) == claim_of(h));
        assert(type_of(g) == type_of(h));
        assert(verified(t, new) == new);
        assert(is_set(u) && u.newest == newer(claim_of(h)->0, t.newest));
        assert forall|b: Addr| #[trigger] u.servers.contains_key(b) && u.servers[b].server_type is RsPrimary implies b == a && u.servers[b] == new by {
        }
        assert(primaries(u) =~= Map::empty().insert(a, claim_of(h)->0).restrict(primaries(u).dom())) by {
            assert forall|b: Addr| #[trigger] primaries(u).contains_key(b) implies b == a && primaries(u)[b] == claim_of(h)->0 by { assert(u.servers.contains_key(b)); }
        }
    } else {
        not_trusted(n, t, a, h, new);
        forgets(t, u);
    }
}

proof fn not_trusted(n: Names, t: Topology, a: Addr, h: Hello, new: Server)
    requires sound(t), !trusts(t, a, new, h), new.server_type == type_of(h), new.answer == Answer::Hello(normalized(n, h)),
    ensures ({
        let u = updated(n, t, a, new).0;
        all_say_so(u) && fewer(t, u) && u.newest == t.newest && (is_set(t) ==> is_set(u)) && (is_set(u) ==> is_set(t) || t.topology_type is Unknown)
            && (u.topology_type is Unknown ==> t.topology_type is Unknown)
    }),
{
    hide(update_rs_from_primary); hide(update_rs_without_primary); hide(update_rs_with_primary_from_member);
    assert(type_of(normalized(n, h)) == type_of(h));
    if t.servers.contains_key(a) && !outdated(t.servers[a], new) {
        let s = verified(t, new);
        let t1 = noted(put(t, a, s), s);
        if is_set(t) || t.topology_type is Unknown {
            no_new_primary(n, t1, a, new, h);
        }
    }
}

/// No server but `a` is a primary that was not one, and `a` is none.
spec fn none_new(t: Topology, a: Addr, u: Topology) -> bool {
    &&& u.newest == t.newest
    &&& forall|b: Addr| #[trigger] u.servers.contains_key(b) ==> !(u.servers[b].server_type is RsPrimary) || b != a && t.servers.contains_key(b) && t.servers[b] == u.servers[b]
}

proof fn no_new_primary(n: Names, t: Topology, a: Addr, new: Server, h: Hello)
    requires
        is_set(t) || t.topology_type is Unknown, t.servers.contains_key(a), t.servers[a] == new,
        new.server_type == type_of(h), new.answer == Answer::Hello(normalized(n, h)),
        !(type_of(h) is RsPrimary) || (t.set_name is Some && t.set_name != h.set_name) || stale(claim_of(h)->0, t.newest),
    ensures ({
        let u = acted(n, t, a, new).0;
        none_new(t, a, u) && (is_set(t) ==> is_set(u)) && (is_set(u) || u.topology_type is Unknown || !is_set(t)) && (u.topology_type is Unknown ==> t.topology_type is Unknown)
    }),
{
    hide(update_rs_from_primary); hide(update_rs_without_primary); hide(update_rs_with_primary_from_member);
    let g = normalized(n, h);
    assert(claim_of(g) == claim_of(h));
    let p = typed(t, TopologyType::ReplicaSetWithPrimary);
    let q = typed(t, TopologyType::ReplicaSetNoPrimary);
    if type_of(h) is RsPrimary { from_primary(n, p, a, g); from_primary(n, t, a, g); }
    else {
        without_primary(n, q, a, g); without_primary(n, t, a, g);
        from_member(n, t, a, g);
    }
}

proof fn from_primary(n: Names, t: Topology, a: Addr, g: Hello)
    requires type_of(g) is RsPrimary, (t.set_name is Some && t.set_name != g.set_name) || stale(claim_of(g)->0, t.newest),
    ensures none_new(t, a, update_rs_from_primary(n, t, a, g).0), is_set(update_rs_from_primary(n, t, a, g).0),
{
}

proof fn without_primary(n: Names, t: Topology, a: Addr, g: Hello)
    requires t.servers.contains_key(a), !(t.servers[a].server_type is RsPrimary),
    ensures none_new(t, a, update_rs_without_primary(n, t, a, g).0), update_rs_without_primary(n, t, a, g).0.topology_type == t.topology_type,
{
}

proof fn from_member(n: Names, t: Topology, a: Addr, g: Hello)
    requires t.servers.contains_key(a), !(t.servers[a].server_type is RsPrimary),
    ensures none_new(t, a, update_rs_with_primary_from_member(n, t, a, g).0), is_set(t) ==> is_set(update_rs_with_primary_from_member(n, t, a, g).0),
{
}

/// A check that failed, or a server that is no longer what it was.
pub proof fn failure_is_forgotten(n: Names, t: Topology, a: Addr, f: Failure, u: Topology, c: Client)
    requires sound(t), shows(t, c), updates(n, t, a, failed_server(f), u),
    ensures client_can(c, forgot(u)), shows(u, client_after(c, forgot(u))), sound(u),
{
    let v = updated(n, t, a, failed_server(f)).0;
    forgets(t, v);
    same_but_blame(v, u);
}

pub proof fn balancer_is_forgotten(n: Names, t: Topology, a: Addr, u: Topology, c: Client)
    requires sound(t), shows(t, c), updates(n, t, a, balancer(), u),
    ensures client_can(c, forgot(u)), shows(u, client_after(c, forgot(u))), sound(u),
{
    let v = updated(n, t, a, balancer()).0;
    forgets(t, v);
    same_but_blame(v, u);
}

pub proof fn time_is_forgotten(t: Topology, x: ClusterTime, c: Client)
    requires sound(t), shows(t, c),
    ensures ({
        let u = with_cluster_time(t, Some(x));
        client_can(c, forgot(u)) && shows(u, client_after(c, forgot(u))) && sound(u)
    }),
{
    let u = with_cluster_time(t, Some(x));
    forgets(t, u);
}

pub proof fn sync_is_forgotten(t: Topology, hosts: Set<Addr>, max: nat, u: Topology, c: Client)
    requires sound(t), shows(t, c), synced(t, hosts, max, u),
    ensures client_can(c, forgot(u)), shows(u, client_after(c, forgot(u))), sound(u),
{
    forgets(t, u);
}

pub proof fn starts(n: Names, o: Settings)
    ensures ({
        let t = initial(n, o);
        sound(t) && shows(t, client_after(client_start(), forgot(t))) && client_can(client_start(), forgot(t))
    }),
{
    let t = initial(n, o);
    assert(primaries(t) =~= Map::empty());
    assert(Map::<Addr, Claim>::empty().restrict(primaries(t).dom()) =~= Map::empty());
}

/// The description `t` is what the look saw.
pub open spec fn saw(l: Look, t: Topology) -> bool { l.is_set == is_set(t) && l.primaries == primaries(t) }

/// `t` is the copy that the operation took when it looked.
pub proof fn write_is_allowed(t: Topology, avoid: Set<Addr>, limits: Limits, a: Addr, c: Client, by: nat)
    requires by < c.looks.len(), saw(c.looks[by as int], t), choices(t, avoid, for_write(), limits).contains(a),
    ensures client_can(c, Event::Write { to: a, by }),
{
    writes_go_to_the_primary(t, avoid, limits, a);
    if is_set(t) { assert(primaries(t).contains_key(a)); }
}

/// Clauses 1 and 2 on the description itself, as the standard's functions leave it.
pub proof fn no_stale_primary_in(t: Topology, c: Client, a: Addr)
    requires shows(t, c), holds(c), is_set(t), t.servers.contains_key(a), t.servers[a].server_type is RsPrimary,
    ensures ({
        let k = claim_of(hello_of(t.servers[a])->0)->0;
        &&& k.modern ==> t.newest == k.tuple
        &&& !below(k.modern, k.tuple, t.newest) || !k.modern && (!whole(k.tuple) || after_half(c.trusted))
    }),
{
    holds_is_safe(c);
    assert(primaries(t).contains_key(a));
    assert(c.primaries.contains_key(a));
}

} // verus!
