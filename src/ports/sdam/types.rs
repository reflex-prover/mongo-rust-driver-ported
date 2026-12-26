//! What the port takes from elsewhere: the host, and plain versions of the std and bson types that upstream uses. [port, T2] [port, T3]
//! `ServerAddress`, `ClusterTime`, `TopologyVersion` and the errors are adapted from the MongoDB Rust driver, and changed.
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpecImpl;
use crate::protocol::Sdam::hello::{Addr, ClusterTime as SpecClusterTime, Id, Text, TopologyVersion as SpecTopologyVersion};
use crate::protocol::Sdam::table::{lowered, Cause, Failure, Names, Told};

verus! {

/// What the driver asks of its surroundings. What the clock and the random choice say is on the host's own record, which only their two
/// functions make longer: a time that the clock did not show just then, or a choice that was not made, is not on it. The host also counts
/// how often it is asked, whichever of the four functions it is.
pub trait Host {
    /// The host names' grammar: `str::to_lowercase` and `ServerAddress::parse`.
    spec fn names(&self) -> Names;
    /// How many questions there have been.
    spec fn questions(&self) -> nat;
    /// `str::to_lowercase`. Lower case stays as it is.
    fn to_lowercase(&mut self, s: &str) -> (r: String)
        ensures
            self.names() == old(self).names(), self.told() == old(self).told(), self.questions() == old(self).questions() + 1,
            r@ == (self.names().lower)(s@), (self.names().lower)(r@) == r@;
    /// `ServerAddress::parse`. The host name in the result is in lower case.
    fn parse(&mut self, s: &str) -> (r: Option<ServerAddress>)
        ensures
            self.names() == old(self).names(), self.told() == old(self).told(), self.questions() == old(self).questions() + 1,
            match r { Some(a) => (self.names().parse)(s@) == Some(a@) && lowered(self.names(), a@) == a@, None => (self.names().parse)(s@) is None };
    /// Everything that `now` and `choose_n` have said, in order.
    spec fn told(&self) -> Seq<Told>;
    /// `DateTime::now()`, in milliseconds.
    fn now(&mut self) -> (r: i64)
        ensures self.names() == old(self).names(), self.told() == old(self).told().push(Told::Time(r as int)), self.questions() == old(self).questions() + 1;
    /// `choose_n`: `n` of the `len` positions in the list `from`, at random (all of them if there are no more).
    fn choose_n(&mut self, len: usize, n: usize, Ghost(from): Ghost<Seq<Addr>>) -> (r: Vec<usize>)
        requires from.len() == len,
        ensures
            self.names() == old(self).names(), self.told() == old(self).told().push(Told::Drawn { from, picked: positions(r@) }),
            self.questions() == old(self).questions() + 1,
            r@.len() == if n <= len { n } else { len },
            forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] < len,
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> #[trigger] r@[i] != #[trigger] r@[j];
}

pub open spec fn positions(v: Seq<usize>) -> Seq<int> { v.map_values(|i: usize| i as int) }

/// The host is the one it was, and may have said more.
pub open spec fn asked_more<H: Host>(old: &H, new: &H) -> bool { new.names() == old.names() && old.told().is_prefix_of(new.told()) }

/// The host was asked about names, at most `n` times, and for nothing else.
pub open spec fn only_names<H: Host>(old: &H, new: &H, n: nat) -> bool {
    new.names() == old.names() && new.told() == old.told() && new.questions() <= old.questions() + n
}

/// What the host said in between.
pub open spec fn said<H: Host>(old: &H, new: &H) -> Seq<Told> { new.told().skip(old.told().len() as int) }

pub open spec fn text(s: Option<String>) -> Option<Text> { match s { Some(t) => Some(t@), None => None } }

pub fn clone_text(s: &Option<String>) -> (r: Option<String>)
    ensures text(r) == text(*s),
{
    match s { Some(t) => Some(t.clone()), None => None }
}

pub fn same_text(a: &Option<String>, b: &Option<String>) -> (r: bool)
    ensures r == (text(*a) == text(*b)),
{
    match (a, b) { (Some(x), Some(y)) => *x == *y, (None, None) => true, _ => false }
}

/// `std::time::Duration`.
#[derive(Clone, Copy)]
pub struct Duration { pub nanos: u128 }

impl Duration {
    pub const MAX: Duration = Duration { nanos: u128::MAX };

    pub const fn from_secs(secs: u64) -> (r: Duration)
        ensures r.nanos == secs * 1_000_000_000,
    {
        Duration { nanos: secs as u128 * 1_000_000_000 }
    }

    pub const fn from_millis(millis: u64) -> (r: Duration)
        ensures r.nanos == millis * 1_000_000,
    {
        Duration { nanos: millis as u128 * 1_000_000 }
    }

    pub fn as_millis(&self) -> (r: u128)
        ensures r == self.nanos / 1_000_000,
    {
        self.nanos / 1_000_000
    }

    /// The sum, or the longest duration if there is none.
    pub fn plus(self, other: Duration) -> (r: Duration)
        ensures r.nanos == if self.nanos + other.nanos <= u128::MAX { self.nanos + other.nanos } else { u128::MAX as int },
    {
        match self.nanos.checked_add(other.nanos) { Some(nanos) => Duration { nanos }, None => Duration::MAX }
    }
}

pub open spec fn nanos(d: Option<Duration>) -> Option<nat> { match d { Some(x) => Some(x.nanos as nat), None => None } }

/// `bson::oid::ObjectId`.
#[derive(Clone, Copy)]
pub struct ObjectId { pub bytes: [u8; 12] }

/// The number that the octets write.
pub open spec fn number(b: Seq<u8>) -> nat
    decreases b.len(),
{
    if b.len() == 0 { 0 } else { number(b.drop_last()) * 256 + b.last() as nat }
}

/// Of two rows of octets of one length, the first difference decides.
proof fn first_difference(a: Seq<u8>, b: Seq<u8>, i: int)
    requires a.len() == b.len(), 0 <= i < a.len(), a.take(i) == b.take(i), a[i] < b[i],
    ensures number(a) < number(b),
    decreases a.len(),
{
    let p = a.drop_last();
    let q = b.drop_last();
    if i < p.len() {
        assert(p.take(i) =~= a.take(i));
        assert(q.take(i) =~= b.take(i));
        first_difference(p, q, i);
    } else {
        assert(p =~= a.take(i));
        assert(q =~= b.take(i));
    }
}

impl ObjectId {
    pub open spec fn view(&self) -> Id { number(self.bytes@) }

    /// `self < other`, as the derived order of `[u8; 12]` has it, and whether they are equal.
    pub fn compare(&self, other: &ObjectId) -> (r: (bool, bool))
        ensures r.0 == (self@ < other@), r.1 == (self@ == other@),
    {
        let mut i: usize = 0;
        while i < 12
            invariant i <= 12, self.bytes@.take(i as int) == other.bytes@.take(i as int),
            decreases 12 - i,
        {
            if self.bytes[i] != other.bytes[i] {
                let less = self.bytes[i] < other.bytes[i];
                proof {
                    if less { first_difference(self.bytes@, other.bytes@, i as int); } else { first_difference(other.bytes@, self.bytes@, i as int); }
                }
                return (less, false);
            }
            proof {
                assert(self.bytes@.take(i + 1) =~= self.bytes@.take(i as int).push(self.bytes@[i as int]));
                assert(other.bytes@.take(i + 1) =~= other.bytes@.take(i as int).push(other.bytes@[i as int]));
            }
            i += 1;
        }
        proof {
            assert(self.bytes@.take(12) =~= self.bytes@);
            assert(other.bytes@.take(12) =~= other.bytes@);
        }
        (false, true)
    }
}

pub open spec fn id(e: Option<ObjectId>) -> Option<Id> { match e { Some(x) => Some(x@), None => None } }

#[derive(Clone, Copy)]
pub struct TopologyVersion {
    pub process_id: ObjectId,
    pub counter: i64,
}

pub open spec fn topology_version(v: Option<TopologyVersion>) -> Option<SpecTopologyVersion> {
    match v { Some(x) => Some(SpecTopologyVersion { process: x.process_id@, counter: x.counter as int }), None => None }
}

/// `client::ClusterTime`: a timestamp, and a signature that the order does not look at.
pub struct ClusterTime {
    pub time: u32,
    pub increment: u32,
    pub signature: Vec<u8>,
}

impl ClusterTime {
    pub open spec fn view(&self) -> SpecClusterTime { SpecClusterTime { time: self.time as nat, increment: self.increment as nat, signature: self.signature@ } }

    pub fn clone(&self) -> (r: ClusterTime)
        ensures r@ == self@,
    {
        let mut signature: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < self.signature.len()
            invariant i <= self.signature@.len(), signature@ == self.signature@.take(i as int),
            decreases self.signature@.len() - i,
        {
            signature.push(self.signature[i]);
            proof { assert(self.signature@.take(i + 1) =~= self.signature@.take(i as int).push(self.signature@[i as int])); }
            i += 1;
        }
        proof { assert(self.signature@.take(i as int) =~= self.signature@); }
        ClusterTime { time: self.time, increment: self.increment, signature }
    }
}

pub open spec fn cluster_time(c: Option<ClusterTime>) -> Option<SpecClusterTime> { match c { Some(x) => Some(x@), None => None } }

/// `options::ServerAddress`.
pub enum ServerAddress {
    Tcp { host: String, port: Option<u16> },
    Unix { path: String },
}

pub const DEFAULT_PORT: u16 = 27017;

impl ServerAddress {
    pub open spec fn view(&self) -> Addr {
        match self {
            ServerAddress::Tcp { host, port } => Addr::Tcp { host: host@, port: match *port { Some(p) => p as nat, None => 27017 } },
            ServerAddress::Unix { path } => Addr::Unix { path: path@ },
        }
    }

    pub fn clone(&self) -> (r: ServerAddress)
        ensures r@ == self@,
    {
        match self {
            ServerAddress::Tcp { host, port } => ServerAddress::Tcp { host: host.clone(), port: *port },
            ServerAddress::Unix { path } => ServerAddress::Unix { path: path.clone() },
        }
    }
}

/// `==`: a port that is not given is the default port.
impl PartialEq for ServerAddress {
    fn eq(&self, other: &ServerAddress) -> bool {
        match (self, other) {
            (ServerAddress::Tcp { host, port }, ServerAddress::Tcp { host: other_host, port: other_port }) => {
                let p = match *port { Some(p) => p, None => DEFAULT_PORT };
                let q = match *other_port { Some(p) => p, None => DEFAULT_PORT };
                *host == *other_host && p == q
            }
            (ServerAddress::Unix { path }, ServerAddress::Unix { path: other_path }) => *path == *other_path,
            _ => false,
        }
    }
}

impl PartialEqSpecImpl for ServerAddress {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &ServerAddress) -> bool { self@ == other@ }
}

pub open spec fn addrs(v: Seq<ServerAddress>) -> Set<Addr> { v.map_values(|a: ServerAddress| a@).to_set() }

pub proof fn addrs_has(v: Seq<ServerAddress>, a: Addr)
    ensures addrs(v).contains(a) <==> exists|i: int| 0 <= i < v.len() && (#[trigger] v[i])@ == a,
{
    let m = v.map_values(|a: ServerAddress| a@);
    if addrs(v).contains(a) { let i = choose|i: int| 0 <= i < m.len() && m[i] == a; assert(v[i]@ == a); }
    if exists|i: int| 0 <= i < v.len() && (#[trigger] v[i])@ == a { let i = choose|i: int| 0 <= i < v.len() && (#[trigger] v[i])@ == a; assert(m[i] == a); }
}

/// `addresses.contains(&address)`.
pub fn contains(addresses: &Vec<ServerAddress>, address: &ServerAddress) -> (r: bool)
    ensures r == addrs(addresses@).contains(address@),
{
    let mut i: usize = 0;
    while i < addresses.len()
        invariant i <= addresses@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] addresses@[j])@ != address@,
        decreases addresses@.len() - i,
    {
        if addresses[i].eq(address) { proof { addrs_has(addresses@, address@); } return true; }
        i += 1;
    }
    proof { addrs_has(addresses@, address@); }
    false
}

/// The kinds of error that the topology description makes or keeps. Upstream's are messages.
#[derive(Clone, Copy)]
pub enum ErrorKind {
    /// "primary marked stale due to electionId/setVersion mismatch"
    StalePrimary,
    /// "primary marked stale due to discovery of newer primary"
    NewerPrimary,
    /// "Connection string replicaSet name {} does not match actual name {}"
    SetNameMismatch,
    /// A host name that names no server.
    InvalidAddress,
    /// "cannot transition to a load balancer"
    Internal,
    /// Whatever a check reported. The error itself stays with the host; the number stands for it.
    Reported(u64),
}

/// `error::Error`. Only a command error has a topology version.
#[derive(Clone, Copy)]
pub struct Error {
    pub kind: ErrorKind,
    pub topology_version: Option<TopologyVersion>,
}

impl Error {
    pub open spec fn view(&self) -> Failure {
        Failure {
            cause: match self.kind {
                ErrorKind::StalePrimary => Cause::StalePrimary,
                ErrorKind::NewerPrimary => Cause::NewerPrimary,
                ErrorKind::SetNameMismatch => Cause::WrongSetName,
                ErrorKind::InvalidAddress => Cause::BadName,
                ErrorKind::Internal => Cause::NoBalancer,
                ErrorKind::Reported(error) => Cause::Reported { error: error as nat },
            },
            topology_version: topology_version(self.topology_version),
        }
    }

    pub fn new(kind: ErrorKind) -> (r: Error)
        ensures r.kind == kind, r.topology_version is None,
    {
        Error { kind, topology_version: None }
    }
}

/// `HashMap<ServerAddress, V>`. The order of the entries means nothing.
pub struct AddressMap<V> { pub entries: Vec<(ServerAddress, V)> }

pub open spec fn keys<V>(es: Seq<(ServerAddress, V)>) -> Set<Addr> { es.map_values(|e: (ServerAddress, V)| e.0@).to_set() }
pub open spec fn position<V>(es: Seq<(ServerAddress, V)>, a: Addr) -> int { choose|i: int| 0 <= i < es.len() && (#[trigger] es[i]).0@ == a }

pub proof fn keys_has<V>(es: Seq<(ServerAddress, V)>, a: Addr)
    ensures keys(es).contains(a) <==> exists|i: int| 0 <= i < es.len() && (#[trigger] es[i]).0@ == a,
{
    let m = es.map_values(|e: (ServerAddress, V)| e.0@);
    if keys(es).contains(a) { let i = choose|i: int| 0 <= i < m.len() && m[i] == a; assert(es[i].0@ == a); }
    if exists|i: int| 0 <= i < es.len() && (#[trigger] es[i]).0@ == a { let i = choose|i: int| 0 <= i < es.len() && (#[trigger] es[i]).0@ == a; assert(m[i] == a); }
}

impl<V> AddressMap<V> {
    pub closed spec fn view(&self) -> Map<Addr, V> { Map::new(keys(self.entries@), |a: Addr| self.entries@[position(self.entries@, a)].1) }

    /// No address twice.
    pub open spec fn inv(&self) -> bool {
        forall|i: int, j: int| 0 <= i < self.entries@.len() && 0 <= j < self.entries@.len() && (#[trigger] self.entries@[i]).0@ == (#[trigger] self.entries@[j]).0@ ==> i == j
    }

    /// The map is its entries.
    pub proof fn lemma_entries(&self)
        requires self.inv(),
        ensures
            forall|i: int| 0 <= i < self.entries@.len() ==> self@.contains_key((#[trigger] self.entries@[i]).0@) && self@[self.entries@[i].0@] == self.entries@[i].1,
            forall|a: Addr| #[trigger] self@.contains_key(a) ==> exists|i: int| 0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0@ == a,
    {
        assert forall|i: int| 0 <= i < self.entries@.len() implies self@.contains_key((#[trigger] self.entries@[i]).0@) && self@[self.entries@[i].0@] == self.entries@[i].1 by {
            keys_has(self.entries@, self.entries@[i].0@);
        }
        assert forall|a: Addr| #[trigger] self@.contains_key(a) implies exists|i: int| 0 <= i < self.entries@.len() && (#[trigger] self.entries@[i]).0@ == a by { keys_has(self.entries@, a); }
    }

    pub fn new() -> (r: AddressMap<V>)
        ensures r.inv(), r@ == Map::<Addr, V>::empty(),
    {
        let r = AddressMap { entries: Vec::new() };
        proof {
            assert forall|a: Addr| !(#[trigger] r@.contains_key(a)) by { keys_has(r.entries@, a); }
            assert(r@ =~= Map::<Addr, V>::empty());
        }
        r
    }

    fn find(&self, address: &ServerAddress) -> (r: Option<usize>)
        requires self.inv(),
        ensures match r {
            Some(i) => i < self.entries@.len() && self.entries@[i as int].0@ == address@ && self@.contains_key(address@) && self@[address@] == self.entries@[i as int].1,
            None => !self@.contains_key(address@),
        },
    {
        proof { self.lemma_entries(); }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant self.inv(), i <= self.entries@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] self.entries@[j]).0@ != address@,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].0.eq(address) { proof { self.lemma_entries(); assert(self.entries@[i as int].0@ == address@); } return Some(i); }
            i += 1;
        }
        None
    }

    pub fn get(&self, address: &ServerAddress) -> (r: Option<&V>)
        requires self.inv(),
        ensures match r { Some(v) => self@.contains_key(address@) && self@[address@] == *v, None => !self@.contains_key(address@) },
    {
        match self.find(address) { Some(i) => Some(&self.entries[i].1), None => None }
    }

    pub fn insert(&mut self, address: ServerAddress, v: V)
        requires old(self).inv(),
        ensures self.inv(), self@ == old(self)@.insert(address@, v),
    {
        let found = self.find(&address);
        proof { self.lemma_entries(); }
        match found {
            Some(i) => { self.entries.set(i, (address, v)); }
            None => { self.entries.push((address, v)); }
        }
        proof {
            let n = match found { Some(i) => i as int, None => old(self).entries@.len() as int };
            assert(self.entries@[n] == (address, v));
            assert forall|j: int| 0 <= j < old(self).entries@.len() && j != n implies self.entries@[j] == #[trigger] old(self).entries@[j] by {}
            assert(self.inv()) by {
                if found is None {
                    assert forall|j: int| 0 <= j < old(self).entries@.len() implies (#[trigger] old(self).entries@[j]).0@ != address@ by {}
                }
            }
            self.lemma_entries();
            assert forall|a: Addr| #[trigger] self@.contains_key(a) <==> old(self)@.insert(address@, v).contains_key(a) by {
                if self@.contains_key(a) { let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).0@ == a; if k != n { assert(old(self).entries@[k] == self.entries@[k]); } }
                if old(self)@.contains_key(a) { let k = choose|k: int| 0 <= k < old(self).entries@.len() && (#[trigger] old(self).entries@[k]).0@ == a; assert(self.entries@[k].0@ == a); }
                if a == address@ { assert(self.entries@[n].0@ == a); }
            }
            assert forall|a: Addr| #[trigger] self@.contains_key(a) implies self@[a] == old(self)@.insert(address@, v)[a] by {
                let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).0@ == a;
                if k != n { assert(old(self).entries@[k] == self.entries@[k]); }
            }
            assert(self@ =~= old(self)@.insert(address@, v));
        }
    }

    pub fn remove(&mut self, address: &ServerAddress)
        requires old(self).inv(),
        ensures self.inv(), self@ == old(self)@.remove(address@),
    {
        let found = self.find(address);
        proof { self.lemma_entries(); }
        if let Some(i) = found {
            let _ = self.entries.swap_remove(i);
        }
        proof {
            let o = old(self).entries@;
            let e = self.entries@;
            if let Some(i) = found {
                let i = i as int;
                assert forall|j: int| 0 <= j < e.len() implies (#[trigger] e[j]) == o[if j == i { o.len() - 1 } else { j }] by {}
                assert(self.inv());
                self.lemma_entries();
                assert forall|a: Addr| #[trigger] self@.contains_key(a) <==> old(self)@.remove(address@).contains_key(a) by {
                    if self@.contains_key(a) { let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).0@ == a; assert(o[if k == i { o.len() - 1 } else { k }].0@ == a); }
                    if old(self)@.contains_key(a) && a != address@ { let k = choose|k: int| 0 <= k < o.len() && (#[trigger] o[k]).0@ == a; assert(e[if k == o.len() - 1 { i } else { k }].0@ == a); }
                }
                assert forall|a: Addr| #[trigger] self@.contains_key(a) implies self@[a] == old(self)@[a] by {
                    let k = choose|k: int| 0 <= k < e.len() && (#[trigger] e[k]).0@ == a;
                    assert(o[if k == i { o.len() - 1 } else { k }].0@ == a);
                }
            }
            assert(self@ =~= old(self)@.remove(address@));
        }
    }

    /// `keys().cloned().collect()`.
    pub fn addresses(&self) -> (r: Vec<ServerAddress>)
        requires self.inv(),
        ensures addrs(r@) == self@.dom(), forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
            r@.len() == self.entries@.len(),
    {
        let mut r: Vec<ServerAddress> = Vec::new();
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant i <= self.entries@.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] r@[j])@ == self.entries@[j].0@,
            decreases self.entries@.len() - i,
        {
            r.push(self.entries[i].0.clone());
            i += 1;
        }
        proof {
            self.lemma_entries();
            assert forall|a: Addr| addrs(r@).contains(a) <==> #[trigger] self@.dom().contains(a) by {
                addrs_has(r@, a);
                if addrs(r@).contains(a) { let k = choose|k: int| 0 <= k < r@.len() && (#[trigger] r@[k])@ == a; assert(self.entries@[k].0@ == a); }
                if self@.contains_key(a) { let k = choose|k: int| 0 <= k < self.entries@.len() && (#[trigger] self.entries@[k]).0@ == a; assert(r@[k]@ == a); }
            }
            assert(addrs(r@) =~= self@.dom());
            assert forall|i: int, j: int| 0 <= i < j < r@.len() implies (#[trigger] r@[i])@ != (#[trigger] r@[j])@ by {
                assert(r@[i]@ == self.entries@[i].0@ && r@[j]@ == self.entries@[j].0@);
            }
        }
        r
    }
}

/// A map has as many entries as addresses.
pub proof fn size<V>(m: AddressMap<V>)
    requires m.inv(),
    ensures m@.dom().len() == m.entries@.len(),
{
    m.lemma_entries();
    assert(m@.dom() == keys(m.entries@));
    let names = m.entries@.map_values(|e: (ServerAddress, V)| e.0@);
    assert(names.no_duplicates());
    names.unique_seq_to_set();
}

} // verus!
