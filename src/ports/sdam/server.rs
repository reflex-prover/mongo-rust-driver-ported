//! The description of one server. Adapted from driver/src/sdam/description/server.rs of the MongoDB Rust driver, and changed.
use vstd::prelude::*;
use crate::protocol::Sdam::hello::{Addr, Text};
use crate::protocol::Sdam::select as sp;
use crate::protocol::Sdam::table::*;
use super::hello::*;
use super::types::*;

verus! {

pub const DRIVER_MIN_WIRE_VERSION: i32 = 9;
pub const DRIVER_MAX_WIRE_VERSION: i32 = 29;

impl ServerType {
    pub fn is_data_bearing(self) -> (r: bool)
        ensures r == data_bearing(self@),
    {
        matches!(self, ServerType::Standalone | ServerType::RsPrimary | ServerType::RsSecondary | ServerType::Mongos | ServerType::LoadBalancer)
    }

    pub fn is_available(self) -> (r: bool)
        ensures r == !(self@ is Unknown),
    {
        !matches!(self, ServerType::Unknown)
    }
}

/// Why a server and the driver cannot talk. Upstream's is a message with the same facts.
pub enum CompatibilityError {
    /// "Server at {} requires wire version {}, but this version of the MongoDB Rust driver only supports up to {}"
    ServerTooNew { address: ServerAddress, min_wire_version: i32 },
    /// "Server at {} reports wire version {}, but this version of the MongoDB Rust driver requires at least {}"
    ServerTooOld { address: ServerAddress, max_wire_version: i32 },
}

impl CompatibilityError {
    pub open spec fn view(&self) -> Blame {
        match self {
            CompatibilityError::ServerTooNew { address, min_wire_version } => Blame { at: address@, reason: Reason::TooNew { min: *min_wire_version as int } },
            CompatibilityError::ServerTooOld { address, max_wire_version } => Blame { at: address@, reason: Reason::TooOld { max: *max_wire_version as int } },
        }
    }

    // [port, T6]
    pub fn clone(&self) -> (r: Self)
        ensures r@ == self@,
    {
        match self {
            CompatibilityError::ServerTooNew { address, min_wire_version } => CompatibilityError::ServerTooNew { address: address.clone(), min_wire_version: *min_wire_version },
            CompatibilityError::ServerTooOld { address, max_wire_version } => CompatibilityError::ServerTooOld { address: address.clone(), max_wire_version: *max_wire_version },
        }
    }
}

pub open spec fn blame(e: Option<CompatibilityError>) -> Option<Blame> { match e { Some(x) => Some(x@), None => None } }

/// `ServerDescription`.
pub struct ServerDescription {
    pub address: ServerAddress,
    pub server_type: ServerType,
    pub last_update_time: Option<i64>,
    pub average_round_trip_time: Option<Duration>,
    pub reply: Result<Option<HelloReply>, Error>,
}

/// If every listed name was parsed, in order, these are the servers that the reply lists.
proof fn all_are_listed(n: Names, h: crate::protocol::Sdam::hello::Hello, known: Seq<ServerAddress>)
    requires parsed(n, listed_names(h), known),
    ensures
        names_parse(n, h), addrs(known) == listed_servers(n, h), known.len() == listed_names(h).len(),
        forall|i: int| 0 <= i < known.len() ==> (n.parse)(listed_names(h)[i]) == Some((#[trigger] known[i])@),
        forall|i: int| 0 <= i < known.len() ==> lowered(n, (#[trigger] known[i])@) == known[i]@,
{
    let ts = listed_names(h);
    assert forall|i: int| 0 <= i < known.len() implies lowered(n, (#[trigger] known[i])@) == known[i]@ by { let t = ts[i]; assert((n.parse)(t) == Some(known[i]@)); }
    assert forall|x: Addr| addrs(known).contains(x) <==> #[trigger] named(n, ts).contains(x) by {
        addrs_has(known, x);
        named_is(n, ts, x);
        if addrs(known).contains(x) { let i = choose|i: int| 0 <= i < known.len() && (#[trigger] known[i])@ == x; assert((n.parse)(ts[i]) == Some(x)); }
        if named(n, ts).contains(x) { let i = choose|i: int| 0 <= i < ts.len() && (n.parse)(#[trigger] ts[i]) == Some(x); assert(known[i]@ == x); }
    }
    assert(addrs(known) =~= named(n, ts));
}

impl ServerDescription {
    pub open spec fn view(&self) -> Server {
        Server {
            server_type: self.server_type@,
            answer: match self.reply { Ok(None) => Answer::Nothing, Ok(Some(r)) => Answer::Hello(r@), Err(e) => Answer::Failed(e@) },
            rtt: nanos(self.average_round_trip_time),
            updated: match (self.reply, self.last_update_time) { (Ok(_), Some(t)) => Some(t as int), _ => None },
        }
    }

    /// A type other than Unknown and LoadBalancer comes from a reply, and the address is in lower case.
    pub open spec fn ok(&self, n: Names) -> bool {
        &&& !(self@.server_type is Unknown || self@.server_type is LoadBalancer) ==> hello_of(self@) is Some
        &&& lowered(n, self.address@) == self.address@
    }

    // [port, T4]
    pub fn new<H: Host>(host: &mut H, address: &ServerAddress) -> (r: Self)
        ensures
            r@ == new_server(), r.address@ == lowered(host.names(), address@), r.ok(host.names()), r.reply == Ok::<Option<HelloReply>, Error>(None),
            only_names(old(host), host, 1),
    {
        ServerDescription {
            address: match address {
                ServerAddress::Tcp { host: name, port } => ServerAddress::Tcp { host: host.to_lowercase(name.as_str()), port: *port },
                ServerAddress::Unix { path } => ServerAddress::Unix { path: path.clone() },
            },
            server_type: ServerType::Unknown,
            last_update_time: None,
            reply: Ok(None),
            average_round_trip_time: None,
        }
    }

    // [port, T1] [port, T4] [port, T6]
    pub fn new_from_hello_reply<H: Host>(host: &mut H, address: &ServerAddress, reply: HelloReply, average_rtt: Duration) -> (r: Self)
        ensures
            r@.updated is Some, r@ == replied(old(host).names(), reply@, average_rtt.nanos as nat, r@.updated->0),
            host.names() == old(host).names(), host.told() == old(host).told().push(Told::Time(r@.updated->0)),
            host.questions() <= old(host).questions() + 2 + names_in(reply@),
            r.address@ == lowered(host.names(), address@), r.ok(host.names()),
    {
        let mut description = Self::new(host, address);
        description.average_round_trip_time = Some(average_rtt);
        description.last_update_time = Some(host.now());

        // Infer the server type from the hello response.
        description.server_type = reply.command_response.server_type(Ghost(reply.cluster_time));

        // Normalize all instances of hostnames to lowercase.
        let ghost before = reply@;
        let HelloReply { command_response, cluster_time } = reply;
        let mut command_response = command_response;
        command_response.hosts = lowercase_all(host, command_response.hosts);
        command_response.passives = lowercase_all(host, command_response.passives);
        command_response.arbiters = lowercase_all(host, command_response.arbiters);
        command_response.me = match command_response.me { Some(me) => Some(host.to_lowercase(me.as_str())), None => None };
        let reply = HelloReply { command_response, cluster_time };
        proof { assert(reply@ == normalized(host.names(), before)); }

        description.reply = Ok(Some(reply));

        description
    }

    // [port, T4]
    pub fn new_from_error<H: Host>(host: &mut H, address: &ServerAddress, error: Error) -> (r: Self)
        ensures
            r@ == failed_server(error@), r.address@ == lowered(host.names(), address@), r.ok(host.names()),
            host.names() == old(host).names(), r.last_update_time matches Some(t) && host.told() == old(host).told().push(Told::Time(t as int)),
            host.questions() <= old(host).questions() + 2,
    {
        let mut description = Self::new(host, address);
        description.last_update_time = Some(host.now());
        description.average_round_trip_time = None;
        description.reply = Err(error);
        description
    }

    pub fn is_available(&self) -> (r: bool)
        ensures r == !(self@.server_type is Unknown),
    {
        self.server_type.is_available()
    }

    // [port, T1] [port, T5]
    pub fn compatibility_error_message(&self) -> (r: Option<CompatibilityError>)
        ensures r is Some == server_incompatible(self@), r matches Some(e) ==> e@.at == self.address@ && is_why(self@, e@.reason),
    {
        if let Ok(Some(reply)) = &self.reply {
            let hello_min_wire_version = match reply.command_response.min_wire_version { Some(v) => v, None => 0 };

            if hello_min_wire_version > DRIVER_MAX_WIRE_VERSION {
                return Some(CompatibilityError::ServerTooNew { address: self.address.clone(), min_wire_version: hello_min_wire_version });
            }

            let hello_max_wire_version = match reply.command_response.max_wire_version { Some(v) => v, None => 0 };

            if hello_max_wire_version < DRIVER_MIN_WIRE_VERSION {
                return Some(CompatibilityError::ServerTooOld { address: self.address.clone(), max_wire_version: hello_max_wire_version });
            }
        }

        None
    }

    // [port, T1] [port, T5]
    pub fn set_name(&self) -> (r: Result<Option<String>, Error>)
        ensures match r { Ok(name) => !(self@.answer is Failed) && text(name) == (match hello_of(self@) { Some(h) => h.set_name, None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply { Ok(Some(reply)) => Ok(clone_text(&reply.command_response.set_name)), Ok(None) => Ok(None), Err(e) => Err(*e) }
    }

    // [port, T1] [port, T4] [port, T5]
    pub fn known_hosts<H: Host>(&self, host: &mut H) -> (r: Result<Vec<ServerAddress>, Error>)
        requires hello_of(self@) is Some,
        ensures only_names(old(host), host, listed_names(hello_of(self@)->0).len()), match r {
            Ok(v) => names_parse(host.names(), hello_of(self@)->0) && addrs(v@) == listed_servers(host.names(), hello_of(self@)->0)
                && v@.len() == listed_names(hello_of(self@)->0).len()
                && (forall|i: int| 0 <= i < v@.len() ==> (host.names().parse)(listed_names(hello_of(self@)->0)[i]) == Some((#[trigger] v@[i])@)) && forall|i: int| 0 <= i < v@.len() ==> lowered(host.names(), (#[trigger] v@[i])@) == v@[i]@,
            Err(e) => !names_parse(host.names(), hello_of(self@)->0) && e@ == (Failure { cause: Cause::BadName, topology_version: None }),
        },
    {
        hide(parsed); hide(names_parse); hide(one_is_no_name); hide(listed_servers);
        let ghost n = host.names();
        let ghost h = hello_of(self@)->0;
        let mut known: Vec<ServerAddress> = Vec::new();
        if let Ok(Some(reply)) = &self.reply {
            let ghost a = listed(h.hosts);
            let ghost b = listed(h.passives);
            let ghost c = listed(h.arbiters);
            proof {
                assert(known@ =~= Seq::empty());
                assert(listed_names(h) =~= a + b + c);
                three_lists(n, h, a, b, c);
            }
            if !parse_all(host, &reply.command_response.hosts, &mut known, Ghost(Seq::empty())) { return Err(Error::new(ErrorKind::InvalidAddress)); }
            if !parse_all(host, &reply.command_response.passives, &mut known, Ghost(a)) { return Err(Error::new(ErrorKind::InvalidAddress)); }
            if !parse_all(host, &reply.command_response.arbiters, &mut known, Ghost(a + b)) { return Err(Error::new(ErrorKind::InvalidAddress)); }
            proof {
                assert(listed_names(h) =~= a + b + c);
                all_are_listed(n, h, known@);
            }
        }
        Ok(known)
    }

    // [port, T1] [port, T4] [port, T5]
    pub fn invalid_me<H: Host>(&self, host: &mut H) -> (r: Result<bool, Error>)
        requires hello_of(self@) is Some,
        ensures only_names(old(host), host, 1), match r { Ok(b) => invalid_me(host.names(), self.address@, hello_of(self@)->0) == Some(b), Err(e) => invalid_me(host.names(), self.address@, hello_of(self@)->0) is None && e@ == (Failure { cause: Cause::BadName, topology_version: None }) },
    {
        if let Ok(Some(reply)) = &self.reply {
            if let Some(me) = &reply.command_response.me {
                return match host.parse(me.as_str()) { Some(address) => Ok(!self.address.eq(&address)), None => Err(Error::new(ErrorKind::InvalidAddress)) };
            }
        }
        Ok(false)
    }

    // [port, T1] [port, T5]
    pub fn set_version(&self) -> (r: Result<Option<i32>, Error>)
        ensures match r { Ok(v) => !(self@.answer is Failed) && whole_number(v) == (match hello_of(self@) { Some(h) => h.set_version, None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply { Ok(Some(reply)) => Ok(reply.command_response.set_version), Ok(None) => Ok(None), Err(e) => Err(*e) }
    }

    // [port, T1] [port, T5]
    pub fn election_id(&self) -> (r: Result<Option<ObjectId>, Error>)
        ensures match r { Ok(v) => !(self@.answer is Failed) && id(v) == (match hello_of(self@) { Some(h) => h.election_id, None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply { Ok(Some(reply)) => Ok(reply.command_response.election_id), Ok(None) => Ok(None), Err(e) => Err(*e) }
    }

    /// Only tests use it upstream; [fix F1] needs it.
    // [port, T1] [port, T5]
    pub fn max_wire_version(&self) -> (r: Result<Option<i32>, Error>)
        ensures match r { Ok(v) => !(self@.answer is Failed) && whole_number(v) == (match hello_of(self@) { Some(h) => h.max_wire_version, None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply { Ok(Some(reply)) => Ok(reply.command_response.max_wire_version), Ok(None) => Ok(None), Err(e) => Err(*e) }
    }

    // [port, T1] [port, T3] [port, T5]
    pub fn last_write_date(&self) -> (r: Result<Option<i64>, Error>)
        ensures match r { Ok(v) => !(self@.answer is Failed) && sp::last_write(self@) == (match v { Some(t) => Some(t as int), None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply { Ok(Some(reply)) => Ok(reply.command_response.last_write), Ok(None) => Ok(None), Err(e) => Err(*e) }
    }

    // [port, T1] [port, T3] [port, T5]
    pub fn logical_session_timeout(&self) -> (r: Result<Option<Duration>, Error>)
        ensures match r { Ok(t) => !(self@.answer is Failed) && nanos(t) == session_timeout_of(self@), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply {
            Ok(Some(reply)) => Ok(match reply.command_response.logical_session_timeout_minutes {
                // [fix F3] `timeout * 60` overflows
                Some(timeout) => Some(Duration::from_secs(if timeout <= u64::MAX / 60 { timeout * 60 } else { u64::MAX })),
                None => None,
            }),
            Ok(None) => Ok(None),
            Err(e) => Err(*e),
        }
    }

    // [port, T1] [port, T5]
    pub fn cluster_time(&self) -> (r: Result<Option<ClusterTime>, Error>)
        ensures match r { Ok(c) => !(self@.answer is Failed) && cluster_time(c) == (match hello_of(self@) { Some(h) => h.cluster_time, None => None }), Err(e) => self@.answer == Answer::Failed(e@) },
    {
        match &self.reply {
            Ok(Some(reply)) => Ok(match &reply.cluster_time { Some(c) => Some(c.clone()), None => None }),
            Ok(None) => Ok(None),
            Err(e) => Err(*e),
        }
    }

    // [port, T5]
    pub fn topology_version(&self) -> (r: Option<TopologyVersion>)
        ensures topology_version(r) == version_of(self@),
    {
        match &self.reply { Ok(None) => None, Ok(Some(reply)) => reply.command_response.topology_version, Err(e) => e.topology_version }
    }

    // [port, T1] [port, T2]
    pub fn matches_tag_set(&self, tag_set: &Vec<(String, String)>) -> (r: bool)
        ensures r == sp::tagged(self@, pairs(tag_set@)),
    {
        // An empty tag set matches any server.
        if tag_set.len() == 0 {
            return true;
        }

        let server_tags = match &self.reply {
            Ok(Some(reply)) => match &reply.command_response.tags { Some(tags) => tags, None => { proof { assert(!sp::has_tag(self@, pairs(tag_set@)[0].0, pairs(tag_set@)[0].1)); } return false; } },
            _ => { proof { assert(!sp::has_tag(self@, pairs(tag_set@)[0].0, pairs(tag_set@)[0].1)); } return false; }
        };

        let mut i: usize = 0;
        while i < tag_set.len()
            invariant
                i <= tag_set@.len(), hello_of(self@) matches Some(h) && h.tags == Some(pairs(server_tags@)),
                forall|j: int| 0 <= j < i ==> sp::has_tag(self@, (#[trigger] pairs(tag_set@)[j]).0, pairs(tag_set@)[j].1),
            decreases tag_set@.len() - i,
        {
            let ok = has_pair(server_tags, &tag_set[i].0, &tag_set[i].1);
            proof { assert(pairs(tag_set@)[i as int] == (tag_set@[i as int].0@, tag_set@[i as int].1@)); }
            if !ok { return false; }
            i += 1;
        }
        true
    }

    // [port, T6]
    pub fn clone(&self) -> (r: Self)
        ensures r@ == self@, r.address@ == self.address@, r.server_type == self.server_type, r.last_update_time == self.last_update_time,
    {
        ServerDescription {
            address: self.address.clone(),
            server_type: self.server_type,
            last_update_time: self.last_update_time,
            average_round_trip_time: self.average_round_trip_time,
            reply: match &self.reply { Ok(Some(reply)) => Ok(Some(reply.clone())), Ok(None) => Ok(None), Err(e) => Err(*e) },
        }
    }
}

// [port, T1] [port, T2]
fn has_pair(tags: &Vec<(String, String)>, key: &String, val: &String) -> (r: bool)
    ensures r == sp::has(pairs(tags@), key@, val@),
{
    let mut i: usize = 0;
    while i < tags.len()
        invariant i <= tags@.len(), forall|j: int| 0 <= j < i ==> #[trigger] pairs(tags@)[j] != (key@, val@),
        decreases tags@.len() - i,
    {
        proof { assert(pairs(tags@)[i as int] == (tags@[i as int].0@, tags@[i as int].1@)); }
        if tags[i].0 == *key && tags[i].1 == *val { return true; }
        i += 1;
    }
    false
}

// [port, T1] [port, T6]
fn lowercase_all<H: Host>(host: &mut H, names: Option<Vec<String>>) -> (r: Option<Vec<String>>)
    ensures list(r) == lower_all(host.names(), list(names)), only_names(old(host), host, listed(list(names)).len()),
{
    match names {
        None => None,
        Some(names) => {
            let mut lower: Vec<String> = Vec::new();
            let mut i: usize = 0;
            while i < names.len()
                invariant
                    i <= names@.len(), lower@.len() == i, only_names(old(host), host, i as nat),
                    forall|j: int| 0 <= j < i ==> (#[trigger] lower@[j])@ == (host.names().lower)(names@[j]@),
                decreases names@.len() - i,
            {
                lower.push(host.to_lowercase(names[i].as_str()));
                i += 1;
            }
            proof { assert(texts(lower@) =~= texts(names@).map_values(host.names().lower)); }
            Some(lower)
        }
    }
}

/// The names that come after `before` are parsed onto the end of `known`.
// [port, T1] [port, T4] [port, T5] [port, T6]
fn parse_all<H: Host>(host: &mut H, given: &Option<Vec<String>>, known: &mut Vec<ServerAddress>, Ghost(before): Ghost<Seq<Text>>) -> (r: bool)
    requires parsed(old(host).names(), before, old(known)@),
    ensures
        only_names(old(host), host, listed(list(*given)).len()),
        r ==> parsed(host.names(), before + listed(list(*given)), known@),
        !r ==> one_is_no_name(host.names(), listed(list(*given))),
{
    let ghost all = listed(list(*given));
    match given {
        None => { proof { assert(before + all =~= before); } true }
        Some(names) => {
            let mut i: usize = 0;
            proof { assert(before + all.take(0) =~= before); }
            while i < names.len()
                invariant
                    i <= names@.len(), all == texts(names@), all == listed(list(*given)), only_names(old(host), host, i as nat), parsed(host.names(), before + all.take(i as int), known@),
                decreases names@.len() - i,
            {
                proof { assert(all[i as int] == names@[i as int]@); }
                match host.parse(names[i].as_str()) {
                    Some(address) => {
                        known.push(address);
                        proof { assert(before + all.take(i + 1) =~= (before + all.take(i as int)).push(all[i as int])); }
                    }
                    None => { return false; }
                }
                i += 1;
            }
            proof { assert(all.take(i as int) =~= all); }
            true
        }
    }
}

/// `v` is what the names in `ts` parse to, one by one.
pub open spec fn parsed(n: Names, ts: Seq<Text>, v: Seq<ServerAddress>) -> bool {
    &&& v.len() == ts.len()
    &&& forall|i: int| 0 <= i < ts.len() ==> (n.parse)(#[trigger] ts[i]) == Some(v[i]@) && lowered(n, v[i]@) == v[i]@
}

/// One of `ts` names no server.
pub open spec fn one_is_no_name(n: Names, ts: Seq<Text>) -> bool { exists|i: int| 0 <= i < ts.len() && (n.parse)(#[trigger] ts[i]) is None }

/// At first nothing is parsed, and one bad name in any of the three lists is one in the reply.
proof fn three_lists(n: Names, h: crate::protocol::Sdam::hello::Hello, a: Seq<Text>, b: Seq<Text>, c: Seq<Text>)
    requires listed_names(h) == a + b + c,
    ensures
        parsed(n, Seq::empty(), Seq::empty()), Seq::<Text>::empty() + a == a,
        one_is_no_name(n, a) || one_is_no_name(n, b) || one_is_no_name(n, c) ==> !names_parse(n, h),
{
    assert(Seq::<Text>::empty() + a =~= a);
    let all = listed_names(h);
    if one_is_no_name(n, a) { let i = choose|i: int| 0 <= i < a.len() && (n.parse)(#[trigger] a[i]) is None; assert(all[i] == a[i]); }
    if one_is_no_name(n, b) { let i = choose|i: int| 0 <= i < b.len() && (n.parse)(#[trigger] b[i]) is None; assert(all[a.len() + i] == b[i]); }
    if one_is_no_name(n, c) { let i = choose|i: int| 0 <= i < c.len() && (n.parse)(#[trigger] c[i]) is None; assert(all[a.len() + b.len() + i] == c[i]); }
}

} // verus!
