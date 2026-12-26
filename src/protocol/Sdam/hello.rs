//! What a server says of itself in reply to `hello`, and the server type the standard reads off it.
//! Source: Server Discovery and Monitoring (SDAM), "Parsing a hello or legacy hello response".
use vstd::prelude::*;

verus! {

pub type Text = Seq<char>;
/// An ObjectId. "It compares electionIds as 12-byte sequence i.e. memory comparison": the order of the numbers the 12 octets write,
/// first octet first.
pub type Id = nat;

/// Where a server is reached.
pub enum Addr {
    Tcp { host: Text, port: nat },
    Unix { path: Text },
}

/// `topologyVersion`.
pub struct TopologyVersion {
    pub process: Id,
    pub counter: int,
}

/// `$clusterTime`: seconds, a counter within the second, and a signature that says nothing about the order.
pub struct ClusterTime {
    pub time: nat,
    pub increment: nat,
    pub signature: Seq<u8>,
}

/// The reply to `hello`, as it arrives. Every field that the update of the topology description or the selection of a server reads.
pub struct Hello {
    pub is_writable_primary: Option<bool>,
    pub is_master: Option<bool>,
    pub msg: Option<Text>,
    pub set_name: Option<Text>,
    pub hidden: Option<bool>,
    pub secondary: Option<bool>,
    pub arbiter_only: Option<bool>,
    pub is_replica_set: Option<bool>,
    pub hosts: Option<Seq<Text>>,
    pub passives: Option<Seq<Text>>,
    pub arbiters: Option<Seq<Text>>,
    pub me: Option<Text>,
    pub set_version: Option<int>,
    pub election_id: Option<Id>,
    pub min_wire_version: Option<int>,
    pub max_wire_version: Option<int>,
    pub last_write: Option<int>,
    pub tags: Option<Seq<(Text, Text)>>,
    pub topology_version: Option<TopologyVersion>,
    pub session_timeout_minutes: Option<nat>,
    pub cluster_time: Option<ClusterTime>,
}

pub enum ServerType {
    Standalone,
    Mongos,
    RsPrimary,
    RsSecondary,
    RsArbiter,
    RsOther,
    RsGhost,
    LoadBalancer,
    Unknown,
}

/// "drivers MUST first check for the `isWritablePrimary` field and fall back to checking for an `ismaster` field if
/// `isWritablePrimary` was not found."
pub open spec fn says_primary(h: Hello) -> bool {
    match h.is_writable_primary { Some(b) => b, None => h.is_master == Some(true) }
}

/// The table of section "type". A hidden member is RSOther whatever else it says.
pub open spec fn type_of(h: Hello) -> ServerType {
    if h.msg == Some("isdbgrid"@) { ServerType::Mongos }
    else if h.set_name is Some {
        if h.hidden == Some(true) { ServerType::RsOther }
        else if says_primary(h) { ServerType::RsPrimary }
        else if h.secondary == Some(true) { ServerType::RsSecondary }
        else if h.arbiter_only == Some(true) { ServerType::RsArbiter }
        else { ServerType::RsOther }
    }
    else if h.is_replica_set == Some(true) { ServerType::RsGhost }
    else { ServerType::Standalone }
}

} // verus!
