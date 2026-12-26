//! The reply to `hello` and the server type in it. Adapted from driver/src/hello.rs of the MongoDB Rust driver, and changed.
use vstd::prelude::*;
use crate::protocol::Sdam::hello::{type_of, Hello, ServerType as SpecServerType, Text};
use crate::protocol::Sdam::select::Tags;
use super::types::*;

verus! {

/// `ServerType`.
#[derive(Clone, Copy)]
pub enum ServerType { Standalone, Mongos, RsPrimary, RsSecondary, RsArbiter, RsOther, RsGhost, LoadBalancer, Unknown }

impl ServerType {
    pub open spec fn view(&self) -> SpecServerType {
        match self {
            ServerType::Standalone => SpecServerType::Standalone,
            ServerType::Mongos => SpecServerType::Mongos,
            ServerType::RsPrimary => SpecServerType::RsPrimary,
            ServerType::RsSecondary => SpecServerType::RsSecondary,
            ServerType::RsArbiter => SpecServerType::RsArbiter,
            ServerType::RsOther => SpecServerType::RsOther,
            ServerType::RsGhost => SpecServerType::RsGhost,
            ServerType::LoadBalancer => SpecServerType::LoadBalancer,
            ServerType::Unknown => SpecServerType::Unknown,
        }
    }
}

/// `HelloCommandResponse`: the fields that the topology description and server selection read. `last_write` is `lastWrite.lastWriteDate`
/// in milliseconds. `tags` is a map upstream.
pub struct HelloCommandResponse {
    pub is_writable_primary: Option<bool>,
    pub is_master: Option<bool>,
    pub hosts: Option<Vec<String>>,
    pub passives: Option<Vec<String>>,
    pub arbiters: Option<Vec<String>>,
    pub msg: Option<String>,
    pub me: Option<String>,
    pub set_name: Option<String>,
    pub set_version: Option<i32>,
    pub election_id: Option<ObjectId>,
    pub secondary: Option<bool>,
    pub arbiter_only: Option<bool>,
    pub hidden: Option<bool>,
    pub is_replica_set: Option<bool>,
    pub logical_session_timeout_minutes: Option<u64>,
    pub last_write: Option<i64>,
    pub min_wire_version: Option<i32>,
    pub max_wire_version: Option<i32>,
    pub tags: Option<Vec<(String, String)>>,
    pub topology_version: Option<TopologyVersion>,
}

/// `HelloReply`.
pub struct HelloReply {
    pub command_response: HelloCommandResponse,
    pub cluster_time: Option<ClusterTime>,
}

pub open spec fn texts(v: Seq<String>) -> Seq<Text> { v.map_values(|s: String| s@) }
pub open spec fn list(v: Option<Vec<String>>) -> Option<Seq<Text>> { match v { Some(x) => Some(texts(x@)), None => None } }
pub open spec fn pairs(v: Seq<(String, String)>) -> Tags { v.map_values(|p: (String, String)| (p.0@, p.1@)) }
pub open spec fn whole_number(v: Option<i32>) -> Option<int> { match v { Some(x) => Some(x as int), None => None } }

impl HelloReply {
    pub open spec fn view(&self) -> Hello {
        let r = self.command_response;
        Hello {
            is_writable_primary: r.is_writable_primary,
            is_master: r.is_master,
            msg: text(r.msg),
            set_name: text(r.set_name),
            hidden: r.hidden,
            secondary: r.secondary,
            arbiter_only: r.arbiter_only,
            is_replica_set: r.is_replica_set,
            hosts: list(r.hosts),
            passives: list(r.passives),
            arbiters: list(r.arbiters),
            me: text(r.me),
            set_version: whole_number(r.set_version),
            election_id: id(r.election_id),
            min_wire_version: whole_number(r.min_wire_version),
            max_wire_version: whole_number(r.max_wire_version),
            last_write: match r.last_write { Some(x) => Some(x as int), None => None },
            tags: match r.tags { Some(x) => Some(pairs(x@)), None => None },
            topology_version: topology_version(r.topology_version),
            session_timeout_minutes: match r.logical_session_timeout_minutes { Some(x) => Some(x as nat), None => None },
            cluster_time: cluster_time(self.cluster_time),
        }
    }
}

impl HelloCommandResponse {
    // [port, T1]
    pub fn server_type(&self, Ghost(c): Ghost<Option<ClusterTime>>) -> (r: ServerType)
        ensures r@ == type_of(HelloReply { command_response: *self, cluster_time: c }@),
    {
        proof { reveal_strlit("isdbgrid"); }
        // [fix F7] `isWritablePrimary` decides if it is there; `ismaster` only if it is not
        let is_primary = match self.is_writable_primary { Some(b) => b, None => match self.is_master { Some(b) => b, None => false } };
        let is_dbgrid = match &self.msg { Some(msg) => msg.as_str() == "isdbgrid", None => false };
        if is_dbgrid {
            ServerType::Mongos
        } else if self.set_name.is_some() {
            if is(self.hidden) {
                ServerType::RsOther
            } else if is_primary {
                ServerType::RsPrimary
            } else if is(self.secondary) {
                ServerType::RsSecondary
            } else if is(self.arbiter_only) {
                ServerType::RsArbiter
            } else {
                ServerType::RsOther
            }
        } else if is(self.is_replica_set) {
            ServerType::RsGhost
        } else {
            ServerType::Standalone
        }
    }
}

// [port, T6]
fn clone_texts(v: &Option<Vec<String>>) -> (r: Option<Vec<String>>)
    ensures list(r) == list(*v),
{
    match v {
        None => None,
        Some(v) => {
            let mut out: Vec<String> = Vec::new();
            let mut i: usize = 0;
            while i < v.len()
                invariant i <= v@.len(), out@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] out@[j])@ == v@[j]@,
                decreases v@.len() - i,
            {
                out.push(v[i].clone());
                i += 1;
            }
            proof { assert(texts(out@) =~= texts(v@)); }
            Some(out)
        }
    }
}

// [port, T6]
pub fn clone_pairs(v: &Vec<(String, String)>) -> (r: Vec<(String, String)>)
    ensures pairs(r@) == pairs(v@),
{
    let mut out: Vec<(String, String)> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), out@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).0@ == v@[j].0@ && out@[j].1@ == v@[j].1@,
        decreases v@.len() - i,
    {
        out.push((v[i].0.clone(), v[i].1.clone()));
        i += 1;
    }
    proof { assert(pairs(out@) =~= pairs(v@)); }
    out
}

impl HelloReply {
    // [port, T6]
    pub fn clone(&self) -> (r: HelloReply)
        ensures r@ == self@,
    {
        let c = &self.command_response;
        HelloReply {
            command_response: HelloCommandResponse {
                is_writable_primary: c.is_writable_primary, is_master: c.is_master,
                hosts: clone_texts(&c.hosts), passives: clone_texts(&c.passives), arbiters: clone_texts(&c.arbiters),
                msg: clone_text(&c.msg), me: clone_text(&c.me), set_name: clone_text(&c.set_name),
                set_version: c.set_version, election_id: c.election_id, secondary: c.secondary, arbiter_only: c.arbiter_only,
                hidden: c.hidden, is_replica_set: c.is_replica_set,
                logical_session_timeout_minutes: c.logical_session_timeout_minutes, last_write: c.last_write,
                min_wire_version: c.min_wire_version, max_wire_version: c.max_wire_version,
                tags: match &c.tags { Some(t) => Some(clone_pairs(t)), None => None },
                topology_version: c.topology_version,
            },
            cluster_time: match &self.cluster_time { Some(t) => Some(t.clone()), None => None },
        }
    }
}

/// `flag == Some(true)`.
// [port, T1]
fn is(flag: Option<bool>) -> (r: bool)
    ensures r == (flag == Some(true)),
{
    match flag { Some(b) => b, None => false }
}

} // verus!
