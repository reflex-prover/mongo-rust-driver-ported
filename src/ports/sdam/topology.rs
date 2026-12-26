//! The description of the topology and its update. Adapted from driver/src/sdam/description/topology.rs of the MongoDB Rust driver, and changed.
use vstd::prelude::*;
use crate::protocol::Sdam::elections::{below, lower_version, newer, nothing, older_election, stale, whole, Claim, Tuple};
use crate::protocol::Sdam::hello::Addr;
use crate::protocol::Sdam::table as sp;
use crate::protocol::Sdam::table::{hello_of, lowered, Cause, Failure, Names, Outcome, Server, Settings, Told, Topology};
use super::hello::*;
use super::server::*;
use super::types::*;

verus! {

/// `DEFAULT_HEARTBEAT_FREQUENCY`.
pub const DEFAULT_HEARTBEAT_FREQUENCY_SECS: u64 = 10;

#[derive(Clone, Copy)]
pub enum TopologyType { Single, ReplicaSetNoPrimary, ReplicaSetWithPrimary, Sharded, LoadBalanced, Unknown }

impl TopologyType {
    pub open spec fn view(&self) -> sp::TopologyType {
        match self {
            TopologyType::Single => sp::TopologyType::Single,
            TopologyType::ReplicaSetNoPrimary => sp::TopologyType::ReplicaSetNoPrimary,
            TopologyType::ReplicaSetWithPrimary => sp::TopologyType::ReplicaSetWithPrimary,
            TopologyType::Sharded => sp::TopologyType::Sharded,
            TopologyType::LoadBalanced => sp::TopologyType::LoadBalanced,
            TopologyType::Unknown => sp::TopologyType::Unknown,
        }
    }
}

#[derive(Clone, Copy)]
pub enum TransactionSupportStatus { Undetermined, Unsupported, Supported }

impl TransactionSupportStatus {
    pub open spec fn view(&self) -> sp::Transactions {
        match self {
            TransactionSupportStatus::Undetermined => sp::Transactions::Undetermined,
            TransactionSupportStatus::Unsupported => sp::Transactions::Unsupported,
            TransactionSupportStatus::Supported => sp::Transactions::Supported,
        }
    }
}

/// `ClientOptions`: what `initialize` reads.
pub struct ClientOptions {
    pub hosts: Vec<ServerAddress>,
    pub direct_connection: Option<bool>,
    pub load_balanced: Option<bool>,
    pub repl_set_name: Option<String>,
    pub local_threshold: Option<Duration>,
    pub heartbeat_freq: Option<Duration>,
    pub srv_max_hosts: Option<u32>,
}

impl ClientOptions {
    pub open spec fn view(&self) -> Settings {
        Settings {
            hosts: self.hosts@.map_values(|a: ServerAddress| a@),
            direct_connection: self.direct_connection == Some(true),
            load_balanced: self.load_balanced == Some(true),
            set_name: text(self.repl_set_name),
        }
    }
}

/// `TopologyDescription`.
pub struct TopologyDescription {
    pub single_seed: bool,
    pub topology_type: TopologyType,
    pub set_name: Option<String>,
    pub max_set_version: Option<i32>,
    pub max_election_id: Option<ObjectId>,
    pub compatibility_error: Option<CompatibilityError>,
    pub logical_session_timeout: Option<Duration>,
    pub transaction_support_status: TransactionSupportStatus,
    pub cluster_time: Option<ClusterTime>,
    pub local_threshold: Option<Duration>,
    pub heartbeat_freq: Option<Duration>,
    pub servers: AddressMap<ServerDescription>,
    pub srv_max_hosts: Option<u32>,
}

pub open spec fn views(m: Map<Addr, ServerDescription>) -> Map<Addr, Server> { m.map_values(|s: ServerDescription| s@) }

impl TopologyDescription {
    pub open spec fn view(&self) -> Topology {
        Topology {
            topology_type: self.topology_type@,
            single_seed: self.single_seed,
            set_name: text(self.set_name),
            newest: Tuple { election: id(self.max_election_id), version: whole_number(self.max_set_version) },
            servers: views(self.servers@),
            incompatible: blame(self.compatibility_error),
            session_timeout: nanos(self.logical_session_timeout),
            transactions: self.transaction_support_status@,
            cluster_time: cluster_time(self.cluster_time),
        }
    }

    /// Every server is filed under its own address, in lower case.
    pub open spec fn ok(&self, n: Names) -> bool {
        &&& self.servers.inv()
        &&& forall|a: Addr| #[trigger] self.servers@.contains_key(a) ==> self.servers@[a].address@ == a && self.servers@[a].ok(n)
    }

    /// What an update never changes.
    pub open spec fn same_settings(&self, old: &Self) -> bool {
        self.local_threshold == old.local_threshold && self.heartbeat_freq == old.heartbeat_freq && self.srv_max_hosts == old.srv_max_hosts
    }

    /// Neither the settings nor the compatibility error are touched.
    pub open spec fn keeps(&self, old: &Self) -> bool { self.same_settings(old) && self.compatibility_error == old.compatibility_error }

    /// `initialize` on `TopologyDescription::default()`.
    // [port, T1] [port, T2] [port, T4]
    pub fn initialize<H: Host>(host: &mut H, options: &ClientOptions) -> (r: Self)
        ensures r@ == sp::initial(host.names(), options@), r.ok(host.names()), only_names(old(host), host, options.hosts@.len()),
            r.local_threshold == options.local_threshold, r.heartbeat_freq == options.heartbeat_freq, r.srv_max_hosts == options.srv_max_hosts,
    {
        let topology_type = if matches!(options.direct_connection, Some(true)) {
            TopologyType::Single
        } else if options.repl_set_name.is_some() {
            TopologyType::ReplicaSetNoPrimary
        } else if matches!(options.load_balanced, Some(true)) {
            TopologyType::LoadBalanced
        } else {
            TopologyType::Unknown
        };

        let transaction_support_status = if matches!(topology_type, TopologyType::LoadBalanced) {
            TransactionSupportStatus::Supported
        } else {
            TransactionSupportStatus::Undetermined
        };

        let mut servers: AddressMap<ServerDescription> = AddressMap::new();
        let ghost n = host.names();
        let ghost low = |a: Addr| lowered(n, a);
        let ghost seeds = options@.hosts.map_values(low);
        let mut i: usize = 0;
        while i < options.hosts.len()
            invariant
                i <= options.hosts@.len(), n == host.names(), only_names(old(host), host, i as nat), servers.inv(), low == |a: Addr| lowered(n, a), seeds == options@.hosts.map_values(low),
                servers@.dom() == seeds.take(i as int).to_set(),
                forall|a: Addr| #[trigger] servers@.contains_key(a) ==> servers@[a].address@ == a && servers@[a].ok(n) && servers@[a]@ == sp::new_server(),
            decreases options.hosts@.len() - i,
        {
            let description = ServerDescription::new(host, &options.hosts[i]);
            // [fix F6] filed under the address in lower case; upstream files it under the address as it was given
            servers.insert(description.address.clone(), description);
            proof {
                let t = seeds.take(i as int);
                assert(seeds[i as int] == lowered(n, options.hosts@[i as int]@));
                assert(seeds.take(i + 1) =~= t.push(seeds[i as int]));
                push_to_set(t, seeds[i as int]);
            }
            i += 1;
        }
        proof {
            assert(seeds.take(i as int) =~= seeds);
            servers.lemma_entries();
            size(servers);
        }

        let single_seed = servers.entries.len() == 1;
        let r = TopologyDescription {
            single_seed,
            topology_type,
            set_name: clone_text(&options.repl_set_name),
            max_set_version: None,
            max_election_id: None,
            compatibility_error: None,
            logical_session_timeout: None,
            transaction_support_status,
            cluster_time: None,
            local_threshold: options.local_threshold,
            heartbeat_freq: options.heartbeat_freq,
            servers,
            srv_max_hosts: options.srv_max_hosts,
        };
        proof {
            assert(r@.servers =~= sp::initial(n, options@).servers);
            assert(r@ == sp::initial(n, options@));
        }
        r
    }

    /// `clone`.
    // [port, T6]
    pub fn clone(&self) -> (r: Self)
        requires self.servers.inv(),
        ensures r@ == self@, r.same_settings(self), forall|n: Names| #[trigger] self.ok(n) ==> r.ok(n), self.filed() ==> r.filed(), r.servers.inv(),
    {
        let mut entries: Vec<(ServerAddress, ServerDescription)> = Vec::new();
        let mut i: usize = 0;
        while i < self.servers.entries.len()
            invariant
                i <= self.servers.entries@.len(), entries@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] entries@[j]).0@ == self.servers.entries@[j].0@ && entries@[j].1@ == self.servers.entries@[j].1@
                    && entries@[j].1.address@ == self.servers.entries@[j].1.address@,
            decreases self.servers.entries@.len() - i,
        {
            let entry = &self.servers.entries[i];
            entries.push((entry.0.clone(), entry.1.clone()));
            i += 1;
        }
        let servers = AddressMap { entries };
        proof {
            assert(servers.inv()) by {
                assert forall|j: int, k: int| 0 <= j < i && 0 <= k < i && (#[trigger] servers.entries@[j]).0@ == (#[trigger] servers.entries@[k]).0@ implies j == k by {
                    assert(self.servers.entries@[j].0@ == self.servers.entries@[k].0@);
                }
            }
            self.servers.lemma_entries();
            servers.lemma_entries();
            assert forall|a: Addr| #[trigger] servers@.contains_key(a) <==> self.servers@.contains_key(a) by {
                if servers@.contains_key(a) { let j = choose|j: int| 0 <= j < servers.entries@.len() && (#[trigger] servers.entries@[j]).0@ == a; assert(self.servers.entries@[j].0@ == a); }
                if self.servers@.contains_key(a) { let j = choose|j: int| 0 <= j < i && (#[trigger] self.servers.entries@[j]).0@ == a; assert(servers.entries@[j].0@ == a); }
            }
            assert forall|a: Addr| #[trigger] servers@.contains_key(a) implies servers@[a]@ == self.servers@[a]@ && servers@[a].address@ == self.servers@[a].address@ by {
                let j = choose|j: int| 0 <= j < servers.entries@.len() && (#[trigger] servers.entries@[j]).0@ == a;
                assert(self.servers.entries@[j].0@ == a);
            }
            assert(views(servers@) =~= views(self.servers@));
        }
        TopologyDescription {
            single_seed: self.single_seed,
            topology_type: self.topology_type,
            set_name: clone_text(&self.set_name),
            max_set_version: self.max_set_version,
            max_election_id: self.max_election_id,
            compatibility_error: match &self.compatibility_error { Some(e) => Some(e.clone()), None => None },
            logical_session_timeout: self.logical_session_timeout,
            transaction_support_status: self.transaction_support_status,
            cluster_time: match &self.cluster_time { Some(t) => Some(t.clone()), None => None },
            local_threshold: self.local_threshold,
            heartbeat_freq: self.heartbeat_freq,
            servers,
            srv_max_hosts: self.srv_max_hosts,
        }
    }

    // [port, T1]
    pub fn is_replica_set(&self) -> (r: bool)
        ensures r == (self@.topology_type is ReplicaSetWithPrimary || self@.topology_type is ReplicaSetNoPrimary),
    {
        matches!(self.topology_type, TopologyType::ReplicaSetWithPrimary | TopologyType::ReplicaSetNoPrimary)
    }

    /// `heartbeat_frequency`.
    // [port, T1] [port, T3]
    pub fn heartbeat_frequency(&self) -> (r: Duration)
        ensures r.nanos == heartbeat(self.heartbeat_freq),
    {
        match self.heartbeat_freq { Some(d) => d, None => Duration::from_secs(DEFAULT_HEARTBEAT_FREQUENCY_SECS) }
    }

    // [port, T1] [port, T2]
    fn check_compatibility(&mut self)
        requires old(self).servers.inv(), forall|a: Addr| #[trigger] old(self).servers@.contains_key(a) ==> old(self).servers@[a].address@ == a,
        ensures self@ == (Topology { incompatible: self@.incompatible, ..old(self)@ }), sp::checked(self@), self.servers == old(self).servers, self.same_settings(old(self)),
    {
        self.compatibility_error = None;

        let mut i: usize = 0;
        proof { self.servers.lemma_entries(); }
        while i < self.servers.entries.len()
            invariant
                i <= self.servers.entries@.len(), self.servers.inv(), self.compatibility_error is None,
                self@ == (Topology { incompatible: None, ..old(self)@ }), self.servers == old(self).servers, self.same_settings(old(self)),
                forall|a: Addr| #[trigger] self.servers@.contains_key(a) ==> self.servers@[a].address@ == a,
                forall|j: int| 0 <= j < i ==> !sp::server_incompatible((#[trigger] self.servers.entries@[j]).1@),
            decreases self.servers.entries@.len() - i,
        {
            let error_message = self.servers.entries[i].1.compatibility_error_message();

            if error_message.is_some() {
                self.compatibility_error = error_message;
                proof {
                    self.servers.lemma_entries();
                    let e = self.servers.entries@[i as int];
                    assert(self.servers@.contains_key(e.0@) && self@.servers[e.0@] == e.1@);
                }
                return;
            }
            i += 1;
        }
        proof {
            self.servers.lemma_entries();
            assert forall|a: Addr| #[trigger] self@.servers.contains_key(a) implies !sp::server_incompatible(self@.servers[a]) by {
                assert(self.servers@.contains_key(a));
                let j = choose|j: int| 0 <= j < self.servers.entries@.len() && (#[trigger] self.servers.entries@[j]).0@ == a;
                assert(!sp::server_incompatible(self.servers.entries@[j].1@));
            }
        }
    }

    // [port, T1] [port, T2]
    fn update_logical_session_timeout(&mut self, server_description: &ServerDescription)
        requires
            old(self).servers.inv(),
            old(self)@.servers.contains_key(server_description.address@) && old(self)@.servers[server_description.address@] == server_description@,
        ensures self@ == sp::with_session_timeout(old(self)@, server_description@), self.servers == old(self).servers, self.keeps(old(self)),
    {
        if !server_description.server_type.is_data_bearing() {
            return;
        }
        let new_timeout = match server_description.logical_session_timeout() { Ok(t) => t, Err(_) => None };
        match new_timeout {
            Some(new_timeout) => match self.logical_session_timeout {
                Some(current_timeout) => {
                    self.logical_session_timeout = Some(if new_timeout.nanos < current_timeout.nanos { new_timeout } else { current_timeout });
                }
                None => {
                    let min_timeout = self.min_timeout(Ghost(server_description.address@));
                    self.logical_session_timeout = min_timeout;
                    proof { sp::least_timeout_is_one(old(self)@.servers, nanos(min_timeout)); }
                }
            },
            // If any data-bearing server does not have a value for logicalSessionTimeoutMinutes,
            // the topology's value should be None.
            None => { self.logical_session_timeout = None; }
        }
    }

    /// The least timeout of the data-bearing servers; `None` is less than any.
    // [port, T1] [port, T6]
    fn min_timeout(&self, Ghost(a): Ghost<Addr>) -> (r: Option<Duration>)
        requires self.servers.inv(), self@.servers.contains_key(a), sp::data_bearing(self@.servers[a].server_type),
        ensures sp::least_timeout(self@.servers, nanos(r)),
    {
        let mut least: Option<Option<Duration>> = None;
        let mut i: usize = 0;
        let ghost m = self@.servers;
        while i < self.servers.entries.len()
            invariant
                i <= self.servers.entries@.len(), self.servers.inv(), m == self@.servers,
                match least {
                    None => forall|j: int| 0 <= j < i ==> !sp::data_bearing((#[trigger] self.servers.entries@[j]).1@.server_type),
                    Some(r) => {
                        &&& exists|j: int| 0 <= j < i && sp::data_bearing((#[trigger] self.servers.entries@[j]).1@.server_type) && sp::session_timeout_of(self.servers.entries@[j].1@) == nanos(r)
                        &&& forall|j: int| 0 <= j < i && sp::data_bearing((#[trigger] self.servers.entries@[j]).1@.server_type) ==> sp::no_more(nanos(r), sp::session_timeout_of(self.servers.entries@[j].1@))
                    },
                },
            decreases self.servers.entries@.len() - i,
        {
            let server = &self.servers.entries[i].1;
            proof { assert(server@ == self.servers.entries@[i as int].1@); }
            if server.server_type.is_data_bearing() {
                let timeout = match server.logical_session_timeout() { Ok(t) => t, Err(_) => None };
                least = match least {
                    None => Some(timeout),
                    Some(None) => Some(None),
                    Some(Some(x)) => match timeout { None => Some(None), Some(y) => Some(Some(if y.nanos < x.nanos { y } else { x })) },
                };
            }
            i += 1;
        }
        proof {
            self.servers.lemma_entries();
            let k = choose|k: int| 0 <= k < self.servers.entries@.len() && (#[trigger] self.servers.entries@[k]).0@ == a;
            assert(sp::data_bearing(self.servers.entries@[k].1@.server_type));
            let r = least->0;
            let j = choose|j: int| 0 <= j < i && sp::data_bearing((#[trigger] self.servers.entries@[j]).1@.server_type) && sp::session_timeout_of(self.servers.entries@[j].1@) == nanos(r);
            let e = self.servers.entries@[j];
            assert(m.contains_key(e.0@) && sp::data_bearing(m[e.0@].server_type) && sp::session_timeout_of(m[e.0@]) == nanos(r));
            assert forall|b: Addr| #[trigger] m.contains_key(b) && sp::data_bearing(m[b].server_type) implies sp::no_more(nanos(r), sp::session_timeout_of(m[b])) by {
                assert(self.servers@.contains_key(b));
                let q = choose|q: int| 0 <= q < self.servers.entries@.len() && (#[trigger] self.servers.entries@[q]).0@ == b;
                assert(self.servers.entries@[q].1@ == m[b]);
            }
        }
        match least { Some(t) => t, None => None }
    }

    // [port, T1]
    fn update_transaction_support_status(&mut self, server_description: &ServerDescription)
        ensures self@ == sp::with_transactions(old(self)@, server_description@), self.servers == old(self).servers, self.keeps(old(self)),
    {
        if !server_description.server_type.is_data_bearing() {
            return;
        }
        let unsupported = matches!(server_description.server_type, ServerType::Standalone)
            || self.logical_session_timeout.is_none();
        self.transaction_support_status = if unsupported {
            TransactionSupportStatus::Unsupported
        } else {
            TransactionSupportStatus::Supported
        };
    }

    // [port, T3]
    pub fn advance_cluster_time(&mut self, new: &ClusterTime)
        ensures self@ == sp::with_cluster_time(old(self)@, Some(new@)), self.servers == old(self).servers, self.keeps(old(self)),
    {
        if let Some(old_time) = &self.cluster_time {
            if !(new.time > old_time.time || (new.time == old_time.time && new.increment > old_time.increment)) {
                return;
            }
        }
        self.cluster_time = Some(new.clone());
    }

    /// `sync_hosts`. The hosts come from a DNS lookup that puts them in lower case (driver/src/srv.rs:49).
    // [port, T1] [port, T2] [port, T4]
    pub fn sync_hosts<H: Host>(&mut self, host: &mut H, hosts: Vec<ServerAddress>)
        requires
            old(self).ok(old(host).names()),
            forall|i: int| 0 <= i < hosts@.len() ==> lowered(old(host).names(), (#[trigger] hosts@[i])@) == hosts@[i]@,
        ensures
            self.ok(host.names()), self.keeps(old(self)), asked_more(old(host), host), host.questions() <= old(host).questions() + 1 + addrs(hosts@).len(),
            sp::synced(old(self)@, addrs(hosts@), match old(self).srv_max_hosts { Some(m) => m as nat, None => 0 }, self@),
            sp::by_lot(old(self)@, addrs(hosts@), match old(self).srv_max_hosts { Some(m) => m as nat, None => 0 }, said(old(host), host), self@),
    {
        let ghost n = host.names();
        let ghost wanted = addrs(hosts@);
        let ghost before = old(self)@;
        // self.servers.retain(|host, _| hosts.contains(host));
        let addresses = self.servers.addresses();
        self.remove_unlisted(&addresses, &hosts);
        let ghost kept = self.servers@;
        proof { assert(kept.dom() =~= before.servers.dom().intersect(wanted)); }

        // the hosts that are not there yet, each once
        let mut new: Vec<ServerAddress> = Vec::new();
        let mut i: usize = 0;
        while i < hosts.len()
            invariant
                i <= hosts@.len(), wanted == addrs(hosts@), self.servers.inv(), self.servers@ == kept, n == host.names(),
                forall|j: int| 0 <= j < hosts@.len() ==> lowered(n, (#[trigger] hosts@[j])@) == hosts@[j]@,
                forall|j: int| 0 <= j < new@.len() ==> wanted.contains((#[trigger] new@[j])@) && !kept.contains_key(new@[j]@) && lowered(n, new@[j]@) == new@[j]@,
                forall|j: int, k: int| 0 <= j < k < new@.len() ==> (#[trigger] new@[j])@ != (#[trigger] new@[k])@,
                forall|j: int| 0 <= j < i ==> kept.contains_key((#[trigger] hosts@[j])@) || addrs(new@).contains(hosts@[j]@),
            decreases hosts@.len() - i,
        {
            let ghost new0 = new@;
            let known = self.servers.get(&hosts[i]).is_some() || contains(&new, &hosts[i]);
            if !known {
                new.push(hosts[i].clone());
                proof {
                    addrs_has(hosts@, hosts@[i as int]@);
                    assert forall|j: int| 0 <= j < new0.len() implies (#[trigger] new0[j])@ != hosts@[i as int]@ by { addrs_has(new0, hosts@[i as int]@); }
                }
            }
            proof {
                assert forall|j: int| 0 <= j < i + 1 implies kept.contains_key((#[trigger] hosts@[j])@) || addrs(new@).contains(hosts@[j]@) by {
                    let a = hosts@[j]@;
                    addrs_has(new0, a);
                    addrs_has(new@, a);
                    if j < i && addrs(new0).contains(a) { let k = choose|k: int| 0 <= k < new0.len() && (#[trigger] new0[k])@ == a; assert(new@[k]@ == a); }
                    if j == i && !known { assert(new@[new0.len() as int]@ == a); }
                }
            }
            i += 1;
        }

        proof {
            assert forall|a: Addr| #[trigger] wanted.contains(a) implies kept.contains_key(a) || addrs(new@).contains(a) by {
                addrs_has(hosts@, a);
                let j = choose|j: int| 0 <= j < hosts@.len() && (#[trigger] hosts@[j])@ == a;
                assert(kept.contains_key(hosts@[j]@) || addrs(new@).contains(hosts@[j]@));
            }
            size(self.servers);
            lemma_sum(kept.dom(), new@);
            assert(kept.dom().union(addrs(new@)) =~= wanted) by {
                assert forall|a: Addr| #[trigger] addrs(new@).contains(a) implies wanted.contains(a) by { addrs_has(new@, a); }
            }
        }
        if let Some(max) = self.srv_max_hosts {
            let max = max as usize;
            let have = self.servers.entries.len();
            // max < self.servers.len() + new.len()
            if max > 0 && (max < have || max - have < new.len()) {
                let ghost all = new@;
                let ghost from = all.map_values(|a: ServerAddress| a@);
                proof {
                    assert(from.no_duplicates());
                    assert(from.to_set() =~= wanted.difference(before.servers.dom()));
                }
                let picked = host.choose_n(new.len(), if max > have { max - have } else { 0 }, Ghost(from));
                new = pick(&new, &picked);
                proof {
                    lemma_sum(kept.dom(), new@);
                    assert(new@.len() <= all.len());
                    assert(new@.map_values(|a: ServerAddress| a@) =~= positions(picked@).map_values(|i: int| from[i]));
                    assert(said(old(host), host) =~= seq![Told::Drawn { from, picked: positions(picked@) }]);
                }
            }
        }
        proof {
            assert forall|a: Addr| #[trigger] addrs(new@).contains(a) implies wanted.contains(a) && !kept.contains_key(a) by { addrs_has(new@, a); }
        }
        self.add_new_servers(host, &new);
        proof {
            assert(self@.servers.dom() =~= kept.dom().union(addrs(new@)));
            assert(before.servers.dom().intersect(wanted) =~= kept.dom());
        }
    }

    /// `servers.remove` for every address in `addresses` that is not in `hosts`.
    // [port, T1] [port, T2] [port, T6]
    fn remove_unlisted(&mut self, addresses: &Vec<ServerAddress>, hosts: &Vec<ServerAddress>)
        requires old(self).servers.inv(),
        ensures
            self.servers.inv(), self.servers@ == old(self).servers@.remove_keys(addrs(addresses@).difference(addrs(hosts@))),
            self@ == (Topology { servers: self@.servers, ..old(self)@ }), self.keeps(old(self)),
    {
        let mut i: usize = 0;
        let ghost m = self.servers@;
        let ghost keep = addrs(hosts@);
        proof { assert(m.remove_keys(addrs(addresses@.take(0)).difference(keep)) =~= m); }
        while i < addresses.len()
            invariant
                i <= addresses@.len(), self.servers.inv(), keep == addrs(hosts@), m == old(self).servers@,
                self.servers@ == m.remove_keys(addrs(addresses@.take(i as int)).difference(keep)),
                self@ == (Topology { servers: self@.servers, ..old(self)@ }), self.keeps(old(self)),
            decreases addresses@.len() - i,
        {
            if !contains(hosts, &addresses[i]) {
                self.servers.remove(&addresses[i]);
            }
            proof {
                let t = addresses@.take(i as int);
                let x = addresses@[i as int];
                assert(addresses@.take(i + 1) =~= t.push(x));
                assert forall|a: Addr| #[trigger] addrs(t.push(x)).contains(a) <==> addrs(t).contains(a) || a == x@ by { addrs_push(t, x, a); }
                assert(self.servers@ =~= m.remove_keys(addrs(t.push(x)).difference(keep)));
            }
            i += 1;
        }
        proof { assert(addresses@.take(i as int) =~= addresses@); }
    }

    /// `add_new_servers`.
    // [port, T1] [port, T2] [port, T4]
    fn add_new_servers<H: Host>(&mut self, host: &mut H, addresses: &Vec<ServerAddress>)
        requires
            old(self).ok(old(host).names()),
            forall|i: int| 0 <= i < addresses@.len() ==> lowered(old(host).names(), (#[trigger] addresses@[i])@) == addresses@[i]@,
        ensures
            self.ok(host.names()), self@ == sp::add_new(old(self)@, addrs(addresses@)), self.keeps(old(self)), only_names(old(host), host, addresses@.len()),
    {
        let ghost n = host.names();
        let ghost m = self.servers@;
        let mut i: usize = 0;
        while i < addresses.len()
            invariant
                i <= addresses@.len(), self.ok(n), n == host.names(), only_names(old(host), host, i as nat), m == old(self).servers@, self.keeps(old(self)),
                forall|i: int| 0 <= i < addresses@.len() ==> lowered(n, (#[trigger] addresses@[i])@) == addresses@[i]@,
                self@ == (Topology { servers: self@.servers, ..old(self)@ }),
                forall|a: Addr| #[trigger] self.servers@.contains_key(a) <==> m.contains_key(a) || addrs(addresses@.take(i as int)).contains(a),
                forall|a: Addr| #[trigger] self.servers@.contains_key(a) ==> self.servers@[a]@ == if m.contains_key(a) { m[a]@ } else { sp::new_server() },
            decreases addresses@.len() - i,
        {
            if self.servers.get(&addresses[i]).is_none() {
                let description = ServerDescription::new(host, &addresses[i]);
                self.servers.insert(addresses[i].clone(), description);
            }
            proof {
                let t = addresses@.take(i as int);
                let x = addresses@[i as int];
                assert(addresses@.take(i + 1) =~= t.push(x));
                assert forall|a: Addr| #[trigger] addrs(t.push(x)).contains(a) <==> addrs(t).contains(a) || a == x@ by { addrs_push(t, x, a); }
            }
            i += 1;
        }
        proof {
            assert(addresses@.take(i as int) =~= addresses@);
            assert(self@.servers =~= sp::add_new(old(self)@, addrs(addresses@)).servers);
        }
    }

    /// `record_primary_state`.
    // [port, T1]
    fn record_primary_state(&mut self)
        requires old(self).servers.inv(),
        ensures self@ == sp::check_if_has_primary(old(self)@), self.servers == old(self).servers, self.keeps(old(self)),
    {
        self.topology_type = if self.primary().is_some() { TopologyType::ReplicaSetWithPrimary } else { TopologyType::ReplicaSetNoPrimary };
    }

    /// `primary`.
    // [port, T1] [port, T2]
    pub fn primary(&self) -> (r: Option<&ServerDescription>)
        requires self.servers.inv(),
        ensures match r {
            Some(p) => p@.server_type is RsPrimary && exists|a: Addr| #[trigger] self.servers@.contains_key(a) && self.servers@[a] == *p,
            None => !sp::has_primary(self@),
        },
            r is Some == sp::has_primary(self@),
    {
        proof { self.servers.lemma_entries(); }
        let mut i: usize = 0;
        while i < self.servers.entries.len()
            invariant
                i <= self.servers.entries@.len(), self.servers.inv(),
                forall|j: int| 0 <= j < i ==> !((#[trigger] self.servers.entries@[j]).1@.server_type is RsPrimary),
            decreases self.servers.entries@.len() - i,
        {
            let server = &self.servers.entries[i].1;
            if matches!(server.server_type, ServerType::RsPrimary) {
                proof {
                    self.servers.lemma_entries();
                    let e = self.servers.entries@[i as int];
                    assert(self.servers@.contains_key(e.0@) && self.servers@[e.0@] == *server);
                    assert(self@.servers.contains_key(e.0@) && self@.servers[e.0@].server_type is RsPrimary);
                }
                return Some(server);
            }
            i += 1;
        }
        proof {
            self.servers.lemma_entries();
            assert forall|a: Addr| #[trigger] self@.servers.contains_key(a) implies !(self@.servers[a].server_type is RsPrimary) by {
                assert(self.servers@.contains_key(a));
                let j = choose|j: int| 0 <= j < self.servers.entries@.len() && (#[trigger] self.servers.entries@[j]).0@ == a;
                assert(!(self.servers.entries@[j].1@.server_type is RsPrimary));
            }
        }
        None
    }

    // [port, T2] [port, T6]
    fn remove(&mut self, address: &ServerAddress)
        requires old(self).servers.inv(),
        ensures self.servers.inv(), self.servers@ == old(self).servers@.remove(address@), self@ == sp::remove(old(self)@, address@), self.keeps(old(self)),
    {
        self.servers.remove(address);
        proof { assert(self@.servers =~= old(self)@.servers.remove(address@)); }
    }

    // [port, T2] [port, T6]
    fn put(&mut self, description: ServerDescription)
        requires old(self).servers.inv(),
        ensures
            self.servers.inv(), self.servers@ == old(self).servers@.insert(description.address@, description),
            self@ == sp::put(old(self)@, description.address@, description@), self.keeps(old(self)),
    {
        self.servers.insert(description.address.clone(), description);
        proof { assert(self@.servers =~= old(self)@.servers.insert(description.address@, description@)); }
    }

    /// "If any other servers are RSPrimary, replace them with an unknown server decscription"
    // [port, T1] [port, T2] [port, T6]
    fn invalidate_others<H: Host>(&mut self, host: &mut H, addresses: &Vec<ServerAddress>, address: &ServerAddress)
        requires
            old(self).ok(old(host).names()), addrs(addresses@) == old(self).servers@.dom(),
            forall|i: int, j: int| 0 <= i < j < addresses@.len() ==> (#[trigger] addresses@[i])@ != (#[trigger] addresses@[j])@,
        ensures
            self.ok(host.names()), self@ == sp::invalidate_others(old(self)@, address@), self.keeps(old(self)), self.servers@.dom() == old(self).servers@.dom(),
            asked_more(old(host), host), host.questions() <= old(host).questions() + 2 * addresses@.len(),
    {
        let ghost n = host.names();
        let ghost m = self.servers@;
        let mut i: usize = 0;
        while i < addresses.len()
            invariant
                i <= addresses@.len(), self.ok(n), n == host.names(), asked_more(old(host), host), host.questions() <= old(host).questions() + 2 * i, m == old(self).servers@, addrs(addresses@) == m.dom(), old(self).ok(n),
                forall|i: int, j: int| 0 <= i < j < addresses@.len() ==> (#[trigger] addresses@[i])@ != (#[trigger] addresses@[j])@,
                self@ == (Topology { servers: self@.servers, ..old(self)@ }), self.keeps(old(self)), self.servers@.dom() == m.dom(),
                forall|j: int| 0 <= j < i ==> self.servers@[(#[trigger] addresses@[j])@]@ == (if addresses@[j]@ != address@ && m[addresses@[j]@]@.server_type is RsPrimary { sp::marked(sp::Cause::NewerPrimary) } else { m[addresses@[j]@]@ }),
                forall|j: int| i <= j < addresses@.len() ==> self.servers@[(#[trigger] addresses@[j])@] == m[addresses@[j]@],
            decreases addresses@.len() - i,
        {
            let ghost x = addresses@[i as int]@;
            proof { addrs_has(addresses@, x); assert(m.dom().contains(x)); assert(self.servers@.contains_key(x)); }
            if !addresses[i].eq(address) {
                let is_primary = match self.servers.get(&addresses[i]) { Some(server) => matches!(server.server_type, ServerType::RsPrimary), None => false };
                if is_primary {
                    let description = ServerDescription::new_from_error(host, &addresses[i], Error::new(ErrorKind::NewerPrimary));
                    proof { assert(m[x].address@ == x && m[x].ok(n)); }
                    self.put(description);
                    proof { assert(self.servers@.dom() =~= m.dom()); }
                }
            }
            i += 1;
        }
        proof {
            let u = sp::invalidate_others(old(self)@, address@).servers;
            assert forall|a: Addr| #[trigger] self@.servers.contains_key(a) implies self@.servers[a] == u[a] by {
                assert(addrs(addresses@).contains(a));
                addrs_has(addresses@, a);
                let j = choose|j: int| 0 <= j < addresses@.len() && (#[trigger] addresses@[j])@ == a;
                assert(self.servers@[addresses@[j]@]@ == u[a]);
            }
            assert(self@.servers =~= u);
        }
    }

    /// `update_rs_from_primary_server`.
    // [port, T2] [port, T4] [port, T5] [port, T6]
    #[verifier::spinoff_prover]
    fn update_rs_from_primary_server<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) -> (r: Result<(), Error>)
        requires
            old(self).ok(old(host).names()), server_description.ok(old(host).names()), hello_of(server_description@) is Some,
            old(self).servers@.contains_key(server_description.address@),
        ensures
            self.ok(host.names()), self.keeps(old(self)), asked_more(old(host), host),
            host.questions() <= old(host).questions() + 2 + 2 * old(self)@.servers.dom().len() + 2 * sp::names_with(server_description@),
            self@ == sp::update_rs_from_primary(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).0,
            stopped(r) == because(sp::update_rs_from_primary(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).1),
    {
        hide(stale); hide(newer); hide(sp::invalidate_others); hide(sp::check_if_has_primary); hide(sp::keep_only); hide(sp::add_new); hide(sp::names_parse);
        let ghost n = host.names();
        let ghost a = server_description.address@;
        let ghost h = hello_of(server_description@)->0;
        let ghost claim = Claim { tuple: Tuple { election: h.election_id, version: h.set_version }, modern: h.max_wire_version matches Some(v) && v >= 17 };
        let server_set_name = server_description.set_name()?;
        if self.set_name.is_none() {
            self.set_name = server_set_name;
        } else if !same_text(&self.set_name, &server_set_name) {
            self.remove(&server_description.address);
            self.record_primary_state();

            return Ok(());
        }
        let ghost t1 = self@;
        proof { assert(t1 == (Topology { set_name: h.set_name, ..old(self)@ })); }

        if self.is_stale_primary(server_description, Ghost(claim))? {
            // Stale primary.
            let description = ServerDescription::new_from_error(host, &server_description.address, Error::new(ErrorKind::StalePrimary));
            self.put(description);
            self.record_primary_state();
            return Ok(());
        }
        self.take_newest(server_description, Ghost(claim))?;

        self.adopt_members(host, server_description)
    }

    /// The comparison in `update_rs_from_primary_server`.
    // [port, T6]
    fn is_stale_primary(&self, server_description: &ServerDescription, Ghost(claim): Ghost<Claim>) -> (r: Result<bool, Error>)
        requires hello_of(server_description@) matches Some(h) && claim == (Claim { tuple: Tuple { election: h.election_id, version: h.set_version }, modern: h.max_wire_version matches Some(v) && v >= 17 }),
        ensures r == Ok::<bool, Error>(stale(claim, self@.newest)),
    {
        let server_set_version = server_description.set_version()?;
        let server_election_id = server_description.election_id()?;
        let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => 0 };

        // [fix F1] from wire version 17 on, electionId goes before setVersion
        if max_wire_version >= 17 {
            let (older, same) = compare_ids(&server_election_id, &self.max_election_id);
            return Ok(older || (same && lower(server_set_version, self.max_set_version)));
        }
        Ok(match (server_set_version, server_election_id, self.max_set_version, self.max_election_id) {
            (Some(server_set_version), Some(server_election_id), Some(topology_max_set_version), Some(topology_max_election_id)) =>
                topology_max_set_version > server_set_version
                    || (topology_max_set_version == server_set_version && server_election_id.compare(&topology_max_election_id).0),
            _ => false,
        })
    }

    /// The assignments to `max_election_id` and `max_set_version` in `update_rs_from_primary_server`.
    // [port, T6]
    fn take_newest(&mut self, server_description: &ServerDescription, Ghost(claim): Ghost<Claim>) -> (r: Result<(), Error>)
        requires hello_of(server_description@) matches Some(h) && claim == (Claim { tuple: Tuple { election: h.election_id, version: h.set_version }, modern: h.max_wire_version matches Some(v) && v >= 17 }),
        ensures
            r is Ok, self@ == (Topology { newest: newer(claim, old(self)@.newest), ..old(self)@ }), self.servers == old(self).servers, self.keeps(old(self)),
    {
        let server_set_version = server_description.set_version()?;
        let server_election_id = server_description.election_id()?;
        let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => 0 };
        if max_wire_version >= 17 {
            // [fix F1] both are taken
            self.max_election_id = server_election_id;
            self.max_set_version = server_set_version;
        } else {
            if server_set_version.is_some() && server_election_id.is_some() {
                self.max_election_id = server_election_id;
            }
            if lower(self.max_set_version, server_set_version) {
                self.max_set_version = server_set_version;
            }
        }
        Ok(())
    }

    /// The rest of `update_rs_from_primary_server`: the other primaries go, and the servers become those that this one lists.
    // [port, T1] [port, T2] [port, T4] [port, T6]
    fn adopt_members<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) -> (r: Result<(), Error>)
        requires old(self).ok(old(host).names()), server_description.ok(old(host).names()), hello_of(server_description@) is Some,
        ensures
            self.ok(host.names()), self.keeps(old(self)), asked_more(old(host), host),
            host.questions() <= old(host).questions() + 2 * old(self)@.servers.dom().len() + 2 * sp::names_with(server_description@),
            ({
                let h = hello_of(server_description@)->0;
                let t = sp::invalidate_others(old(self)@, server_description.address@);
                let l = sp::listed_servers(host.names(), h);
                &&& stopped(r) == because(if sp::names_parse(host.names(), h) { None } else { Some(Cause::BadName) })
                &&& self@ == if r is Ok { sp::check_if_has_primary(sp::keep_only(sp::add_new(t, l), l)) } else { t }
            }),
    {
        let addresses = self.servers.addresses();
        proof {
            size(self.servers);
            assert(self@.servers.dom() =~= self.servers@.dom());
        }
        self.invalidate_others(host, &addresses, &server_description.address);

        let known_hosts = server_description.known_hosts(host)?;
        self.add_new_servers(host, &known_hosts);
        let ghost t3 = self@;
        self.remove_unlisted(&addresses, &known_hosts);
        proof {
            assert(self@.servers =~= sp::keep_only(t3, addrs(known_hosts@)).servers);
        }

        self.record_primary_state();

        Ok(())
    }

    /// `update_rs_without_primary_server`.
    // [port, T2] [port, T4] [port, T5] [port, T6]
    fn update_rs_without_primary_server<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) -> (r: Result<(), Error>)
        requires old(self).ok(old(host).names()), server_description.ok(old(host).names()), hello_of(server_description@) is Some,
        ensures
            self.ok(host.names()), self.keeps(old(self)), only_names(old(host), host, 1 + 2 * sp::names_with(server_description@)),
            self@ == sp::update_rs_without_primary(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).0,
            stopped(r) == because(sp::update_rs_without_primary(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).1),
    {
        let server_set_name = server_description.set_name()?;
        if self.set_name.is_none() {
            self.set_name = server_set_name;
        } else if !same_text(&self.set_name, &server_set_name) {
            self.remove(&server_description.address);

            return Ok(());
        }

        let known_hosts = server_description.known_hosts(host)?;
        self.add_new_servers(host, &known_hosts);

        if server_description.invalid_me(host)? {
            self.remove(&server_description.address);
        }

        Ok(())
    }

    /// `update_rs_with_primary_from_member`.
    // [port, T2] [port, T4] [port, T5] [port, T6]
    fn update_rs_with_primary_from_member<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) -> (r: Result<(), Error>)
        requires old(self).ok(old(host).names()), server_description.ok(old(host).names()), hello_of(server_description@) is Some,
        ensures
            self.ok(host.names()), self.keeps(old(self)), only_names(old(host), host, 1),
            self@ == sp::update_rs_with_primary_from_member(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).0,
            stopped(r) == because(sp::update_rs_with_primary_from_member(host.names(), old(self)@, server_description.address@, hello_of(server_description@)->0).1),
    {
        let server_set_name = server_description.set_name()?;
        if !same_text(&self.set_name, &server_set_name) {
            self.remove(&server_description.address);
            self.record_primary_state();

            return Ok(());
        }

        if server_description.invalid_me(host)? {
            self.remove(&server_description.address);
            self.record_primary_state();

            return Ok(());
        }

        // [fix F2] this member may have been the primary
        self.record_primary_state();

        Ok(())
    }

    /// The four `update_*_topology` functions: the standard's table.
    // [port, T6]
    #[verifier::spinoff_prover]
    fn act<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) -> (r: Result<(), Error>)
        requires
            old(self).ok(old(host).names()), server_description.ok(old(host).names()),
            old(self).servers@.contains_key(server_description.address@),
        ensures
            self.ok(host.names()), self.keeps(old(self)), asked_more(old(host), host),
            host.questions() <= old(host).questions() + 2 + 2 * old(self)@.servers.dom().len() + 2 * sp::names_with(server_description@),
            self@ == sp::acted(host.names(), old(self)@, server_description.address@, server_description@).0,
            stopped(r) == because(sp::acted(host.names(), old(self)@, server_description.address@, server_description@).1),
    {
        hide(sp::update_rs_from_primary); hide(sp::update_rs_without_primary); hide(sp::update_rs_with_primary_from_member);
        let server_type = server_description.server_type;
        match self.topology_type {
            TopologyType::Single | TopologyType::LoadBalanced => {}
            TopologyType::Unknown => match server_type {
                ServerType::Unknown | ServerType::RsGhost => {}
                ServerType::Standalone => {
                    if self.single_seed {
                        self.topology_type = TopologyType::Single;
                    } else {
                        self.remove(&server_description.address);
                    }
                }
                ServerType::Mongos => { self.topology_type = TopologyType::Sharded; }
                ServerType::RsPrimary => {
                    self.topology_type = TopologyType::ReplicaSetWithPrimary;
                    self.update_rs_from_primary_server(host, server_description)?;
                }
                ServerType::RsSecondary | ServerType::RsArbiter | ServerType::RsOther => {
                    self.topology_type = TopologyType::ReplicaSetNoPrimary;
                    self.update_rs_without_primary_server(host, server_description)?;
                }
                ServerType::LoadBalancer => { return Err(Error::new(ErrorKind::Internal)); }
            },
            TopologyType::Sharded => match server_type {
                ServerType::Unknown | ServerType::Mongos => {}
                _ => { self.remove(&server_description.address); }
            },
            TopologyType::ReplicaSetNoPrimary => match server_type {
                ServerType::Unknown | ServerType::RsGhost => {}
                ServerType::Standalone | ServerType::Mongos => { self.remove(&server_description.address); }
                ServerType::RsPrimary => {
                    self.topology_type = TopologyType::ReplicaSetWithPrimary;
                    self.update_rs_from_primary_server(host, server_description)?;
                }
                ServerType::RsSecondary | ServerType::RsArbiter | ServerType::RsOther => {
                    self.update_rs_without_primary_server(host, server_description)?;
                }
                ServerType::LoadBalancer => { return Err(Error::new(ErrorKind::Internal)); }
            },
            TopologyType::ReplicaSetWithPrimary => match server_type {
                ServerType::Unknown | ServerType::RsGhost => { self.record_primary_state(); }
                ServerType::Standalone | ServerType::Mongos => {
                    self.remove(&server_description.address);
                    self.record_primary_state();
                }
                ServerType::RsPrimary => { self.update_rs_from_primary_server(host, server_description)?; }
                ServerType::RsSecondary | ServerType::RsArbiter | ServerType::RsOther => {
                    self.update_rs_with_primary_from_member(host, server_description)?;
                }
                ServerType::LoadBalancer => { return Err(Error::new(ErrorKind::Internal)); }
            },
        }
        Ok(())
    }

    /// `update`.
    // [port, T1] [port, T2] [port, T4] [port, T5] [port, T6]
    #[verifier::spinoff_prover]
    pub fn update<H: Host>(&mut self, host: &mut H, server_description: ServerDescription) -> (r: Result<(), Error>)
        requires old(self).ok(old(host).names()), server_description.ok(old(host).names()),
        ensures
            self.ok(host.names()), self.same_settings(old(self)), asked_more(old(host), host),
            host.questions() <= old(host).questions() + 4 + 2 * old(self)@.servers.dom().len() + 2 * sp::names_with(server_description@),
            sp::updates(host.names(), old(self)@, server_description.address@, server_description@, self@),
            stopped(r) == because(sp::updated(host.names(), old(self)@, server_description.address@, server_description@).1),
    {
        hide(sp::acted); hide(sp::checked); hide(sp::names_in);
        let ghost n = host.names();
        let ghost a = server_description.address@;
        let ghost given = server_description@;
        let mut server_description = server_description;
        match self.servers.get(&server_description.address) {
            None => return Ok(()),
            Some(existing_sd) => {
                // Ignore updates from outdated topology versions.
                if let Some(existing_tv) = existing_sd.topology_version() {
                    if let Some(new_tv) = server_description.topology_version() {
                        if existing_tv.process_id.compare(&new_tv.process_id).1 && new_tv.counter < existing_tv.counter {
                            return Ok(());
                        }
                    }
                }
            }
        }

        if let Some(expected_name) = &self.set_name {
            if server_description.is_available() {
                let got_name = server_description.set_name();
                let matches_name = match &got_name { Ok(Some(name)) => *name == *expected_name, _ => false };
                if matches!(self.topology_type, TopologyType::Single) && !matches_name {
                    // Mark server as unknown.
                    server_description = ServerDescription::new_from_error(host, &server_description.address, Error::new(ErrorKind::SetNameMismatch));
                }
            }
        }
        proof { assert(server_description@ == sp::verified(old(self)@, given)); }

        // Replace the old info about the server with the new info.
        self.put(server_description.clone());
        proof { as_many_servers(old(self)@, a, server_description@); }

        if let TopologyType::LoadBalanced = self.topology_type {
            return Ok(());
        }

        // Update the topology's min logicalSessionTimeout.
        self.update_logical_session_timeout(&server_description);

        // Update the topology's transaction support status.
        self.update_transaction_support_status(&server_description);

        // Update the topology's max reported $clusterTime.
        if let Ok(Some(cluster_time)) = server_description.cluster_time() {
            self.advance_cluster_time(&cluster_time);
        }

        // Update the topology description based on the current topology type.
        self.act(host, &server_description)?;

        // Record any compatibility error.
        self.check_compatibility();

        Ok(())
    }
}

/// `a < b` and `a == b`, where `None` is less than any.
// [port, T1]
fn compare_ids(a: &Option<ObjectId>, b: &Option<ObjectId>) -> (r: (bool, bool))
    ensures r.0 == older_election(id(*a), id(*b)), r.1 == (id(*a) == id(*b)),
{
    match (a, b) { (Some(x), Some(y)) => x.compare(y), (None, None) => (false, true), (None, Some(_)) => (true, false), (Some(_), None) => (false, false) }
}

/// A server that is described anew is one of those that there were.
proof fn as_many_servers(t: Topology, a: Addr, s: Server)
    requires t.servers.contains_key(a),
    ensures sp::put(t, a, s).servers.dom() == t.servers.dom(),
{
    assert(sp::put(t, a, s).servers.dom() =~= t.servers.dom());
}

/// What an update that stopped says.
pub open spec fn stopped(r: Result<(), Error>) -> Option<Failure> { match r { Ok(_) => None, Err(e) => Some(e@) } }

/// The error that has this cause. No topologyVersion comes with it: no command failed.
pub open spec fn because(c: Option<Cause>) -> Option<Failure> { match c { Some(cause) => Some(Failure { cause, topology_version: None }), None => None } }

/// `a < b`, where `None` is less than any.
// [port, T1]
fn lower(a: Option<i32>, b: Option<i32>) -> (r: bool)
    ensures r == lower_version(whole_number(a), whole_number(b)),
{
    match (a, b) { (Some(x), Some(y)) => x < y, (None, Some(_)) => true, _ => false }
}

/// The addresses at the positions that were picked.
// [port, T1]
fn pick(all: &Vec<ServerAddress>, picked: &Vec<usize>) -> (r: Vec<ServerAddress>)
    requires
        forall|i: int| 0 <= i < picked@.len() ==> #[trigger] picked@[i] < all@.len(),
        forall|i: int, j: int| 0 <= i < j < picked@.len() ==> #[trigger] picked@[i] != #[trigger] picked@[j],
        forall|i: int, j: int| 0 <= i < j < all@.len() ==> (#[trigger] all@[i])@ != (#[trigger] all@[j])@,
    ensures
        r@.len() == picked@.len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == all@[picked@[i] as int]@,
        forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i])@ != (#[trigger] r@[j])@,
{
    let mut r: Vec<ServerAddress> = Vec::new();
    let mut i: usize = 0;
    while i < picked.len()
        invariant
            i <= picked@.len(), r@.len() == i,
            forall|i: int| 0 <= i < picked@.len() ==> #[trigger] picked@[i] < all@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] r@[j])@ == all@[picked@[j] as int]@,
        decreases picked@.len() - i,
    {
        proof { assert(picked@[i as int] < all@.len()); }
        r.push(all[picked[i]].clone());
        i += 1;
    }
    proof {
        assert forall|i: int, j: int| 0 <= i < j < r@.len() implies (#[trigger] r@[i])@ != (#[trigger] r@[j])@ by {
            let p = picked@[i] as int;
            let q = picked@[j] as int;
            assert(p != q);
            if p < q { assert(all@[p]@ != all@[q]@); } else { assert(all@[q]@ != all@[p]@); }
        }
    }
    r
}

pub proof fn addrs_push(t: Seq<ServerAddress>, x: ServerAddress, a: Addr)
    ensures addrs(t.push(x)).contains(a) <==> addrs(t).contains(a) || a == x@,
{
    addrs_has(t, a);
    addrs_has(t.push(x), a);
    let u = t.push(x);
    if addrs(u).contains(a) { let i = choose|i: int| 0 <= i < u.len() && (#[trigger] u[i])@ == a; if i < t.len() { assert(t[i]@ == a); } }
    if addrs(t).contains(a) { let i = choose|i: int| 0 <= i < t.len() && (#[trigger] t[i])@ == a; assert(u[i]@ == a); }
    assert(u[t.len() as int]@ == x@);
}

/// New addresses, each once, add to the number of servers.
proof fn lemma_sum(kept: Set<Addr>, new: Seq<ServerAddress>)
    requires
        forall|j: int| 0 <= j < new.len() ==> !kept.contains((#[trigger] new[j])@),
        forall|j: int, k: int| 0 <= j < k < new.len() ==> (#[trigger] new[j])@ != (#[trigger] new[k])@,
    ensures kept.union(addrs(new)).len() == kept.len() + new.len(),
{
    let names = new.map_values(|a: ServerAddress| a@);
    assert(names.no_duplicates()) by {
        assert forall|j: int, k: int| 0 <= j < names.len() && 0 <= k < names.len() && j != k implies names[j] != names[k] by {
            if j < k { assert(new[j]@ != new[k]@); } else { assert(new[k]@ != new[j]@); }
        }
    }
    names.unique_seq_to_set();
    assert(kept.disjoint(addrs(new))) by {
        assert forall|a: Addr| !(kept.contains(a) && #[trigger] addrs(new).contains(a)) by { addrs_has(new, a); }
    }
    vstd::set_lib::lemma_set_disjoint_lens(kept, addrs(new));
}

pub open spec fn heartbeat(d: Option<Duration>) -> nat { match d { Some(x) => x.nanos as nat, None => 10_000_000_000 } }

proof fn push_to_set<T>(s: Seq<T>, x: T)
    ensures s.push(x).to_set() == s.to_set().insert(x),
{
    let u = s.push(x);
    assert(u[s.len() as int] == x);
    assert forall|y: T| #[trigger] u.to_set().contains(y) <==> s.to_set().insert(x).contains(y) by {
        if s.contains(y) { let i = choose|i: int| 0 <= i < s.len() && s[i] == y; assert(u[i] == y); }
        if u.contains(y) { let i = choose|i: int| 0 <= i < u.len() && u[i] == y; if i < s.len() { assert(s[i] == y); } }
    }
    assert(u.to_set() =~= s.to_set().insert(x));
}

} // verus!
