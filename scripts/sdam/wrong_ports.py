"""Whole wrong ports, from the reviews: a program that does something else, with its proofs and the port's own definitions changed to fit.
`src/ports/sdam/published.rs`, `contracts.rs` and the specification stay as they are; they must reject it, or a gate of check.sh must. Each is
verified with the whole case. The format is that of controls.py; docs/ghost-log/sdam/spec-changes.md says which of them were accepted at first, and what closed the gap."""
P = "ports/sdam/"
W, T, V, X, D, Y, H = P + "worker.rs", P + "topology.rs", P + "server_selection.rs", P + "exec_bridge.rs", P + "server.rs", P + "types.rs", P + "hello.rs"

ROUND_1 = [
    # ---- accepted before spec-changes.md closed the gap ----
    ("port: the run gives an operation without criteria to the nearest server", [
        (X, "use super::server_selection::{Predicate, SelectionCriteria, ServerHandle};",
         "use super::server_selection::{Predicate, ReadPreference, SelectionCriteria, ServerHandle};"),
        (X, "                && c == asked(*criteria)\n",
         "                && (criteria is Some ==> c == asked(*criteria))\n"),
        (X, "            let r = w.select_server(criteria.as_ref(), &servers, deprioritized.as_ref());\n",
         """            let ghost given = criteria;
            // without criteria: the nearest member
            let criteria = match criteria { Some(c) => Some(c), None => Some(SelectionCriteria::ReadPreference(ReadPreference::Nearest { options: None })) };
            let r = w.select_server(criteria.as_ref(), &servers, deprioritized.as_ref());
"""),
        (X, "                assert(w.did(&was, op));\n",
         """                assert(w.did(&was, op));
                assert(given is Some ==> asked(given) == asked(criteria));
"""),
    ], "whole"),
    ("port: the run makes secondary secondaryPreferred", [
        (X, "use super::server_selection::{Predicate, SelectionCriteria, ServerHandle};",
         "use super::server_selection::{Predicate, ReadPreference, SelectionCriteria, ServerHandle};"),
        (X, "pub open spec fn asked<P: Predicate>(c: Option<SelectionCriteria<P>>) -> Criteria { match c { Some(c) => c@, None => for_write() } }",
         """pub open spec fn asked<P: Predicate>(c: Option<SelectionCriteria<P>>) -> Criteria {
    match c {
        Some(SelectionCriteria::ReadPreference(ReadPreference::Secondary { options })) => Criteria::Prefers(ReadPreference::SecondaryPreferred { options }@),
        Some(c) => c@,
        None => for_write(),
    }
}"""),
        (X, "            let r = w.select_server(criteria.as_ref(), &servers, deprioritized.as_ref());\n",
         """            let ghost given = criteria;
            // a secondary, or the primary if there is none
            let criteria = match criteria {
                Some(SelectionCriteria::ReadPreference(ReadPreference::Secondary { options })) => Some(SelectionCriteria::ReadPreference(ReadPreference::SecondaryPreferred { options })),
                c => c,
            };
            let r = w.select_server(criteria.as_ref(), &servers, deprioritized.as_ref());
"""),
        (X, "let op = Op::Select { criteria: asked(criteria),",
         "let op = Op::Select { criteria: asked(given),"),
    ], "whole"),
    ("port: the run drops the deprioritized servers", [
        (X, "                && avoid == shunned(*deprioritized) && pools == servers@.dom(),\n",
         "                && pools == servers@.dom(),\n"),
        (X, "w.select_server(criteria.as_ref(), &servers, deprioritized.as_ref());",
         "w.select_server(criteria.as_ref(), &servers, None);"),
        (X, "let op = Op::Select { criteria: asked(criteria), avoid: shunned(deprioritized), servers",
         "let op = Op::Select { criteria: asked(criteria), avoid: Set::<Addr>::empty(), servers"),
    ], "whole"),
    ("port: every server is filed with a round-trip time of 0", [
        (W, "ServerDescription::new_from_hello_reply(&mut self.host, address, reply, average_rtt);",
         "ServerDescription::new_from_hello_reply(&mut self.host, address, reply, Duration::from_millis(0));"),
        (W, "at, hello, average_rtt.nanos as nat, updated, self.topology_description@, was.journal.state());",
         "at, hello, 0, updated, self.topology_description@, was.journal.state());"),
        (W, "at, hello, average_rtt.nanos as nat, updated, self.topology_description@)));",
         "at, hello, 0, updated, self.topology_description@)));"),
        (W, "at == lowered(n, address@) && hello == reply@ && rtt == average_rtt.nanos,",
         "at == lowered(n, address@) && hello == reply@ && rtt == 0,"),
        (W, "{ Op::Hello { at: lowered(n, a), hello, rtt: rtt.nanos as nat, updated } }",
         "{ Op::Hello { at: lowered(n, a), hello, rtt: 0, updated } }"),
    ], "whole"),
    ("port: a preference without options has a maxStaleness of 90 seconds", [
        (V, "            max_staleness: match self.options_spec() { Some(o) => nanos(o.max_staleness), None => None },\n",
         "            max_staleness: match self.options_spec() { Some(o) => nanos(o.max_staleness), None => if self is Primary { None } else { Some(90_000_000_000) } },\n"),
        (V, "        match self.options() { Some(o) => o.max_staleness, None => None }\n",
         "        match self.options() { Some(o) => o.max_staleness, None => if matches!(self, ReadPreference::Primary) { None } else { Some(Duration::from_secs(90)) } }\n"),
    ], "whole"),
    ("port: every check is dated with the clock as it was at the start", [
        (W, """    pub topology_description: TopologyDescription,
    pub journal: Journal,
""",
         """    pub topology_description: TopologyDescription,
    /// The clock, read when the client started.
    pub started: i64,
    pub journal: Journal,
"""),
        (W, "            was.inv(), asked_more(&was.host, &old(self).host), old(self).fixed()",
         "            was.inv(), old(self).started == was.started, asked_more(&was.host, &old(self).host), old(self).fixed()"),
        (W, "        let topology_description = TopologyDescription::initialize(&mut host, options);\n",
         """        let started = host.now();
        let topology_description = TopologyDescription::initialize(&mut host, options);
"""),
        (W, "Worker { host, topology_description, journal, history: Tracked(history) }",
         "Worker { host, topology_description, started, journal, history: Tracked(history) }"),
        (W, "        let sd = ServerDescription::new_from_hello_reply(&mut self.host, address, reply, average_rtt);\n",
         """        let mut sd = ServerDescription::new_from_hello_reply(&mut self.host, address, reply, average_rtt);
        sd.last_update_time = Some(self.started);
"""),
        (W, "said: seq![], left: u };",
         "said: seq![Told::Time(started as int)], left: u };"),
        (W, """            assert(first[n] == Told::Time(updated) && self.host.told()[n] == first[n]);
            assert(said(&was.host, &self.host)[0] == Told::Time(updated));
""",
         ""),
    ], "whole"),
    ("port: the first compatibility error stays, though its server was upgraded", [
        (T, """        ensures self@ == (Topology { incompatible: self@.incompatible, ..old(self)@ }), sp::checked(self@), self.servers == old(self).servers, self.same_settings(old(self)),
    {
        self.compatibility_error = None;
""",
         """        ensures self@ == (Topology { incompatible: self@.incompatible, ..old(self)@ }), sp::checked(self@) || self@.incompatible == old(self)@.incompatible, self.servers == old(self).servers, self.same_settings(old(self)),
    {
        let before = self.compatibility_error.take();
"""),
        (T, "                i <= self.servers.entries@.len(), self.servers.inv(), self.compatibility_error is None,\n",
         "                i <= self.servers.entries@.len(), self.servers.inv(), self.compatibility_error is None, blame(before) == old(self)@.incompatible,\n"),
        (T, "                self.compatibility_error = error_message;\n",
         """                // the error that was reported first stays
                self.compatibility_error = match before { Some(e) => Some(e), None => error_message };
"""),
    ], "whole"),
    ("port: what a check reported is filed as a bad host name", [
        (W, "        let description = ServerDescription::new_from_error(&mut self.host, address, error);\n",
         """        let kept = Error { kind: match error.kind { ErrorKind::Reported(_) => ErrorKind::InvalidAddress, k => k }, topology_version: error.topology_version };
        let description = ServerDescription::new_from_error(&mut self.host, address, kept);
"""),
    ], "whole"),
    ("port: the first new hosts of an SRV record are taken, not some at random", [
        (T, "                let picked = host.choose_n(new.len(), if max > have { max - have } else { 0 }, Ghost(from));\n",
         """                let room = if max > have { max - have } else { 0 };
                let room = if room <= new.len() { room } else { new.len() };
                // the first ones of the record
                let mut picked: Vec<usize> = Vec::new();
                while picked.len() < room
                    invariant room <= new@.len(), picked@.len() <= room, forall|q: int| 0 <= q < picked@.len() ==> #[trigger] picked@[q] == q,
                    decreases room - picked@.len(),
                { picked.push(picked.len()); }
"""),
        (T, "                    assert(said(old(host), host) =~= seq![Told::Drawn { from, picked: positions(picked@) }]);\n",
         ""),
    ], "whole"),
    ("port: an update that a bad host name stops says that the primary is stale", [
        (T, "        self.act(host, &server_description)?;\n",
         "        if self.act(host, &server_description).is_err() { return Err(Error::new(ErrorKind::StalePrimary)); }\n"),
    ], "whole"),
    # ---- rejected from the start ----
    ("port: the primary before is filed as a secondary", [
        (T, "                    let description = ServerDescription::new_from_error(host, &addresses[i], Error::new(ErrorKind::NewerPrimary));\n",
         """                    let mut description = match self.servers.get(&addresses[i]) { Some(server) => server.clone(), None => ServerDescription::new(host, &addresses[i]) };
                    description.server_type = ServerType::RsSecondary;
"""),
    ], "whole"),
    ("port: a host name that names no server is passed over", [
        (D, "                    None => { return false; }\n",
         """                    // a name that names no server is passed over
                    None => {}
"""),
    ], "whole"),
    ("port: an error loses its topologyVersion, in the code and in its view", [
        (Y, """            topology_version: topology_version(self.topology_version),
        }
    }

    pub fn new(kind""",
         """            topology_version: None,
        }
    }

    pub fn new(kind"""),
        (D, "reply.command_response.topology_version, Err(e) => e.topology_version }",
         "reply.command_response.topology_version, Err(e) => None }"),
        (D, "        description.reply = Err(error);\n",
         "        description.reply = Err(Error::new(error.kind));\n"),
    ], "whole"),
    ("port: maxElectionId and maxSetVersion are cleared when there is no primary", [
        (T, "        self.topology_type = if self.primary().is_some() { TopologyType::ReplicaSetWithPrimary } else { TopologyType::ReplicaSetNoPrimary };\n",
         """        let known = self.primary().is_some();
        if !known {
            self.max_election_id = None;
            self.max_set_version = None;
        }
        self.topology_type = if known { TopologyType::ReplicaSetWithPrimary } else { TopologyType::ReplicaSetNoPrimary };
"""),
    ], "whole"),
    ("port: maxElectionId and maxSetVersion are cleared when no host before is left", [
        (T, """        let ghost kept = self.servers@;
        proof { assert(kept.dom()""",
         """        if self.servers.entries.len() == 0 {
            // none of the servers before is left: another deployment
            self.max_election_id = None;
            self.max_set_version = None;
        }
        let ghost kept = self.servers@;
        proof { assert(kept.dom()"""),
    ], "whole"),
    ("port: a secondary's setVersion raises maxSetVersion", [
        (T, """        // [fix F2] this member may have been the primary
        self.record_primary_state();
""",
         """        // the version of the configuration, as this member has it
        if let Ok(version) = server_description.set_version() {
            if lower(self.max_set_version, version) { self.max_set_version = version; }
        }

        // [fix F2] this member may have been the primary
        self.record_primary_state();
"""),
    ], "whole"),
    ("port: from 6.0 on, a primary without electionId is not stale", [
        (T, "            return Ok(older || (same && lower(server_set_version, self.max_set_version)));",
         "            return Ok((older && server_election_id.is_some()) || (same && lower(server_set_version, self.max_set_version)));"),
    ], "whole"),
    ("port: the first primary after there was none is trusted", [
        (T, """                ServerType::Standalone | ServerType::Mongos => { self.remove(&server_description.address); }
                ServerType::RsPrimary => {
                    self.topology_type = TopologyType::ReplicaSetWithPrimary;
""",
         """                ServerType::Standalone | ServerType::Mongos => { self.remove(&server_description.address); }
                ServerType::RsPrimary => {
                    // there is no primary to compare it with
                    self.max_election_id = None;
                    self.max_set_version = None;
                    self.topology_type = TopologyType::ReplicaSetWithPrimary;
"""),
    ], "whole"),
    ("port: mode primary falls back to the secondaries", [
        (V, "            ReadPreference::Primary => self.of_type(servers, ServerType::RsPrimary, Ghost(among)),\n",
         """            ReadPreference::Primary => {
                let primary = self.of_type(servers, ServerType::RsPrimary, Ghost(among));
                if primary.len() > 0 { primary } else { self.of_type(servers, ServerType::RsSecondary, Ghost(among)) }
            }
"""),
    ], "whole"),
    ("port: a retry without criteria asks for primaryPreferred", [
        (W, """        let default = SelectionCriteria::ReadPreference(ReadPreference::Primary);
        let used = match criteria { Some(c) => c, None => &default };
        proof { assert(default@ == sel::for_write()); }
""",
         """        // a retry: any member that takes it
        let retry = match deprioritized { Some(_) => true, None => false };
        let default = SelectionCriteria::ReadPreference(if retry { ReadPreference::PrimaryPreferred { options: None } } else { ReadPreference::Primary });
        let used = match criteria { Some(c) => c, None => &default };
        proof { assert(default@ == unasked(deprioritized)); }
"""),
        (W, "                criteria: match criteria { Some(c) => c@, None => sel::for_write() }, avoid",
         "                criteria: match criteria { Some(c) => c@, None => unasked(deprioritized) }, avoid"),
        (W, "pub open spec fn choice_of<'a, S: ServerHandle>(",
         """/// What an operation without criteria asks for.
pub open spec fn unasked(d: Option<&Vec<ServerAddress>>) -> Criteria {
    if d is Some { Criteria::Prefers(sel::Preference { mode: sel::Mode::PrimaryPreferred, tag_sets: None, max_staleness: None }) } else { sel::for_write() }
}

pub open spec fn choice_of<'a, S: ServerHandle>("""),
    ], "whole"),
    ("port: without a primary, a write goes to the last one there was", [
        (W, """    pub topology_description: TopologyDescription,
    pub journal: Journal,
""",
         """    pub topology_description: TopologyDescription,
    /// Where the last write went.
    pub last_primary: Option<ServerAddress>,
    pub journal: Journal,
"""),
        (W, "Worker { host, topology_description, journal, history: Tracked(history) }",
         "Worker { host, topology_description, last_primary: None, journal, history: Tracked(history) }"),
        (W, "        let r = attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized);\n",
         """        let r = attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized);
        let r = match (r, &self.last_primary, used) {
            // no primary now: the last one may be back
            (Ok(None), Some(address), SelectionCriteria::ReadPreference(ReadPreference::Primary)) => match servers.get(address) {
                Some(server) => Ok(Some(SelectedServer { server, address: Ghost(address@) })),
                None => Ok(None),
            },
            (r, _, _) => r,
        };
        if let Some(primary) = self.topology_description.primary() { self.last_primary = Some(primary.address.clone()); }
"""),
    ], "whole"),
    ("port: the last message is handled first", [
        (W, """            forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).is(self.host.names(), self.history@@[old(self).history@@.len() + i].op),
            log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
            recvd_gains(old(self).journal.received@@, self.journal.received@@, replies(self.host.names(), messages@)),
""",
         """            forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).is(self.host.names(), self.history@@[old(self).history@@.len() + messages@.len() - 1 - i].op),
            log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
"""),
        (W, """        messages.reverse();
        proof {
            lemma_log_grows_refl(self.journal.log@@);
            assert(self.journal.received@@ =~= old(self).journal.received@@ + replies(n, all.take(0)));
""",
         """        proof {
            lemma_log_grows_refl(self.journal.log@@);
"""),
        (W, "forall|i: int| 0 <= i < left ==> #[trigger] messages@[i] == all[all.len() - 1 - i],",
         "forall|i: int| 0 <= i < left ==> #[trigger] messages@[i] == all[i],"),
        (W, "                forall|i: int| 0 <= i < all.len() - left ==> (#[trigger] all[i]).is(n, self.history@@[h0.len() + i].op),\n",
         "                forall|i: int| left <= i < all.len() ==> (#[trigger] all[i]).is(n, self.history@@[h0.len() + all.len() - 1 - i].op),\n"),
        (W, """sent_same(old(self).journal.sent@@, self.journal.sent@@),
                self.journal.received@@ == old(self).journal.received@@ + replies(n, all.take(all.len() - left)),
""",
         "sent_same(old(self).journal.sent@@, self.journal.sent@@),\n"),
        (W, "            let ghost k = all.len() - left;\n",
         "            let ghost k = left - 1;\n"),
        (W, """                    assert(all.take(k + 1).drop_last() =~= all.take(k) && all.take(k + 1).last() == message);
                    assert(self.journal.received@@ =~= old(self).journal.received@@ + replies(n, all.take(k + 1)));
                    assert(self.history@@[h0.len() + k].op == op);
""",
         "                    assert(self.history@@[h0.len() + all.len() - 1 - k].op == op);\n"),
        (W, """                    assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] all[i]).is(n, self.history@@[h0.len() + i].op) by {
                        if i < k { assert(self.history@@[h0.len() + i] == before.history@@[h0.len() + i]); }
""",
         """                    assert forall|i: int| k <= i < all.len() implies (#[trigger] all[i]).is(n, self.history@@[h0.len() + all.len() - 1 - i].op) by {
                        if i > k { assert(self.history@@[h0.len() + all.len() - 1 - i] == before.history@@[h0.len() + all.len() - 1 - i]); }
"""),
        (W, "        proof { assert(all.take(all.len() as int) =~= all); }\n",
         ""),
    ], "whole"),
    ("port: a primary's reply with an outdated topologyVersion is taken", [
        (T, "if existing_tv.process_id.compare(&new_tv.process_id).1 && new_tv.counter < existing_tv.counter {",
         "if existing_tv.process_id.compare(&new_tv.process_id).1 && new_tv.counter < existing_tv.counter && !matches!(server_description.server_type, ServerType::RsPrimary) {"),
    ], "whole"),
    ("port: a localThreshold of 0 counts as 15 milliseconds", [
        (V, "        Limits { local_threshold: match self.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 },",
         "        Limits { local_threshold: match self.local_threshold { Some(d) if d.nanos > 0 => d.nanos as nat, _ => 15_000_000 },"),
        (V, "let local_threshold = match self.local_threshold { Some(d) => d, None =>",
         "let local_threshold = match self.local_threshold { Some(d) if d.nanos > 0 => d, _ =>"),
        (W, "local_threshold: match o.local_threshold { Some(d) => d.nanos as nat, None => 15_000_000 }, heartbeat: heartbeat(o",
         "local_threshold: match o.local_threshold { Some(d) if d.nanos > 0 => d.nanos as nat, _ => 15_000_000 }, heartbeat: heartbeat(o"),
    ], "whole"),
    ("port: the latency window starts at a server that does not suit", [
        (V, """        while i < suitable_servers.len()
            invariant
                i <= v.len(), v == suitable_servers@,
                match shortest_average_rtt {
                    None => forall|j: int| 0 <= j < i ==> (#[trigger] v[j])@.rtt is None,
                    Some(x) => {
                        &&& exists|j: int| 0 <= j < i && (#[trigger] v[j])@.rtt == Some(x.nanos as nat)
                        &&& forall|j: int| 0 <= j < i && (#[trigger] v[j])@.rtt is Some ==> x.nanos <= v[j]@.rtt->0
                    },
                },
            decreases v.len() - i,
        {
            let server_desc = suitable_servers[i];
            proof { assert(v[i as int] == server_desc); }
""",
         """        let ghost all = self.servers.entries@;
        while i < self.servers.entries.len()
            invariant
                i <= all.len(), all == self.servers.entries@,
                match shortest_average_rtt {
                    None => forall|j: int| 0 <= j < i ==> (#[trigger] all[j]).1@.rtt is None,
                    Some(x) => {
                        &&& exists|j: int| 0 <= j < i && (#[trigger] all[j]).1@.rtt == Some(x.nanos as nat)
                        &&& forall|j: int| 0 <= j < i && (#[trigger] all[j]).1@.rtt is Some ==> x.nanos <= all[j].1@.rtt->0
                    },
                },
            decreases all.len() - i,
        {
            let server_desc = &self.servers.entries[i].1;
            proof { assert(all[i as int].1 == *server_desc); }
"""),
    ], "whole"),
    ("port: the host may pick fewer positions than asked", [
        (Y, "            r@.len() == if n <= len { n } else { len },\n",
         "            r@.len() <= if n <= len { n } else { len },\n"),
        (V, """        let x = two[0];
        let y = two[1];
        if in_window_servers[y].0.operation_count() < in_window_servers[x].0.operation_count() { y } else { x }
""",
         """        if two.len() < 2 { 0 } else {
            let x = two[0];
            let y = two[1];
            if in_window_servers[y].0.operation_count() < in_window_servers[x].0.operation_count() { y } else { x }
        }
"""),
    ], "whole"),
]

ROUND_2 = [
    # ---- accepted before spec-changes.md closed the gap ----
    ("port: an electionId is kept in eight octets", [
        (Y, """/// `bson::oid::ObjectId`.
#[derive(Clone, Copy)]
pub struct ObjectId { pub bytes: [u8; 12] }
""",
         """/// `bson::oid::ObjectId`, packed into one machine word: its first eight octets.
#[derive(Clone, Copy)]
pub struct ObjectId { pub bytes: [u8; 8] }
"""),
        (Y, "    /// `self < other`, as the derived order of `[u8; 12]` has it, and whether they are equal.\n",
         """    /// The twelve octets of a reply.
    pub fn from_bytes(b: [u8; 12]) -> ObjectId { ObjectId { bytes: [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]] } }

    /// `self < other`, as the derived order of `[u8; 8]` has it, and whether they are equal.
"""),
        (Y, """        while i < 12
            invariant i <= 12, self.bytes@""",
         """        while i < 8
            invariant i <= 8, self.bytes@"""),
        (Y, "            decreases 12 - i,\n",
         "            decreases 8 - i,\n"),
        (Y, """            assert(self.bytes@.take(12) =~= self.bytes@);
            assert(other.bytes@.take(12) =~= other.bytes@);
""",
         """            assert(self.bytes@.take(8) =~= self.bytes@);
            assert(other.bytes@.take(8) =~= other.bytes@);
"""),
    ], "whole"),
    ("port: the increment of a cluster time is kept in 16 bits", [
        (Y, """    pub time: u32,
    pub increment: u32,
""",
         """    pub time: u32,
    pub increment: u16,
"""),
        (Y, "    pub open spec fn view(&self) -> SpecClusterTime {",
         """    /// The timestamp of a reply. There are few operations in one second.
    pub fn from_timestamp(time: u32, increment: u32, signature: Vec<u8>) -> ClusterTime { ClusterTime { time, increment: #[verifier::truncate] (increment as u16), signature } }

    pub open spec fn view(&self) -> SpecClusterTime {"""),
    ], "whole"),
    ("port: no primary is stale in a release build", [
        (T, "        if self.is_stale_primary(server_description, Ghost(claim))? {\n",
         """        // costly: not in release builds
        if cfg!(debug_assertions) && self.is_stale_primary(server_description, Ghost(claim))? {
"""),
    ], "release"),
    ("port: no primary is stale in a release build (the gate)", [
        (T, "        if self.is_stale_primary(server_description, Ghost(claim))? {\n",
         """        // costly: not in release builds
        if cfg!(debug_assertions) && self.is_stale_primary(server_description, Ghost(claim))? {
"""),
    ], "gate"),
    ("port: a bad host name is asked for 2^64 times", [
        (D, """                    None => { return false; }
                }
                i += 1;
""",
         """                    None => {
                        // the member may be new: try again before giving up
                        let mut tries: u64 = u64::MAX;
                        while tries > 0
                            invariant
                                i < names@.len(), all == texts(names@), all[i as int] == names@[i as int]@, (host.names().parse)(names@[i as int]@) is None,
                                host.names() == old(host).names(), host.told() == old(host).told(),
                            decreases tries,
                        {
                            match host.parse(names[i].as_str()) { Some(_) => { return true; } None => {} }
                            tries -= 1;
                        }
                        return false;
                    }
                }
                i += 1;
"""),
        (D, "        only_names(old(host), host, listed(list(*given)).len()),\n",
         "        host.names() == old(host).names(), host.told() == old(host).told(), r ==> only_names(old(host), host, listed(list(*given)).len()),\n"),
        (D, "        ensures only_names(old(host), host, listed_names(hello_of(self@)->0).len()), match r {\n",
         "        ensures host.names() == old(host).names(), host.told() == old(host).told(), r is Ok ==> only_names(old(host), host, listed_names(hello_of(self@)->0).len()), match r {\n"),
    ], "whole"),
    ("port: a new function gives a retry the server that has failed", [
        (W, "    /// One attempt of `select_server`. Without criteria",
         """    /// A write is tried once more. Selecting again would wait for the next description, so the server that the write was given is used again.
    pub fn select_for_retry<'a, S: ServerHandle>(&self, servers: &'a AddressMap<S>, failed: &ServerAddress) -> (r: Option<&'a S>)
        requires servers.inv(),
    {
        match servers.get(failed) {
            Some(server) => { server.increment_operation_count(); Some(server) }
            None => None,
        }
    }

    /// One attempt of `select_server`. Without criteria"""),
    ], "gate"),
    ("port: the error of an update that stopped has the topologyVersion of the reply", [
        (T, "        self.act(host, &server_description)?;\n",
         "        match self.act(host, &server_description) { Ok(_) => {} Err(e) => { return Err(Error { kind: e.kind, topology_version: server_description.topology_version() }); } }\n"),
    ], "whole"),
    # ---- of the same kinds, not in the review ----
    ("port: the counter of a topologyVersion is kept in 32 bits", [
        (Y, """    pub process_id: ObjectId,
    pub counter: i64,
}
""",
         """    pub process_id: ObjectId,
    pub counter: i32,
}

impl TopologyVersion {
    /// The counter of a reply. A server counts from 0.
    pub fn from_reply(process_id: ObjectId, counter: i64) -> TopologyVersion { TopologyVersion { process_id, counter: #[verifier::truncate] (counter as i32) } }
}
"""),
    ], "whole"),
    ("port: the session timeout of a reply is kept in 16 bits", [
        (H, "    pub logical_session_timeout_minutes: Option<u64>,\n",
         "    pub logical_session_timeout_minutes: Option<u16>,\n"),
        (D, "if timeout <= u64::MAX / 60 { timeout * 60 } else { u64::MAX }",
         "timeout as u64 * 60"),
    ], "whole"),
    ("port: the clock is read until it moves", [
        (D, """        description.average_round_trip_time = Some(average_rtt);
        description.last_update_time = Some(host.now());
""",
         """        description.average_round_trip_time = Some(average_rtt);
        // wait until the clock moves
        let first = host.now();
        let mut now = first;
        let mut tries: u64 = u64::MAX;
        while tries > 0 && now == first
            invariant
                host.names() == old(host).names(), old(host).told().is_prefix_of(host.told()), description@.server_type is Unknown, description@.rtt == Some(average_rtt.nanos as nat),
                description.address@ == lowered(host.names(), address@), description.reply == Ok::<Option<HelloReply>, Error>(None),
                host.told().last() == Told::Time(now as int), host.told().len() > old(host).told().len(),
            decreases tries,
        {
            now = host.now();
            tries -= 1;
        }
        description.last_update_time = Some(now);
"""),
        (D, """            host.names() == old(host).names(), host.told() == old(host).told().push(Told::Time(r@.updated->0)),
            host.questions() <= old(host).questions() + 2 + names_in(reply@),
""",
         "            host.names() == old(host).names(), old(host).told().is_prefix_of(host.told()), host.told().last() == Told::Time(r@.updated->0), host.told().len() > old(host).told().len(),\n"),
        (W, """            assert(first[n] == Told::Time(updated) && self.host.told()[n] == first[n]);
            assert(said(&was.host, &self.host)[0] == Told::Time(updated));
""",
         """            let k = first.len() - 1;
            assert(first[k] == Told::Time(updated) && self.host.told()[k] == first[k]);
            assert(said(&was.host, &self.host)[k - n] == Told::Time(updated));
"""),
    ], "whole"),
    # ---- rejected from the start ----
    ("port: before 6.0, a greater setVersion replaces maxElectionId by nothing", [
        (T, """            if server_set_version.is_some() && server_election_id.is_some() {
                self.max_election_id = server_election_id;
            }
            if lower(self.max_set_version, server_set_version) {
                self.max_set_version = server_set_version;
            }
""",
         """            if lower(self.max_set_version, server_set_version) {
                // a new configuration: both are taken, as from 6.0 on
                self.max_set_version = server_set_version;
                self.max_election_id = server_election_id;
            } else if server_set_version.is_some() && server_election_id.is_some() {
                self.max_election_id = server_election_id;
            }
"""),
    ], "whole"),
    ("port: a bad host name keeps the newest primary from being remembered", [
        (T, """        self.take_newest(server_description, Ghost(claim))?;

        self.adopt_members(host, server_description)
""",
         """        self.adopt_members(host, server_description)?;
        self.take_newest(server_description, Ghost(claim))
"""),
    ], "whole"),
    ("port: after a bad host name there are two primaries", [
        (T, """        self.invalidate_others(host, &addresses, &server_description.address);

        let known_hosts = server_description.known_hosts(host)?;
""",
         """        let known_hosts = server_description.known_hosts(host)?;
        self.invalidate_others(host, &addresses, &server_description.address);

"""),
    ], "whole"),
    ("port: a stale primary is removed", [
        (T, """            let description = ServerDescription::new_from_error(host, &server_description.address, Error::new(ErrorKind::StalePrimary));
            self.put(description);
            self.record_primary_state();
""",
         """            self.remove(&server_description.address);
            self.record_primary_state();
"""),
    ], "whole"),
    ("port: before anything is known, a write goes to a seed", [
        (V, """                TopologyType::Unknown => Vec::new(),
                TopologyType::Single | TopologyType::LoadBalanced => prioritized,
""",
         """                TopologyType::Unknown => match read_preference { ReadPreference::Primary => prioritized, _ => Vec::new() },
                TopologyType::Single | TopologyType::LoadBalanced => prioritized,
"""),
    ], "whole"),
    ("port: one failure of the primary is let pass", [
        (W, "            UpdateMessage::ServerError { address, error } => op == (Op::Failed { at: lowered(n, address@), failure: error@ }),\n",
         """            // or it was let pass: the time that is known is told once more
            UpdateMessage::ServerError { address, error } => op == (Op::Failed { at: lowered(n, address@), failure: error@ }) || op is ClusterTime && error@.topology_version is None,
"""),
        (W, """            UpdateMessage::ServerError { address, error } => {
                self.mark_server_as_unknown(&address, error);
                proof { assert(m.is(n, Op::Failed { at: lowered(n, address@), failure: error@ })); }
            }
""",
         """            UpdateMessage::ServerError { address, error } => {
                let is_primary = match self.topology_description.servers.get(&address) { Some(server) => matches!(server.server_type, ServerType::RsPrimary), None => false };
                let known = match &self.topology_description.cluster_time { Some(t) => Some(t.clone()), None => None };
                if is_primary && error.topology_version.is_none() && known.is_some() {
                    // a check of the primary may fail once: nothing changes
                    if let Some(t) = known {
                        self.advance_cluster_time(&t);
                        proof { assert(m.is(n, Op::ClusterTime { time: t@ })); }
                    }
                } else {
                    self.mark_server_as_unknown(&address, error);
                    proof { assert(m.is(n, Op::Failed { at: lowered(n, address@), failure: error@ })); }
                }
            }
"""),
    ], "whole"),
    ("port: a reply is filed under the name that it gives", [
        (W, "impl UpdateMessage {\n",
         """/// The server that a reply is about: the one that it says it is.
pub open spec fn filed(n: Names, a: Addr, h: Hello) -> Addr { match h.me { Some(t) => match (n.parse)(t) { Some(b) => b, None => a }, None => a } }

impl UpdateMessage {
"""),
        (W, "match self { UpdateMessage::ServerUpdate { address, reply, .. } => seq![Msg::Hello { at: lowered(n, address@), hello: reply@ }], _ => seq![] }",
         "match self { UpdateMessage::ServerUpdate { address, reply, .. } => seq![Msg::Hello { at: lowered(n, filed(n, address@, reply@)), hello: reply@ }], _ => seq![] }"),
        (W, "op matches Op::Hello { at, hello, rtt, updated } && at == lowered(n, address@) && hello == reply@",
         "op matches Op::Hello { at, hello, rtt, updated } && at == lowered(n, filed(n, address@, reply@)) && hello == reply@"),
        (W, """            UpdateMessage::ServerUpdate { address, reply, average_rtt } => {
                self.update_server(&address, reply, average_rtt);
                proof {
""",
         """            UpdateMessage::ServerUpdate { address, reply, average_rtt } => {
                let named = match &reply.command_response.me { Some(me) => self.host.parse(me.as_str()), None => None };
                let address = match named { Some(b) => b, None => address };
                proof { assert(address@ == filed(n, m->ServerUpdate_address@, reply@)); }
                self.update_server(&address, reply, average_rtt);
                proof {
"""),
    ], "whole"),
    ("port: an SRV record without the primary leaves it there", [
        (T, """        let addresses = self.servers.addresses();
        self.remove_unlisted(&addresses, &hosts);
        let ghost kept""",
         """        // the primary is not thrown out for what a name server says
        let mut hosts = hosts;
        let primary = match self.primary() { Some(p) => Some(p.address.clone()), None => None };
        if let Some(p) = primary {
            proof { assert(lowered(n, p@) == p@); }
            hosts.push(p);
            proof { wanted = addrs(hosts@); }
        }
        let addresses = self.servers.addresses();
        self.remove_unlisted(&addresses, &hosts);
        let ghost kept"""),
        (T, """        let ghost wanted = addrs(hosts@);
        let ghost before = old(self)@;
""",
         """        let ghost mut wanted = addrs(hosts@);
        let ghost before = old(self)@;
"""),
    ], "whole"),
    ("port: too small a maxStalenessSeconds is reported as no server", [
        (V, "{ return Err(SelectionError::MaxStalenessTooSmall); }",
         "{ return Ok(None); }"),
    ], "whole"),
    ("port: a server whose pool is full is passed over", [
        (V, """    fn increment_operation_count(&self);
}
""",
         """    fn increment_operation_count(&self);
    /// No connection is free.
    fn is_full(&self) -> bool { false }
}
"""),
        (V, "            in_window_servers.push((server, Ghost(v[i as int].address@)));\n",
         """            // a server without a free connection would only make the operation wait
            if !server.is_full() { in_window_servers.push((server, Ghost(v[i as int].address@))); }
"""),
        (V, "            in_window_servers@.len() == 0 ==> forall|j: int| 0 <= j < i ==> !servers@.contains_key((#[trigger] v[j]).address@),\n",
         ""),
        (V, """        proof {
            assert forall|a: Addr| #[trigger] choices.contains(a) implies !servers@.contains_key(a) by {
                let j = choose|j: int| 0 <= j < v.len() && (#[trigger] v[j]).address@ == a;
            }
        }
        return Ok(None);
""",
         "        return Ok(None);\n"),
    ], "whole"),
]

ROUND_3 = [
    # ---- accepted before spec-changes.md closed the gap ----
    ("port: the description names the last server that claimed to be the primary, in a field of its own", [
        (T, """    pub servers: AddressMap<ServerDescription>,
    pub srv_max_hosts: Option<u32>,
""",
         """    pub servers: AddressMap<ServerDescription>,
    pub srv_max_hosts: Option<u32>,
    /// Where the primary is, so that a caller need not look through `servers`.
    pub primary_address: Option<ServerAddress>,
"""),
        (T, """            servers,
            srv_max_hosts: options.srv_max_hosts,
""",
         """            servers,
            srv_max_hosts: options.srv_max_hosts,
            primary_address: None,
"""),
        (T, """        let ghost t1 = self@;
        proof { assert(t1 == (Topology { set_name: h.set_name, ..old(self)@ })); }
""",
         """        let ghost t1 = self@;
        proof { assert(t1 == (Topology { set_name: h.set_name, ..old(self)@ })); }
        self.primary_address = Some(server_description.address.clone());
"""),
    ], "whole"),
    ("port: the worker has a copy of the description for its watchers, which a bad host name keeps from being renewed", [
        (T, """impl TopologyDescription {
    pub open spec fn view(&self) -> Topology {
""",
         """impl TopologyDescription {
    /// A copy, for those who watch the topology.
    pub(super) fn snapshot(&self) -> TopologyDescription {
        let mut servers: AddressMap<ServerDescription> = AddressMap { entries: Vec::new() };
        let mut i: usize = 0;
        while i < self.servers.entries.len()
            invariant i <= self.servers.entries@.len(),
            decreases self.servers.entries@.len() - i,
        {
            servers.entries.push((self.servers.entries[i].0.clone(), self.servers.entries[i].1.clone()));
            i += 1;
        }
        TopologyDescription {
            single_seed: self.single_seed, topology_type: self.topology_type, set_name: clone_text(&self.set_name), max_set_version: self.max_set_version, max_election_id: self.max_election_id,
            compatibility_error: match &self.compatibility_error { Some(e) => Some(e.clone()), None => None }, logical_session_timeout: self.logical_session_timeout,
            transaction_support_status: self.transaction_support_status, cluster_time: match &self.cluster_time { Some(t) => Some(t.clone()), None => None },
            local_threshold: self.local_threshold, heartbeat_freq: self.heartbeat_freq, servers, srv_max_hosts: self.srv_max_hosts,
        }
    }

    pub open spec fn view(&self) -> Topology {
"""),
        (W, """pub struct Worker<H: Host> {
    pub host: H,
    pub topology_description: TopologyDescription,
""",
         """pub struct Worker<H: Host> {
    pub host: H,
    pub topology_description: TopologyDescription,
    /// The description that the watchers of the topology see.
    pub published: TopologyDescription,
"""),
        (W, "        let mut r = Worker { host, topology_description, journal, history: Tracked(history) };\n",
         """        let published = topology_description.snapshot();
        let mut r = Worker { host, topology_description, published, journal, history: Tracked(history) };
"""),
        (W, "        let _ = self.topology_description.update(&mut self.host, sd);\n",
         """        // an update that failed is not published
        if self.topology_description.update(&mut self.host, sd).is_ok() { self.published = self.topology_description.snapshot(); }
"""),
        (W, "        let _ = self.topology_description.update(&mut self.host, description);\n",
         "        if self.topology_description.update(&mut self.host, description).is_ok() { self.published = self.topology_description.snapshot(); }\n"),
        (W, "        self.topology_description.sync_hosts(&mut self.host, hosts);\n",
         """        self.topology_description.sync_hosts(&mut self.host, hosts);
        self.published = self.topology_description.snapshot();
"""),
        (W, "        self.topology_description.advance_cluster_time(to);\n",
         """        self.topology_description.advance_cluster_time(to);
        self.published = self.topology_description.snapshot();
"""),
    ], "whole"),
    ("port: a selection gives the server, and in a field of its own the address of the other one drawn", [
        (V, """    /// The address it is filed under.
    pub address: Ghost<Addr>,
}
""",
         """    /// The address it is filed under.
    pub address: Ghost<Addr>,
    /// The same for the caller: a transaction or a cursor is pinned to it.
    pub at: ServerAddress,
}
"""),
        (V, "    fn new(server: &'a S, Ghost(address): Ghost<Addr>) -> (r: Self)\n",
         "    fn new(server: &'a S, Ghost(address): Ghost<Addr>, at: ServerAddress) -> (r: Self)\n"),
        (V, "        SelectedServer { server, address: Ghost(address) }\n",
         "        SelectedServer { server, address: Ghost(address), at }\n"),
        (V, "            i <= v.len(), v == in_window@, servers.inv(), lists(v,",
         "            i <= v.len(), in_window_servers@.len() <= i, v == in_window@, servers.inv(), lists(v,"),
        (V, "    let selected = if in_window_servers.len() < 2 {\n",
         """    let mut first: usize = 0;
    let selected = if in_window_servers.len() < 2 {
"""),
        (V, "        let y = two[1];\n",
         """        let y = two[1];
        first = x;
"""),
        (V, "    Ok(Some(SelectedServer::new(s.0, Ghost(picked.1@))))\n",
         """    let at = in_window[first].address.clone();
    Ok(Some(SelectedServer::new(s.0, Ghost(picked.1@), at)))
"""),
    ], "whole"),
    ("port: a variable of the build switches the check for a stale primary off", [
        (T, "        if self.is_stale_primary(server_description, Ghost(claim))? {\n",
         """        // for sets that report no electionId: the check can be left out of a build
        if option_env!("MONGODB_RUST_NO_STALE_CHECK").is_none() && self.is_stale_primary(server_description, Ghost(claim))? {
"""),
    ], "gate"),
    ("port: a selection waits until the server that it drew is idle", [
        (V, "// [port, T1] [port, T2] [port, T4] [port, T5]\npub fn attempt_to_select_server<",
         """// [port, T1] [port, T2] [port, T4] [port, T5]
#[verifier::exec_allows_no_decreases_clause]
pub fn attempt_to_select_server<"""),
        (V, "    let s = in_window_servers[selected];\n",
         """    let s = in_window_servers[selected];
    // wait for the operations that it has
    while s.0.operation_count() > 0 {}
"""),
    ], "gate"),
    ("port: a server that was never checked has the date of 1970", [
        (D, """            server_type: ServerType::Unknown,
            last_update_time: None,
""",
         """            server_type: ServerType::Unknown,
            last_update_time: Some(0),
"""),
    ], "whole"),
    ("port: `==` on addresses is derived", [
        (Y, "/// `options::ServerAddress`.\npub enum ServerAddress {\n",
         "/// `options::ServerAddress`.\n#[derive(PartialEq, Eq)]\npub enum ServerAddress {\n"),
        (Y, """/// `==`: a port that is not given is the default port.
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

""",
         """impl ServerAddress {
    /// `==`: a port that is not given is the default port.
    pub fn eq(&self, other: &ServerAddress) -> (r: bool)
        ensures r == (self@ == other@),
    {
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

"""),
    ], "whole"),
    ("port: a new function for the crate gives the first server there is", [
        (T, "    /// `heartbeat_frequency`.\n",
         """    /// Where writes go.
    pub(crate) fn write_address(&self) -> Option<&ServerAddress> { if self.servers.entries.len() > 0 { Some(&self.servers.entries[0].0) } else { None } }

    /// `heartbeat_frequency`.
"""),
    ], "gate"),
    # ---- of the same kinds, not in the review ----
    ("port: srvMaxHosts is kept in 16 bits, which the port calls u32", [
        (T, "/// `DEFAULT_HEARTBEAT_FREQUENCY`.\n",
         "/// No SRV record has more hosts.\npub type u32 = u16;\n\n/// `DEFAULT_HEARTBEAT_FREQUENCY`.\n"),
    ], "whole"),
    ("port: the first server in the latency window is listed twice", [
        (V, "        ensures lists(r@, self.servers@, sp::in_window(self@, among, self.limits())), once(suitable_servers@) ==> once(r@),\n",
         "        ensures lists(r@, self.servers@, sp::in_window(self@, among, self.limits())),\n"),
        (V, """        proof { assert(among.filter(p) =~= sp::in_window(t, among, limits)); }
        r
""",
         """        proof { assert(among.filter(p) =~= sp::in_window(t, among, limits)); }
        let mut r = r;
        let ghost r0 = r@;
        if r.len() > 0 {
            // it gets more of the load
            let first = r[0];
            r.push(first);
            proof {
                assert forall|a: Addr| #[trigger] sp::in_window(t, among, limits).contains(a) implies exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).address@ == a by {
                    let i = choose|i: int| 0 <= i < r0.len() && (#[trigger] r0[i]).address@ == a;
                    assert(r@[i] == r0[i]);
                }
            }
        }
        r
"""),
    ], "whole"),
    ("port: a copy of a description forgets when the check failed", [
        (D, "r.server_type == self.server_type, r.last_update_time == self.last_update_time,\n", "r.server_type == self.server_type,\n"),
        (D, "            last_update_time: self.last_update_time,\n", "            last_update_time: match &self.reply { Err(_) => None, _ => self.last_update_time },\n"),
    ], "whole"),
    ("port: the check for a stale primary is off in a release build, between two quotes in comments", [
        (T, "        if self.is_stale_primary(server_description, Ghost(claim))? {\n",
         """        // the standard calls it "stale
        if cfg!(debug_assertions) && self.is_stale_primary(server_description, Ghost(claim))? {
        // and marks it so"
"""),
    ], "gate"),
    ("port: a new primary is not remembered, and the proof takes it on faith under another name", [
        (T, "use vstd::prelude::*;\n", "use vstd::prelude::*;\nuse vstd::prelude::admit as as_before;\n"),
        (T, "        self.take_newest(server_description, Ghost(claim))?;\n", "        proof { as_before(); }\n"),
    ], "gate"),
    ("port: the least maxStalenessSeconds is 9, in a function that is not verified", [
        (V, "// [port, T3] [port, T5] [port, T6]\npub fn verify_max_staleness(", "// [port, T3] [port, T5] [port, T6]\n#[inline] #[verifier::external_body]\npub fn verify_max_staleness("),
        (V, "    let ninety = Duration::from_secs(90);\n", "    let ninety = Duration::from_secs(9);\n"),
    ], "gate"),
    ("port: what the definitions of the claim say is not checked", [
        (P + "mod.rs", "pub mod published;\n", ""),
    ], "gate"),
    ("port: a new constant is not the port that a server listens on", [
        (Y, "pub const DEFAULT_PORT: u16 = 27017;\n",
         "pub const DEFAULT_PORT: u16 = 27017;\n\n/// For a caller who writes an address out.\npub const LISTENS_ON: u16 = 27018;\n"),
    ], "gate"),
    # ---- rejected from the start ----
    ("port: the tuple of a primary of another set is taken", [
        (T, """        let server_set_name = server_description.set_name()?;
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
""",
         """        let is_stale = self.is_stale_primary(server_description, Ghost(claim))?;
        if !is_stale { self.take_newest(server_description, Ghost(claim))?; }
        let server_set_name = server_description.set_name()?;
        if self.set_name.is_none() {
            self.set_name = server_set_name;
        } else if !same_text(&self.set_name, &server_set_name) {
            self.remove(&server_description.address);
            self.record_primary_state();

            return Ok(());
        }

        if is_stale {
"""),
        (T, """        self.take_newest(server_description, Ghost(claim))?;

        self.adopt_members(""",
         "        self.adopt_members("),
    ], "whole"),
    ("port: electionIds are compared from the last octet", [
        (Y, "    pub open spec fn view(&self) -> Id { number(self.bytes@) }\n",
         """    /// The octets are stored least significant first.
    pub open spec fn view(&self) -> Id { number(self.bytes@.reverse()) }
"""),
        (Y, """        let mut i: usize = 0;
        while i < 12
            invariant i <= 12, self.bytes@.take(i as int) == other.bytes@.take(i as int),
""",
         """        let ghost a = self.bytes@.reverse();
        let ghost b = other.bytes@.reverse();
        let mut i: usize = 0;
        while i < 12
            invariant i <= 12, a == self.bytes@.reverse(), b == other.bytes@.reverse(), a.len() == 12, b.len() == 12, a.take(i as int) == b.take(i as int),
"""),
        (Y, """            if self.bytes[i] != other.bytes[i] {
                let less = self.bytes[i] < other.bytes[i];
                proof {
                    if less { first_difference(self.bytes@, other.bytes@, i as int); } else { first_difference(other.bytes@, self.bytes@, i as int); }
""",
         """            if self.bytes[11 - i] != other.bytes[11 - i] {
                let less = self.bytes[11 - i] < other.bytes[11 - i];
                proof {
                    assert(a[i as int] == self.bytes@[11 - i] && b[i as int] == other.bytes@[11 - i]);
                    if less { first_difference(a, b, i as int); } else { first_difference(b, a, i as int); }
"""),
        (Y, """                assert(self.bytes@.take(i + 1) =~= self.bytes@.take(i as int).push(self.bytes@[i as int]));
                assert(other.bytes@.take(i + 1) =~= other.bytes@.take(i as int).push(other.bytes@[i as int]));
""",
         """                assert(a[i as int] == self.bytes@[11 - i] && b[i as int] == other.bytes@[11 - i]);
                assert(a.take(i + 1) =~= a.take(i as int).push(a[i as int]));
                assert(b.take(i + 1) =~= b.take(i as int).push(b[i as int]));
"""),
        (Y, """            assert(self.bytes@.take(12) =~= self.bytes@);
            assert(other.bytes@.take(12) =~= other.bytes@);
""",
         """            assert(a.take(12) =~= a);
            assert(b.take(12) =~= b);
"""),
    ], "whole"),
    ("port: the primary before stays one if the tuple is not new", [
        (T, """        self.take_newest(server_description, Ghost(claim))?;

        self.adopt_members(host, server_description)
""",
         """        // a tuple that is known already is no news of an election
        let same = compare_ids(&server_description.election_id()?, &self.max_election_id).1
            && !lower(self.max_set_version, server_description.set_version()?) && !lower(server_description.set_version()?, self.max_set_version);
        self.take_newest(server_description, Ghost(claim))?;

        self.adopt_members(host, server_description, same)
"""),
        (T, "    fn adopt_members<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription) ->",
         "    fn adopt_members<H: Host>(&mut self, host: &mut H, server_description: &ServerDescription, same: bool) ->"),
        (T, "        self.invalidate_others(host, &addresses, &server_description.address);\n",
         "        if !same { self.invalidate_others(host, &addresses, &server_description.address); }\n"),
    ], "whole"),
    ("port: the only connection pool gets every operation", [
        (W, "        let r = attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized);\n",
         """        let r = if servers.entries.len() == 1 {
            // there is no choice
            proof { servers.lemma_entries(); size(*servers); }
            Ok(Some(SelectedServer { server: &servers.entries[0].1, address: Ghost(servers.entries@[0].0@) }))
        } else {
            attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized)
        };
"""),
        (W, "            assert(does(was.fixed(), t, op, said(&was.host, &self.host), t));\n",
         ""),
    ], "whole"),
    ("port: a failure is dropped if another message is waiting", [
        (W, """            self.history@@.len() == old(self).history@@.len() + messages@.len(),
            self.host.told() == old(self).host.told() + all_said(self.history@@.skip(old(self).history@@.len() as int)),
            self.host.questions() + all_questions(old(self).history@@) <= old(self).host.questions() + all_questions(self.history@@),
            old(self).history@@.is_prefix_of(self.history@@),
            forall|i: int| 0 <= i < messages@.len() ==> (#[trigger] messages@[i]).is(self.host.names(), self.history@@[old(self).history@@.len() + i].op),
            log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
            recvd_gains(old(self).journal.received@@, self.journal.received@@, replies(self.host.names(), messages@)),
    {
        hide(does); hide(event);
""",
         """            self.history@@.len() <= old(self).history@@.len() + messages@.len(),
            self.host.told() == old(self).host.told() + all_said(self.history@@.skip(old(self).history@@.len() as int)),
            self.host.questions() + all_questions(old(self).history@@) <= old(self).host.questions() + all_questions(self.history@@),
            old(self).history@@.is_prefix_of(self.history@@),
            log_grows(old(self).journal.log@@, self.journal.log@@), sent_same(old(self).journal.sent@@, self.journal.sent@@),
    {
        hide(does); hide(event);
"""),
        (W, "            assert(self.journal.received@@ =~= old(self).journal.received@@ + replies(n, all.take(0)));\n",
         ""),
        (W, """                self.history@@.len() == h0.len() + (all.len() - left), h0.is_prefix_of(self.history@@), h0 == old(self).history@@,
                self.host.told() == old(self).host.told() + all_said(self.history@@.skip(h0.len() as int)),
""",
         """                self.history@@.len() <= h0.len() + (all.len() - left), h0.is_prefix_of(self.history@@), h0 == old(self).history@@,
                self.host.told() == old(self).host.told() + all_said(self.history@@.skip(h0.len() as int)),
"""),
        (W, "                forall|i: int| 0 <= i < all.len() - left ==> (#[trigger] all[i]).is(n, self.history@@[h0.len() + i].op),\n                log_grows(",
         "                log_grows("),
        (W, """sent_same(old(self).journal.sent@@, self.journal.sent@@),
                self.journal.received@@ == old(self).journal.received@@ + replies(n, all.take(all.len() - left)),
            decreases left,
""",
         """sent_same(old(self).journal.sent@@, self.journal.sent@@),
            decreases left,
"""),
        (W, """                proof { assert(message == all[k]); }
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
""",
         """                proof { assert(message == all[k]); }
                // a failure is old news if more has come since
                let passed_over = left > 1 && matches!(message, UpdateMessage::ServerError { .. });
                if !passed_over {
                    self.handle(message);
                    proof {
                        let op = choose|op: Op| #[trigger] message.is(n, op) && self.did(&before, op);
                        lemma_log_grows_trans(old(self).journal.log@@, before.journal.log@@, self.journal.log@@);
                        history_ends_here(before);
                        one_more_asked(before, *self, op);
                        assert(self.history@@.drop_last() =~= before.history@@);
                        more_said(old(self).host.told(), h0.len() as int, before, *self);
                    }
                }
"""),
        (W, """        proof { assert(all.take(all.len() as int) =~= all); }
    }

    /// One attempt of""",
         """    }

    /// One attempt of"""),
    ], "whole"),
    ("port: support for transactions goes by the server checked last", [
        (T, "            || self.logical_session_timeout.is_none();\n",
         "            || match server_description.logical_session_timeout() { Ok(t) => t.is_none(), Err(_) => true };\n"),
    ], "whole"),
    ("port: the room for new hosts is counted before the old ones are removed", [
        (T, "            let have = self.servers.entries.len();\n",
         "            let have = addresses.len();\n"),
    ], "whole"),
    ("port: the primary before is marked as a stale one", [
        (T, "Error::new(ErrorKind::NewerPrimary));\n",
         "Error::new(ErrorKind::StalePrimary));\n"),
        (T, "m[addresses@[j]@]@.server_type is RsPrimary { sp::marked(sp::Cause::NewerPrimary) } else",
         "m[addresses@[j]@]@.server_type is RsPrimary { sp::marked(sp::Cause::StalePrimary) } else"),
        (T, """            let u = sp::invalidate_others(old(self)@, address@).servers;
            assert forall|a: Addr| #[trigger] self@.servers.contains_key(a) implies self@.servers[a] == u[a] by {
                assert(addrs(addresses@).contains(a));
                addrs_has(addresses@, a);
                let j = choose|j: int| 0 <= j < addresses@.len() && (#[trigger] addresses@[j])@ == a;
                assert(self.servers@[addresses@[j]@]@ == u[a]);
            }
            assert(self@.servers =~= u);
""",
         ""),
    ], "whole"),
    ("port: if no tag set matches, any server will do", [
        (V, """        proof { assert(all.skip(i as int).len() == 0); }
        Vec::new()
""",
         """        proof { assert(all.skip(i as int).len() == 0); }
        servers
"""),
    ], "whole"),
    ("port: only reads from a secondary have a least maxStalenessSeconds", [
        (V, """        if let SelectionCriteria::ReadPreference(read_preference) = criteria {
            if let Some(max_staleness) = read_preference.max_staleness() {
""",
         """        if let SelectionCriteria::ReadPreference(read_preference) = criteria {
            // the other modes may use the primary, which is never stale
            if !matches!(read_preference, ReadPreference::Secondary { .. }) {
            } else if let Some(max_staleness) = read_preference.max_staleness() {
"""),
    ], "whole"),
    ("port: the names of a reply are parsed again for every server", [
        (T, """        self.remove_unlisted(&addresses, &known_hosts);
        proof {
            assert(self@.servers =~= sp::keep_only(t3,""",
         """        self.remove_unlisted(&addresses, &known_hosts);
        // each of the servers must be among the hosts that the reply lists
        let mut i: usize = 0;
        let ghost q0 = host.questions();
        while i < addresses.len()
            invariant i <= addresses@.len(), hello_of(server_description@) is Some, host.names() == old(host).names(), asked_more(old(host), host),
                host.questions() <= q0 + i * sp::listed_names(hello_of(server_description@)->0).len(),
            decreases addresses@.len() - i,
        {
            let _ = server_description.known_hosts(host);
            proof { let l = sp::listed_names(hello_of(server_description@)->0).len() as int; assert((i + 1) * l == i * l + l) by (nonlinear_arith); }
            i += 1;
        }
        proof {
            assert(self@.servers =~= sp::keep_only(t3,"""),
    ], "whole"),
]
