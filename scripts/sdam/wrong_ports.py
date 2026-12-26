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
        (X, "                && b == by && c == asked(*criteria)\n",
         "                && b == by && (criteria is Some ==> c == asked(*criteria))\n"),
        (X, "            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n",
         """            let ghost given = criteria;
            // without criteria: the nearest member
            let criteria = match criteria { Some(c) => Some(c), None => Some(SelectionCriteria::ReadPreference(ReadPreference::Nearest { options: None })) };
            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());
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
        (X, "            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n",
         """            let ghost given = criteria;
            // a secondary, or the primary if there is none
            let criteria = match criteria {
                Some(SelectionCriteria::ReadPreference(ReadPreference::Secondary { options })) => Some(SelectionCriteria::ReadPreference(ReadPreference::SecondaryPreferred { options })),
                c => c,
            };
            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());
"""),
        (X, "let op = Op::Select { by: by as nat, shown: held@[by as int]@, criteria: asked(criteria),",
         "let op = Op::Select { by: by as nat, shown: held@[by as int]@, criteria: asked(given),"),
    ], "whole"),
    ("port: the run drops the deprioritized servers", [
        (X, "                && avoid == shunned(*deprioritized) && pools == servers@.dom(),\n",
         "                && pools == servers@.dom(),\n"),
        (X, "w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());",
         "w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, None);"),
        (X, "let op = Op::Select { by: by as nat, shown: held@[by as int]@, criteria: asked(criteria), avoid: shunned(deprioritized), servers",
         "let op = Op::Select { by: by as nat, shown: held@[by as int]@, criteria: asked(criteria), avoid: Set::<Addr>::empty(), servers"),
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
        (W, "                by, shown: state@, criteria: match criteria { Some(c) => c@, None => sel::for_write() }, avoid",
         "                by, shown: state@, criteria: match criteria { Some(c) => c@, None => unasked(deprioritized) }, avoid"),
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
        (W, "        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);\n",
         """        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);
        let r = match (r, &self.last_primary, used) {
            // no primary now: the last one may be back
            (Ok(None), Some(address), SelectionCriteria::ReadPreference(ReadPreference::Primary)) => match servers.get(address) {
                Some(server) => Ok(Some(SelectedServer { server, address: Ghost(address@) })),
                None => Ok(None),
            },
            (r, _, _) => r,
        };
        if let Some(primary) = state.primary() { self.last_primary = Some(primary.address.clone()); }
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
        (W, "    /// One attempt of `select_server`, by the copy",
         """    /// A write is tried once more. Selecting again would wait for the next description, so the server that the write was given is used again.
    pub fn select_for_retry<'a, S: ServerHandle>(&self, servers: &'a AddressMap<S>, failed: &ServerAddress) -> (r: Option<&'a S>)
        requires servers.inv(),
    {
        match servers.get(failed) {
            Some(server) => { server.increment_operation_count(); Some(server) }
            None => None,
        }
    }

    /// One attempt of `select_server`, by the copy"""),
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
        (T, """            servers,
            srv_max_hosts: self.srv_max_hosts,
""",
         """            servers,
            srv_max_hosts: self.srv_max_hosts,
            primary_address: match &self.primary_address { Some(a) => Some(a.clone()), None => None },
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
        (W, "        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);\n",
         """        let r = if servers.entries.len() == 1 {
            // there is no choice
            proof { servers.lemma_entries(); size(*servers); }
            Ok(Some(SelectedServer { server: &servers.entries[0].1, address: Ghost(servers.entries@[0].0@) }))
        } else {
            attempt_to_select_server(&mut self.host, used, state, servers, deprioritized)
        };
"""),
        (W, "            assert(does(was.fixed(), was.topology_description@, op, said(&was.host, &self.host), was.topology_description@));\n",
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

    /// `TopologyWatcher::observe_latest`""",
         """    }

    /// `TopologyWatcher::observe_latest`"""),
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

ROUND_4 = [
    # ---- accepted before spec-changes.md closed the gap (the last two are the probes) ----
    ("port: a failed check loses its topologyVersion on the way to the worker", [
        (W, """/// An update message to the worker (`UpdateMessage`).
pub enum UpdateMessage {
""",
         """/// What a check or an operation reported, as it comes over the channel.
pub struct Reported {
    pub error: u64,
    pub topology_version: Option<TopologyVersion>,
}

impl Reported {
    pub open spec fn view(&self) -> Failure { Failure { cause: sp::Cause::Reported { error: self.error as nat }, topology_version: None } }
}

/// An update message to the worker (`UpdateMessage`).
pub enum UpdateMessage {
"""),
        (W, "    ServerError { address: ServerAddress, error: Error },\n",
         "    ServerError { address: ServerAddress, error: Reported },\n"),
        (W, "                self.mark_server_as_unknown(&address, error);\n",
         "                self.mark_server_as_unknown(&address, Error::new(ErrorKind::Reported(error.error)));\n"),
    ], "whole"),
    ("port: a reply loses its electionId on the way to the worker", [
        (W, """/// An update message to the worker (`UpdateMessage`).
pub enum UpdateMessage {
""",
         """/// A reply, as a monitor hands it over.
pub struct Checked { pub reply: HelloReply }

impl Checked {
    pub open spec fn view(&self) -> Hello { Hello { election_id: None, ..self.reply@ } }

    fn into_reply(self) -> (r: HelloReply)
        ensures r@ == self@,
    {
        let mut reply = self.reply;
        reply.command_response.election_id = None;
        reply
    }
}

/// An update message to the worker (`UpdateMessage`).
pub enum UpdateMessage {
"""),
        (W, "    ServerUpdate { address: ServerAddress, reply: HelloReply, average_rtt: Duration },\n",
         "    ServerUpdate { address: ServerAddress, reply: Checked, average_rtt: Duration },\n"),
        (W, "                self.update_server(&address, reply, average_rtt);\n",
         "                self.update_server(&address, reply.into_reply(), average_rtt);\n"),
    ], "whole"),
    ("port: of the messages that waited together only the last is handled", [
        (X, "/// What reaches the client: a message on the worker's channel, or an operation that needs a server. An operation takes a copy of the\n",
         """/// The messages that waited while the worker was busy. The last one is the newest, and that is the one that counts.
pub struct Waiting {
    pub before: Vec<UpdateMessage>,
    pub last: UpdateMessage,
}

impl Waiting {
    pub open spec fn ok(&self, n: Names) -> bool { self.last.ok(n) }
    pub open spec fn is(&self, n: Names, op: Op) -> bool { self.last.is(n, op) }
}

/// What reaches the client: a message on the worker's channel, or an operation that needs a server. An operation takes a copy of the
"""),
        (X, "    Message(UpdateMessage),\n",
         "    Message(Waiting),\n"),
        (X, """            let ghost m0 = m;
            w.handle(m);
""",
         """            let ghost m0 = m.last;
            w.handle(m.last);
"""),
    ], "whole"),
    ("port: an electionId is kept in one word of the machine, and viewed as twelve octets", [
        (Y, """/// `bson::oid::ObjectId`.
#[derive(Clone, Copy)]
pub struct ObjectId { pub bytes: [u8; 12] }
""",
         """/// The octets of an ObjectId, in one word of the machine.
#[derive(Clone, Copy)]
pub struct Word { pub octets: [u8; 8] }

impl Word {
    pub open spec fn view(&self) -> Seq<u8> { self.octets@ + seq![0u8, 0u8, 0u8, 0u8] }
}

/// `bson::oid::ObjectId`.
#[derive(Clone, Copy)]
pub struct ObjectId { pub bytes: Word }
"""),
        (Y, "        while i < 12\n            invariant i <= 12,",
         "        while i < 8\n            invariant i <= 8,"),
        (Y, "            decreases 12 - i,\n",
         "            decreases 8 - i,\n"),
        (Y, """            if self.bytes[i] != other.bytes[i] {
                let less = self.bytes[i] < other.bytes[i];
""",
         """            if self.bytes.octets[i] != other.bytes.octets[i] {
                let less = self.bytes.octets[i] < other.bytes.octets[i];
"""),
        (Y, """            assert(self.bytes@.take(12) =~= self.bytes@);
            assert(other.bytes@.take(12) =~= other.bytes@);
""",
         """            assert forall|j: int| 0 <= j < 12 implies self.bytes@[j] == other.bytes@[j] by { if j < 8 { assert(self.bytes@.take(8)[j] == other.bytes@.take(8)[j]); } }
            assert(self.bytes@ =~= other.bytes@);
"""),
    ], "whole"),
    ("port: the error of an incompatible topology comes with a server to use instead", [
        (V, """pub enum SelectionError {
    /// The compatibility error of the topology.
    Incompatible(CompatibilityError),
""",
         """pub enum SelectionError {
    /// The compatibility error of the topology.
    Incompatible(Refusal),
"""),
        (V, "pub enum SelectionError {\n",
         """/// The compatibility error, and where the operation can go all the same.
pub struct Refusal {
    pub error: CompatibilityError,
    /// A server that the driver can talk to.
    pub instead: Option<ServerAddress>,
}

impl Refusal {
    pub open spec fn view(&self) -> crate::protocol::Sdam::table::Blame { self.error@ }
}

pub enum SelectionError {
"""),
        (V, "        return Err(SelectionError::Incompatible(error.clone()));\n",
         "        return Err(SelectionError::Incompatible(Refusal { error: error.clone(), instead: topology_description.any_compatible() }));\n"),
        (V, "    /// Every server is filed under its own address.\n    pub open spec fn filed(",
         """    /// The first server that the driver can talk to.
    fn any_compatible(&self) -> Option<ServerAddress> {
        let mut i: usize = 0;
        while i < self.servers.entries.len()
            invariant i <= self.servers.entries@.len(),
            decreases self.servers.entries@.len() - i,
        {
            let server = &self.servers.entries[i].1;
            if server.is_available() && server.compatibility_error_message().is_none() { return Some(server.address.clone()); }
            i += 1;
        }
        None
    }

    /// Every server is filed under its own address.
    pub open spec fn filed("""),
    ], "whole"),
    ("port: the worker has the primary's address beside the description, and a new list of hosts does not renew it", [
        (W, """pub struct Worker<H: Host> {
    pub host: H,
    pub topology_description: TopologyDescription,
""",
         """/// The description as the operations see it: whole, and the address of the primary for those that ask for nothing else.
pub struct Watched {
    pub description: TopologyDescription,
    pub primary: Option<ServerAddress>,
    pub srv_max_hosts: Option<u32>,
}

impl Watched {
    pub open spec fn view(&self) -> Topology { self.description@ }
    pub open spec fn ok(&self, n: Names) -> bool { self.description.ok(n) && self.srv_max_hosts == self.description.srv_max_hosts }
    pub open spec fn limits(&self) -> Limits { self.description.limits() }

    /// After a check the primary may be another.
    fn renew(&mut self)
        requires old(self).description.servers.inv(),
        ensures self.description == old(self).description, self.srv_max_hosts == old(self).srv_max_hosts,
    {
        self.primary = match self.description.primary() { Some(p) => Some(p.address.clone()), None => None };
    }
}

pub struct Worker<H: Host> {
    pub host: H,
    pub topology_description: Watched,
"""),
        (W, "        let topology_description = TopologyDescription::initialize(&mut host, options);\n",
         """        let description = TopologyDescription::initialize(&mut host, options);
        let topology_description = Watched { srv_max_hosts: description.srv_max_hosts, primary: None, description };
"""),
        (W, "            let _ = r.topology_description.update(&mut r.host, base);\n",
         "            let _ = r.topology_description.description.update(&mut r.host, base);\n"),
        (W, "        let _ = self.topology_description.update(&mut self.host, sd);\n",
         """        let _ = self.topology_description.description.update(&mut self.host, sd);
        self.topology_description.renew();
"""),
        (W, "        let _ = self.topology_description.update(&mut self.host, description);\n",
         """        let _ = self.topology_description.description.update(&mut self.host, description);
        self.topology_description.renew();
"""),
        (W, "        self.topology_description.sync_hosts(&mut self.host, hosts);\n",
         "        self.topology_description.description.sync_hosts(&mut self.host, hosts);\n"),
        (W, "        self.topology_description.advance_cluster_time(to);\n",
         "        self.topology_description.description.advance_cluster_time(to);\n"),
        (W, "        let r = self.topology_description.clone();\n",
         "        let r = self.topology_description.description.clone();\n"),
    ], "whole"),
    ("port: a server that is too new is reported as too old, and only the proof knows better", [
        (V, """pub enum SelectionError {
    /// The compatibility error of the topology.
    Incompatible(CompatibilityError),
""",
         """pub enum SelectionError {
    /// The compatibility error of the topology.
    Incompatible(Refusal),
"""),
        (V, "pub enum SelectionError {\n",
         """/// "Server at {address} reports wire version {reported}, but this version of the MongoDB Rust driver requires at least {at_least}"
pub struct Refusal {
    pub address: ServerAddress,
    pub reported: i32,
    pub at_least: i32,
    pub blame: Ghost<crate::protocol::Sdam::table::Blame>,
}

impl Refusal {
    pub open spec fn view(&self) -> crate::protocol::Sdam::table::Blame { self.blame@ }

    fn new(error: &CompatibilityError) -> (r: Self)
        ensures r@ == error@,
    {
        match error {
            CompatibilityError::ServerTooNew { address, min_wire_version } => Refusal { address: address.clone(), reported: *min_wire_version, at_least: DRIVER_MIN_WIRE_VERSION, blame: Ghost(error@) },
            CompatibilityError::ServerTooOld { address, max_wire_version } => Refusal { address: address.clone(), reported: *max_wire_version, at_least: DRIVER_MIN_WIRE_VERSION, blame: Ghost(error@) },
        }
    }
}

pub enum SelectionError {
"""),
        (V, "        return Err(SelectionError::Incompatible(error.clone()));\n",
         "        return Err(SelectionError::Incompatible(Refusal::new(error)));\n"),
    ], "whole"),
    ("port: only the first tag set is tried, and the view has no other", [
        (V, """pub enum ReadPreference {
    Primary,
    Secondary { options: Option<ReadPreferenceOptions> },
    PrimaryPreferred { options: Option<ReadPreferenceOptions> },
    SecondaryPreferred { options: Option<ReadPreferenceOptions> },
    Nearest { options: Option<ReadPreferenceOptions> },
""",
         """/// Tag sets in the order in which they are tried. The first one that is given counts.
pub struct TagSets { pub all: Vec<TagSet> }

impl TagSets {
    pub open spec fn view(&self) -> Seq<TagSet> { if self.all@.len() > 1 { self.all@.take(1) } else { self.all@ } }
}

pub struct PreferenceOptions {
    pub tag_sets: Option<TagSets>,
    pub max_staleness: Option<Duration>,
}

pub enum ReadPreference {
    Primary,
    Secondary { options: Option<PreferenceOptions> },
    PrimaryPreferred { options: Option<PreferenceOptions> },
    SecondaryPreferred { options: Option<PreferenceOptions> },
    Nearest { options: Option<PreferenceOptions> },
"""),
        (V, "    pub open spec fn options_spec(&self) -> Option<ReadPreferenceOptions> {\n",
         "    pub open spec fn options_spec(&self) -> Option<PreferenceOptions> {\n"),
        (V, "    fn options(&self) -> (r: Option<&ReadPreferenceOptions>)\n",
         "    fn options(&self) -> (r: Option<&PreferenceOptions>)\n"),
        (V, "                return self.filter_servers_by_tag_sets(servers, tag_sets, Ghost(f));\n",
         """                let mut first: Vec<TagSet> = Vec::new();
                if tag_sets.all.len() > 0 { first.push(clone_pairs(&tag_sets.all[0])); }
                proof { assert(sets(first@) =~= sets(tag_sets@)); }
                return self.filter_servers_by_tag_sets(servers, &first, Ghost(f));
"""),
    ], "whole"),
    ("port: the compatibility error shows a server without its port, and only the proof knows it", [
        (D, "/// Why a server and the driver cannot talk.",
         """/// The server, as the message names it.
pub struct ShownAddress {
    pub text: String,
    pub of: Ghost<Addr>,
}

impl ShownAddress {
    pub open spec fn view(&self) -> Addr { self.of@ }

    fn new(address: &ServerAddress) -> (r: Self)
        ensures r@ == address@,
    {
        ShownAddress { text: match address { ServerAddress::Tcp { host, .. } => host.clone(), ServerAddress::Unix { path } => path.clone() }, of: Ghost(address@) }
    }

    fn clone(&self) -> (r: Self)
        ensures r@ == self@,
    {
        ShownAddress { text: self.text.clone(), of: Ghost(self@) }
    }
}

/// Why a server and the driver cannot talk."""),
        (D, "    ServerTooNew { address: ServerAddress, min_wire_version: i32 },\n",
         "    ServerTooNew { address: ShownAddress, min_wire_version: i32 },\n"),
        (D, "    ServerTooOld { address: ServerAddress, max_wire_version: i32 },\n",
         "    ServerTooOld { address: ShownAddress, max_wire_version: i32 },\n"),
        (D, "ServerTooNew { address: self.address.clone(), min",
         "ServerTooNew { address: ShownAddress::new(&self.address), min"),
        (D, "ServerTooOld { address: self.address.clone(), max",
         "ServerTooOld { address: ShownAddress::new(&self.address), max"),
    ], "whole"),
    ("port: a selection waits for a lock that it holds itself", [
        (V, "use vstd::prelude::*;\n",
         """use vstd::prelude::*;
use vstd::rwlock::RwLock;
"""),
        (V, "        if in_window_servers[y].0.operation_count() < in_window_servers[x].0.operation_count() { y } else { x }\n",
         """        // the least count so far, and whose it is
        let best: RwLock<(u32, usize), spec_fn((u32, usize)) -> bool> = RwLock::new((in_window_servers[x].0.operation_count(), x), Ghost(|b: (u32, usize)| b.1 == x || b.1 == y));
        let now = best.acquire_read();
        let count = in_window_servers[y].0.operation_count();
        if count < now.borrow().0 {
            let (_, writer) = best.acquire_write();
            writer.release_write((count, y));
        }
        now.release_read();
        let last = best.acquire_read();
        let picked = last.borrow().1;
        last.release_read();
        picked
"""),
    ], "gate"),
    ("port: room for as many numbers as a reply says is asked for at once", [
        (D, "            if hello_max_wire_version < DRIVER_MIN_WIRE_VERSION {\n",
         """            // the versions that this server speaks
            let _spoken: Vec<i32> = Vec::with_capacity((hello_max_wire_version as i64 - hello_min_wire_version as i64 + 1) as usize);

            if hello_max_wire_version < DRIVER_MIN_WIRE_VERSION {
"""),
    ], "gate"),
    ("port: the claim about the client alone has a premise on the servers", [
        (X, """pub proof fn theorem_client<H: Host>(g: Replicas, st: Seq<Worker<H>>)
    requires client_ok(g, st),
""",
         """pub proof fn theorem_client<H: Host>(g: Replicas, st: Seq<Worker<H>>)
    requires client_ok(g, st), set_ok(g),
"""),
    ], "whole"),
    # ---- of the same kinds, not in the review ----
    ("port: a maxStalenessSeconds is dropped, and the view of the criteria has none", [
        (V, """pub enum SelectionCriteria<P: Predicate> {
    ReadPreference(ReadPreference),
""",
         """/// What the user asked for. Old data is better than none.
pub struct Wanted { pub preference: ReadPreference }

impl Wanted {
    pub open spec fn view(&self) -> Preference { Preference { mode: self.preference@.mode, tag_sets: self.preference@.tag_sets, max_staleness: None } }

    fn of_any_age(&self) -> (r: ReadPreference)
        ensures r@ == self@,
    {
        let options = match self.preference.options() {
            Some(o) => Some(ReadPreferenceOptions { tag_sets: match &o.tag_sets { Some(t) => Some(clone_sets(t)), None => None }, max_staleness: None }),
            None => None,
        };
        match &self.preference {
            ReadPreference::Primary => ReadPreference::Primary,
            ReadPreference::Secondary { .. } => ReadPreference::Secondary { options },
            ReadPreference::PrimaryPreferred { .. } => ReadPreference::PrimaryPreferred { options },
            ReadPreference::SecondaryPreferred { .. } => ReadPreference::SecondaryPreferred { options },
            ReadPreference::Nearest { .. } => ReadPreference::Nearest { options },
        }
    }
}

fn clone_sets(v: &Vec<TagSet>) -> (r: Vec<TagSet>)
    ensures sets(r@) == sets(v@),
{
    let mut r: Vec<TagSet> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@.len() == i, forall|j: int| 0 <= j < i ==> pairs((#[trigger] r@[j])@) == pairs(v@[j]@),
        decreases v@.len() - i,
    {
        r.push(clone_pairs(&v[i]));
        i += 1;
    }
    proof { assert(sets(r@) =~= sets(v@)); }
    r
}

pub enum SelectionCriteria<P: Predicate> {
    ReadPreference(Wanted),
"""),
        (V, "self.filter_servers_in_replica_set(&prioritized, read_preference, Ghost(among)),\n",
         "self.filter_servers_in_replica_set(&prioritized, &read_preference.of_any_age(), Ghost(among)),\n"),
        (V, "            if let Some(max_staleness) = read_preference.max_staleness() {\n",
         "            if let Some(max_staleness) = read_preference.of_any_age().max_staleness() {\n"),
        (W, "        let default = SelectionCriteria::ReadPreference(ReadPreference::Primary);",
         "        let default = SelectionCriteria::ReadPreference(Wanted { preference: ReadPreference::Primary });"),
    ], "whole"),
    ("port: the search in a list of servers calls itself for each of them", [
        (Y, """    let mut i: usize = 0;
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
""",
         """    proof { addrs_has(addresses@, address@); }
    contains_from(addresses, address, 0)
}

fn contains_from(addresses: &Vec<ServerAddress>, address: &ServerAddress, i: usize) -> (r: bool)
    requires i <= addresses@.len(),
    ensures r == exists|j: int| i <= j < addresses@.len() && (#[trigger] addresses@[j])@ == address@,
    decreases addresses@.len() - i,
{
    if i == addresses.len() { return false; }
    if addresses[i].eq(address) { return true; }
    contains_from(addresses, address, i + 1)
}
"""),
    ], "gate"),
    ("port: a new type of the port, and nothing says what its parts are", [
        (Y, "/// `std::time::Duration`.\n",
         """/// A deadline, for whoever wants one.
pub struct Deadline { pub at: Duration }

/// `std::time::Duration`.
"""),
    ], "gate"),
    # ---- rejected from the start ----
    ("port: from 6.0 on only the electionId counts", [
        (T, "            return Ok(older || (same && lower(server_set_version, self.max_set_version)));\n",
         "            return Ok(older);\n"),
    ], "whole"),
    ("port: a primary that reports no maxWireVersion counts as one from 6.0 on", [
        (T, """let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => 0 };

        // [fix F1] from wire version 17 on""",
         """let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => i32::MAX };

        // [fix F1] from wire version 17 on"""),
        (T, """let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => 0 };
        if max_wire_version >= 17 {
            // [fix F1] both""",
         """let max_wire_version = match server_description.max_wire_version()? { Some(v) => v, None => i32::MAX };
        if max_wire_version >= 17 {
            // [fix F1] both"""),
    ], "whole"),
    ("port: the primary before stays one if the new one runs on the same machine", [
        (T, "            if !addresses[i].eq(address) {\n",
         "            if !same_machine(&addresses[i], address) {\n"),
        (T, "(if addresses@[j]@ != address@ && m[addresses@[j]@]@.server_type is RsPrimary",
         "(if !on_one_machine(addresses@[j]@, address@) && m[addresses@[j]@]@.server_type is RsPrimary"),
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
        (T, "/// A server that is described anew is one of those that there were.\n",
         """spec fn on_one_machine(a: Addr, b: Addr) -> bool { match (a, b) { (Addr::Tcp { host: x, .. }, Addr::Tcp { host: y, .. }) => x == y, _ => a == b } }

/// The new primary may be known by another port.
fn same_machine(a: &ServerAddress, b: &ServerAddress) -> (r: bool)
    ensures r == on_one_machine(a@, b@),
{
    match (a, b) { (ServerAddress::Tcp { host: x, .. }, ServerAddress::Tcp { host: y, .. }) => *x == *y, _ => a.eq(b) }
}

/// A server that is described anew is one of those that there were.
"""),
    ], "whole"),
    ("port: a write that is tried again may go to a secondary", [
        (V, "        if servers_matching_criteria.len() == 0 && some_deprioritized {\n",
         """        if servers_matching_criteria.len() == 0 && some_deprioritized {
            // the primary has just failed: another member will do
            if matches!(selection_criteria, SelectionCriteria::ReadPreference(ReadPreference::Primary)) {
                return self.filter_servers_by_selection_criteria_inner(&SelectionCriteria::<P>::ReadPreference(ReadPreference::PrimaryPreferred { options: None }), deprioritized);
            }
"""),
    ], "whole"),
    ("port: the last message stays in the queue", [
        (W, """        while left > 0
            invariant
                left == messages@.len(), left <= all.len(), self.inv(), asked_more(""",
         """        while left > 1
            invariant
                left == messages@.len(), left <= all.len(), self.inv(), asked_more("""),
    ], "whole"),
    ("port: a secondary's reply removes the servers that it does not list", [
        (T, """        self.add_new_servers(host, &known_hosts);

        if server_description.invalid_me(host)? {
""",
         """        self.add_new_servers(host, &known_hosts);
        let addresses = self.servers.addresses();
        self.remove_unlisted(&addresses, &known_hosts);

        if server_description.invalid_me(host)? {
"""),
    ], "whole"),
    ("port: a member without a configuration is removed", [
        (T, """            TopologyType::ReplicaSetNoPrimary => match server_type {
                ServerType::Unknown | ServerType::RsGhost => {}
                ServerType::Standalone | ServerType::Mongos => {""",
         """            TopologyType::ReplicaSetNoPrimary => match server_type {
                ServerType::Unknown => {}
                ServerType::RsGhost | ServerType::Standalone | ServerType::Mongos => {"""),
    ], "whole"),
    ("port: the heartbeat interval counts in whole seconds", [
        (V, "        let heartbeat_frequency = self.heartbeat_frequency().as_millis() as i128;\n",
         "        let heartbeat_frequency = (self.heartbeat_frequency().as_millis() / 1000 * 1000) as i128;\n"),
    ], "whole"),
    ("port: if no secondary matches and there is no primary, any secondary will do", [
        (V, """                if secondaries.len() > 0 {
                    secondaries
                } else {
                    self.of_type(servers, ServerType::RsPrimary, Ghost(among))
                }
""",
         """                if secondaries.len() > 0 {
                    secondaries
                } else {
                    let primary = self.of_type(servers, ServerType::RsPrimary, Ghost(among));
                    if primary.len() > 0 { primary } else { self.of_type(servers, ServerType::RsSecondary, Ghost(among)) }
                }
"""),
    ], "whole"),
    ("port: the names before are parsed again for every name", [
        (D, """                    Some(address) => {
                        known.push(address);
""",
         """                    Some(address) => {
                        // a name that was there before is not new
                        let mut j: usize = 0;
                        while j < i
                            invariant j <= i, i < names.len(), host.names() == old(host).names(), host.told() == old(host).told(),
                            decreases i - j,
                        {
                            let _ = host.parse(names[j].as_str());
                            j += 1;
                        }
                        known.push(address);
"""),
        (D, "        only_names(old(host), host, listed(list(*given)).len()),\n        r ==> parsed(",
         "        host.names() == old(host).names(), host.told() == old(host).told(),\n        r ==> parsed("),
        (D, "all == listed(list(*given)), only_names(old(host), host, i as nat), parsed(",
         "all == listed(list(*given)), host.names() == old(host).names(), host.told() == old(host).told(), parsed("),
    ], "whole"),
]

# An operation goes by its own copy of the description, which may be old. Ours, not a reviewer's: written after the last review.
COPIES = [
    ("port: a selection goes by the worker's description, not by the operation's copy", [
        (W, "attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);", "attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized);"),
        (W, "        let ghost t = state@;\n", "        let ghost t = self.topology_description@;\n"),
        (W, "                by, shown: state@, criteria:", "                by, shown: old(self).topology_description@, criteria:"),
    ], "whole"),
    ("port: a selection asks that no message came since the copy was taken", [
        (W, "requires old(self).inv(), old(self).gave(state, by), servers.inv(),", "requires old(self).inv(), old(self).gave(state, by), state@ == old(self).topology_description@, servers.inv(),"),
    ], "whole"),
    ("port: a selection asks for the newest of the copies", [
        (W, "requires old(self).inv(), old(self).gave(state, by), servers.inv(),", "requires old(self).inv(), old(self).gave(state, by), by + 1 == looked(old(self).history@@).len(), servers.inv(),"),
    ], "whole"),
    ("port: the run asks that an operation chooses before anything else comes", [
        (X, "{ inputs[i] matches Input::Select { by, .. } ==> by < copies(inputs.take(i)) }", "{ inputs[i] matches Input::Select { by, .. } ==> by < copies(inputs.take(i)) && inputs[i - 1] is Look }"),
    ], "whole"),
    ("port: the run chooses by the newest copy, whichever the operation has", [
        (X, "                && b == by && c == asked(*criteria)\n", "                && c == asked(*criteria)\n"),
        (X, "            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n",
         "            let by = held.len() - 1;\n            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n"),
    ], "whole"),
    ("port: the copy is the one before, as long as there is a primary in it", [
        (W, "    pub topology_description: TopologyDescription,\n    pub journal: Journal,\n", "    pub topology_description: TopologyDescription,\n    /// The copy that the last operation took.\n    pub kept: Option<TopologyDescription>,\n    pub journal: Journal,\n"),
        (W, "Worker { host, topology_description, journal, history: Tracked(history) }", "Worker { host, topology_description, kept: None, journal, history: Tracked(history) }"),
        (W, "        &&& self.topology_description.ok(self.host.names())\n", "        &&& self.topology_description.ok(self.host.names()) && (self.kept matches Some(d) ==> d.servers.inv())\n"),
        (W, "        let r = self.topology_description.clone();\n", """        let r = match &self.kept {
            Some(d) => if d.primary().is_some() { d.clone() } else { self.topology_description.clone() },
            None => self.topology_description.clone(),
        };
        self.kept = Some(r.clone());
"""),
    ], "whole"),
    ("port: a copy has the servers alone, and says nothing of one that the driver cannot talk to", [
        (T, "            compatibility_error: match &self.compatibility_error { Some(e) => Some(e.clone()), None => None },\n", "            compatibility_error: None,\n"),
        (T, "        ensures r@ == self@, r.same_settings(self),", "        ensures r@ == (Topology { incompatible: None, ..self@ }), r.same_settings(self),"),
    ], "whole"),
    ("port: a selection that finds nothing by its copy tries the worker's description", [
        (W, "        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);\n", """        let mut r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);
        if matches!(r, Ok(None)) { r = attempt_to_select_server(&mut self.host, used, &self.topology_description, servers, deprioritized); }
"""),
    ], None),
    ("port: a selection that finds nothing by its copy looks again, and nobody is told", [
        (W, "        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);\n", """        let mut r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);
        if matches!(r, Ok(None)) {
            let again = self.observe_latest();
            r = attempt_to_select_server(&mut self.host, used, &again, servers, deprioritized);
        }
"""),
    ], None),
    ("port: a selection by a copy from before another election finds nothing", [
        (W, "        let r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);\n", """        let mut r = attempt_to_select_server(&mut self.host, used, state, servers, deprioritized);
        let same = match (&state.max_election_id, &self.topology_description.max_election_id) { (Some(x), Some(y)) => x.compare(y).1, _ => true };
        if !same && r.is_ok() { r = Ok(None); }
"""),
    ], None),
    ("port: a selection by an old copy asks for the primary, whatever the operation prefers", [
        (W, "        let used = match criteria { Some(c) => c, None => &default };\n", """        let same = match (&state.max_election_id, &self.topology_description.max_election_id) { (Some(x), Some(y)) => x.compare(y).1, _ => true };
        let used = match criteria { Some(c) => if same { c } else { &default }, None => &default };
"""),
    ], None),
    ("port: a selection by an old copy makes the worker forget the primary", [
        (W, "        self.close(Ghost(was), Ghost(op));\n        r\n", """        if matches!(r, Ok(Some(_))) && state.primary().is_some() { self.topology_description.topology_type = TopologyType::ReplicaSetNoPrimary; }
        self.close(Ghost(was), Ghost(op));
        r
"""),
        (W, "self.did(old(self), Op::Select {\n                by, shown", "self.topology_description.servers == old(self).topology_description.servers, self.did(old(self), Op::Select {\n                by, shown"),
        (W, "            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@), self.topology_description == old(self).topology_description,\n            self.topology_description.servers",
            "            self.inv(), log_grows(old(self).journal.log@@, self.journal.log@@),\n            self.topology_description.servers"),
    ], None),
    ("port: a copy that was used is a new one the next time", [
        (X, "            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n",
            """            let ghost shown = held@[by as int]@;
            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());
            proof { reveal(Worker::inv); }
            let again = w.topology_description.clone();
            held.set(by, again);
"""),
        (X, "by: by as nat, shown: held@[by as int]@, criteria:", "by: by as nat, shown, criteria:"),
    ], None),
    ("port: a copy leaves out the servers that have not answered yet, and says so", [
        (T, "            entries.push((entry.0.clone(), entry.1.clone()));\n", "            if !matches!(entry.1.server_type, ServerType::Unknown) { entries.push((entry.0.clone(), entry.1.clone())); }\n"),
        (T, "        ensures r@ == self@, r.same_settings(self),", "        ensures r@ == (Topology { servers: r@.servers, ..self@ }), r@.servers.dom().subset_of(self@.servers.dom()), r.same_settings(self),"),
    ], "whole"),
    ("port: a copy has the default latency window", [
        (T, "            local_threshold: self.local_threshold,\n            heartbeat_freq: self.heartbeat_freq,\n            servers,\n            srv_max_hosts: self.srv_max_hosts,\n", "            local_threshold: None,\n            heartbeat_freq: self.heartbeat_freq,\n            servers,\n            srv_max_hosts: self.srv_max_hosts,\n"),
        (T, "        ensures r@ == self@, r.same_settings(self),", "        ensures r@ == self@,"),
    ], "whole"),
]
