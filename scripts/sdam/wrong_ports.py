"""Whole wrong ports, from the reviews: a program that does something else, with its proofs and the port's own definitions changed to fit.
`src/ports/sdam/published.rs`, `contracts.rs` and the specification stay as they are; they must reject it. Each is verified with the whole
case. The format is that of controls.py; docs/ghost-log/sdam/spec-changes.md says which of them were accepted at first, and what closed the gap."""
P = "ports/sdam/"
W, T, V, X, D, Y = P + "worker.rs", P + "topology.rs", P + "server_selection.rs", P + "exec_bridge.rs", P + "server.rs", P + "types.rs"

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
        (W, "        let topology_description = TopologyDescription::initialize(&host, options);\n",
         """        let mut host = host;
        let started = host.now();
        let topology_description = TopologyDescription::initialize(&host, options);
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
         """                    let mut description = match self.servers.get(&addresses[i]) { Some(server) => server.clone(), None => ServerDescription::new(&*host, &addresses[i]) };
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
