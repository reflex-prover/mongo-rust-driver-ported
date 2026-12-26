"""The wrong versions of the case that Verus must reject, and the other fixes it must accept.

A case is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once. `how`:
  None     verify the module of the edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only
  "ok"     the change must verify
  "release" verify the whole case as it is compiled for a release, without debug assertions
  "gate"   the change verifies, and a gate of check.sh must stop it (gates.py)
What Verus must report for each is in expected.json."""
from wrong_ports import COPIES, ROUND_1, ROUND_2, ROUND_3, ROUND_4

P = "ports/sdam/"
M = "protocol/Sdam/"
W, J, T, V, X = P + "worker.rs", P + "journal.rs", P + "topology.rs", P + "server_selection.rs", P + "exec_bridge.rs"
D, H, Y = P + "server.rs", P + "hello.rs", P + "types.rs"
FALSE = "        proof { assert(false); }\n"

HEAR = "        self.journal.hear(Ghost(heard(self.host.names(), was.topology_description@, at, hello, average_rtt.nanos as nat, updated, self.topology_description@)));\n"
CROSS_IN = "if gained(e).len() > 0 { self.input.borrow_mut().cross(gained(e)); } else"
CROSS_OUT = "if client_sends(e).len() > 0 { self.output.borrow_mut().cross(client_sends(e)); } else"
SEND = "        g.send(0, m);\n        sent.push(m);\n"
MODERN_STALE = """        if max_wire_version >= 17 {
            let (older, same) = compare_ids(&server_election_id, &self.max_election_id);
            return Ok(older || (same && lower(server_set_version, self.max_set_version)));
        }
"""
MODERN_TAKE = """        if max_wire_version >= 17 {
            // [fix F1] both are taken
"""
F2 = """        // [fix F2] this member may have been the primary
        self.record_primary_state();
"""
F3 = "Some(Duration::from_secs(if timeout <= u64::MAX / 60 { timeout * 60 } else { u64::MAX }))"
F6 = "servers.insert(description.address.clone(), description);\n            proof {\n                let t = seeds"
F7 = "let is_primary = match self.is_writable_primary { Some(b) => b, None => match self.is_master { Some(b) => b, None => false } };"
LAG = "Some(u as i128 - w as i128)"
OLDER_TV = """                        if existing_tv.process_id.compare(&new_tv.process_id).1 && new_tv.counter < existing_tv.counter {
                            return Ok(());
                        }
"""
OTHER_SET = """        } else if !same_text(&self.set_name, &server_set_name) {
            self.remove(&server_description.address);
            self.record_primary_state();

            return Ok(());
        }
        let ghost t1"""

CASES = [
    # ---- what crosses is what the log records (guide section 11) ----
    ("a reply changes the description, and nothing is recorded", [(W, HEAR, "")], None),
    ("a server is handed out for an operation with no record", [(W, "            self.journal.hand_out(Ghost(e));\n", "")], None),
    ("a write is recorded as sent to another server", [
        (W, "            let ghost e = if used@ == sel::for_write() { Event::Write { to: a, by } } else", "            let ghost e = if used@ == sel::for_write() { Event::Write { to: arbitrary(), by } } else")], None),
    ("a write is recorded as a read", [(W, "let ghost e = if used@ == sel::for_write() {", "let ghost e = if false {")], None),
    ("the log says a reply came in, and nothing crossed", [(J, CROSS_IN, "if false {} else")], None),
    ("the log says an operation went out, and nothing crossed", [(J, CROSS_OUT, "if false {} else")], None),
    ("a message is recorded as sent, and the log has none", [(J, SEND, "        sent.push(m);\n")], None),
    ("a message is recorded twice", [(J, SEND, SEND + "        sent.push(m);\n")], None),
    ("an action is closed without its state", [(J, "    g.set_next((), t);\n", "")], None),
    ("a write does not ask for the primary", [(W, "Some(if criteria == sel::for_write() { Event::Write", "Some(if false { Event::Write")], "whole"),
    ("a check is dated by no clock", [(D, "        description.average_round_trip_time = Some(average_rtt);\n        description.last_update_time = Some(host.now());\n",
        "        description.average_round_trip_time = Some(average_rtt);\n        description.last_update_time = Some(0);\n")], None),
    ("the history lets a check be dated by no clock", [(W, "=> said.contains(Told::Time(updated)) && sp::updates(", "=> sp::updates(")], "whole"),
    ("an incompatible server is blamed for a version it did not report", [
        (D, "min_wire_version: hello_min_wire_version }", "min_wire_version: i32::MAX }")], None),
    ("another server is blamed than the incompatible one", [
        (D, "CompatibilityError::ServerTooOld { address: self.address.clone(), max_wire_version: hello_max", "CompatibilityError::ServerTooOld { address: ServerAddress::Unix { path: String::new() }, max_wire_version: hello_max")], None),
    ("the start may add any server as the load balancer", [(W, "    &&& h.len() == 2 ==> h[1].op == (Op::Balancer { at: lowered(n, o.hosts@[0]@) })\n", "")], "whole"),
    ("a failed check is recorded as nothing", [
        (W, "        self.journal.note(Ghost(forgot(self.topology_description@)));\n        self.close(Ghost(was), Ghost(Op::Failed { at, failure: error@ }));\n",
         "        self.close(Ghost(was), Ghost(Op::Failed { at, failure: error@ }));\n")], None),
    ("a copy of the description is taken with no record", [(W, "        self.journal.note(Ghost(Event::Look));\n", "")], None),
    ("an operation is done and is not in the history", [(W, "            self.history.borrow_mut().push(done);\n", "")], None),
    ("the history leaves out what the host said", [(W, "let done = Done { op, said: said(&was.host, &self.host),", "let done = Done { op, said: seq![],")], None),
    # ---- the worker: every message is handled, once and in order ----
    ("a reply is dropped", [(W, "        let _ = self.topology_description.update(&mut self.host, sd);\n", "")], None),
    ("a failed check is dropped", [(W, "        let _ = self.topology_description.update(&mut self.host, description);\n", "")], None),
    ("a cluster time is dropped", [(W, "                self.advance_cluster_time(&to);\n", "")], None),
    ("a list of hosts is dropped", [(W, "                self.sync_hosts(hosts);\n", "")], None),
    # ---- clause 1: maxElectionId and maxSetVersion ----
    ("an equal tuple is stale", [
        (T, "server_election_id.compare(&topology_max_election_id).0),", "!topology_max_election_id.compare(&server_election_id).0),")], None),
    ("before 6.0 the election goes first", [
        (T, "topology_max_set_version > server_set_version\n                    || (topology_max_set_version == server_set_version && server_election_id.compare(&topology_max_election_id).0),",
         "server_election_id.compare(&topology_max_election_id).0,")], None),
    ("no primary is ever stale", [(T, "if self.is_stale_primary(server_description, Ghost(claim))? {", "if self.is_stale_primary(server_description, Ghost(claim))? && false {")], None),
    ("a stale primary's tuple is taken", [
        (T, "            // Stale primary.\n", "            // Stale primary.\n            self.take_newest(server_description, Ghost(claim))?;\n")], None),
    ("maxSetVersion goes down", [(T, "            if lower(self.max_set_version, server_set_version) {", "            if server_set_version.is_some() {")], None),
    ("maxElectionId is taken without a setVersion", [
        (T, "if server_set_version.is_some() && server_election_id.is_some() {", "if server_election_id.is_some() {")], None),
    ("a server is of version 6.0 from wire version 21 on", [(T, MODERN_TAKE, MODERN_TAKE.replace("17", "21"))], None),
    # ---- clause 2: at most one primary, and it is not stale ----
    ("a stale primary stays the primary", [
        (T, "            self.put(description);\n            self.record_primary_state();\n            return Ok(());\n", "            self.record_primary_state();\n            return Ok(());\n")], None),
    ("the primary before stays one", [(T, "        self.invalidate_others(host, &addresses, &server_description.address);\n", "")], None),
    ("a primary of another set stays listed", [(T, OTHER_SET, OTHER_SET.replace("            self.remove(&server_description.address);\n", ""))], None),
    # ---- the table of SDAM ----
    ("a standalone among several seeds makes the topology Single", [(T, "if self.single_seed {", "if true {")], None),
    ("a server that is no mongos stays in a sharded cluster", [
        (T, "                ServerType::Unknown | ServerType::Mongos => {}\n                _ => { self.remove(&server_description.address); }\n", "                _ => {}\n")], None),
    ("a mongos stays in a replica set", [
        (T, "                ServerType::Standalone | ServerType::Mongos => { self.remove(&server_description.address); }\n", "                ServerType::Standalone | ServerType::Mongos => {}\n")], None),
    ("the primary is lost and the topology keeps its type", [
        (T, "ServerType::Unknown | ServerType::RsGhost => { self.record_primary_state(); }", "ServerType::Unknown | ServerType::RsGhost => {}")], None),
    ("an outdated topologyVersion is taken", [(T, OLDER_TV, "")], None),
    ("a reply with the same topologyVersion is ignored", [(T, "new_tv.counter < existing_tv.counter", "new_tv.counter <= existing_tv.counter")], None),
    ("a counter of another process is compared", [(T, "existing_tv.process_id.compare(&new_tv.process_id).1 && ", "")], None),
    ("a direct connection to another set is kept", [(T, "matches!(self.topology_type, TopologyType::Single) && !matches_name", "false && !matches_name")], None),
    ("the compatibility error stays", [(T, "        self.compatibility_error = None;\n", "")], None),
    ("a server that the driver cannot talk to is found, and nothing is kept of it", [
        (T, "                self.compatibility_error = error_message;\n", "")], None),
    ("a server that is too new is compatible", [(D, "hello_min_wire_version > DRIVER_MAX_WIRE_VERSION", "false")], None),
    ("the passive members are not learned", [
        (D, "            if !parse_all(host, &reply.command_response.passives, &mut known, Ghost(a)) { return Err(Error::new(ErrorKind::InvalidAddress)); }\n", "")], None),
    ("a member known by another name stays listed", [
        (T, "        if server_description.invalid_me(host)? {\n            self.remove(&server_description.address);\n        }\n", "")], None),
    ("the greatest cluster time is not kept", [(T, "            if !(new.time > old_time.time || (new.time == old_time.time && new.increment > old_time.increment)) {\n                return;\n            }\n", "")], None),
    ("the hosts of an SRV record are added past srvMaxHosts", [(T, "if max > 0 && (max < have || max - have < new.len()) {", "if false {")], None),
    ("new hosts are drawn at random, and the first ones are taken", [
        (T, "                new = pick(&new, &picked);\n", "                let mut first: Vec<usize> = Vec::new();\n                while first.len() < picked.len()\n                    invariant first@.len() <= picked@.len() <= new@.len(), forall|q: int| 0 <= q < first@.len() ==> #[trigger] first@[q] == q,\n                    decreases picked@.len() - first@.len(),\n                { first.push(first.len()); }\n                new = pick(&new, &first);\n")], None),
    ("new hosts are drawn from another list than the one on record", [(T, "{ 0 }, Ghost(from));", "{ 0 }, Ghost(from.reverse()));")], None),
    ("a host that the SRV record drops stays", [(T, "        self.remove_unlisted(&addresses, &hosts);\n        let ghost kept", "        let ghost kept")], None),
    # ---- clause 3 and server selection ----
    ("a write may go to a secondary", [(V, "            ReadPreference::Primary => self.of_type(servers, ServerType::RsPrimary, Ghost(among)),", "            ReadPreference::Primary => self.of_type(servers, ServerType::RsSecondary, Ghost(among)),")], None),
    ("an operation without criteria goes to any server", [
        (W, "        let default = SelectionCriteria::ReadPreference(ReadPreference::Primary);", "        let default = SelectionCriteria::ReadPreference(ReadPreference::PrimaryPreferred { options: None });")], None),
    ("an incompatible topology is used", [(V, "    if let Some(error) = &topology_description.compatibility_error {\n        return Err(SelectionError::Incompatible(error.clone()));\n    }\n", "")], None),
    ("a server is chosen although all are deprioritized, and another was not", [
        (V, "if servers_matching_criteria.len() == 0 && some_deprioritized {", "if some_deprioritized {")], None),
    ("the deprioritized servers are not chosen when there is no other", [
        (V, "if servers_matching_criteria.len() == 0 && some_deprioritized {", "if false && some_deprioritized {")], None),
    ("maxStalenessSeconds is not checked against 90 seconds", [(V, "    let ninety = Duration::from_secs(90);", "    let ninety = Duration::from_secs(9);")], None),
    ("maxStalenessSeconds is not applied", [(V, "            if max_staleness.nanos > 0 {", "            if false {")], None),
    ("the heartbeat interval is not added to the staleness", [(V, "Some(y)) => x - y + heartbeat_frequency <=", "Some(y)) => x - y <=")], None),
    ("a server without a lastWriteDate is fresh", [(V, "- w as i128 + heartbeat_frequency <= max_staleness_ms, _ => false }", "- w as i128 + heartbeat_frequency <= max_staleness_ms, _ => true }")], None),
    ("the second tag set is never tried", [(V, "            if hit.len() > 0 {\n                return hit;\n            }\n", "            if i == 0 {\n                return hit;\n            }\n")], None),
    ("only the first tag of a set must match", [(D, "            if !ok { return false; }\n            i += 1;\n", "            if !ok { return false; }\n            return true;\n")], None),
    ("the latency window starts at the slowest server", [(V, "Some(if prev.nanos <= curr.nanos { prev } else { curr })", "Some(if prev.nanos <= curr.nanos { curr } else { prev })")], None),
    ("a server without a round-trip time is in the window", [(V, "                    None => matches!(s.server_type, ServerType::LoadBalancer),\n", "                    None => true,\n")], None),
    ("primaryPreferred ignores the primary", [(V, "                if primary.len() > 0 {\n", "                if false {\n")], None),
    # ---- the server types ----
    ("a hidden member is a secondary", [(H, "            if is(self.hidden) {\n                ServerType::RsOther\n            } else if", "            if")], None),
    ("a ghost is a standalone", [(H, "        } else if is(self.is_replica_set) {\n            ServerType::RsGhost\n", "")], None),
    ("a server that is not ok to be anything is a primary", [(H, "            } else {\n                ServerType::RsOther\n            }\n        } else if", "            } else {\n                ServerType::RsPrimary\n            }\n        } else if")], None),
    # ---- the fixes: upstream's code, and another fix ----
    ("F1: setVersion goes before electionId at any version, as at the pin", [(T, MODERN_STALE, "")], None),
    ("F1: the tuple of a 6.0 server is taken by halves, as at the pin", [(T, MODERN_TAKE, MODERN_TAKE.replace("max_wire_version >= 17", "false"))], None),
    ("F1, fixed in another way: the versions are compared first", [
        (T, "            return Ok(older || (same && lower(server_set_version, self.max_set_version)));",
         "            let behind = lower(server_set_version, self.max_set_version);\n            return Ok(if behind { older || same } else { older });")], "ok"),
    ("F2: a primary that became a secondary leaves the topology WithPrimary, as at the pin", [(T, F2, "")], None),
    ("F2, fixed in another way: the type is set in place", [
        (T, F2, "        self.topology_type = if self.primary().is_none() { TopologyType::ReplicaSetNoPrimary } else { TopologyType::ReplicaSetWithPrimary };\n")], "ok"),
    ("F3: the session timeout overflows, as at the pin", [(D, F3, "Some(Duration::from_secs(timeout * 60))")], None),
    ("F3, fixed in another way: checked_mul", [
        (D, F3, "Some(Duration::from_secs(match timeout.checked_mul(60) { Some(s) => s, None => u64::MAX }))")], "ok"),
    ("F4: the lag is computed in 64 bits, as at the pin", [(V, LAG, "Some((u - w) as i128)")], None),
    ("F4: the staleness without a primary is computed in 64 bits, as at the pin", [(V, "max_write_date as i128 - w as i128 + heartbeat_frequency", "(max_write_date - w) as i128 + heartbeat_frequency")], None),
    ("F4, fixed in another way: the comparison is turned round", [
        (V, "Some(y)) => x - y + heartbeat_frequency <= max_staleness_ms", "Some(y)) => x + heartbeat_frequency <= max_staleness_ms + y")], "ok"),
    ("F6: a seed is filed under the address as it was given, as at the pin", [(T, F6, F6.replace("description.address.clone()", "options.hosts[i].clone()"))], None),
    ("F6, fixed in another way: the seed is put in lower case first", [
        (T, "            let description = ServerDescription::new(host, &options.hosts[i]);\n", "            let seed = ServerDescription::new(host, &options.hosts[i]);\n            let description = ServerDescription { address: seed.address.clone(), ..seed };\n")], "ok"),
    ("F7: `ismaster` counts beside `isWritablePrimary: false`, as at the pin", [(H, F7, "let is_primary = is(self.is_writable_primary) || is(self.is_master);")], None),
    ("F7, fixed in another way: `ismaster` only if the other is missing", [
        (H, F7, "let is_primary = is(self.is_writable_primary) || (self.is_writable_primary.is_none() && is(self.is_master));")], "ok"),
    # ---- the views and the claim ----
    ("the claim forgets that the operations were done in order", [
        (X, "        // what holds of the worker alone (`theorem_client`)\n        all_done(st[0].fixed(), st.last().history@@),\n", "        // what holds of the worker alone (`theorem_client`)\n")], "whole"),
    ("the claim forgets that maxElectionId and maxSetVersion never go down", [
        (X, "        st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,\n        forall|c: int| 0 <= c < st.len() - 1 ==> #[trigger] grew(st, c),\n", "        st.last().history@@.len() == st[0].history@@.len() + st.len() - 1,\n")], "whole"),
    ("the claim speaks of elections only at the start", [
        (X, "clauses 2 and 3 in terms of tuples\n        forall|k: int| 0 <= k < worlds.len() ==> writes_follow_elections(g, #[trigger] worlds[k]) && client_safe(client_in(worlds[k])),",
         "clauses 2 and 3 in terms of tuples\n        forall|k: int| 0 <= k < worlds.len() ==> (writes_follow_elections(g, #[trigger] worlds[k]) || k > 0) && client_safe(client_in(worlds[k])),")], "whole"),
    ("the run may be a behavior that ends in another state than the worker's", [(X, "    &&& client_in(worlds.last()) == last\n", "")], "whole"),
    ("the claim forgets what an operation does", [
        (W, "    &&& forall|k: int| 0 <= k < h.len() ==> does(f, #[trigger] before(h, k), h[k].op, h[k].said, h[k].left)\n", "")], "whole"),
    ("the claim forgets that a selection goes by a copy that was taken", [(W, "    &&& forall|k: int| 0 <= k < h.len() ==> went_by(#[trigger] h.take(k), h[k].op)\n", "")], "whole"),
    ("the claim forgets which copy a selection goes by", [(W, "by < looked(h).len() && looked(h)[by as int] == shown }", "by < looked(h).len() }")], "whole"),
    ("the looks in the log need not show the copies", [
        (W, "    looks.len() == copies.len() && forall|i: int| 0 <= i < looks.len() ==> saw(#[trigger] looks[i], copies[i])\n", "    looks.len() == copies.len()\n")], "whole"),
    ("the claim forgets what a reply does", [
        (W, "sp::updates(f.names, t, at, sp::replied(f.names, hello, rtt, updated), u),", "true,")], "whole"),
    ("the claim forgets which servers may be chosen", [
        (W, "(is_set(t) ==> staleness_ok(criteria, f.limits)) && choices.contains(a) && servers.contains(a),", "(is_set(t) ==> staleness_ok(criteria, f.limits)) && servers.contains(a),")], "whole"),
    ("the claim lets a selection find nothing at any time", [
        (W, "(is_set(t) ==> staleness_ok(criteria, f.limits)) && choices.disjoint(servers),", "(is_set(t) ==> staleness_ok(criteria, f.limits)),")], "whole"),
    ("the claim forgets that a message was handled as what it is", [
        (W, "            UpdateMessage::ServerError { address, error } => op == (Op::Failed { at: lowered(n, address@), failure: error@ }),", "            UpdateMessage::ServerError { address, error } => true,")], "in published"),
    ("a reply is viewed without its electionId", [(H, "            election_id: id(r.election_id),\n", "            election_id: None,\n")], "whole"),
    ("a reply is viewed without its setVersion", [(H, "            set_version: whole_number(r.set_version),\n", "            set_version: None,\n")], "whole"),
    ("a reply is viewed without `ismaster`", [(H, "            is_master: r.is_master,\n", "            is_master: None,\n")], "whole"),
    ("a reply is viewed with its arbiters as passive members", [(H, "            arbiters: list(r.arbiters),\n", "            arbiters: list(r.passives),\n")], "in published"),
    ("the description is viewed without maxElectionId", [
        (T, "newest: Tuple { election: id(self.max_election_id), version: whole_number(self.max_set_version) },", "newest: Tuple { election: None, version: whole_number(self.max_set_version) },")], "whole"),
    ("the description is viewed as compatible", [(T, "            incompatible: blame(self.compatibility_error),\n", "            incompatible: None,\n")], "whole"),
    ("a server is viewed without what it answered", [
        (D, "answer: match self.reply { Ok(None) => Answer::Nothing, Ok(Some(r)) => Answer::Hello(r@), Err(e) => Answer::Failed(e@) },", "answer: Answer::Nothing,")], "whole"),
    ("a preference is viewed without its tag sets", [
        (V, "tag_sets: match self.options_spec() { Some(o) => match o.tag_sets { Some(t) => Some(sets(t@)), None => None }, None => None },", "tag_sets: None,")], "whole"),
    ("the state match leaves out the primaries", [
        (W, "            primaries: primaries(self.topology_description@), // [code]\n", "            primaries: self.journal.state().primaries, // [code]\n")], "in published"),
    ("a reply that arrives is not compared with the log", [
        (X, "    open spec fn reads(&self, cfg: Replicas, i: int, e: Entry<S>, w: Msg) -> bool { e matches Entry::Recv(_, m) && m == w }", "    open spec fn reads(&self, cfg: Replicas, i: int, e: Entry<S>, w: Msg) -> bool { e is Recv }")], "whole"),
    ("the history lets new hosts be taken without a draw", [(W, " && sp::by_lot(t, hosts, f.max_hosts, said, u),", ",")], "whole"),
    ("an error is viewed as what a check reported, whatever it is", [(Y, "                ErrorKind::InvalidAddress => Cause::BadName,\n", "                ErrorKind::InvalidAddress => Cause::Reported { error: 0 },\n")], "whole"),
    ("a compatibility error is viewed without its server", [(D, "ServerTooOld { address, max_wire_version } => Blame { at: address@,", "ServerTooOld { address, max_wire_version } => Blame { at: arbitrary(),")], "whole"),
    ("a second reading of the clock is not on the host's record", [
        (Y, "self.told() == old(self).told().push(Told::Time(r as int)), self", "(self.told() == old(self).told() || self.told() == old(self).told().push(Told::Time(r as int))), self")], "whole"),
    ("the host does not count how often it is asked about a name", [
        (Y, "self.told() == old(self).told(), self.questions() == old(self).questions() + 1,\n            r@ ==", "self.told() == old(self).told(),\n            r@ ==")], "whole"),
    ("the claim forgets how often an operation may ask the host", [
        (W, "        &&& self.host.questions() <= old.host.questions() + sp::most_questions(old.topology_description@, names_given(op))\n", "")], "whole"),
    ("the specification lets an operation ask the host any number of times", [
        (M + "table.rs", "{ 6 + 2 * t.servers.dom().len() + 3 * names }", "{ arbitrary() }")], "whole"),
    ("the host promises that every name parses", [(Y, "None => (self.names().parse)(s@) is None };", "None => false };")], "whole"),
    ("the host promises nothing of the positions it picks", [
        (Y, ",\n            forall|i: int, j: int| 0 <= i < j < r@.len() ==> #[trigger] r@[i] != #[trigger] r@[j];", ";")], "whole"),
    ("the worker asks for more: a reply with a set name", [
        (W, "    pub fn update_server(&mut self, address: &ServerAddress, reply: HelloReply, average_rtt: Duration)\n        requires old(self).inv(),",
         "    pub fn update_server(&mut self, address: &ServerAddress, reply: HelloReply, average_rtt: Duration)\n        requires old(self).inv(), reply.command_response.set_name is Some,")], "whole"),
    # ---- the gates ----
    ("a function of the port is not verified", [
        (T, "\nverus! {\n", "\npub fn first(d: &TopologyDescription) -> &ServerDescription { &d.servers.entries[0].1 }\n\nverus! {\n")], "gate"),
    ("the port implements a trait, and no contract speaks of it", [
        (Y, "pub open spec fn nanos(", "impl Default for Duration {\n    fn default() -> Self { Duration { nanos: 1 } }\n}\n\npub open spec fn nanos(")], "gate"),
    ("the port asks its surroundings for one thing more", [
        (V, "    fn increment_operation_count(&self);\n", "    fn increment_operation_count(&self);\n    fn is_full(&self) -> bool { false }\n")], "gate"),
    # ---- the model ----
    ("the model lets any claim be trusted", [(M + "elections.rs", "claim_of(hello) is Some && !stale(claim_of(hello)->0, s.newest)", "claim_of(hello) is Some")], "whole"),
    ("the model lets a write go to any server", [(M + "elections.rs", "Event::Write { to, by } => by < s.looks.len() && (s.looks[by as int].is_set ==> s.looks[by as int].primaries.contains_key(to)),", "Event::Write { to, by } => by < s.looks.len(),")], "whole"),
    ("the model lets a write go only to the primary held when it is sent", [
        (M + "elections.rs", "Event::Write { to, by } => by < s.looks.len() && (s.looks[by as int].is_set ==> s.looks[by as int].primaries.contains_key(to)),", "Event::Write { to, by } => by < s.looks.len() && (s.is_set ==> s.primaries.contains_key(to)),")], "whole"),
    ("the model lets a write go by no look", [
        (M + "elections.rs", "Event::Write { to, by } => by < s.looks.len() && (s.looks", "Event::Write { to, by } => (s.looks")], "whole"),
    ("a look of the model does not see the primaries", [(M + "elections.rs", "Look { is_set: s.is_set, primaries: s.primaries, heard", "Look { is_set: s.is_set, primaries: Map::empty(), heard")], "whole"),
    ("a look of the model counts no claims", [(M + "elections.rs", "primaries: s.primaries, heard: s.trusted.len() }", "primaries: s.primaries, heard: 0 }")], "whole"),
    ("the example of a late write has the write go to the later primary", [(M + "elections.rs", "run[6].writes[1].to == a && run[6].writes[1].heard == 1", "run[6].writes[1].to == b && run[6].writes[1].heard == 1")], "whole"),
    ("assert(false) at the end of late_write", [(M + "elections.rs", "    assert(s6.trusted =~= seq![claim_of(ha)->0, claim_of(hb)->0]);\n", "    assert(s6.trusted =~= seq![claim_of(ha)->0, claim_of(hb)->0]);\n    assert(false);\n")], "whole"),
    ("a write counts as if its operation had heard all that is trusted now", [(M + "elections.rs", "claim: l.primaries[to], heard: l.heard }", "claim: l.primaries[to], heard: s.trusted.len() }")], "whole"),
    # ---- the exceptions of clauses 2 and 3: without them the clauses are false ----
    ("clause 2 with no exception for what comes after a setVersion alone", [(M + "elections.rs", "    cs.len() > 0 && newest_of(cs.drop_last()).version is Some && newest_of(cs.drop_last()).election is None\n", "    false\n")], "whole"),
    ("clause 2 with no exception for half a tuple", [
        (M + "elections.rs", "        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && (!whole(c.tuple) || after_half(s.trusted))\n        &&& !c.modern && whole(c.tuple) && !after_half(s.trusted) ==> s.newest == c.tuple\n    }\n}\n",
         "        &&& !below(c.modern, c.tuple, s.newest) || !c.modern && after_half(s.trusted)\n        &&& !c.modern && whole(c.tuple) && !after_half(s.trusted) ==> s.newest == c.tuple\n    }\n}\n")], "whole"),
    ("clause 3 by pairs across a primary of the other kind", [
        (M + "elections.rs", "{ forall|j: int| k <= j < heard ==> (#[trigger] cs[j]).modern == cs[k].modern }", "{ cs[heard - 1].modern == cs[k].modern }")], "whole"),
    ("clause 3 by pairs for half a tuple from before 6.0", [(M + "elections.rs", "one_kind(s.trusted, k, heard) && compared(c) && compared(x) ==> !below(c.modern, x.tuple, c.tuple)\n        &&& settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) ==> !older_election(x.tuple.election, c.tuple.election)\n    }\n}\n",
        "one_kind(s.trusted, k, heard) && compared(c) ==> !below(c.modern, x.tuple, c.tuple)\n        &&& settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) ==> !older_election(x.tuple.election, c.tuple.election)\n    }\n}\n")], "whole"),
    ("clause 3 by electionId for half a tuple from before 6.0", [(M + "elections.rs", "        &&& settled(s.trusted, k, heard) && (forall|j: int| k <= j < heard ==> compared(#[trigger] s.trusted[j])) ==> !older_election(x.tuple.election, c.tuple.election)\n    }\n}\n",
        "        &&& settled(s.trusted, k, heard) ==> !older_election(x.tuple.election, c.tuple.election)\n    }\n}\n")], "whole"),
    ("clause 3 by elections whatever a primary from before 6.0 reports", [(M + "elections.rs", "!cs[j].modern && lower_version(cs[j - 1].tuple.version, cs[j].tuple.version) && older_election(cs[j].tuple.election, cs[j - 1].tuple.election)\n", "false\n")], "whole"),
    ("clause 3 by elections as if the last primary before the write did not count", [(M + "elections.rs", "{ forall|j: int| k < j < heard ==> !#[trigger] goes_back(cs, j) }", "{ forall|j: int| k < j < heard - 1 ==> !#[trigger] goes_back(cs, j) }")], "whole"),
    ("clause 3 by elections as if no primary of a mixed set were from before 6.0", [(M + "elections.rs", "    !cs[j].modern && lower_version(cs[j - 1].tuple.version,", "    !cs[j].modern && !cs[j - 1].modern && lower_version(cs[j - 1].tuple.version,")], "whole"),
    ("the example of a new configuration has the second write go to the later primary", [(M + "elections.rs", "run[6].writes[1].to == a && run[6].writes[1].heard == 2", "run[6].writes[1].to == b && run[6].writes[1].heard == 2")], "whole"),
    ("the example of a new configuration has it reported by a primary from 6.0 on", [(M + "elections.rs", "claim_of(hb) is Some, !claim_of(ha)->0.modern,\n        older_election(", "claim_of(hb) is Some, claim_of(ha)->0.modern,\n        older_election(")], "whole"),
    ("the example of a new configuration has none", [(M + "elections.rs", "        lower_version(claim_of(hb)->0.tuple.version, claim_of(ha)->0.tuple.version),\n", "        claim_of(hb)->0.tuple.version == claim_of(ha)->0.tuple.version, whole(claim_of(ha)->0.tuple), whole(claim_of(hb)->0.tuple),\n")], "whole"),
    ("the example of half tuples has whole ones", [(M + "elections.rs", "whole(claim_of(ha)->0.tuple), claim_of(hc)->0.tuple.election is None,", "whole(claim_of(ha)->0.tuple), whole(claim_of(hc)->0.tuple),")], "whole"),
    ("assert(false) at the end of reconfigured_write", [(M + "elections.rs", "    holds_is_safe(s6);\n    seq![client_start(), s1, s2, s3, s4, s5, s6]\n", "    holds_is_safe(s6);\n    assert(false);\n    seq![client_start(), s1, s2, s3, s4, s5, s6]\n")], "whole"),
    ("assert(false) at the end of half_tuples", [(M + "elections.rs", "    seq![client_start(), s1, s2, s3]\n", "    assert(false);\n    seq![client_start(), s1, s2, s3]\n")], "whole"),
    ("the model lets the primary before stay one", [(M + "elections.rs", "primaries: Map::empty().insert(at, c).restrict(keeps)", "primaries: s.primaries.insert(at, c).restrict(keeps)")], "whole"),
    ("the model lets a member claim an election it did not win", [(M + "elections.rs", "Event::Answer { at, hello } => tells(ids, m, hello),", "Event::Answer { at, hello } => true,")], "whole"),
    ("the model lets a reply come from nowhere", [(M + "system.rs", "    &&& e matches Event::Hear { at, hello, .. } ==> w.net.contains(Msg::Hello { at, hello })\n", "")], "whole"),
    ("the model lets electionIds repeat", [(M + "system.rs", "s < t ==> #[trigger] (g.ids)(s) < #[trigger] (g.ids)(t)", "s < t ==> #[trigger] (g.ids)(s) <= #[trigger] (g.ids)(t)")], "whole"),
    # ---- the theorems the claim rests on (top.txt) ----
    ("the runs are not shown to be one behavior", [(X, "    let sched = gx::theorem_exec_run::<S, Wire>(Wire, g, runs);\n", "    let sched = arbitrary::<Seq<int>>();\n")], None),
    ("the worlds are not shown to have the invariant", [(X, "    lemma_ds_at_props::<S>(g, logs, sched, k);\n", "")], None),
    ("the last world is not tied to the logs", [(X, "    lemma_ds_at_props::<S>(g, logs, sched, sched.len() as int);\n", "")], None),
    ("the safety of the model is not used", [(X, "    world_is_safe(g, ds_at::<S>(g, logs, sched, k));\n", "")], None),
    ("the safety of the client is not used", [(X, "    holds_is_safe(w.journal.state());\n", "")], None),
    ("the description is not tied to the state", [(X, "{ no_stale_primary_in(t, w.journal.state(), a); }", "{ }")], None),
] + [
    (f"assert(false) at the end of {name}", [(P + "exec_bridge.rs" if "stated" not in name else P + "published.rs", old, old + "    assert(false);\n")], None)
    for name, old in [
        ("theorem_exec_sdam", "    theorem_client(g, st);\n"),
        ("run_is_a_world", "    assert(worlds.last() == worlds[sched.len() as int]);\n"),
        ("theorem_stated", "    let worlds = theorem_exec_sdam(g, st, runs);\n"),
        ("operations_stated", "    reveal(grew);\n"),
        ("theorem_client", "        server_is_not_stale(st[c], a);\n    }\n"),
    ]
] + [
    (f"assert(false) at the end of {name}", [(P + file, old, old + FALSE if after else FALSE + old)], None)
    for name, file, old, after in [
        ("run_client", "exec_bridge.rs", "    (w, Ghost(st))\n", False),
        ("done", "exec_bridge.rs", "            let r = w.select_server(&held[by], Ghost(by as nat), criteria.as_ref(), &servers, deprioritized.as_ref());\n", True),
        ("Worker::initialize", "worker.rs", "        if matches!(options.load_balanced, Some(true)) && options.hosts.len() > 0 {\n", False),
        ("Worker::update_server", "worker.rs", "        self.close(Ghost(was), Ghost(hello_op(was.host.names(), address@, hello, average_rtt, updated)));\n", True),
        ("Worker::mark_server_as_unknown", "worker.rs", "        self.close(Ghost(was), Ghost(Op::Failed { at, failure: error@ }));\n", True),
        ("Worker::start", "worker.rs", "        proof { assert(all.take(all.len() as int) =~= all); }\n", True),
        ("Worker::sync_hosts", "worker.rs", "        self.close(Ghost(was), Ghost(Op::Hosts { hosts: wanted }));\n", True),
        ("Worker::advance_cluster_time", "worker.rs", "        self.close(Ghost(was), Ghost(Op::ClusterTime { time: to@ }));\n", True),
        ("Worker::observe_latest", "worker.rs", "        self.close(Ghost(was), Ghost(Op::Look));\n", True),
        ("Worker::select_server", "worker.rs", "        self.close(Ghost(was), Ghost(op));\n        r\n", False),
        ("TopologyDescription::update", "topology.rs", "        // Record any compatibility error.\n", False),
        ("attempt_to_select_server", "server_selection.rs", "    let ghost picked = in_window_servers@[selected as int];\n", True),
    ]
] + ROUND_1 + ROUND_2 + ROUND_3 + ROUND_4 + COPIES
