# MongoDB Rust driver, server discovery, ported for ReFlex

The mongo-rust-driver case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of how [the driver at fcbb705d](https://github.com/mongodb/mongo-rust-driver/tree/fcbb705d31df5394f0dd4136de44c9292ded8117/driver/src/sdam)
  keeps its view of a deployment, and of how it selects a server;
- a specification: MongoDB's published rules as functions, and a model of a client and of a replica set that elects primaries;
- the proofs, scripts and evidence.

**What is verified.** For any replies, in any order, late or repeated:
- the greatest (electionId, setVersion) that the driver has trusted never goes down, in the order that fits the primary's version;
- a server below it is not held to be the primary, with one exception before MongoDB 6.0 that the standard itself makes;
- in a replica set, an operation that asks for the primary, as the driver's writes do, is given only the server that was held to be the
  primary when the operation looked. An operation first takes a copy of the driver's view (it looks), and then chooses by the copy;
- a write never goes to the primary of an earlier election than one whose claim was trusted before the operation looked, or than the write
  of an operation that looked before. This holds if every server is MongoDB 6.0 or later, tells the truth about itself and stays at its
  address, the members of the set are fixed, and electionIds grow with the term.

**What this leaves open.** If the driver hears of a newer primary between an operation's look and its write, the write can still go to the
old one. That is so in the driver, and the standard allows it. And for a client that has ever trusted a primary from before 6.0 the last claim is not
made, not even after an upgrade. While both kinds are primaries in turn, the standard itself does not ensure it.

The port carries six fixes, so this is a claim about the corrected port, not about upstream as it stands. The specification has not been
reviewed by a person. The [property map](docs/ghost-log/sdam/property-map.md) and the
[specification](docs/ghost-log/sdam/spec.md) have the claim in full, with its assumptions and omissions.

Start with the [case documentation](docs/ghost-log/sdam/README.md).

## Verify

This repository is a submodule of reflex at `cases/mongo-rust-driver-ported`. The proofs use ReFlex's framework
(`src/protocol/ghost_log_*.rs`) and its review tools from the reflex checkout around them, so run everything from there. Use the latest
stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/mongo-rust-driver-ported/scripts/sdam/check.sh
cases/mongo-rust-driver-ported/scripts/sdam/diff.sh
cases/mongo-rust-driver-ported/scripts/sdam/port_diff.sh
cases/mongo-rust-driver-ported/scripts/sdam/recovery.sh
python3 cases/mongo-rust-driver-ported/scripts/sdam/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks. `check.sh` also runs reflex's ghost-field and
I/O-boundary lints on it.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/sdam/` are adapted from the MongoDB Rust driver and stay under
its license, Apache-2.0 ([`LICENSE`](src/ports/sdam/LICENSE)). Each of them says that it was changed.
