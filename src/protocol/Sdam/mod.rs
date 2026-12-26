//! Server discovery and monitoring for a MongoDB replica set.
//! - `hello`: what a server says of itself, and its type;
//! - `elections`: the model. Members win elections and answer; the client trusts, forgets, and sends writes;
//! - `table`: how the standard updates the topology description, as a function;
//! - `select`: which servers the standard allows for an operation;
//! - `link`: the table is an implementation of the model's client;
//! - `system`: the client and the members together.
pub mod hello;
pub mod elections;
pub mod table;
pub mod select;
pub mod link;
//pub mod system;
