//! Rust core for plogic (work in progress: atoms, terms and errors so far).
pub mod atoms;
pub mod fxhash;
pub mod error;
pub mod term;
pub mod reader;
pub mod writer;
pub mod arith;
pub mod solver;
pub mod tabling;
pub mod builtins;
pub mod database;
pub mod text;
pub mod engine;
pub mod datalog;

#[cfg(feature = "python")]
mod py;
