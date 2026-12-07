//! Rust core for plogic: both engines (Prolog and Datalog mode), and the Python bindings.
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

/// Run `f`, first switching to a new 4 MiB stack segment if less than 256 KiB of the current one
/// is left. Recursive functions (the parser, the writer, the Python conversions) call this at each
/// level, so deeply nested terms don't overflow the host thread's stack, whatever its size (1 MiB
/// on Windows, often less in Python threads).
#[inline]
pub fn grow<R>(f: impl FnOnce() -> R) -> R {
    stacker::maybe_grow(256 * 1024, 4 * 1024 * 1024, f)
}
