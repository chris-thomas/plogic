//! Interned atoms. Ids are stable for the life of the thread; a few common atoms have fixed ids.
use crate::fxhash::Map;
use std::cell::RefCell;
use std::rc::Rc;

pub type Atom = u32;

struct Table {
    names: Vec<Rc<str>>,
    ids: Map<Rc<str>, Atom>,
}

/// Atoms with fixed ids, in the order `PREDEFINED` lists them.
pub const NIL: Atom = 0;
pub const DOT: Atom = 1;
pub const TRUE: Atom = 2;
pub const FAIL: Atom = 3;
pub const COMMA: Atom = 4;
pub const SEMI: Atom = 5;
pub const ARROW: Atom = 6;
pub const NOT: Atom = 7;
pub const CUT: Atom = 8;
pub const NECK: Atom = 9;
pub const CURLY: Atom = 10;
pub const MINUS: Atom = 11;
pub const PLUS: Atom = 12;
pub const CALL: Atom = 13;
pub const FALSE: Atom = 14;
pub const FINDALL: Atom = 15;
pub const CATCH: Atom = 16;
pub const THROW: Atom = 17;
pub const ERROR: Atom = 18;
pub const CONTEXT: Atom = 19;
pub const SLASH: Atom = 20;
pub const VAR: Atom = 21; // '$VAR'
pub const QUERY: Atom = 22; // ?-
pub const EMPTY: Atom = 23; // ''
pub const BAR: Atom = 24; // '|'
// arithmetic functions
pub const STAR: Atom = 25; // *
pub const INTDIV: Atom = 26; // //
pub const MOD: Atom = 27; // mod
pub const REM: Atom = 28; // rem
pub const CARET: Atom = 29; // ^
pub const POW: Atom = 30; // **
pub const MIN: Atom = 31; // min
pub const MAX: Atom = 32; // max
pub const GCD: Atom = 33; // gcd
pub const ABS: Atom = 34; // abs
pub const SIGN: Atom = 35; // sign
pub const MSB: Atom = 36; // msb
pub const TRUNCATE: Atom = 37; // truncate
pub const INTEGER: Atom = 38; // integer
pub const FLOAT: Atom = 39; // float

const PREDEFINED: &[&str] = &[
    "[]", ".", "true", "fail", ",", ";", "->", "\\+", "!", ":-", "{}", "-", "+", "call", "false", "findall",
    "catch", "throw", "error", "context", "/", "$VAR", "?-", "", "|", "*", "//", "mod", "rem", "^", "**", "min", "max",
    "gcd", "abs", "sign", "msb", "truncate", "integer", "float",
];

thread_local! {
    static TABLE: RefCell<Table> = RefCell::new({
        let mut t = Table { names: Vec::new(), ids: Map::default() };
        for s in PREDEFINED {
            let r: Rc<str> = Rc::from(*s);
            t.ids.insert(r.clone(), t.names.len() as Atom);
            t.names.push(r);
        }
        t
    });
}

/// The atom named `s`.
pub fn atom(s: &str) -> Atom {
    TABLE.with(|t| {
        let mut t = t.borrow_mut();
        if let Some(&a) = t.ids.get(s) {
            return a;
        }
        let r: Rc<str> = Rc::from(s);
        let a = t.names.len() as Atom;
        t.ids.insert(r.clone(), a);
        t.names.push(r);
        a
    })
}

/// The name of atom `a`.
pub fn name(a: Atom) -> Rc<str> {
    TABLE.with(|t| t.borrow().names[a as usize].clone())
}
