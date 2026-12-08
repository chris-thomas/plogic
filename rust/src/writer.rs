//! Canonical output, matching SWI-Prolog `writeq` (a port of writer.py). Unbound variables print as `_`.
use crate::atoms::{self, CURLY, DOT, NIL, VAR};
use crate::reader::{infix_op, is_solo, is_symbol_char, prefix_op};
use crate::term::{Store, Term};

fn plain(name: &str) -> bool {
    let mut cs = name.chars();
    let first = match cs.clone().next() {
        None => return false,
        Some(c) => c,
    };
    if first.is_lowercase() && first.is_alphabetic() {
        return name.chars().all(|c| c.is_alphanumeric() || c == '_');
    }
    if matches!(name, "[]" | "!" | ";" | "{}") {
        return true;
    }
    if name.chars().count() == 1 && is_solo(first) {
        return true;
    }
    let _ = cs.next();
    name.chars().all(is_symbol_char) && !name.starts_with("/*") && name != "."
}

/// Escape `c` inside a quoted atom (`quote` = `'`) or string (`quote` = `"`), as SWI-Prolog writes it.
fn esc(c: char, quote: char, out: &mut String) {
    match c {
        '\\' => out.push_str("\\\\"),
        q if q == quote => {
            out.push('\\');
            out.push(q)
        }
        '\n' => out.push_str("\\n"),
        '\t' => out.push_str("\\t"),
        '\r' => out.push_str("\\r"),
        '\0' => out.push_str("\\0\\"),
        '\x07' => out.push_str("\\a"),
        '\x08' => out.push_str("\\b"),
        '\x0c' => out.push_str("\\f"),
        '\x0b' => out.push_str("\\v"),
        c if (c as u32) < 32 || (127..160).contains(&(c as u32)) => out.push_str(&format!("\\x{:X}\\", c as u32)),
        c => out.push(c),
    }
}

pub fn fmt_atom(name: &str, quoted: bool) -> String {
    if !quoted || plain(name) {
        return name.to_string();
    }
    let mut s = String::from("'");
    for c in name.chars() {
        esc(c, '\'', &mut s);
    }
    s.push('\'');
    s
}

/// A string's text: as written (`write`), or in double quotes with escapes (`writeq`).
pub fn fmt_string(text: &str, quoted: bool) -> String {
    if !quoted {
        return text.to_string();
    }
    let mut s = String::from("\"");
    for c in text.chars() {
        esc(c, '"', &mut s);
    }
    s.push('"');
    s
}

/// SWI-Prolog's float text: shortest round-trip digits, in fixed notation unless the decimal
/// exponent is below -4 or more than three zeros would follow the digits.
pub fn fmt_float(x: f64) -> String {
    if x.is_nan() {
        return "1.5NaN".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "1.0Inf".into() } else { "-1.0Inf".into() };
    }
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if x == 0.0 {
        return format!("{}0.0", sign);
    }
    // Shortest round-trip digit count; then the exact value correctly rounded (half to even) to that
    // many digits, as Python's repr chooses between equally short candidates.
    let short = format!("{:e}", x.abs()); // e.g. 1.2345e-5
    let ndig = short.split_once('e').unwrap().0.chars().filter(|c| c.is_ascii_digit()).count();
    let exact = format!("{:.*e}", ndig - 1, x.abs());
    let e = if exact.parse::<f64>().ok() == Some(x.abs()) { exact } else { short };
    let (mant, exp) = e.split_once('e').unwrap();
    let exp: i64 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let digits = digits.trim_end_matches('0').to_string();
    let digits = if digits.is_empty() { "0".to_string() } else { digits };
    let nd = digits.len() as i64;
    let decpt = exp + 1;
    if decpt < -3 || decpt - nd > 3 {
        let e = decpt - 1;
        let rest = if nd > 1 { &digits[1..] } else { "0" };
        return format!("{}{}.{}e{}{:02}", sign, &digits[..1], rest, if e >= 0 { "+" } else { "-" }, e.abs());
    }
    if decpt <= 0 {
        return format!("{}0.{}{}", sign, "0".repeat((-decpt) as usize), digits);
    }
    if decpt >= nd {
        return format!("{}{}{}.0", sign, digits, "0".repeat((decpt - nd) as usize));
    }
    format!("{}{}.{}", sign, &digits[..decpt as usize], &digits[decpt as usize..])
}

pub fn int_text(t: &Term) -> String {
    match t {
        Term::Int(i) => i.to_string(),
        Term::Big(b) => b.to_string(),
        _ => String::new(),
    }
}

fn is_op_atom(t: &Term) -> bool {
    match t {
        Term::Atom(a) => {
            let n = atoms::name(*a);
            infix_op(&n).is_some() || prefix_op(&n).is_some() || &*n == "."
        }
        _ => false,
    }
}

fn is_neg(t: &Term) -> bool {
    match t {
        Term::Int(i) => *i < 0,
        Term::Big(b) => b.sign() == num_bigint::Sign::Minus,
        Term::Float(f) => *f < 0.0 || f.is_sign_negative(),
        _ => false,
    }
}

struct W<'a> {
    store: &'a Store,
    /// Source names of template variables (`Arg(i)`), for `fmt_names`; others print as `_`.
    names: &'a [(String, u32)],
    quoted: bool,
    out: Vec<String>,
    depth: usize,
}

fn last_char(out: &[String]) -> Option<char> {
    out.last().and_then(|s| s.chars().last())
}

impl<'a> W<'a> {
    fn emit(&mut self, s: String) {
        if !self.out.is_empty() && !s.is_empty() {
            if let Some(prev) = last_char(&self.out) {
                let s0 = s.chars().next().unwrap();
                let word = |c: char| c.is_alphanumeric() || c == '_';
                if (is_symbol_char(prev) && is_symbol_char(s0)) || (word(prev) && word(s0)) || (prev == ',' && s == "|") {
                    self.out.push(" ".into());
                }
            }
        }
        self.out.push(s);
    }

    fn atom(&mut self, a: u32) {
        let s = fmt_atom(&atoms::name(a), self.quoted);
        self.emit(s);
    }

    fn write(&mut self, t: &Term, maxp: u32, oparg: bool) {
        crate::grow(|| self.write_level(t, maxp, oparg))
    }

    fn write_level(&mut self, t: &Term, maxp: u32, oparg: bool) {
        let t = self.store.dr(t);
        match &t {
            Term::Arg(i) => {
                let n = self.names.iter().find(|(_, j)| j == i).map(|(n, _)| n.clone());
                self.emit(n.unwrap_or_else(|| "_".into()))
            }
            Term::Var(_) => self.emit("_".into()),
            Term::Int(_) | Term::Big(_) => self.emit(int_text(&t)),
            Term::Float(f) => self.emit(fmt_float(*f)),
            Term::Str(s) => self.emit(fmt_string(s, self.quoted)),
            Term::Atom(a) => {
                if oparg && is_op_atom(&t) {
                    self.out.push("(".into());
                    self.atom(*a);
                    self.out.push(")".into());
                } else {
                    self.atom(*a)
                }
            }
            Term::Cmp(c) => {
                self.depth += 1;
                if self.depth > 20_000 {
                    // too deep to print safely; keep the text short
                    self.emit("...".into());
                    self.depth -= 1;
                    return;
                }
                self.compound(&t, c, maxp);
                self.depth -= 1;
            }
        }
    }

    fn compound(&mut self, t: &Term, c: &crate::term::Cmp, maxp: u32) {
        let name = atoms::name(c.name);
        let args = &c.args;
        if c.name == DOT && args.len() == 2 {
            return self.lst(t);
        }
        if c.name == VAR && args.len() == 1 {
            match self.store.dr(&args[0]) {
                Term::Int(x) if x >= 0 => {
                    let s = format!("{}{}", (b'A' + (x % 26) as u8) as char, if x >= 26 { (x / 26).to_string() } else { String::new() });
                    return self.emit(s);
                }
                Term::Atom(a) => return self.emit(atoms::name(a).to_string()),
                _ => {}
            }
        }
        if c.name == CURLY && args.len() == 1 {
            self.emit("{".into());
            self.write(&args[0], 1200, false);
            self.emit("}".into());
            return;
        }
        if args.len() == 2 {
            if let Some((p, typ)) = infix_op(&name) {
                let lp = if typ.as_bytes()[0] == b'x' { p - 1 } else { p };
                let rp = if typ.as_bytes()[2] == b'x' { p - 1 } else { p };
                let paren = p > maxp;
                if paren {
                    self.out.push("(".into());
                }
                self.operand(&args[0], lp, false);
                if &*name == "," {
                    self.emit(",".into());
                } else {
                    // SWI spaces an operator only where tokens would merge (`[a|b]is c`); an alphanumeric one
                    // that needed a space before gets one after too (`0 is (->)`, but `(;)rem(*)`)
                    let n0 = self.out.len();
                    self.emit(fmt_atom(&name, self.quoted));
                    if name.chars().next().unwrap().is_alphabetic() && self.out.len() - n0 == 2 {
                        self.out.push(" ".into());
                    }
                }
                self.operand(&args[1], rp, true);
                if paren {
                    self.out.push(")".into());
                }
                return;
            }
        }
        if args.len() == 1 {
            if let Some((p, typ)) = prefix_op(&name) {
                let a0 = self.store.dr(&args[0]);
                if !(&*name == "-" && a0.is_number()) {
                    let ap = if typ == "fx" { p - 1 } else { p };
                    let paren = p > maxp;
                    if paren {
                        self.out.push("(".into());
                    }
                    self.emit(fmt_atom(&name, self.quoted));
                    let at = self.out.len();
                    self.operand(&args[0], ap, true);
                    let first = self.out.get(at).cloned().unwrap_or_default();
                    if first == "(" || first == "{" {
                        self.out.insert(at, " ".into()); // `- (1+2)`, `:- {a}`, as SWI
                    }
                    let first = self.out.get(at).cloned().unwrap_or_default();
                    if name.chars().next().unwrap().is_alphabetic() && first.chars().next().map(is_symbol_char).unwrap_or(false) {
                        self.out.insert(at, " ".into()); // `dynamic -a`, not `dynamic-a` (reads as infix -)
                    }
                    if paren {
                        self.out.push(")".into());
                    }
                    return;
                }
            }
            if &*name == "-" {
                // -(1) must not read back as the number -1 (`+1` is +(1), as SWI writes it)
                self.emit("-".into());
                self.out.push(" ".into());
                self.write(&args[0], 200, false);
                return;
            }
        }
        self.atom(c.name);
        self.out.push("(".into());
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                self.out.push(",".into());
            }
            self.write(a, 999, false);
        }
        self.out.push(")".into());
    }

    fn operand(&mut self, t: &Term, maxp: u32, after_op: bool) {
        let t = self.store.dr(t);
        if after_op && t.is_number() && is_neg(&t) {
            // `a- -1`, but `a,-1` and `a xor-1`, as SWI
            let s = match &t {
                Term::Float(f) => fmt_float(*f),
                _ => int_text(&t),
            };
            return self.emit(s);
        }
        self.write(&t, maxp, true);
    }

    fn lst(&mut self, t: &Term) {
        self.out.push("[".into());
        let mut t = t.clone();
        let mut first = true;
        loop {
            if !first {
                self.out.push(",".into());
            }
            first = false;
            let c = match &t {
                Term::Cmp(c) => c.clone(),
                _ => unreachable!(),
            };
            self.write(&c.args[0], 999, false);
            t = self.store.dr(&c.args[1]);
            if t.as_cmp(DOT, 2).is_some() {
                continue;
            }
            if !t.is_atom(NIL) {
                self.out.push("|".into());
                self.write(&t, 999, false);
            }
            break;
        }
        self.out.push("]".into());
    }
}

/// Canonical text of `t` (`writeq` style; plain `write` when `quoted` is false).
pub fn fmt(store: &Store, t: &Term, quoted: bool) -> String {
    fmt_names(store, t, quoted, &[])
}

/// `fmt`, printing template variables by their source names (`fmt(t, varnames=True)` in Python).
pub fn fmt_names(store: &Store, t: &Term, quoted: bool, names: &[(String, u32)]) -> String {
    let mut w = W { store, names, quoted, out: Vec::new(), depth: 0 };
    w.write(t, 1200, false);
    w.out.concat()
}
