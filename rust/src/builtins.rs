//! Builtin predicates other than control constructs (a port of builtins.py).
//!
//! A deterministic builtin is `fn(m, args) -> Res<bool>`. A nondeterministic one is
//! `fn(m, args, state) -> Res<(ok, next_state)>`: `state` is None on the first call, and a
//! `next_state` leaves a choicepoint that calls it again.
use crate::fxhash::Map;
use crate::arith::{self, domain_error, eval, inst_error, ncmp, type_error};
use crate::atoms::{self, NIL};
use crate::error::{PlError, Res};
use crate::reader::{negate, tokenize, Kind};
use crate::solver::{Builtin, DetFn, Machine, NondetFn, PKey, State};
use crate::term::{mklist, Store, Term};
use crate::writer::{fmt, fmt_float, int_text};
use num_traits::Signed;
use num_bigint::BigInt;
use std::cmp::Ordering;
use std::rc::Rc;

/// `(items, tail)` of a possibly partial list; `tail` is dereferenced (`[]` for a proper list).
pub fn list_items(store: &Store, t: &Term) -> (Vec<Term>, Term) {
    let mut items = Vec::new();
    let mut t = store.dr(t);
    while let Some(c) = t.as_cmp(atoms::DOT, 2) {
        items.push(c.args[0].clone());
        let nt = store.dr(&c.args[1]);
        t = nt;
    }
    (items, t)
}

pub fn is_var(t: &Term) -> bool {
    matches!(t, Term::Var(_))
}

/// A type error whose culprit is only text (no formal term), as Python's `type_error(kind, str)`.
pub fn type_error_str(kind: &str, c: &str) -> PlError {
    PlError::new("type_error", format!("expected {}, found `{}`", kind, c)).with_str("expected", kind).with_str("culprit", c)
}

pub fn inst() -> PlError {
    inst_error("argument is not sufficiently instantiated")
}

/// Python's `str.isspace`.
pub fn py_space(c: char) -> bool {
    c.is_whitespace() || ('\x1c'..='\x1f').contains(&c)
}

/// Text of an atom, string or number; `type_error(what)` otherwise. `[]` is empty text, as in SWI-Prolog 7.
pub fn text_of(store: &Store, t: &Term, what: &str) -> Res<String> {
    let t = store.dr(t);
    match &t {
        Term::Str(s) => Ok(s.to_string()),
        Term::Atom(a) if *a == NIL => Ok(String::new()),
        Term::Atom(a) => Ok(atoms::name(*a).to_string()),
        Term::Int(_) | Term::Big(_) => Ok(int_text(&t)),
        Term::Float(f) => Ok(fmt_float(*f)),
        Term::Var(_) => Err(inst()),
        _ => Err(type_error(store, what, &t)),
    }
}

/// The number that text `s` denotes (optional sign, Prolog syntax), or None. As in SWI-Prolog,
/// `number_codes/2` allows leading layout and `atom_number/2` none; neither allows trailing layout.
pub fn parse_number(s: &str, leading_layout: bool) -> Option<Term> {
    let s = if leading_layout { s.trim_start_matches(py_space) } else { s };
    if s.is_empty() || s.trim_matches(py_space) != s {
        return None;
    }
    let neg = s.starts_with('-');
    let s = if neg || s.starts_with('+') { &s[1..] } else { s };
    let src: Vec<char> = s.chars().collect();
    let toks = tokenize(&src).ok()?;
    if toks.len() != 2 || toks[0].kind != Kind::Num || toks[0].layout {
        return None;
    }
    let v = toks[0].num.clone().unwrap();
    Some(if neg { negate(&v) } else { v })
}

/// The character for code `x`, or `type_error(character_code, x)` as SWI-Prolog raises.
pub fn code_char(store: &Store, x: &Term) -> Res<char> {
    if let Term::Int(i) = x {
        if (0..=0x10FFFF).contains(i) {
            if let Some(c) = char::from_u32(*i as u32) {
                return Ok(c);
            }
        }
    }
    Err(type_error(store, "character_code", x))
}

/// Text from a list of codes or of one-char atoms; None if partial. A list that mixes codes and
/// chars, or holds anything else, is a `type_error(character_code, X)`. A string stands for its
/// text, as SWI-Prolog takes `"ab"` wherever it takes a code list.
pub fn text_list(store: &Store, t: &Term) -> Res<Option<String>> {
    if let Term::Str(s) = store.dr(t) {
        return Ok(Some(s.to_string()));
    }
    let (items, tail) = list_items(store, t);
    if is_var(&tail) {
        return Ok(None);
    }
    if !tail.is_atom(NIL) {
        return Err(type_error(store, "list", &store.dr(t)));
    }
    let mut out = String::new();
    let mut mode = 0; // 1 chars, 2 codes
    for x in items {
        let x = store.dr(&x);
        let m = match &x {
            Term::Var(_) => return Ok(None),
            Term::Atom(a) if atoms::name(*a).chars().count() == 1 => 1,
            Term::Int(_) | Term::Big(_) => 2,
            _ => 0,
        };
        if m == 0 || (mode != 0 && m != mode) {
            return Err(type_error(store, "character_code", &x));
        }
        mode = m;
        if m == 1 {
            if let Term::Atom(a) = x {
                out.push_str(&atoms::name(a));
            }
        } else {
            out.push(code_char(store, &x)?);
        }
    }
    Ok(Some(out))
}

/// Text of an atom, number, or code or char list (SWI's text input).
pub fn text_in(store: &Store, t: &Term) -> Res<String> {
    let t = store.dr(t);
    if is_var(&t) {
        return Err(inst());
    }
    if t.as_cmp(atoms::DOT, 2).is_some() {
        return text_list(store, &t)?.ok_or_else(inst);
    }
    text_of(store, &t, "atomic")
}

pub fn codes(s: &str, tail: Term) -> Term {
    mklist(s.chars().map(|c| Term::Int(c as i64)).collect(), tail)
}

pub fn chars(s: &str, tail: Term) -> Term {
    mklist(s.chars().map(|c| Term::Atom(atoms::atom(c.encode_utf8(&mut [0; 4])))).collect(), tail)
}

// ---------- arithmetic ----------

fn is(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let v = eval(&m.store, &a[1])?.to_term();
    Ok(m.unify(&a[0], &v))
}

fn arith_cmp(m: &mut Machine, a: &[Term], ok: fn(Option<Ordering>) -> bool) -> Res<bool> {
    let x = eval(&m.store, &a[0])?;
    let y = eval(&m.store, &a[1])?;
    Ok(ok(ncmp(&x, &y)))
}

fn eq(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| o == Some(Ordering::Equal))
}
fn ne(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| o != Some(Ordering::Equal))
}
fn lt(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| o == Some(Ordering::Less))
}
fn gt(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| o == Some(Ordering::Greater))
}
fn le(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| matches!(o, Some(Ordering::Less | Ordering::Equal)))
}
fn ge(m: &mut Machine, a: &[Term]) -> Res<bool> {
    arith_cmp(m, a, |o| matches!(o, Some(Ordering::Greater | Ordering::Equal)))
}

// ---------- unification and comparison ----------

fn unify(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.unify(&a[0], &a[1]))
}

fn not_unify(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
    let ok = m.unify(&a[0], &a[1]);
    m.store.restore(mark, nv);
    Ok(!ok)
}

fn std_eq(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) == Ordering::Equal)
}
fn std_ne(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) != Ordering::Equal)
}
fn std_lt(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) == Ordering::Less)
}
fn std_gt(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) == Ordering::Greater)
}
fn std_le(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) != Ordering::Greater)
}
fn std_ge(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.compare(&a[0], &a[1]) != Ordering::Less)
}

fn compare(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let o = m.store.dr(&a[0]);
    match &o {
        Term::Var(_) => {}
        Term::Atom(x) if matches!(&*atoms::name(*x), "<" | "=" | ">") => {}
        Term::Atom(x) => {
            let (f, _) = m.store.to_template(&Term::cmp_s("domain_error", vec![Term::atom("order"), o.clone()]));
            return Err(PlError::new("domain_error", format!("expected order (<, = or >), found `{}`", atoms::name(*x))).formal(f));
        }
        _ => return Err(type_error(&m.store, "atom", &o)),
    }
    let c = m.store.compare(&a[1], &a[2]);
    let r = Term::atom(match c {
        Ordering::Less => "<",
        Ordering::Greater => ">",
        Ordering::Equal => "=",
    });
    Ok(m.unify(&o, &r))
}

// ---------- type checks ----------

fn t_var(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(is_var(&m.store.dr(&a[0])))
}
fn t_nonvar(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(!is_var(&m.store.dr(&a[0])))
}
fn t_atom(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Atom(_)))
}
fn t_number(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.dr(&a[0]).is_number())
}
fn t_integer(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Int(_) | Term::Big(_)))
}
fn t_float(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Float(_)))
}
fn t_atomic(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Atom(_) | Term::Str(_) | Term::Int(_) | Term::Big(_) | Term::Float(_)))
}
fn t_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Str(_)))
}
fn t_callable(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Atom(_) | Term::Cmp(_)))
}
fn t_compound(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(matches!(m.store.dr(&a[0]), Term::Cmp(_)))
}
fn t_is_list(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(list_items(&m.store, &a[0]).1.is_atom(NIL))
}
fn t_ground(m: &mut Machine, a: &[Term]) -> Res<bool> {
    Ok(m.store.is_ground(&a[0]))
}

// ---------- atoms and text ----------

fn atom_to_list(m: &mut Machine, a: &[Term], as_chars: bool) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text_of(&m.store, &t, "atomic")?;
        if let Term::Str(x) = m.store.dr(&a[1]) {
            return Ok(*x == *s); // SWI compares the texts: atom_codes(abc, "abc")
        }
        let tail = list_items(&m.store, &a[1]).1;
        if !is_var(&tail) && !tail.is_atom(NIL) {
            return Err(type_error(&m.store, "list", &m.store.dr(&a[1])));
        }
        let l = if as_chars { chars(&s, Term::Atom(NIL)) } else { codes(&s, Term::Atom(NIL)) };
        return Ok(m.unify(&a[1], &l));
    }
    let s = text_list(&m.store, &a[1])?.ok_or_else(inst)?;
    Ok(m.unify(&t, &Term::atom(&s)))
}

fn atom_chars(m: &mut Machine, a: &[Term]) -> Res<bool> {
    atom_to_list(m, a, true)
}
fn atom_codes(m: &mut Machine, a: &[Term]) -> Res<bool> {
    atom_to_list(m, a, false)
}

fn atom_length(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text_in(&m.store, &a[0])?;
    let n = m.store.dr(&a[1]);
    if !matches!(n, Term::Var(_) | Term::Int(_) | Term::Big(_)) {
        return Err(type_error(&m.store, "integer", &n));
    }
    Ok(m.unify(&n, &Term::Int(s.chars().count() as i64)))
}

fn atom_number(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    let n = m.store.dr(&a[1]);
    if !matches!(t, Term::Atom(_) | Term::Str(_)) && n.is_number() {
        let s = text_of(&m.store, &n, "atomic")?;
        return Ok(m.unify(&t, &Term::atom(&s))); // atom_number(12, 12) fails, as SWI
    }
    if is_var(&t) {
        if is_var(&n) {
            return Err(inst());
        }
        return Err(type_error(&m.store, "number", &n));
    }
    let name = match &t {
        Term::Atom(_) | Term::Str(_) => text_of(&m.store, &t, "atom")?,
        _ => return Err(type_error(&m.store, "atom", &t)),
    };
    match parse_number(&name, false) {
        Some(v) => Ok(m.unify(&a[1], &v)),
        None => Ok(false),
    }
}

fn number_codes(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        if !t.is_number() {
            return Err(type_error(&m.store, "number", &t));
        }
        let s = text_of(&m.store, &t, "atomic")?;
        return Ok(m.unify(&a[1], &codes(&s, Term::Atom(NIL))));
    }
    let s = text_list(&m.store, &a[1])?.ok_or_else(inst)?;
    match parse_number(&s, true) {
        Some(v) => Ok(m.unify(&t, &v)),
        None => Err(PlError::new("syntax_error", format!("illegal number `{}`", s)).formal(Term::cmp_s("syntax_error", vec![Term::atom("illegal_number")]))),
    }
}

fn char_code(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let c = m.store.dr(&a[0]);
    let n = m.store.dr(&a[1]);
    if !matches!(n, Term::Var(_) | Term::Int(_) | Term::Big(_)) {
        return Err(type_error(&m.store, "integer", &n));
    }
    if n.is_int() || matches!(n, Term::Big(_)) {
        code_char(&m.store, &n)?;
    }
    match &c {
        Term::Atom(x) => {
            let s = atoms::name(*x);
            let mut it = s.chars();
            match (it.next(), it.next()) {
                (Some(ch), None) => Ok(m.unify(&n, &Term::Int(ch as i64))),
                _ => Err(type_error(&m.store, "character", &c)),
            }
        }
        Term::Var(_) => {
            if is_var(&n) {
                return Err(inst());
            }
            let ch = code_char(&m.store, &n)?;
            Ok(m.unify(&c, &Term::atom(ch.encode_utf8(&mut [0; 4]))))
        }
        _ => Err(type_error(&m.store, "character", &c)),
    }
}

fn atom_concat(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (s, mut i): (Rc<Vec<char>>, usize) = match state {
        Some(st) => st.downcast_ref::<(Rc<Vec<char>>, usize)>().unwrap().clone(),
        None => {
            let (x, y, z) = (m.store.dr(&a[0]), m.store.dr(&a[1]), m.store.dr(&a[2]));
            for t in [&x, &y, &z] {
                if matches!(t, Term::Cmp(_)) {
                    return Err(type_error(&m.store, "atomic", t));
                }
            }
            if is_var(&z) || !is_var(&x) || !is_var(&y) {
                return Ok((atom_concat_det(m, &x, &y, &z)?, None));
            }
            (Rc::new(text_of(&m.store, &z, "atomic")?.chars().collect()), 0)
        }
    };
    while i <= s.len() {
        // a split can fail to unify, e.g. atom_concat(X, X, abab)
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        let p: String = s[..i].iter().collect();
        let q: String = s[i..].iter().collect();
        if m.unify(&a[0], &Term::atom(&p)) && m.unify(&a[1], &Term::atom(&q)) {
            let next: Option<State> = if i < s.len() { Some(Rc::new((s.clone(), i + 1))) } else { None };
            return Ok((true, next));
        }
        m.store.restore(mark, nv);
        i += 1;
    }
    Ok((false, None))
}

fn atom_concat_det(m: &mut Machine, x: &Term, y: &Term, z: &Term) -> Res<bool> {
    if !is_var(x) && !is_var(y) {
        let s = text_of(&m.store, x, "atomic")? + &text_of(&m.store, y, "atomic")?;
        return Ok(m.unify(z, &Term::atom(&s)));
    }
    if is_var(z) {
        return Err(inst_error("atom_concat/3: give the first two arguments, or the third and one other"));
    }
    let s = text_of(&m.store, z, "atomic")?;
    if !is_var(x) {
        let p = text_of(&m.store, x, "atomic")?;
        return Ok(match s.strip_prefix(p.as_str()) {
            Some(rest) => m.unify(y, &Term::atom(rest)),
            None => false,
        });
    }
    let q = text_of(&m.store, y, "atomic")?;
    Ok(match s.strip_suffix(q.as_str()) {
        Some(rest) => m.unify(x, &Term::atom(rest)),
        None => false,
    })
}

// ---------- numbers, ranges, lists ----------

fn int_or_var(store: &Store, t: &Term) -> Res<Term> {
    let t = store.dr(t);
    if !matches!(t, Term::Var(_) | Term::Int(_) | Term::Big(_)) {
        return Err(type_error(store, "integer", &t));
    }
    Ok(t)
}

/// between/3 state: the next value and the upper bound (None: infinite).
#[derive(Clone)]
enum Range {
    Small(i64, Option<i64>),
    Big(BigInt, Option<BigInt>),
}

fn between(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let r: Range = match state {
        Some(st) => st.downcast_ref::<Range>().unwrap().clone(),
        None => {
            let (lo, hi, x) = (m.store.dr(&a[0]), m.store.dr(&a[1]), m.store.dr(&a[2]));
            if is_var(&lo) || is_var(&hi) {
                return Err(inst());
            }
            let lo_b = lo.to_bigint().filter(|_| !matches!(lo, Term::Float(_))).ok_or_else(|| type_error(&m.store, "integer", &lo))?;
            let hi_b: Option<BigInt> = match &hi {
                Term::Atom(h) if matches!(&*atoms::name(*h), "inf" | "infinite") => None,
                Term::Int(_) | Term::Big(_) => hi.to_bigint(),
                _ => return Err(type_error(&m.store, "integer", &hi)),
            };
            if !is_var(&x) {
                let xb = match &x {
                    Term::Int(_) | Term::Big(_) => x.to_bigint().unwrap(),
                    _ => return Err(type_error(&m.store, "integer", &x)),
                };
                return Ok((lo_b <= xb && hi_b.as_ref().map_or(true, |h| xb <= *h), None));
            }
            if let Some(h) = &hi_b {
                if lo_b > *h {
                    return Ok((false, None));
                }
            }
            match (&lo, &hi_b) {
                (Term::Int(l), None) => Range::Small(*l, None),
                (Term::Int(l), Some(h)) if h.bits() < 63 => Range::Small(*l, Some(i64::try_from(h).unwrap())),
                _ => Range::Big(lo_b, hi_b),
            }
        }
    };
    match r {
        Range::Small(i, hi) => {
            m.unify(&a[2], &Term::Int(i));
            let more = hi.map_or(true, |h| i < h);
            let next: Option<State> = if !more {
                None
            } else if i == i64::MAX {
                Some(Rc::new(Range::Big(BigInt::from(i) + 1, hi.map(BigInt::from))))
            } else {
                Some(Rc::new(Range::Small(i + 1, hi)))
            };
            Ok((true, next))
        }
        Range::Big(i, hi) => {
            m.unify(&a[2], &Term::big(i.clone()));
            let more = hi.as_ref().map_or(true, |h| i < *h);
            Ok((true, if more { Some(Rc::new(Range::Big(i + 1, hi)) as State) } else { None }))
        }
    }
}

fn succ(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let x = int_or_var(&m.store, &a[0])?;
    let y = int_or_var(&m.store, &a[1])?;
    if !is_var(&x) {
        let xb = x.to_bigint().unwrap();
        if xb < BigInt::from(0) {
            return Err(arith::domain_error(&m.store, "not_less_than_zero", &x));
        }
        return Ok(m.unify(&y, &Term::big(xb + 1)));
    }
    if is_var(&y) {
        return Err(inst());
    }
    let yb = y.to_bigint().unwrap();
    if yb < BigInt::from(0) {
        return Err(arith::domain_error(&m.store, "not_less_than_zero", &y));
    }
    Ok(yb > BigInt::from(0) && m.unify(&x, &Term::big(yb - 1)))
}

fn fresh_list(m: &mut Machine, n: usize) -> Term {
    let vs: Vec<Term> = (0..n).map(|_| m.store.new_var()).collect();
    mklist(vs, Term::Atom(NIL))
}

fn length(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (tail, base, extra) = match state {
        Some(st) => st.downcast_ref::<(Term, usize, usize)>().unwrap().clone(),
        None => {
            let (items, tail) = list_items(&m.store, &a[0]);
            let n = int_or_var(&m.store, &a[1])?;
            if tail.is_atom(NIL) {
                return Ok((m.unify(&n, &Term::Int(items.len() as i64)), None));
            }
            if !is_var(&tail) {
                return Err(type_error(&m.store, "list", &m.store.dr(&a[0]))); // length(a, N), length("ab", N), as SWI
            }
            if !is_var(&n) {
                let k = match n {
                    Term::Int(k) => k,
                    _ => return Err(PlError::new("resource_error", "length/2: the list would be too long")),
                };
                if k < items.len() as i64 {
                    return Ok((false, None));
                }
                let l = fresh_list(m, k as usize - items.len());
                return Ok((m.unify(&tail, &l), None));
            }
            (tail, items.len(), 0)
        }
    };
    let l = fresh_list(m, extra);
    let ok = m.unify(&tail, &l) && m.unify(&a[1], &Term::Int((base + extra) as i64));
    Ok((ok, Some(Rc::new((tail, base, extra + 1)))))
}

fn sortable(store: &Store, t: &Term) -> Res<Vec<Term>> {
    let (items, tail) = list_items(store, t);
    if is_var(&tail) {
        return Err(inst());
    }
    if !tail.is_atom(NIL) {
        return Err(type_error(store, "list", &store.dr(t)));
    }
    Ok(items)
}

fn msort(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let mut items = sortable(&m.store, &a[0])?;
    let st = &m.store;
    items.sort_by(|x, y| st.compare(x, y));
    Ok(m.unify(&a[1], &mklist(items, Term::Atom(NIL))))
}

fn sort(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let mut items = sortable(&m.store, &a[0])?;
    let st = &m.store;
    items.sort_by(|x, y| st.compare(x, y));
    let mut out: Vec<Term> = Vec::new();
    for x in items {
        if out.last().map_or(true, |l| st.compare(l, &x) != Ordering::Equal) {
            out.push(x);
        }
    }
    Ok(m.unify(&a[1], &mklist(out, Term::Atom(NIL))))
}

/// Sort `K-V` pairs by key, stably (pairs with equal keys keep their order).
fn keysort(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let minus = atoms::atom("-");
    let items: Vec<Term> = sortable(&m.store, &a[0])?.iter().map(|x| m.store.dr(x)).collect();
    for x in &items {
        if is_var(x) {
            return Err(inst());
        }
        if x.as_cmp(minus, 2).is_none() {
            return Err(type_error(&m.store, "pair", x));
        }
    }
    let mut items = items;
    let st = &m.store;
    items.sort_by(|x, y| st.compare(&x.as_cmp(minus, 2).unwrap().args[0], &y.as_cmp(minus, 2).unwrap().args[0]));
    Ok(m.unify(&a[1], &mklist(items, Term::Atom(NIL))))
}

fn no_arg(store: &Store, k: &Term, x: &Term) -> PlError {
    let (f, _) = store.to_template(&Term::cmp_s("existence_error", vec![Term::atom("argument"), k.clone(), x.clone()]));
    PlError::new("existence_error", format!("`{}` has no argument {}", fmt(store, x, true), int_text(k))).formal(f)
}

/// sort(+Key, +Order, +List, -Sorted): stable; Key 0 sorts on whole elements, N on their Nth
/// argument; `@<` and `@>` drop duplicate keys. Arguments are checked in SWI-Prolog's order.
fn sort4(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let (k, o) = (m.store.dr(&a[0]), m.store.dr(&a[1]));
    let key: Option<i64> = match &k {
        Term::Var(_) => return Err(inst()),
        Term::Int(i) => Some(*i),
        Term::Big(b) => Some(if b.is_negative() { -1 } else { i64::MAX }),
        Term::Atom(_) => None, // a dict key in SWI-Prolog; plogic has no dicts
        Term::Float(_) => return Err(type_error(&m.store, "sort_key", &k)),
        _ => return Err(type_error(&m.store, "integer", &k)),
    };
    if matches!(key, Some(i) if i < 0) {
        return Err(domain_error(&m.store, "not_less_than_one", &k)); // SWI's wording, though 0 is allowed
    }
    let (desc, dedup) = match &o {
        Term::Var(_) => return Err(inst()),
        Term::Atom(x) => match &*atoms::name(*x) {
            "@<" => (false, true),
            "@=<" => (false, false),
            "@>" => (true, true),
            "@>=" => (true, false),
            _ => return Err(domain_error(&m.store, "order", &o)),
        },
        _ => return Err(type_error(&m.store, "atom", &o)),
    };
    let items: Vec<Term> = sortable(&m.store, &a[2])?.iter().map(|x| m.store.dr(x)).collect();
    let key = match key {
        Some(k) => k,
        None => {
            if let Some(x) = items.first() {
                return Err(if is_var(x) { inst() } else { type_error(&m.store, "dict", x) });
            }
            return Ok(m.unify(&a[3], &Term::Atom(NIL)));
        }
    };
    let mut keyed: Vec<(Term, Term)> = Vec::with_capacity(items.len());
    for x in items {
        let kx = if key == 0 {
            x.clone()
        } else {
            match &x {
                Term::Var(_) => return Err(inst()),
                Term::Cmp(c) if key as u64 > c.args.len() as u64 => return Err(no_arg(&m.store, &k, &x)),
                Term::Cmp(c) => c.args[key as usize - 1].clone(),
                _ => return Err(type_error(&m.store, "compound", &x)),
            }
        };
        keyed.push((kx, x));
    }
    let st = &m.store;
    if desc {
        keyed.sort_by(|p, q| st.compare(&q.0, &p.0)); // stable either way
    } else {
        keyed.sort_by(|p, q| st.compare(&p.0, &q.0));
    }
    let mut out: Vec<(Term, Term)> = Vec::new();
    for p in keyed {
        if !(dedup && out.last().map_or(false, |l| st.compare(&l.0, &p.0) == Ordering::Equal)) {
            out.push(p);
        }
    }
    let r = mklist(out.into_iter().map(|p| p.1).collect(), Term::Atom(NIL));
    Ok(m.unify(&a[3], &r))
}

// ---------- terms ----------

/// A bigger functor/3 arity is a resource_error, not an out-of-memory crash.
const MAX_ARITY: i64 = 1 << 24;

/// The name of a compound for functor/3, =../2 and standard order: a list cell is `'[|]'`, as in SWI-Prolog 7.
pub fn cmp_name(name: atoms::Atom, n: usize) -> atoms::Atom {
    if name == atoms::DOT && n == 2 { atoms::atom("[|]") } else { name }
}

/// The compound `name(args...)`; `'[|]'(H, T)` is a list cell.
fn build(name: atoms::Atom, args: Vec<Term>) -> Term {
    let name = if args.len() == 2 && &*atoms::name(name) == "[|]" { atoms::DOT } else { name };
    Term::cmp(name, args)
}

fn functor(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    match &t {
        Term::Cmp(c) => {
            let (n, k) = (Term::Atom(cmp_name(c.name, c.args.len())), Term::Int(c.args.len() as i64));
            return Ok(m.unify(&a[1], &n) && m.unify(&a[2], &k));
        }
        Term::Var(_) => {}
        _ => return Ok(m.unify(&a[1], &t) && m.unify(&a[2], &Term::Int(0))),
    }
    // checked in SWI-Prolog's order
    let (name, n) = (m.store.dr(&a[1]), m.store.dr(&a[2]));
    if matches!(name, Term::Cmp(_)) {
        return Err(type_error(&m.store, "atomic", &name));
    }
    if is_var(&name) || is_var(&n) {
        return Err(inst());
    }
    let k = match &n {
        Term::Int(k) => *k,
        Term::Big(b) => if b.is_negative() { -1 } else { i64::MAX },
        _ => return Err(type_error(&m.store, "integer", &n)),
    };
    if k < 0 {
        return Err(domain_error(&m.store, "not_less_than_zero", &n));
    }
    if k == 0 {
        return Ok(m.unify(&t, &name));
    }
    let name = match name {
        Term::Atom(x) => x,
        _ => return Err(type_error(&m.store, "atom", &name)),
    };
    if k > MAX_ARITY {
        return Err(PlError::new("resource_error", format!("functor/3: arity {} is too big", int_text(&n))));
    }
    let args: Vec<Term> = (0..k).map(|_| m.store.new_var()).collect();
    Ok(m.unify(&t, &build(name, args)))
}

/// arg(?N, +Term, ?Arg): the Nth argument, or each argument in turn when N is unbound.
fn arg(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (t, mut i): (Term, usize) = match state {
        Some(st) => st.downcast_ref::<(Term, usize)>().unwrap().clone(),
        None => {
            let (n, t) = (m.store.dr(&a[0]), m.store.dr(&a[1]));
            if is_var(&t) {
                return Err(inst());
            }
            if !matches!(n, Term::Var(_) | Term::Int(_) | Term::Big(_)) {
                return Err(type_error(&m.store, "integer", &n));
            }
            let c = match &t {
                Term::Cmp(c) => c.clone(),
                _ => return Err(type_error(&m.store, "compound", &t)),
            };
            match &n {
                Term::Int(k) if *k < 0 => return Err(domain_error(&m.store, "not_less_than_zero", &n)),
                Term::Big(b) if b.is_negative() => return Err(domain_error(&m.store, "not_less_than_zero", &n)),
                Term::Int(k) => {
                    let ok = *k >= 1 && (*k as usize) <= c.args.len() && m.unify(&a[2], &c.args[*k as usize - 1]);
                    return Ok((ok, None));
                }
                Term::Big(_) => return Ok((false, None)),
                _ => {}
            }
            (t, 1)
        }
    };
    let c = match &t {
        Term::Cmp(c) => c.clone(),
        _ => unreachable!(),
    };
    let n = c.args.len();
    while i <= n {
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        if m.unify(&a[0], &Term::Int(i as i64)) && m.unify(&a[2], &c.args[i - 1]) {
            let next: Option<State> = if i < n { Some(Rc::new((t.clone(), i + 1))) } else { None };
            return Ok((true, next));
        }
        m.store.restore(mark, nv);
        i += 1;
    }
    Ok((false, None))
}

fn univ(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    match &t {
        Term::Cmp(c) => {
            let mut items = vec![Term::Atom(cmp_name(c.name, c.args.len()))];
            items.extend(c.args.iter().cloned());
            return Ok(m.unify(&a[1], &mklist(items, Term::Atom(NIL))));
        }
        Term::Var(_) => {}
        _ => return Ok(m.unify(&a[1], &mklist(vec![t.clone()], Term::Atom(NIL)))),
    }
    let (items, tail) = list_items(&m.store, &a[1]);
    if is_var(&tail) {
        return Err(inst());
    }
    if !tail.is_atom(NIL) {
        return Err(type_error(&m.store, "list", &m.store.dr(&a[1])));
    }
    if items.is_empty() {
        return Err(domain_error(&m.store, "non_empty_list", &Term::Atom(NIL)));
    }
    let h = m.store.dr(&items[0]);
    if is_var(&h) {
        return Err(inst());
    }
    if items.len() == 1 {
        if matches!(h, Term::Cmp(_)) {
            return Err(type_error(&m.store, "atomic", &h));
        }
        return Ok(m.unify(&t, &h));
    }
    let name = match h {
        Term::Atom(x) => x,
        _ => return Err(type_error(&m.store, "atom", &h)),
    };
    Ok(m.unify(&t, &build(name, items[1..].to_vec())))
}

fn copy_term(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let (tmpl, n) = m.store.to_template(&a[0]);
    let c = m.store.instantiate(&tmpl, &mut vec![None; n]);
    Ok(m.unify(&a[1], &c))
}

fn term_variables(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let vs: Vec<Term> = m.store.term_vars(&a[0]).into_iter().map(Term::Var).collect();
    Ok(m.unify(&a[1], &mklist(vs, Term::Atom(NIL))))
}

pub fn register(b: &mut Map<PKey, Builtin>) {
    let dets: &[(&str, usize, DetFn)] = &[
        ("is", 2, is),
        ("=:=", 2, eq),
        ("=\\=", 2, ne),
        ("<", 2, lt),
        (">", 2, gt),
        ("=<", 2, le),
        (">=", 2, ge),
        ("=", 2, unify),
        ("\\=", 2, not_unify),
        ("==", 2, std_eq),
        ("\\==", 2, std_ne),
        ("@<", 2, std_lt),
        ("@>", 2, std_gt),
        ("@=<", 2, std_le),
        ("@>=", 2, std_ge),
        ("compare", 3, compare),
        ("var", 1, t_var),
        ("nonvar", 1, t_nonvar),
        ("atom", 1, t_atom),
        ("number", 1, t_number),
        ("integer", 1, t_integer),
        ("float", 1, t_float),
        ("atomic", 1, t_atomic),
        ("string", 1, t_string),
        ("callable", 1, t_callable),
        ("compound", 1, t_compound),
        ("is_list", 1, t_is_list),
        ("ground", 1, t_ground),
        ("atom_chars", 2, atom_chars),
        ("atom_codes", 2, atom_codes),
        ("atom_length", 2, atom_length),
        ("atom_number", 2, atom_number),
        ("number_codes", 2, number_codes),
        ("char_code", 2, char_code),
        ("succ", 2, succ),
        ("msort", 2, msort),
        ("sort", 2, sort),
        ("keysort", 2, keysort),
        ("sort", 4, sort4),
        ("functor", 3, functor),
        ("=..", 2, univ),
        ("copy_term", 2, copy_term),
        ("term_variables", 2, term_variables),
    ];
    for (n, a, f) in dets {
        b.insert((atoms::atom(n), *a), Builtin::Det(*f));
    }
    let nondets: &[(&str, usize, NondetFn)] = &[("atom_concat", 3, atom_concat), ("between", 3, between), ("length", 2, length), ("arg", 3, arg)];
    for (n, a, f) in nondets {
        b.insert((atoms::atom(n), *a), Builtin::Nondet(*f));
    }
}
