//! Text predicates: `split_string/4`, `format/3`, `atomic_list_concat/2,3`, `sub_atom/5`,
//! `sub_string/5` and the SWI-Prolog string predicates (a port of text.py). Strings are SWI-Prolog 7
//! strings (`Term::Str`); text arguments may be atoms, strings, numbers, code lists or char lists.
use crate::fxhash::Map;
use crate::arith::{domain_error, eval, inst_error, type_error, N};
use crate::atoms::{self, NIL};
use crate::builtins::{chars, codes, inst, is_var, list_items, parse_number, text_list, text_of};
use crate::error::{PlError, Res};
use crate::solver::{Builtin, DetFn, Machine, PKey, State};
use crate::term::{mklist, Store, Term};
use crate::writer::{fmt, int_text};
use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use std::rc::Rc;

/// Text of an atom, string, number, or code or char list; `type_error(what)` for anything else.
fn text(store: &Store, t: &Term, what: &str) -> Res<String> {
    let t = store.dr(t);
    match &t {
        Term::Var(_) => Err(inst()),
        Term::Atom(a) if *a == NIL => Ok(String::new()),
        Term::Cmp(_) if t.as_cmp(atoms::DOT, 2).is_some() => match text_list(store, &t) {
            Err(_) => Err(type_error(store, what, &t)),
            Ok(None) => Err(inst()),
            Ok(Some(s)) => Ok(s),
        },
        Term::Cmp(_) => Err(type_error(store, what, &t)),
        _ => text_of(store, &t, what),
    }
}

fn nil() -> Term {
    Term::Atom(NIL)
}

// ---------- split_string/4 ----------

/// Split `s` at any char in `sep`, then strip chars in `pad` from both ends of each field, as
/// SWI-Prolog does. After a separator that is also a pad char, the pad chars that follow are
/// skipped too, so a run of such separators acts as one.
pub fn split_text(s: &[char], sep: &[char], pad: &[char]) -> Vec<String> {
    let (mut start, mut end) = (0, s.len());
    while start < end && pad.contains(&s[start]) {
        start += 1;
    }
    while end > start && pad.contains(&s[end - 1]) {
        end -= 1;
    }
    let mut out = Vec::new();
    loop {
        let mut el = start;
        while el < end && !sep.contains(&s[el]) {
            el += 1;
        }
        let (mut a, mut b) = (start, el);
        while a < b && pad.contains(&s[a]) {
            a += 1;
        }
        while b > a && pad.contains(&s[b - 1]) {
            b -= 1;
        }
        out.push(s[a..b].iter().collect());
        if el >= end {
            return out;
        }
        start = el + 1;
        if pad.contains(&s[el]) {
            while start < end && pad.contains(&s[start]) {
                start += 1;
            }
        }
    }
}

fn split_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s: Vec<char> = text(&m.store, &a[0], "string")?.chars().collect();
    let sep: Vec<char> = text(&m.store, &a[1], "string")?.chars().collect();
    let pad: Vec<char> = text(&m.store, &a[2], "string")?.chars().collect();
    let parts: Vec<Term> = split_text(&s, &sep, &pad).iter().map(|x| Term::string(x)).collect();
    Ok(m.unify(&a[3], &mklist(parts, nil())))
}

// ---------- strings ----------

fn atom_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text(&m.store, &t, "atomic")?;
        return Ok(m.unify(&a[1], &Term::string(&s)));
    }
    let s = text(&m.store, &a[1], "string")?;
    Ok(m.unify(&t, &Term::atom(&s)))
}

fn string_to_atom(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text(&m.store, &t, "string")?;
        return Ok(m.unify(&a[1], &Term::atom(&s)));
    }
    let s = text(&m.store, &a[1], "atomic")?;
    Ok(m.unify(&t, &Term::string(&s)))
}

fn number_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = m.store.dr(&a[1]);
    if is_var(&s) {
        let n = m.store.dr(&a[0]);
        if is_var(&n) {
            return Err(inst());
        }
        if !n.is_number() {
            return Err(type_error(&m.store, "number", &n));
        }
        let t = text_of(&m.store, &n, "atomic")?;
        return Ok(m.unify(&s, &Term::string(&t)));
    }
    // as SWI-Prolog: no layout, and text that is not a number fails
    match parse_number(&text(&m.store, &s, "string")?, false) {
        Some(v) => Ok(m.unify(&a[0], &v)),
        None => Ok(false),
    }
}

fn string_codes(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text(&m.store, &t, "string")?;
        return Ok(m.unify(&a[1], &codes(&s, nil())));
    }
    let s = text(&m.store, &a[1], "list")?;
    Ok(m.unify(&t, &Term::string(&s)))
}

fn string_chars(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text(&m.store, &t, "string")?;
        return Ok(m.unify(&a[1], &chars(&s, nil())));
    }
    let s = text(&m.store, &a[1], "list")?;
    Ok(m.unify(&t, &Term::string(&s)))
}

fn string_length(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let n = m.store.dr(&a[1]);
    if !matches!(n, Term::Var(_) | Term::Int(_) | Term::Big(_)) {
        return Err(type_error(&m.store, "integer", &n));
    }
    let s = text(&m.store, &a[0], "string")?;
    Ok(m.unify(&n, &Term::Int(s.chars().count() as i64)))
}

/// string_code(?Index, +String, ?Code): the code at 1-based `Index` (fails outside the string), or every index in turn.
fn string_code(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    type St = (Rc<Vec<char>>, usize);
    let (s, mut i): St = match state {
        Some(st) => st.downcast_ref::<St>().unwrap().clone(),
        None => {
            let s: Vec<char> = text(&m.store, &a[1], "string")?.chars().collect();
            let i = m.store.dr(&a[0]);
            match i {
                Term::Var(_) => (Rc::new(s), 1),
                Term::Int(k) if k < 0 => return Err(domain_error(&m.store, "not_less_than_zero", &i)),
                Term::Int(k) => {
                    let ok = k >= 1 && (k as usize) <= s.len() && m.unify(&a[2], &Term::Int(s[k as usize - 1] as i64));
                    return Ok((ok, None));
                }
                Term::Big(ref b) if b.is_negative() => return Err(domain_error(&m.store, "not_less_than_zero", &i)),
                Term::Big(_) => return Ok((false, None)),
                _ => return Err(type_error(&m.store, "integer", &i)),
            }
        }
    };
    while i <= s.len() {
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        if m.unify(&a[0], &Term::Int(i as i64)) && m.unify(&a[2], &Term::Int(s[i - 1] as i64)) {
            let next: Option<State> = if i < s.len() { Some(Rc::new((s.clone(), i + 1))) } else { None };
            return Ok((true, next));
        }
        m.store.restore(mark, nv);
        i += 1;
    }
    Ok((false, None))
}

/// Split a string into lines (a final newline ends the last line), or join lines, each ending in a newline.
fn string_lines(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if !is_var(&t) {
        let s = text(&m.store, &t, "string")?;
        let mut lines: Vec<&str> = s.split('\n').collect();
        if lines.last() == Some(&"") {
            lines.pop();
        }
        return Ok(m.unify(&a[1], &mklist(lines.into_iter().map(Term::string).collect(), nil())));
    }
    let (items, tail) = list_items(&m.store, &a[1]);
    if !tail.is_atom(NIL) {
        return Err(if is_var(&tail) { inst() } else { type_error(&m.store, "list", &m.store.dr(&a[1])) });
    }
    let mut out = String::new();
    for x in items {
        out.push_str(&text(&m.store, &x, "string")?);
        out.push('\n');
    }
    Ok(m.unify(&t, &Term::string(&out)))
}

fn string_lower(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text(&m.store, &a[0], "string")?.to_lowercase();
    Ok(m.unify(&a[1], &Term::string(&s)))
}
fn string_upper(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text(&m.store, &a[0], "string")?.to_uppercase();
    Ok(m.unify(&a[1], &Term::string(&s)))
}
fn upcase_atom(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text(&m.store, &a[0], "atomic")?.to_uppercase();
    Ok(m.unify(&a[1], &Term::atom(&s)))
}
fn downcase_atom(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text(&m.store, &a[0], "atomic")?.to_lowercase();
    Ok(m.unify(&a[1], &Term::atom(&s)))
}
fn text_to_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = text(&m.store, &a[0], "text")?;
    Ok(m.unify(&a[1], &Term::string(&s)))
}

/// The term that text `t` reads as, with fresh variables (`term_string/2`, `term_to_atom/2`).
fn parse_text(m: &mut Machine, t: &Term) -> Res<Term> {
    let s = text(&m.store, t, "text")?;
    let (tmpl, n, _) = crate::reader::read_term(&s)?;
    Ok(m.store.instantiate(&tmpl, &mut vec![None; n]))
}

/// term_string/2 (`as_atom` false) or term_to_atom/2: write the term, or parse the text when only it is bound.
fn term_text(m: &mut Machine, a: &[Term], as_atom: bool) -> Res<bool> {
    let t = m.store.dr(&a[0]);
    if is_var(&t) && !is_var(&m.store.dr(&a[1])) {
        let p = parse_text(m, &a[1])?;
        return Ok(m.unify(&t, &p));
    }
    let s = fmt(&m.store, &t, true);
    Ok(m.unify(&a[1], &if as_atom { Term::atom(&s) } else { Term::string(&s) }))
}
fn term_string(m: &mut Machine, a: &[Term]) -> Res<bool> {
    term_text(m, a, false)
}
fn term_to_atom(m: &mut Machine, a: &[Term]) -> Res<bool> {
    term_text(m, a, true)
}

/// As `atom_concat/3`, making strings: with only the third argument bound it enumerates the splits.
fn string_concat(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    type St = (Rc<Vec<char>>, usize);
    let (s, mut i): St = match state {
        Some(st) => st.downcast_ref::<St>().unwrap().clone(),
        None => {
            let (x, y, z) = (m.store.dr(&a[0]), m.store.dr(&a[1]), m.store.dr(&a[2]));
            for t in [&x, &y, &z] {
                if matches!(t, Term::Cmp(_)) {
                    return Err(type_error(&m.store, "atomic", t));
                }
            }
            if !is_var(&x) && !is_var(&y) {
                let r = text(&m.store, &x, "text")? + &text(&m.store, &y, "text")?;
                return Ok((m.unify(&z, &Term::string(&r)), None));
            }
            if is_var(&z) {
                return Err(inst());
            }
            let s = text(&m.store, &z, "text")?;
            if !is_var(&x) {
                let p = text(&m.store, &x, "text")?;
                let ok = s.starts_with(p.as_str()) && m.unify(&y, &Term::string(&s[p.len()..]));
                return Ok((ok, None));
            }
            if !is_var(&y) {
                let q = text(&m.store, &y, "text")?;
                let ok = s.ends_with(q.as_str()) && m.unify(&x, &Term::string(&s[..s.len() - q.len()]));
                return Ok((ok, None));
            }
            (Rc::new(s.chars().collect()), 0)
        }
    };
    while i <= s.len() {
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        let (p, q): (String, String) = (s[..i].iter().collect(), s[i..].iter().collect());
        if m.unify(&a[0], &Term::string(&p)) && m.unify(&a[1], &Term::string(&q)) {
            let next: Option<State> = if i < s.len() { Some(Rc::new((s.clone(), i + 1))) } else { None };
            return Ok((true, next));
        }
        m.store.restore(mark, nv);
        i += 1;
    }
    Ok((false, None))
}

// ---------- atomic_list_concat/2,3 ----------

/// The texts of a proper list of atomic terms, or None if the list or an element is unbound.
fn atomic_items(store: &Store, lst: &Term) -> Res<Option<Vec<String>>> {
    let (items, tail) = list_items(store, lst);
    if is_var(&tail) {
        return Ok(None);
    }
    if !tail.is_atom(NIL) {
        return Err(type_error(store, "list", &store.dr(lst)));
    }
    let mut out = Vec::new();
    for x in items {
        let x = store.dr(&x);
        match &x {
            Term::Var(_) => return Ok(None),
            Term::Cmp(_) => return Err(type_error(store, "atomic", &x)),
            _ => out.push(text_of(store, &x, "atomic")?),
        }
    }
    Ok(Some(out))
}

fn alc2(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let parts = atomic_items(&m.store, &a[0])?.ok_or_else(inst)?;
    Ok(m.unify(&a[1], &Term::atom(&parts.concat())))
}

/// Join with a separator, or (list unbound, atom and a non-empty separator given) split.
fn alc3(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let sep = m.store.dr(&a[1]);
    if is_var(&sep) {
        return Err(inst());
    }
    if matches!(sep, Term::Cmp(_)) {
        return Err(type_error(&m.store, "atomic", &sep));
    }
    let sep = text_of(&m.store, &sep, "atomic")?;
    if let Some(parts) = atomic_items(&m.store, &a[0])? {
        return Ok(m.unify(&a[2], &Term::atom(&parts.join(&sep))));
    }
    if sep.is_empty() {
        return Err(domain_error(&m.store, "non_empty_atom", &Term::atom("")));
    }
    let whole = m.store.dr(&a[2]);
    if is_var(&whole) {
        return Err(inst());
    }
    let w = text_of(&m.store, &whole, "atomic")?;
    let l = mklist(w.split(sep.as_str()).map(Term::atom).collect(), nil());
    Ok(m.unify(&a[0], &l))
}

// ---------- sub_atom/5 ----------

fn int_arg(store: &Store, t: &Term) -> Res<Option<i64>> {
    let t = store.dr(t);
    match t {
        Term::Var(_) => Ok(None),
        Term::Int(i) => Ok(Some(i)),
        Term::Big(ref b) => Ok(Some(if b.is_negative() { i64::MIN / 2 } else { i64::MAX / 2 })), // out of range
        _ => Err(type_error(store, "integer", &t)),
    }
}

/// sub_atom/5 (`as_atom`) or sub_string/5: solutions by increasing Before, then increasing Length.
fn sub_text(m: &mut Machine, a: &[Term], state: Option<State>, as_atom: bool) -> Res<(bool, Option<State>)> {
    // (text, candidates (Before, Length), next candidate, Sub when it was bound)
    type St = (Rc<Vec<char>>, Rc<Vec<(i64, i64)>>, usize, Option<Term>);
    let (s, cands, mut i, fixed): St = match state {
        Some(st) => st.downcast_ref::<St>().unwrap().clone(),
        None => {
            let t = m.store.dr(&a[0]);
            if is_var(&t) {
                return Err(inst());
            }
            if as_atom && !matches!(t, Term::Atom(_) | Term::Str(_)) {
                return Err(type_error(&m.store, "atom", &t));
            }
            let s: Vec<char> = text(&m.store, &t, "string")?.chars().collect();
            let n = s.len() as i64;
            let (b, l, af) = (int_arg(&m.store, &a[1])?, int_arg(&m.store, &a[2])?, int_arg(&m.store, &a[3])?);
            let sub = m.store.dr(&a[4]);
            if matches!(sub, Term::Cmp(_)) {
                return Err(type_error(&m.store, if as_atom { "atom" } else { "string" }, &sub));
            }
            let (cands, fixed): (Vec<(i64, i64)>, Option<Term>) = if !is_var(&sub) {
                // only where Sub occurs; Sub matches on text, as sub_atom(abc, B, L, A, "b")
                let sc: Vec<char> = text(&m.store, &sub, "string")?.chars().collect();
                let k = sc.len() as i64;
                ((0..(n - k + 1).max(0)).filter(|&b| s[b as usize..].starts_with(&sc)).map(|b| (b, k)).collect(), Some(sub))
            } else {
                let c = match (b, l, af) {
                    (Some(b), Some(l), _) => vec![(b, l)],
                    (Some(b), None, Some(af)) => vec![(b, n - b - af)],
                    (None, Some(l), Some(af)) => vec![(n - l - af, l)],
                    (Some(b), None, None) => if (0..=n).contains(&b) { (0..=n - b).map(|l| (b, l)).collect() } else { vec![] },
                    (None, Some(l), None) => if (0..=n).contains(&l) { (0..=n - l).map(|b| (b, l)).collect() } else { vec![] },
                    (None, None, Some(af)) => if (0..=n).contains(&af) { (0..=n - af).map(|b| (b, n - af - b)).collect() } else { vec![] },
                    (None, None, None) => (0..=n).flat_map(|b| (0..=n - b).map(move |l| (b, l))).collect(),
                };
                (c, None)
            };
            (Rc::new(s), Rc::new(cands), 0, fixed)
        }
    };
    let n = s.len() as i64;
    while i < cands.len() {
        let (b, l) = cands[i];
        i += 1;
        if b < 0 || l < 0 || b + l > n {
            continue;
        }
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        let sub = match &fixed {
            Some(x) => x.clone(),
            None => {
                let t: String = s[b as usize..(b + l) as usize].iter().collect();
                if as_atom { Term::atom(&t) } else { Term::string(&t) }
            }
        };
        if m.unify(&a[1], &Term::Int(b)) && m.unify(&a[2], &Term::Int(l)) && m.unify(&a[3], &Term::Int(n - b - l)) && m.unify(&a[4], &sub) {
            let next: Option<State> = if i < cands.len() { Some(Rc::new((s.clone(), cands.clone(), i, fixed.clone()))) } else { None };
            return Ok((true, next));
        }
        m.store.restore(mark, nv);
    }
    Ok((false, None))
}

fn sub_atom(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    sub_text(m, a, state, true)
}
fn sub_string(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    sub_text(m, a, state, false)
}

// ---------- format/3 ----------

fn ferr(msg: &str) -> PlError {
    PlError::new("format", format!("format/3: {}", msg)).formal(Term::cmp_s("format", vec![Term::atom(msg)]))
}

fn argtype(store: &Store, d: char, x: &Term) -> PlError {
    let ds = d.to_string();
    let (f, _) = store.to_template(&Term::cmp_s("format_argument_type", vec![Term::atom(&ds), x.clone()]));
    PlError::new("format_argument_type", format!("format/3: ~{} cannot print `{}`", d, fmt(store, x, true))).formal(f)
}

/// 1234567 -> 1,234,567
fn group(digits: &str) -> String {
    let mut out = String::new();
    let n = digits.len();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (n - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn nonfinite(x: f64) -> Option<String> {
    if x.is_nan() {
        Some("nan".into())
    } else if x.is_infinite() {
        Some(if x > 0.0 { "inf".into() } else { "-inf".into() })
    } else {
        None
    }
}

/// `x` with `n` digits after the point, rounding the exact value half to even, as C's printf does.
fn fixed(x: &N, n: usize) -> String {
    match x {
        N::F(f) => nonfinite(*f).unwrap_or_else(|| format!("{:.*}", n, f)),
        _ => {
            let t = int_text(&x.clone().to_term());
            if n > 0 { format!("{}.{}", t, "0".repeat(n)) } else { t }
        }
    }
}

/// C's `%.*e`: one digit before the point, a sign and at least two digits in the exponent.
fn c_exp(x: f64, prec: usize) -> String {
    if let Some(s) = nonfinite(x) {
        return s;
    }
    let s = format!("{:.*e}", prec, x);
    let (mant, e) = s.split_once('e').unwrap();
    let e: i64 = e.parse().unwrap();
    format!("{}e{}{:02}", mant, if e < 0 { '-' } else { '+' }, e.abs())
}

/// C's `%.*g`.
fn c_gen(x: f64, prec: usize) -> String {
    if let Some(s) = nonfinite(x) {
        return s;
    }
    let p = if prec == 0 { 1 } else { prec };
    let es = format!("{:.*e}", p - 1, x);
    let e: i64 = es.split_once('e').unwrap().1.parse().unwrap();
    let mut s = if (e as i128) < p as i128 && e >= -4 { format!("{:.*}", (p as i64 - 1 - e) as usize, x) } else { c_exp(x, p - 1) };
    // drop trailing zeros (and a trailing point) from the fraction
    let (num, exp) = match s.find('e') {
        Some(k) => (s[..k].to_string(), s[k..].to_string()),
        None => (s.clone(), String::new()),
    };
    if num.contains('.') {
        let t = num.trim_end_matches('0').trim_end_matches('.');
        s = format!("{}{}", t, exp);
    }
    s
}

/// The text `format/3` produces for format text `f` and the argument terms `args`.
pub fn format_text(store: &Store, f: &str, args: Vec<Term>) -> Res<String> {
    let f: Vec<char> = f.chars().collect();
    let mut out: Vec<char> = Vec::new();
    let mut fills: Vec<(usize, char)> = Vec::new(); // fill points since the last column stop
    let (mut stop, mut seg, mut shift): (i64, usize, i64) = (0, 0, 0);
    let mut args: std::collections::VecDeque<Term> = args.into();
    let n = f.len();
    let mut i = 0;
    macro_rules! take {
        () => {
            match args.pop_front() {
                Some(x) => x,
                None => return Err(ferr("not enough arguments")),
            }
        };
    }
    fn line_start(out: &[char]) -> usize {
        out.iter().rposition(|&c| c == '\n').map(|p| p + 1).unwrap_or(0)
    }
    // A column stop at `target`; as in SWI-Prolog, a column the text overflows pushes later `~N|` columns right.
    let column = |out: &mut Vec<char>, fills: &mut Vec<(usize, char)>, stop: &mut i64, seg: &mut usize, shift: &mut i64, target: i64, absolute: bool| {
        let line = line_start(out);
        if out[(*seg).min(out.len())..].contains(&'\n') {
            *stop = 0;
            *shift = 0;
        }
        let cur = (out.len() - line) as i64;
        let mut target = target;
        if absolute {
            target += *shift;
        }
        if cur > target {
            *shift += cur - target;
        }
        if target > cur {
            let pad = (target - cur) as usize;
            let pts: Vec<(usize, char)> = if fills.is_empty() { vec![(out.len(), ' ')] } else { fills.clone() };
            let (base, rem) = (pad / pts.len(), pad % pts.len());
            for k in (0..pts.len()).rev() {
                // the remainder goes to the last fill points, as in SWI
                let (pos, ch) = pts[k];
                let w = base + if k >= pts.len() - rem { 1 } else { 0 };
                out.splice(pos..pos, std::iter::repeat(ch).take(w));
            }
        }
        *stop = target.max(cur);
        fills.clear();
        *seg = out.len();
    };
    while i < n {
        let c = f[i];
        if c != '~' {
            out.push(c);
            i += 1;
            continue;
        }
        i += 1;
        if i >= n {
            return Err(ferr("truncated format specification"));
        }
        let mut arg: Option<i64> = None;
        if f[i] == '*' {
            let t = take!();
            match eval(store, &t)? {
                N::I(v) if v >= 0 => arg = Some(v),
                _ => return Err(ferr("no or negative integer for `*' argument")),
            }
            i += 1;
        } else if f[i] == '`' {
            if i + 1 >= n {
                return Err(ferr("truncated format specification"));
            }
            arg = Some(f[i + 1] as i64);
            i += 2;
        } else {
            let mut j = i;
            while j < n && f[j].is_ascii_digit() {
                j += 1;
            }
            if j > i {
                arg = Some(f[i..j].iter().collect::<String>().parse().unwrap_or(i64::MAX));
                i = j;
            }
        }
        if i >= n {
            return Err(ferr("truncated format specification"));
        }
        let d = f[i];
        i += 1;
        let push = |out: &mut Vec<char>, s: &str| out.extend(s.chars());
        match d {
            'w' => {
                let t = take!();
                push(&mut out, &fmt(store, &t, false))
            }
            'p' | 'q' => {
                let t = take!();
                push(&mut out, &fmt(store, &t, true))
            }
            'a' => {
                let x = store.dr(&take!());
                match &x {
                    Term::Atom(a) => push(&mut out, &atoms::name(*a)),
                    Term::Str(s) => push(&mut out, s),
                    _ => return Err(argtype(store, 'a', &x)),
                }
            }
            'd' | 'D' => {
                let t = take!();
                let x = eval(store, &t)?;
                let xb = match &x {
                    N::I(v) => BigInt::from(*v),
                    N::B(b) => b.clone(),
                    N::F(_) => return Err(argtype(store, d, &x.to_term())),
                };
                let sign = if xb.is_negative() { "-" } else { "" };
                let mut digits = xb.abs().to_string();
                let k = arg.unwrap_or(0).max(0) as usize;
                let g = |s: &str| if d == 'D' { group(s) } else { s.to_string() };
                if k > 0 {
                    if digits.len() < k + 1 {
                        digits = format!("{}{}", "0".repeat(k + 1 - digits.len()), digits);
                    }
                    let (ip, fp) = digits.split_at(digits.len() - k);
                    push(&mut out, &format!("{}{}.{}", sign, g(ip), fp));
                } else {
                    push(&mut out, &format!("{}{}", sign, g(&digits)));
                }
            }
            'e' | 'f' | 'g' => {
                let t = take!();
                let x = eval(store, &t)?;
                let k = arg.unwrap_or(6).max(0) as usize;
                if d == 'f' {
                    push(&mut out, &fixed(&x, k));
                } else {
                    let v = match &x {
                        N::I(i) => *i as f64,
                        N::B(b) => match b.to_f64() {
                            Some(v) if v.is_finite() => v,
                            _ => return Err(crate::arith::eval_error("float_overflow")),
                        },
                        N::F(v) => *v,
                    };
                    push(&mut out, &if d == 'e' { c_exp(v, k) } else { c_gen(v, k) });
                }
            }
            'c' => {
                let x = store.dr(&take!());
                let ch = match &x {
                    Term::Int(v) if (0..=0x10FFFF).contains(v) => char::from_u32(*v as u32),
                    _ => None,
                };
                match ch {
                    Some(ch) => out.extend(std::iter::repeat(ch).take(arg.unwrap_or(1).max(0) as usize)),
                    None => return Err(argtype(store, 'c', &x)),
                }
            }
            'r' | 'R' => {
                let t = take!();
                let x = eval(store, &t)?;
                let xb = match &x {
                    N::I(v) => BigInt::from(*v),
                    N::B(b) => b.clone(),
                    N::F(_) => return Err(argtype(store, d, &x.to_term())),
                };
                let base = arg.unwrap_or(8);
                if !(2..=36).contains(&base) {
                    return Err(ferr("radix must be between 2 and 36"));
                }
                let mut ds = if xb.is_zero() { "0".to_string() } else { xb.abs().to_str_radix(base as u32) };
                if d == 'R' {
                    ds = ds.to_uppercase();
                }
                push(&mut out, &format!("{}{}", if xb.is_negative() { "-" } else { "" }, ds));
            }
            's' => {
                // a string, a code or char list, or an atom
                let x = store.dr(&take!());
                if !(matches!(x, Term::Atom(_) | Term::Str(_)) || x.as_cmp(atoms::DOT, 2).is_some()) {
                    return Err(argtype(store, 's', &x));
                }
                match text(store, &x, "text") {
                    Ok(s) => push(&mut out, &s),
                    Err(_) => return Err(argtype(store, 's', &x)),
                }
            }
            'n' => out.extend(std::iter::repeat('\n').take(arg.unwrap_or(1).max(0) as usize)),
            '~' => out.push('~'),
            'i' => {
                take!();
            }
            't' => fills.push((out.len(), arg.and_then(|v| char::from_u32(v as u32)).unwrap_or(' '))),
            '|' => {
                let (t, abs) = match arg {
                    None => ((out.len() - line_start(&out)) as i64, false),
                    Some(a) => (a, true),
                };
                column(&mut out, &mut fills, &mut stop, &mut seg, &mut shift, t, abs);
            }
            '+' => {
                if out[seg.min(out.len())..].contains(&'\n') {
                    // a newline since the last column stop: columns count from the new line
                    stop = 0;
                    shift = 0;
                }
                let t = stop + arg.unwrap_or(8);
                column(&mut out, &mut fills, &mut stop, &mut seg, &mut shift, t, false);
            }
            _ => {
                let ds = d.to_string();
                return Err(PlError::new("existence_error", format!("format/3: unknown directive `~{}`", d))
                    .formal(Term::cmp_s("existence_error", vec![Term::atom("format_character"), Term::atom(&ds)])));
            }
        }
    }
    if !args.is_empty() {
        return Err(ferr("too many arguments"));
    }
    Ok(out.into_iter().collect())
}

/// format(+Sink, +Format, +Args), Sink one of atom(A), string(S), codes(C), codes(C, Tail), chars(C), chars(C, Tail).
fn format3(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let sink = m.store.dr(&a[0]);
    if is_var(&sink) {
        return Err(inst_error("format/3: the output sink is unbound"));
    }
    let f = m.store.dr(&a[1]);
    if is_var(&f) {
        return Err(inst_error("format/3: the format is unbound"));
    }
    let ftxt = text(&m.store, &f, "text")?;
    let args = m.store.dr(&a[2]);
    let (items, tail) = list_items(&m.store, &args);
    let args = if tail.is_atom(NIL) { items } else { vec![args] };
    let s = format_text(&m.store, &ftxt, args)?;
    if let Term::Cmp(c) = &sink {
        let k = (&*atoms::name(c.name), c.args.len());
        let r = match k {
            ("atom", 1) => Some(Term::atom(&s)),
            ("string", 1) => Some(Term::string(&s)),
            ("codes", 1) => Some(codes(&s, nil())),
            ("codes", 2) => Some(codes(&s, c.args[1].clone())),
            ("chars", 1) => Some(chars(&s, nil())),
            ("chars", 2) => Some(chars(&s, c.args[1].clone())),
            _ => None,
        };
        if let Some(r) = r {
            return Ok(m.unify(&c.args[0], &r));
        }
    }
    let (fm, _) = m.store.to_template(&Term::cmp_s("existence_error", vec![Term::atom("stream"), sink.clone()]));
    Err(PlError::new(
        "existence_error",
        format!("format/3: `{}` is not an output plogic supports; use atom(A), string(S), codes(C) or chars(C)", fmt(&m.store, &sink, true)),
    )
    .formal(fm))
}

pub fn register(b: &mut Map<PKey, Builtin>) {
    let dets: &[(&str, usize, DetFn)] = &[
        ("split_string", 4, split_string),
        ("atom_string", 2, atom_string),
        ("number_string", 2, number_string),
        ("string_codes", 2, string_codes),
        ("string_chars", 2, string_chars),
        ("string_length", 2, string_length),
        ("string_to_atom", 2, string_to_atom),
        ("string_lines", 2, string_lines),
        ("string_lower", 2, string_lower),
        ("string_upper", 2, string_upper),
        ("upcase_atom", 2, upcase_atom),
        ("downcase_atom", 2, downcase_atom),
        ("text_to_string", 2, text_to_string),
        ("term_string", 2, term_string),
        ("term_to_atom", 2, term_to_atom),
        ("atomic_list_concat", 2, alc2),
        ("atomic_list_concat", 3, alc3),
        ("format", 3, format3),
    ];
    for (n, a, f) in dets {
        b.insert((atoms::atom(n), *a), Builtin::Det(*f));
    }
    b.insert((atoms::atom("sub_atom"), 5), Builtin::Nondet(sub_atom));
    b.insert((atoms::atom("sub_string"), 5), Builtin::Nondet(sub_string));
    b.insert((atoms::atom("string_code"), 3), Builtin::Nondet(string_code));
    b.insert((atoms::atom("string_concat"), 3), Builtin::Nondet(string_concat));
}
