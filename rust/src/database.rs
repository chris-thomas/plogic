//! The dynamic database: `assertz/1`, `asserta/1`, `assert/1`, `retract/1`, `retractall/1`,
//! `clause/2` and `abolish/1` (a port of database.py).
//!
//! Predicates created by `assert*`, `retractall` or a `:- dynamic` directive are dynamic; consulted
//! predicates are static. Running calls see the clauses as they were when called: `assertz` grows a
//! `Pred` in place (calls bound their snapshot by its clause count), while `asserta` and `retract`
//! build a new `Pred`.
use crate::fxhash::Map;
use crate::arith::{inst_error, type_error};
use crate::atoms::{self, Atom, NECK, TRUE};
use crate::builtins::list_items;
use crate::error::{PlError, Res};
use crate::solver::{clause_body, compile_clause, Builtin, Db, DetFn, Machine, NondetFn, PKey, Pred, PredRef, State, StoredClause};
use crate::term::{Store, Term};
use crate::writer::fmt;
use std::cell::RefCell;
use std::rc::Rc;

fn pi(key: PKey) -> Term {
    Term::cmp(atoms::SLASH, vec![Term::Atom(key.0), Term::Int(key.1 as i64)])
}

fn perm(action: &str, typ: &str, key: PKey, why: &str) -> PlError {
    PlError::new("permission_error", format!("cannot {} {}/{}: {}", action, atoms::name(key.0), key.1, why))
        .formal(Term::cmp_s("permission_error", vec![Term::atom(action), Term::atom(typ), pi(key)]))
}

fn callable(store: &Store, t: &Term, what: &str) -> Res<Term> {
    let t = store.dr(t);
    match t {
        Term::Var(_) => Err(inst_error(&format!("{} is an unbound variable", what))),
        Term::Atom(_) | Term::Cmp(_) => Ok(t),
        _ => Err(type_error(store, "callable", &t)),
    }
}

/// Head and body of a clause term (`H :- B` or a fact).
fn split_clause(store: &Store, t: &Term) -> Res<(Term, Term)> {
    let t = store.dr(t);
    if let Some(c) = t.as_cmp(NECK, 2) {
        return Ok((callable(store, &c.args[0], "the clause head")?, store.dr(&c.args[1])));
    }
    Ok((callable(store, &t, "the clause")?, Term::Atom(TRUE)))
}

pub fn key_of(h: &Term) -> PKey {
    h.key().unwrap()
}

/// The dynamic `Pred` for `key` (created if `create`), or None if it doesn't exist.
fn modifiable(db: &mut Db, key: PKey, create: bool) -> Res<Option<PredRef>> {
    if db.is_builtin(&key) {
        return Err(perm("modify", "static_procedure", key, "it is a built-in predicate"));
    }
    if db.library.contains_key(&key) && !db.db.contains_key(&key) {
        return Err(perm("modify", "static_procedure", key, "it is a library predicate"));
    }
    if let Some(p) = db.db.get(&key) {
        if !p.borrow().dynamic {
            let why = format!(
                "it was consulted, so it is static (declare it with `:- dynamic {}/{}.` to change it at run time)",
                atoms::name(key.0),
                key.1
            );
            return Err(perm("modify", "static_procedure", key, &why));
        }
        return Ok(Some(p.clone()));
    }
    if create {
        let p = Rc::new(RefCell::new(Pred::new(Vec::new(), true)));
        db.db.insert(key, p.clone());
        return Ok(Some(p));
    }
    Ok(None)
}

/// Handle `dynamic(Spec)`: `f/1`, `(f/1, g/2)` or `[f/1, g/2]`.
pub fn declare_dynamic(db: &mut Db, store: &Store, spec: &Term, line: usize) -> Res<()> {
    let spec = store.dr(spec);
    let mut items = if spec.as_cmp(atoms::DOT, 2).is_some() { list_items(store, &spec).0 } else { Vec::new() };
    if items.is_empty() {
        let mut stack = vec![spec];
        while let Some(s) = stack.pop() {
            let s = store.dr(&s);
            if let Some(c) = s.as_cmp(atoms::COMMA, 2) {
                stack.push(c.args[1].clone());
                stack.push(c.args[0].clone());
            } else {
                items.push(s);
            }
        }
    }
    for s in items {
        let s = store.dr(&s);
        let key = match s.as_cmp(atoms::SLASH, 2).map(|c| (store.dr(&c.args[0]), store.dr(&c.args[1]))) {
            Some((Term::Atom(a), Term::Int(n))) => (a, n as usize),
            _ => {
                let f = fmt(store, &s, true);
                return Err(PlError::new("type_error", format!("dynamic: expected name/arity, found `{}`", f))
                    .with_str("expected", "predicate_indicator")
                    .with_str("culprit", f)
                    .with_int("line", line as i64));
            }
        };
        if db.is_builtin(&key) || db.library.contains_key(&key) {
            return Err(perm("modify", "static_procedure", key, "it is a built-in or library predicate"));
        }
        let (exists, dynamic, has_clauses) = match db.db.get(&key) {
            Some(p) => {
                let p = p.borrow();
                (true, p.dynamic, !p.clauses.is_empty())
            }
            None => (false, false, false),
        };
        if exists && !dynamic && has_clauses {
            return Err(perm(
                "modify",
                "static_procedure",
                key,
                "an earlier consult defined it as static; declare it dynamic in the same program text as its clauses",
            ));
        }
        if !exists || !dynamic {
            db.db.insert(key, Rc::new(RefCell::new(Pred::new(Vec::new(), true))));
        }
    }
    Ok(())
}

fn do_assert(m: &mut Machine, a: &[Term], front: bool) -> Res<bool> {
    let (head, body) = split_clause(&m.store, &a[0])?;
    if body.is_number() {
        return Err(type_error(&m.store, "callable", &body));
    }
    let key = key_of(&head);
    let p = modifiable(&mut m.db.borrow_mut(), key, true)?.unwrap();
    let term = if body.is_atom(TRUE) { head } else { Term::cmp(NECK, vec![head, body]) };
    let (tmpl, n) = m.store.to_template(&term);
    let text = fmt(&m.store, &a[0], true) + ".";
    let c = Rc::new(compile_clause(&m.store, &tmpl, n, 0, &text)?);
    if front {
        let mut cs = vec![c];
        cs.extend(p.borrow().clauses.iter().cloned());
        m.db.borrow_mut().db.insert(key, Rc::new(RefCell::new(Pred::new(cs, true))));
    } else {
        p.borrow_mut().add(c);
    }
    Ok(true)
}

fn assertz(m: &mut Machine, a: &[Term]) -> Res<bool> {
    do_assert(m, a, false)
}
fn asserta(m: &mut Machine, a: &[Term]) -> Res<bool> {
    do_assert(m, a, true)
}

/// Unify the head arguments of clause `c` with `head`'s; the clause variables go in `vs`.
fn match_head(store: &mut Store, c: &StoredClause, head: &Term, vs: &mut Vec<Option<Term>>) -> bool {
    match (&c.head, head) {
        (Term::Cmp(hc), Term::Cmp(h)) => hc.args.iter().zip(h.args.iter()).all(|(pa, ta)| store.unify_head(pa, ta, vs)),
        _ => true,
    }
}

/// First clause at or after `i` (of the first `n`) matching `head :- body`; its index, or None.
fn find_match(m: &mut Machine, p: &PredRef, n: usize, mut i: usize, head: &Term, body: &Term) -> Option<usize> {
    while i < n {
        let c = p.borrow().clauses[i].clone();
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        let mut vs = vec![None; c.nvars];
        if match_head(&mut m.store, &c, head, &mut vs) {
            let b = clause_body(&mut m.store, &c, &mut vs);
            if m.unify(body, &b) {
                return Some(i);
            }
        }
        m.store.restore(mark, nv);
        i += 1;
    }
    None
}

fn retract(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (head, body) = split_clause(&m.store, &a[0])?;
    let (key, p, n, i): (PKey, PredRef, usize, usize) = match state {
        Some(st) => st.downcast_ref::<(PKey, PredRef, usize, usize)>().unwrap().clone(),
        None => {
            let key = key_of(&head);
            match modifiable(&mut m.db.borrow_mut(), key, false)? {
                None => return Ok((false, None)), // ISO: retract on an unknown predicate fails
                Some(p) => {
                    let n = p.borrow().clauses.len();
                    (key, p, n, 0)
                }
            }
        }
    };
    let i = match find_match(m, &p, n, i, &head, &body) {
        None => return Ok((false, None)),
        Some(i) => i,
    };
    let gone = p.borrow().clauses[i].clone();
    let cur = m.db.borrow().db.get(&key).cloned();
    if let Some(cur) = cur {
        let keep: Option<Vec<Rc<StoredClause>>> = {
            let cb = cur.borrow();
            if cb.clauses.iter().any(|x| Rc::ptr_eq(x, &gone)) {
                Some(cb.clauses.iter().filter(|x| !Rc::ptr_eq(x, &gone)).cloned().collect())
            } else {
                None
            }
        };
        if let Some(keep) = keep {
            let dynamic = cur.borrow().dynamic;
            m.db.borrow_mut().db.insert(key, Rc::new(RefCell::new(Pred::new(keep, dynamic))));
        }
    }
    let next: Option<State> = if i + 1 < n { Some(Rc::new((key, p, n, i + 1))) } else { None };
    Ok((true, next))
}

fn retractall(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let head = callable(&m.store, &a[0], "the head")?;
    let key = key_of(&head);
    let p = modifiable(&mut m.db.borrow_mut(), key, true)?.unwrap();
    let clauses: Vec<Rc<StoredClause>> = p.borrow().clauses.clone();
    let mut keep = Vec::new();
    for c in &clauses {
        let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
        let mut vs = vec![None; c.nvars];
        let hit = match_head(&mut m.store, c, &head, &mut vs);
        m.store.restore(mark, nv);
        if !hit {
            keep.push(c.clone());
        }
    }
    if keep.len() != clauses.len() {
        m.db.borrow_mut().db.insert(key, Rc::new(RefCell::new(Pred::new(keep, true))));
    }
    Ok(true)
}

fn clause(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (p, n, i): (PredRef, usize, usize) = match state {
        Some(st) => st.downcast_ref::<(PredRef, usize, usize)>().unwrap().clone(),
        None => {
            let head = callable(&m.store, &a[0], "the head")?;
            let body = m.store.dr(&a[1]);
            if body.is_number() {
                return Err(type_error(&m.store, "callable", &body));
            }
            let key = key_of(&head);
            if m.db.borrow().is_builtin(&key) {
                return Err(perm("access", "private_procedure", key, "it is a built-in predicate"));
            }
            let p = {
                let db = m.db.borrow();
                db.db.get(&key).or_else(|| db.library.get(&key)).cloned()
            };
            match p {
                None => return Ok((false, None)),
                Some(p) => {
                    let n = p.borrow().clauses.len();
                    (p, n, 0)
                }
            }
        }
    };
    let head = m.store.dr(&a[0]);
    let body = a[1].clone();
    match find_match(m, &p, n, i, &head, &body) {
        None => Ok((false, None)),
        Some(i) => Ok((true, if i + 1 < n { Some(Rc::new((p, n, i + 1)) as State) } else { None })),
    }
}

fn abolish(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let s = m.store.dr(&a[0]);
    if matches!(s, Term::Var(_)) {
        return Err(inst_error("abolish/1: the predicate indicator is unbound"));
    }
    let c = match s.as_cmp(atoms::SLASH, 2) {
        Some(c) => c,
        None => return Err(type_error(&m.store, "predicate_indicator", &s)),
    };
    let (name, n) = (m.store.dr(&c.args[0]), m.store.dr(&c.args[1]));
    if matches!(name, Term::Var(_)) || matches!(n, Term::Var(_)) {
        return Err(inst_error("abolish/1: the predicate indicator is not fully instantiated"));
    }
    let name: Atom = match name {
        Term::Atom(x) => x,
        _ => return Err(type_error(&m.store, "atom", &name)),
    };
    let n = match n {
        Term::Int(i) => i,
        Term::Big(_) => return Ok(true), // no predicate has such an arity
        _ => return Err(type_error(&m.store, "integer", &n)),
    };
    if n < 0 {
        return Ok(true);
    }
    let key = (name, n as usize);
    if modifiable(&mut m.db.borrow_mut(), key, false)?.is_some() {
        m.db.borrow_mut().db.remove(&key);
    }
    Ok(true)
}

pub fn register(b: &mut Map<PKey, Builtin>) {
    let dets: &[(&str, usize, DetFn)] =
        &[("assertz", 1, assertz), ("assert", 1, assertz), ("asserta", 1, asserta), ("retractall", 1, retractall), ("abolish", 1, abolish)];
    for (n, a, f) in dets {
        b.insert((atoms::atom(n), *a), Builtin::Det(*f));
    }
    let nondets: &[(&str, usize, NondetFn)] = &[("retract", 1, retract), ("clause", 2, clause)];
    for (n, a, f) in nondets {
        b.insert((atoms::atom(n), *a), Builtin::Nondet(*f));
    }
}
