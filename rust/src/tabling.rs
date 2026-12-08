//! Tabling (`:- table p/2`) in Prolog mode, by linear tabling with SCC completion. A port of
//! tabling.py, whose docstring describes the algorithm.
use crate::fxhash::{Map, Set};
use crate::atoms::{self, Atom};
use crate::error::{PlError, Res};
use crate::solver::{Builtin, Machine, PKey, State};
use crate::term::{Store, Term};
use crate::writer::fmt;
use num_bigint::BigInt;
use std::collections::HashSet;
use std::rc::Rc;

pub fn tabled_name(name: &str) -> String {
    format!("$tbl {}", name)
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum VK {
    V(usize),
    A(Atom),
    S(Atom, usize),
    F(u64),
    I(i64),
    B(BigInt),
    T(Rc<str>),
}

/// A key equal for two terms exactly when they are variants (equal up to renaming variables).
pub fn variant_key(store: &Store, t: &Term) -> Vec<VK> {
    let mut out = Vec::new();
    let mut seen: Map<usize, usize> = Map::default();
    let mut stack = vec![t.clone()];
    while let Some(x) = stack.pop() {
        match store.dr(&x) {
            Term::Var(v) => {
                let n = seen.len();
                out.push(VK::V(*seen.entry(v).or_insert(n)))
            }
            Term::Arg(_) => unreachable!(),
            Term::Atom(a) => out.push(VK::A(a)),
            Term::Cmp(c) => {
                out.push(VK::S(c.name, c.args.len()));
                stack.extend(c.args.iter().rev().cloned());
            }
            Term::Float(f) => out.push(VK::F(if f.is_nan() { f64::NAN.to_bits() } else { f.to_bits() })),
            Term::Int(i) => out.push(VK::I(i)),
            Term::Big(b) => out.push(VK::B((*b).clone())),
            Term::Str(s) => out.push(VK::T(s.clone())),
        }
    }
    out
}

/// The predicate keys in a `table` directive: `p/2`, `(p/2, q/1)` or `[p/2, q/1]`.
pub fn table_keys(store: &Store, spec: &Term, line: usize) -> Res<Vec<PKey>> {
    let spec = store.dr(spec);
    let mut items = Vec::new();
    let mut t = spec.clone();
    while let Some(c) = t.as_cmp(atoms::DOT, 2) {
        items.push(c.args[0].clone());
        let nt = store.dr(&c.args[1]);
        t = nt;
    }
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
    let mut keys = Vec::new();
    for s in items {
        let s = store.dr(&s);
        if let Some(c) = s.as_cmp(atoms::SLASH, 2) {
            if let (Term::Atom(a), Term::Int(n)) = (store.dr(&c.args[0]), store.dr(&c.args[1])) {
                keys.push((a, n as usize));
                continue;
            }
        }
        match s {
            Term::Atom(_) | Term::Cmp(_) => {
                return Err(PlError::new(
                    "unsupported_construct",
                    format!(
                        "line {}: `table {}`: plogic supports only plain tabling, given as name/arity (`:- table path/2.`), not answer subsumption or table modes",
                        line,
                        fmt(store, &s, true)
                    ),
                )
                .with_int("line", line as i64))
            }
            _ => {
                let f = fmt(store, &s, true);
                return Err(PlError::new("type_error", format!("table: expected name/arity, found `{}`", f))
                    .with_str("expected", "predicate_indicator")
                    .with_str("culprit", f)
                    .with_int("line", line as i64));
            }
        }
    }
    Ok(keys)
}

/// The clause template that makes `key` tabled: `p(A, B) :- '$tbl_call'(p(A, B), '$tbl p'(A, B))`.
pub fn wrapper_clause(key: PKey) -> (Term, usize) {
    let (name, n) = key;
    let vs: Vec<Term> = (0..n as u32).map(Term::Arg).collect();
    let tn = atoms::atom(&tabled_name(&atoms::name(name)));
    let (head, orig) = if n > 0 { (Term::cmp(name, vs.clone()), Term::cmp(tn, vs)) } else { (Term::Atom(name), Term::Atom(tn)) };
    (Term::cmp(atoms::NECK, vec![head.clone(), Term::cmp_s("$tbl_call", vec![head, orig])]), n)
}

pub struct Table {
    pub answers: Vec<(Term, usize)>,
    keys: Set<Vec<VK>>,
    pub complete: bool,
    pub active: bool,
    idx: u64,
    low: u64,
    round: u64,
    height: usize,
    dep: Option<(usize, u64)>, // (ancestor table, its round number)
}

/// The tables of one query.
#[derive(Default)]
pub struct Space {
    tables: Map<Vec<VK>, usize>,
    by_id: Vec<Table>,
    stack: Vec<usize>,
    incomplete: Vec<usize>,
    counter: u64,
    added: i64,
    rounds: u64,
}

fn space<'m>(m: &'m mut Machine) -> &'m mut Space {
    m.tables.get_or_insert_with(Space::default)
}

/// An exception unwound the choicepoint stack to `height`: drop the evaluations it cut short and their incomplete tables.
pub fn abandon(m: &mut Machine, height: usize) {
    let sp = match m.tables.as_mut() {
        Some(sp) => sp,
        None => return,
    };
    match sp.stack.last() {
        Some(&t) if sp.by_id[t].height > height => {}
        _ => return,
    }
    let mut low = 0;
    while let Some(&t) = sp.stack.last() {
        if sp.by_id[t].height <= height {
            break;
        }
        sp.stack.pop();
        sp.by_id[t].active = false;
        low = sp.by_id[t].idx;
    }
    let drop: HashSet<usize> = sp.incomplete.iter().copied().filter(|&t| sp.by_id[t].idx >= low).collect();
    sp.incomplete.retain(|t| !drop.contains(t));
    sp.tables.retain(|_, t| !drop.contains(t));
}

fn id_of(m: &Machine, t: &Term) -> usize {
    match m.store.dr(t) {
        Term::Int(i) => i as usize,
        _ => panic!("tabling: bad table id"),
    }
}

fn variant(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let k = variant_key(&m.store, &a[0]);
    let sp = space(m);
    let id = match sp.tables.get(&k) {
        Some(&t) => t,
        None => {
            let id = sp.by_id.len();
            sp.by_id.push(Table { answers: Vec::new(), keys: Set::default(), complete: false, active: false, idx: 0, low: 0, round: 0, height: 0, dep: None });
            sp.tables.insert(k, id);
            id
        }
    };
    let t = &sp.by_id[id];
    let st = if t.complete {
        "complete"
    } else if t.active {
        "active"
    } else if matches!(t.dep, Some((anc, r)) if sp.by_id[anc].active && sp.by_id[anc].round == r) {
        "active" // already run in this round
    } else {
        "eval"
    };
    Ok(m.unify(&a[1], &Term::Int(id as i64)) && m.unify(&a[2], &Term::atom(st)))
}

fn answer(m: &mut Machine, a: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
    let (id, mut i) = match state {
        Some(s) => *s.downcast_ref::<(usize, usize)>().unwrap(),
        None => {
            let id = id_of(m, &a[0]);
            let sp = space(m);
            if !sp.by_id[id].complete {
                if let Some(&top) = sp.stack.last() {
                    let t = &sp.by_id[id];
                    let dep = if t.active { t.idx } else { t.low };
                    if dep < sp.by_id[top].low {
                        sp.by_id[top].low = dep;
                    }
                }
            }
            (id, 0)
        }
    };
    loop {
        let (x, n) = {
            let ans = &m.tables.as_ref().unwrap().by_id[id].answers;
            if i >= ans.len() {
                return Ok((false, None));
            }
            ans[i].clone()
        };
        i += 1;
        let mark = m.store.trail.len();
        let nv = m.store.vals.len();
        let mut vs = vec![None; n];
        let t = m.store.instantiate(&x, &mut vs);
        if m.unify(&a[1], &t) {
            return Ok((true, Some(Rc::new((id, i)))));
        }
        m.store.restore(mark, nv);
    }
}

fn push(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let id = id_of(m, &a[0]);
    let h = m.cps.len();
    let sp = space(m);
    sp.counter += 1;
    let c = sp.counter;
    let t = &mut sp.by_id[id];
    t.idx = c;
    t.low = c;
    t.active = true;
    t.round = 0;
    t.dep = None;
    t.height = h;
    if !sp.incomplete.contains(&id) {
        sp.incomplete.push(id);
    }
    sp.stack.push(id);
    Ok(true)
}

fn round(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let id = id_of(m, &a[0]);
    let sp = space(m);
    sp.rounds += 1;
    sp.by_id[id].round = sp.rounds; // unique across tables and re-evaluations, so a stale `dep` never matches
    let added = sp.added;
    Ok(m.unify(&a[1], &Term::Int(added)))
}

fn add(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let id = id_of(m, &a[0]);
    let k = variant_key(&m.store, &a[1]);
    let sp = m.tables.get_or_insert_with(Space::default);
    if !sp.by_id[id].keys.contains(&k) {
        let tmpl = m.store.to_template(&a[1]);
        let sp = m.tables.as_mut().unwrap();
        sp.by_id[id].keys.insert(k);
        sp.by_id[id].answers.push(tmpl);
        sp.added += 1;
    }
    Ok(true)
}

fn pop(m: &mut Machine, a: &[Term]) -> Res<bool> {
    let id = id_of(m, &a[0]);
    let n0 = match m.store.dr(&a[1]) {
        Term::Int(i) => i,
        _ => -1,
    };
    let sp = space(m);
    let t = *sp.stack.last().unwrap();
    assert_eq!(t, id, "tabling: evaluations out of order");
    let mut again = false;
    let (low, idx) = (sp.by_id[t].low, sp.by_id[t].idx);
    if low < idx {
        // depends on an older evaluation, which runs this one again in its next round
        sp.stack.pop();
        sp.by_id[t].active = false;
        let anc = *sp.stack.iter().rev().find(|&&x| sp.by_id[x].idx == low).unwrap();
        sp.by_id[t].dep = Some((anc, sp.by_id[anc].round));
        let top = *sp.stack.last().unwrap();
        if low < sp.by_id[top].low {
            sp.by_id[top].low = low;
        }
    } else if sp.added != n0 {
        again = true;
    } else {
        // a leader at its fixpoint: it and everything evaluated under it are complete
        sp.stack.pop();
        sp.by_id[t].active = false;
        for &x in &sp.incomplete {
            if sp.by_id[x].idx >= idx {
                sp.by_id[x].complete = true;
            }
        }
        let by_id = &sp.by_id;
        sp.incomplete.retain(|&x| !by_id[x].complete);
    }
    Ok(m.unify(&a[2], &Term::atom(if again { "true" } else { "false" })))
}

/// Tables last for one query, so between queries there is nothing to abolish; within a query this
/// drops the complete tables.
fn abolish_all_tables(m: &mut Machine, _a: &[Term]) -> Res<bool> {
    if let Some(sp) = m.tables.as_mut() {
        let by_id = &sp.by_id;
        sp.tables.retain(|_, t| !by_id[*t].complete);
    }
    Ok(true)
}

pub fn register(b: &mut Map<PKey, Builtin>) {
    let mut det = |n: &str, a: usize, f: crate::solver::DetFn| {
        b.insert((atoms::atom(n), a), Builtin::Det(f));
    };
    det("$tbl_variant", 3, variant);
    det("$tbl_push", 1, push);
    det("$tbl_round", 2, round);
    det("$tbl_add", 2, add);
    det("$tbl_pop", 3, pop);
    det("abolish_all_tables", 0, abolish_all_tables);
    b.insert((atoms::atom("$tbl_answer"), 2), Builtin::Nondet(answer));
}
