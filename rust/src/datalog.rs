//! Datalog mode: consult-time checks, stratification and semi-naive bottom-up evaluation (a port of
//! datalog.py). Every derived fact keeps its first derivation, for `explain`, `follows` and traces.
//! Evaluation order follows the Python engine exactly, so step counts, traces and first
//! derivations agree.
use crate::atoms::{self, Atom, NECK, NIL, QUERY};
use crate::error::{PlError, Res};
use crate::fxhash::{Map, Set};
use crate::reader::{read_term, Clause};
use crate::solver::PKey;
use crate::tabling::table_keys;
use crate::term::{Store, Term};
use crate::writer::{fmt, fmt_names};
use num_bigint::BigInt;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::rc::Rc;

/// A Datalog constant: an atom (not `[]`) or an integer.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Val {
    A(Atom),
    I(i64),
    B(Rc<BigInt>),
}

impl Val {
    fn from_term(t: &Term) -> Option<Val> {
        match t {
            Term::Atom(a) if *a != NIL => Some(Val::A(*a)),
            Term::Int(i) => Some(Val::I(*i)),
            Term::Big(b) => Some(Val::B(b.clone())),
            _ => None,
        }
    }
    pub fn to_term(&self) -> Term {
        match self {
            Val::A(a) => Term::Atom(*a),
            Val::I(i) => Term::Int(*i),
            Val::B(b) => Term::Big(b.clone()),
        }
    }
    fn int(&self) -> Option<BigInt> {
        match self {
            Val::I(i) => Some(BigInt::from(*i)),
            Val::B(b) => Some((**b).clone()),
            Val::A(_) => None,
        }
    }
}

pub type Row = Rc<[Val]>;

fn fmt_val(v: &Val) -> String {
    fmt(&Store::default(), &v.to_term(), true)
}

pub fn fmt_fact(key: PKey, row: &[Val]) -> String {
    let st = Store::default();
    if row.is_empty() {
        fmt(&st, &Term::Atom(key.0), true)
    } else {
        fmt(&st, &Term::cmp(key.0, row.iter().map(|v| v.to_term()).collect()), true)
    }
}

fn short(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

const COMPARISONS: &[&str] = &["=", "\\=", "==", "\\==", "<", ">", "=<", ">="];

fn control_name(name: &str) -> Option<&'static str> {
    Some(match name {
        "," => "conjunction",
        ";" => "disjunction (`;`)",
        "->" => "if-then-else (`->`)",
        "*->" => "soft-cut (`*->`)",
        "!" => "cut (`!`)",
        "is" => "arithmetic (`is/2`)",
        "findall" => "`findall/3`",
        "call" => "`call/N`",
        "=:=" => "arithmetic comparison (`=:=`)",
        "=\\=" => "arithmetic comparison (`=\\=`)",
        _ => return None,
    })
}

const NOLISTS: &str = "there are no lists";
const NOAGG: &str = "there are no lists or aggregates; derive the facts you need with rules";
const NOCTL: &str = "write the inner goal as an ordinary body literal";
const NOARITH: &str = "there is no arithmetic, only comparisons (`<`, `=<`, `>`, `>=`) of bound integers";
const NOSIDE: &str = "rules cannot have side effects";
const TYPETEST: &str = "there are no type tests; every argument is an atom or an integer";
const STDORDER: &str = "to keep each pair only once, use `\\=`, or `<` when the values are integers";
const FORALL: &str = "for \"every X has Y\", define a helper for a counterexample and negate it: `missing(X) :- x(X), \\+ y(X).`";

/// The hint for a Prolog predicate that Datalog mode lacks, or None.
pub fn habit_hint(name: &str, n: usize) -> Option<&'static str> {
    let (arities, hint): (&[usize], &str) = match name {
        "@<" | "@>" | "@=<" | "@>=" => (&[2], STDORDER),
        "compare" => (&[3], STDORDER),
        "setof" | "bagof" | "aggregate_all" | "aggregate" => (&[3, 4], NOAGG),
        "forall" => (&[2], FORALL),
        "length" | "member" | "memberchk" | "append" | "nth0" | "nth1" | "last" | "msort" | "sort" | "predsort" | "reverse"
        | "sum_list" | "sumlist" | "max_list" | "min_list" | "list_to_set" | "exclude" | "include" | "maplist" => (&[1, 2, 3], NOLISTS),
        "once" | "ignore" => (&[1], NOCTL),
        "between" | "succ" | "plus" => (&[2, 3], NOARITH),
        "write" | "writeln" | "print" | "format" | "nl" | "assert" | "asserta" | "assertz" | "retract" => (&[0, 1, 2], NOSIDE),
        "var" | "nonvar" | "atom" | "number" | "integer" | "atomic" | "compound" | "ground" | "is_list" => (&[1], TYPETEST),
        _ => return None,
    };
    if arities.contains(&n) {
        Some(hint)
    } else {
        None
    }
}

fn kname(k: PKey) -> String {
    format!("{}/{}", atoms::name(k.0), k.1)
}

/// A rule argument: a constant, a variable slot, or `_` (in a negated literal).
#[derive(Clone, Debug)]
pub enum A {
    C(Val),
    V(usize),
    Anon,
}

#[derive(Clone, Debug)]
pub enum Lit {
    Pos(PKey, Vec<A>),
    Neg(PKey, Vec<A>),
    Cmp(&'static str, A, A),
}

pub struct Rule {
    pub index: usize,
    pub head: Vec<A>,
    pub key: PKey,
    pub body: Vec<Lit>,
    pub nvars: usize,
    pub line: usize,
    pub text: String,
    pub deps: Vec<(PKey, bool)>,
}

/// A set of tuples with lazily built hash indexes on bound positions.
#[derive(Default)]
pub struct Relation {
    pub rows: Vec<Row>,
    pub set: Set<Row>,
    idx: RefCell<Map<Vec<usize>, Map<Vec<Val>, Vec<Row>>>>,
}

impl Relation {
    pub fn add(&mut self, row: Row) -> bool {
        if self.set.contains(&row) {
            return false;
        }
        self.set.insert(row.clone());
        for (pos, ix) in self.idx.get_mut().iter_mut() {
            let k: Vec<Val> = pos.iter().map(|&i| row[i].clone()).collect();
            ix.entry(k).or_default().push(row.clone());
        }
        self.rows.push(row);
        true
    }

    fn lookup(&self, pos: &[usize], vals: &[Val]) -> Vec<Row> {
        if pos.is_empty() {
            return self.rows.clone();
        }
        let mut idx = self.idx.borrow_mut();
        let ix = idx.entry(pos.to_vec()).or_insert_with(|| {
            let mut m: Map<Vec<Val>, Vec<Row>> = Map::default();
            for r in &self.rows {
                m.entry(pos.iter().map(|&i| r[i].clone()).collect()).or_default().push(r.clone());
            }
            m
        });
        ix.get(vals).cloned().unwrap_or_default()
    }

    fn any(&self, pos: &[usize], vals: &[Val]) -> bool {
        if pos.is_empty() {
            return !self.rows.is_empty();
        }
        !self.lookup(pos, vals).is_empty()
    }
}

// ---------- compiling clauses ----------

/// Checks one clause and compiles it to slot-based literals.
struct Compiler<'a> {
    line: usize,
    text: String,
    names: &'a [(String, u32)],
    slots: Vec<u32>, // template variable index by slot
    query: bool,
}

impl<'a> Compiler<'a> {
    fn fmt(&self, t: &Term) -> String {
        fmt_names(&Store::default(), t, true, self.names)
    }

    fn name_of(&self, arg: u32) -> String {
        self.names.iter().find(|(_, j)| *j == arg).map(|(n, _)| n.clone()).unwrap_or_else(|| "_".into())
    }

    fn fail(&self, cat: &str, msg: String) -> PlError {
        if self.query {
            PlError::new(cat, format!("query `{}` {}", self.text, msg))
        } else {
            PlError::new(cat, format!("line {}: `{}` {}", self.line, self.text, msg)).with_int("line", self.line as i64)
        }
    }

    fn unsupported(&self, what: String, hint: Option<&str>) -> PlError {
        let h = hint.map(|h| format!("; {}", h)).unwrap_or_default();
        self.fail("unsupported_construct", format!("uses {}, which Datalog mode does not support{}", what, h))
    }

    fn arg(&mut self, t: &Term, anon_ok: bool) -> Res<A> {
        match t {
            Term::Arg(i) => {
                let named = self.names.iter().any(|(_, j)| j == i);
                if !named && anon_ok {
                    return Ok(A::Anon);
                }
                let s = match self.slots.iter().position(|x| x == i) {
                    Some(s) => s,
                    None => {
                        self.slots.push(*i);
                        self.slots.len() - 1
                    }
                };
                Ok(A::V(s))
            }
            _ => {
                if let Some(v) = Val::from_term(t) {
                    return Ok(A::C(v));
                }
                let f = self.fmt(t);
                Err(match t {
                    Term::Float(_) => self.unsupported(format!("the float `{}` (only atoms and integers are allowed)", f), None),
                    Term::Str(_) => self.unsupported(format!("the string `{}` (only atoms and integers are allowed)", f), None),
                    Term::Atom(_) => self.unsupported(format!("the list `{}`", f), None),
                    Term::Cmp(c) if c.name == atoms::DOT && c.args.len() == 2 => self.unsupported(format!("the list `{}`", f), None),
                    Term::Cmp(c) if matches!(&*atoms::name(c.name), "+" | "-" | "*" | "/" | "//" | "mod" | "^" | "**") && (1..=2).contains(&c.args.len()) => {
                        self.unsupported(format!("the arithmetic expression `{}`", f), None)
                    }
                    _ => self.unsupported(format!("the compound term `{}` (only atoms, integers and variables are allowed as arguments)", f), None),
                })
            }
        }
    }

    fn atom(&mut self, t: &Term, anon_ok: bool) -> Res<(PKey, Vec<A>)> {
        match t {
            Term::Atom(a) => Ok(((*a, 0), Vec::new())),
            Term::Cmp(c) => {
                let mut args = Vec::new();
                for a in c.args.iter() {
                    args.push(self.arg(a, anon_ok)?);
                }
                Ok(((c.name, c.args.len()), args))
            }
            _ => unreachable!(),
        }
    }

    fn literal(&mut self, g: &Term) -> Res<Lit> {
        let (name, n, args): (Atom, usize, &[Term]) = match g {
            Term::Arg(_) => return Err(self.unsupported("a variable as a goal".into(), None)),
            Term::Atom(a) => (*a, 0, &[]),
            Term::Cmp(c) => (c.name, c.args.len(), &c.args),
            _ => return Err(self.unsupported(format!("`{}` as a goal", self.fmt(g)), None)),
        };
        let nm = atoms::name(name);
        let nm = &*nm;
        let a0_cmp = |names: &[&str]| -> Option<String> {
            match args.first() {
                Some(Term::Cmp(c)) if c.args.len() == 2 && names.contains(&&*atoms::name(c.name)) => Some(atoms::name(c.name).to_string()),
                _ => None,
            }
        };
        if (nm == ";" || nm == "*->") && n == 2 {
            if let Some(inner) = a0_cmp(&["->", "*->"]) {
                return Err(self.unsupported(
                    format!("{} with an else branch", control_name(&inner).unwrap()),
                    Some("write one rule per case, with the condition (or its negation with `\\+`) in each body"),
                ));
            }
        }
        if nm == "->" && n == 2 {
            return Err(self.unsupported(control_name(nm).unwrap().into(), Some("put the condition in the rule body as an ordinary literal")));
        }
        if nm == ";" && n == 2 {
            return Err(self.unsupported(control_name(nm).unwrap().into(), Some("write one rule per alternative")));
        }
        if control_name(nm).is_some() && !(nm == "," && n != 2) {
            return Err(self.unsupported(control_name(nm).unwrap().into(), None));
        }
        if (nm == "not" || nm == "\\+") && n == 1 {
            if let Term::Cmp(c) = &args[0] {
                if c.name == atoms::COMMA {
                    return Err(self.unsupported(
                        format!("`{}` applied to the conjunction `{}`", nm, self.fmt(&args[0])),
                        Some("define a helper predicate for the conjunction and negate that: `both(X) :- a(X), b(X).` then `\\+ both(X)`"),
                    ));
                }
            }
        }
        if nm == "not" && n == 1 && matches!(args[0], Term::Atom(_) | Term::Cmp(_)) {
            let hint = format!("write negation as `\\+ {}`", self.fmt(&args[0]));
            return Err(self.unsupported(format!("`not/1` in `{}`", self.fmt(g)), Some(&hint)));
        }
        if let Some(hint) = habit_hint(nm, n) {
            if args.iter().any(|a| !matches!(a, Term::Arg(_) | Term::Atom(_) | Term::Int(_) | Term::Big(_))) {
                return Err(self.unsupported(format!("the Prolog predicate `{}/{}`", nm, n), Some(hint)));
            }
        }
        if nm == "\\+" && n == 1 {
            let inner = &args[0];
            let bad = match inner {
                Term::Atom(_) | Term::Cmp(_) => {
                    let iname = atoms::name(inner.key().unwrap().0);
                    COMPARISONS.contains(&&*iname) || control_name(&iname).is_some() || &*iname == "\\+"
                }
                _ => true,
            };
            if bad {
                return Err(self.unsupported(format!("`\\+` applied to `{}` (negate a single predicate call)", self.fmt(inner)), None));
            }
            let (key, a) = self.atom(inner, true)?;
            return Ok(Lit::Neg(key, a));
        }
        if n == 2 {
            if let Some(op) = COMPARISONS.iter().find(|c| **c == nm) {
                let a = self.arg(&args[0], false)?;
                let b = self.arg(&args[1], false)?;
                return Ok(Lit::Cmp(op, a, b));
            }
        }
        if n == 0 && matches!(nm, "true" | "fail" | "false") {
            return Err(self.unsupported(format!("`{}`", nm), None));
        }
        let (key, a) = self.atom(g, false)?;
        Ok(Lit::Pos(key, a))
    }
}

fn vars(args: &[A]) -> Vec<usize> {
    args.iter().filter_map(|a| if let A::V(i) = a { Some(*i) } else { None }).collect()
}

fn lit_vars(l: &Lit) -> Vec<usize> {
    match l {
        Lit::Pos(_, a) | Lit::Neg(_, a) => vars(a),
        Lit::Cmp(_, a, b) => vars(&[a.clone(), b.clone()]),
    }
}

fn flatten(t: &Term) -> Vec<Term> {
    let mut goals = Vec::new();
    let mut stack = vec![t.clone()];
    while let Some(g) = stack.pop() {
        if let Some(c) = g.as_cmp(atoms::COMMA, 2) {
            stack.push(c.args[1].clone());
            stack.push(c.args[0].clone());
        } else {
            goals.push(g);
        }
    }
    goals
}

pub enum Compiled {
    Fact(PKey, Row),
    Rule(Rule),
}

/// Check a clause for Datalog mode and compile it.
fn compile_rule(c: &Clause, index: usize) -> Res<Compiled> {
    let mut cp = Compiler { line: c.line, text: short(&c.text), names: &c.varnames, slots: Vec::new(), query: false };
    let term = &c.term;
    let (head, body) = match term.as_cmp(NECK, 2) {
        Some(x) => (x.args[0].clone(), Some(x.args[1].clone())),
        None => (term.clone(), None),
    };
    if head.as_cmp(NECK, 1).is_some() || head.as_cmp(QUERY, 1).is_some() {
        return Err(cp.unsupported("a directive (`:- ...`)".into(), None));
    }
    if !matches!(head, Term::Atom(_) | Term::Cmp(_)) {
        return Err(cp.fail("type_error", "has a head that is not a predicate".into()));
    }
    let hname = atoms::name(head.key().unwrap().0);
    if COMPARISONS.contains(&&*hname) || control_name(&hname).is_some() || &*hname == "\\+" {
        return Err(cp.fail("permission_error", format!("redefines the built-in {}", hname)));
    }
    let (key, hargs) = cp.atom(&head, false)?;
    let body = match body {
        None => {
            if hargs.iter().any(|a| !matches!(a, A::C(_))) {
                let names: Vec<String> = cp.slots.iter().map(|&i| cp.name_of(i)).collect();
                let s = if names.len() > 1 { "s" } else { "" };
                return Err(cp.fail("unsafe_rule", format!("is a fact with variable{} {}; facts must be ground", s, names.join(", "))));
            }
            let row: Row = hargs.iter().map(|a| if let A::C(v) = a { v.clone() } else { unreachable!() }).collect();
            return Ok(Compiled::Fact(key, row));
        }
        Some(b) => b,
    };
    let mut goals = Vec::new();
    for g in flatten(&body) {
        goals.push(cp.literal(&g)?);
    }
    let names: Vec<String> = cp.slots.iter().map(|&i| cp.name_of(i)).collect();
    let mut bound: Set<usize> = Set::default();
    for l in &goals {
        if let Lit::Pos(_, a) = l {
            bound.extend(vars(a));
        }
    }
    let mut changed = true;
    while changed {
        // `X = a` and `X = Y` with one side bound bind the other side
        changed = false;
        for l in &goals {
            if let Lit::Cmp("=", a, b) = l {
                let sides = [a, b];
                if sides.iter().any(|s| match s {
                    A::C(_) => true,
                    A::V(i) => bound.contains(i),
                    A::Anon => false,
                }) {
                    for s in sides {
                        if let A::V(i) = s {
                            if bound.insert(*i) {
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
    }
    let unsafe_ = |vs: Vec<usize>, where_: String| -> Res<()> {
        // distinct variables, by name (two `_` are listed twice, as in Python)
        let mut slots: Vec<usize> = vs.into_iter().filter(|v| !bound.contains(v)).collect();
        slots.sort();
        slots.dedup();
        let mut bad: Vec<String> = slots.iter().map(|&v| names[v].clone()).collect();
        bad.sort();
        if !bad.is_empty() {
            let s = if bad.len() > 1 { "s" } else { "" };
            return Err(cp.fail("unsafe_rule", format!("is unsafe: variable{} {} {} must also appear in a positive body literal", s, bad.join(", "), where_)));
        }
        Ok(())
    };
    unsafe_(vars(&hargs), "in the head".into())?;
    for l in &goals {
        match l {
            Lit::Neg(k, a) => unsafe_(vars(a), format!("in `\\+ {}/{}`", atoms::name(k.0), k.1))?,
            Lit::Cmp(op, _, _) if *op != "=" => unsafe_(lit_vars(l), format!("in the comparison `{}`", op))?,
            _ => {}
        }
    }
    let deps = goals
        .iter()
        .filter_map(|l| match l {
            Lit::Pos(k, _) => Some((*k, false)),
            Lit::Neg(k, _) => Some((*k, true)),
            _ => None,
        })
        .collect();
    Ok(Compiled::Rule(Rule { index, head: hargs, key, nvars: cp.slots.len(), line: c.line, text: cp.text.clone(), body: schedule(goals), deps }))
}

/// Order literals: each filter (comparison, negation) runs as soon as its variables are bound.
fn schedule(goals: Vec<Lit>) -> Vec<Lit> {
    let mut out = Vec::new();
    let mut bound: Set<usize> = Set::default();
    let mut rest = goals;
    let side_ok = |s: &A, bound: &Set<usize>| match s {
        A::C(_) => true,
        A::V(i) => bound.contains(i),
        A::Anon => false,
    };
    while !rest.is_empty() {
        let ready = |l: &Lit, bound: &Set<usize>| match l {
            Lit::Cmp("=", a, b) => side_ok(a, bound) || side_ok(b, bound),
            Lit::Cmp(..) => lit_vars(l).iter().all(|v| bound.contains(v)),
            Lit::Neg(_, a) => vars(a).iter().all(|v| bound.contains(v)),
            Lit::Pos(..) => false,
        };
        let i = rest
            .iter()
            .position(|l| !matches!(l, Lit::Pos(..)) && ready(l, &bound))
            .or_else(|| rest.iter().position(|l| matches!(l, Lit::Pos(..))))
            .unwrap_or(0);
        let f = rest.remove(i);
        match &f {
            Lit::Pos(_, a) => bound.extend(vars(a)),
            Lit::Cmp("=", ..) => bound.extend(lit_vars(&f)),
            _ => {}
        }
        out.push(f);
    }
    out
}

fn int_cmp(a: &Val, b: &Val) -> Ordering {
    match (a, b) {
        (Val::I(x), Val::I(y)) => x.cmp(y),
        _ => a.int().unwrap().cmp(&b.int().unwrap()),
    }
}

fn cmp(op: &str, a: &Option<Val>, b: &Option<Val>) -> Res<bool> {
    if matches!(op, "<" | ">" | "=<" | ">=") {
        for x in [a, b] {
            if !matches!(x, Some(Val::I(_) | Val::B(_))) {
                let f = x.as_ref().map(fmt_val).unwrap_or_else(|| "None".into());
                return Err(PlError::new("type_error", format!("expected a number, found `{}` in `{}`", f, op)).with_str("expected", "evaluable").with_str("culprit", f));
            }
        }
        let o = int_cmp(a.as_ref().unwrap(), b.as_ref().unwrap());
        return Ok(match op {
            "<" => o == Ordering::Less,
            ">" => o == Ordering::Greater,
            "=<" => o != Ordering::Greater,
            _ => o != Ordering::Less,
        });
    }
    let same = a == b;
    Ok(if op == "=" || op == "==" { same } else { !same })
}

/// Iterative Tarjan. Strongly connected components, dependencies first.
fn sccs(nodes: &[PKey], edges: &Map<PKey, Vec<PKey>>) -> Vec<Vec<PKey>> {
    let mut index: Map<PKey, usize> = Map::default();
    let mut low: Map<PKey, usize> = Map::default();
    let mut onstack: Set<PKey> = Set::default();
    let mut stack: Vec<PKey> = Vec::new();
    let mut out = Vec::new();
    let mut counter = 0;
    let empty: Vec<PKey> = Vec::new();
    for &root in nodes {
        if index.contains_key(&root) {
            continue;
        }
        let mut work: Vec<(PKey, usize)> = vec![(root, 0)];
        index.insert(root, counter);
        low.insert(root, counter);
        counter += 1;
        stack.push(root);
        onstack.insert(root);
        while let Some(&(v, i)) = work.last() {
            let es = edges.get(&v).unwrap_or(&empty);
            if i < es.len() {
                work.last_mut().unwrap().1 += 1;
                let w = es[i];
                if !index.contains_key(&w) {
                    index.insert(w, counter);
                    low.insert(w, counter);
                    counter += 1;
                    stack.push(w);
                    onstack.insert(w);
                    work.push((w, 0));
                } else if onstack.contains(&w) {
                    let m = low[&v].min(index[&w]);
                    low.insert(v, m);
                }
                continue;
            }
            work.pop();
            if let Some(&(u, _)) = work.last() {
                let m = low[&u].min(low[&v]);
                low.insert(u, m);
            }
            if low[&v] == index[&v] {
                let mut comp = Vec::new();
                loop {
                    let w = stack.pop().unwrap();
                    onstack.remove(&w);
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                out.push(comp);
            }
        }
    }
    out
}

#[derive(Clone)]
pub enum Prov {
    Given(usize, String),
    Rule(usize, Vec<(PKey, Row)>, Vec<(PKey, Row)>),
}

/// The given facts, by predicate in first-seen order; each fact keeps its first (line, text).
#[derive(Clone, Default)]
pub struct Edb {
    pub keys: Vec<PKey>,
    pub rows: Map<PKey, Vec<(Row, usize, String)>>,
    seen: Map<PKey, Set<Row>>,
}

impl Edb {
    fn add(&mut self, key: PKey, row: Row, line: usize, text: String) {
        if !self.rows.contains_key(&key) {
            self.keys.push(key);
        }
        if self.seen.entry(key).or_default().insert(row.clone()) {
            self.rows.entry(key).or_default().push((row, line, text));
        }
    }
}

/// One entry of the derivation log (Datalog traces).
pub struct Derivation {
    pub fact: String,
    pub rule: usize,
    pub line: usize,
    pub premises: Vec<String>,
}

/// A node of a proof tree (`explain`), in post-order; premises refer to earlier nodes.
pub struct Node {
    pub fact: String,
    pub given: bool,
    pub line: usize,
    pub clause: String,
    pub rule: usize,
    pub premises: Vec<usize>,
    pub absent: Vec<String>,
}

/// Why `explain` or `follows` rejected its fact text: not a fact, or not ground.
pub enum FactError {
    NotFact(String),
    NotGround(String),
    Pl(PlError),
}

type Model = Map<PKey, Relation>;

/// A Datalog program: facts, rules, the computed model and each fact's first derivation.
#[derive(Default)]
pub struct Datalog {
    pub edb: Edb,
    pub rules: Vec<Rc<Rule>>,
    strata: Vec<Vec<PKey>>,
    dirty: bool,
    model: Model,
    prov: Map<(PKey, Row), Prov>,
    log: Vec<(PKey, Row)>,
}

pub type Solutions = Vec<Vec<(String, Val)>>;

impl Datalog {
    pub fn new() -> Datalog {
        Datalog { dirty: true, ..Default::default() }
    }

    // ---------- loading and checks ----------

    pub fn add(&mut self, clauses: &[Clause]) -> Res<()> {
        let mut edb = self.edb.clone();
        let mut rules = self.rules.clone();
        let st = Store::default();
        for c in clauses {
            if let Some(d) = c.term.as_cmp(NECK, 1) {
                if let Term::Cmp(t) = &d.args[0] {
                    if t.name == atoms::atom("table") {
                        table_keys(&st, &t.args[0], c.line)?; // every Datalog predicate is evaluated to completion already
                        continue;
                    }
                }
            }
            match compile_rule(c, rules.len())? {
                Compiled::Rule(r) => rules.push(Rc::new(r)),
                Compiled::Fact(k, row) => edb.add(k, row, c.line, short(&c.text)),
            }
        }
        let strata = stratify(&edb, &rules)?;
        self.edb = edb;
        self.rules = rules;
        self.strata = strata;
        self.dirty = true;
        Ok(())
    }

    // ---------- evaluation ----------

    /// Compute the model (semi-naive, stratum by stratum), spending `budget` steps.
    fn compute(&mut self, budget: &mut i64) -> Res<()> {
        let mut defined: Set<PKey> = self.edb.keys.iter().copied().collect();
        defined.extend(self.rules.iter().map(|r| r.key));
        for r in &self.rules {
            for (k, _) in &r.deps {
                if !defined.contains(k) {
                    let kn = kname(*k);
                    if let Some(h) = habit_hint(&atoms::name(k.0), k.1) {
                        return Err(PlError::new(
                            "unsupported_construct",
                            format!("line {}: `{}` uses the Prolog predicate `{}`, which Datalog mode does not support; {}", r.line, r.text, kn, h),
                        )
                        .with_int("line", r.line as i64)
                        .with_str("predicate", kn));
                    }
                    return Err(PlError::new("existence_error", format!("line {}: `{}` uses {}, which has no facts or rules", r.line, r.text, kn))
                        .with_int("line", r.line as i64)
                        .with_str("predicate", kn));
                }
            }
        }
        let mut model: Model = Map::default();
        let mut prov: Map<(PKey, Row), Prov> = Map::default();
        let mut log = Vec::new();
        for k in &self.edb.keys {
            let rel = model.entry(*k).or_default();
            for (row, line, text) in &self.edb.rows[k] {
                rel.add(row.clone());
                prov.insert((*k, row.clone()), Prov::Given(*line, text.clone()));
            }
        }
        for comp in &self.strata {
            let cset: Set<PKey> = comp.iter().copied().collect();
            let rules: Vec<Rc<Rule>> = self.rules.iter().filter(|r| cset.contains(&r.key)).cloned().collect();
            if rules.is_empty() {
                continue;
            }
            for k in comp {
                model.entry(*k).or_default();
            }
            let mut delta = round(&rules, &mut model, None, &cset, &mut prov, &mut log, budget)?;
            while !delta.is_empty() {
                let rec: Vec<Rc<Rule>> = rules.iter().filter(|r| r.deps.iter().any(|(k, n)| cset.contains(k) && !n)).cloned().collect();
                delta = round(&rec, &mut model, Some(&delta), &cset, &mut prov, &mut log, budget)?;
            }
        }
        self.model = model;
        self.prov = prov;
        self.log = log;
        self.dirty = false;
        Ok(())
    }

    fn ensure(&mut self) -> Res<()> {
        if self.dirty {
            let mut b: i64 = 1_000_000_000_000;
            self.compute(&mut b)?;
        }
        Ok(())
    }

    /// The facts of `key` in the model.
    pub fn facts(&mut self, key: PKey) -> Res<Vec<Row>> {
        self.ensure()?;
        Ok(self.model.get(&key).map(|r| r.rows.clone()).unwrap_or_default())
    }

    // ---------- queries ----------

    /// Answer `query`: the solutions as (variable name, value) pairs, sorted by their text; the
    /// steps spent (rows examined, including computing the model if it was out of date), also on
    /// an error; and the derivation log if `trace`.
    pub fn query(&mut self, query: &str, max_steps: i64, trace: bool, max_trace_events: usize) -> (Res<Solutions>, i64, Option<Vec<Derivation>>) {
        // a syntax error stops the query before evaluation starts, so its trace is empty
        let parsed = match read_term(query) {
            Ok(x) => x,
            Err(e) => return (Err(e), 0, if trace { Some(Vec::new()) } else { None }),
        };
        let mut budget = max_steps;
        let r = self.query_inner(parsed, &mut budget);
        let tr = if trace { Some(self.derivation_log(max_trace_events)) } else { None };
        (r, max_steps - budget, tr)
    }

    fn query_inner(&mut self, parsed: (Term, usize, Vec<(String, u32)>), budget: &mut i64) -> Res<Solutions> {
        let (goal, _, varnames) = parsed;
        if self.dirty {
            self.compute(budget)?;
        }
        let text = short(&fmt_names(&Store::default(), &goal, true, &varnames));
        let mut cp = Compiler { line: 0, text, names: &varnames, slots: Vec::new(), query: true };
        let mut goals = Vec::new();
        for g in flatten(&goal) {
            goals.push(cp.literal(&g)?);
        }
        for l in &goals {
            if let Lit::Pos(k, _) | Lit::Neg(k, _) = l {
                if !self.model.contains_key(k) && !self.edb.rows.contains_key(k) {
                    let kn = kname(*k);
                    if let Some(h) = habit_hint(&atoms::name(k.0), k.1) {
                        return Err(PlError::new(
                            "unsupported_construct",
                            format!("query `{}` uses the Prolog predicate `{}`, which Datalog mode does not support; {}", cp.text, kn, h),
                        )
                        .with_str("predicate", kn));
                    }
                    return Err(PlError::new("existence_error", format!("unknown predicate {}", kn)).with_str("predicate", kn));
                }
            }
        }
        let body = schedule(goals);
        let mut bound: Set<usize> = Set::default();
        let side_ok = |s: &A, bound: &Set<usize>| match s {
            A::C(_) => true,
            A::V(i) => bound.contains(i),
            A::Anon => false,
        };
        for l in &body {
            match l {
                Lit::Pos(_, a) => bound.extend(vars(a)),
                Lit::Cmp("=", a, b) if side_ok(a, &bound) || side_ok(b, &bound) => bound.extend(lit_vars(l)),
                _ => {
                    if matches!(l, Lit::Cmp("=", ..)) || !lit_vars(l).iter().all(|v| bound.contains(v)) {
                        return Err(PlError::new(
                            "unsafe_rule",
                            format!("query `{}`: a variable in a negation or comparison is not bound by a positive literal", cp.text),
                        ));
                    }
                }
            }
        }
        // the query's named variables (not `_...`) that the compiled goal uses, in first-occurrence order
        let slot_of: Vec<(String, usize)> = varnames
            .iter()
            .filter(|(k, _)| !k.starts_with('_'))
            .filter_map(|(k, i)| cp.slots.iter().position(|x| x == i).map(|s| (k.clone(), s)))
            .collect();
        let mut seen: Set<Vec<Option<Val>>> = Set::default();
        let mut sols: Vec<Vec<(String, Option<Val>)>> = Vec::new();
        let mut env = vec![None; cp.slots.len()];
        join(&body, &self.model, None, None, &mut env, budget, None, &mut |env, _, _| {
            let vals: Vec<Option<Val>> = slot_of.iter().map(|(_, s)| env[*s].clone()).collect();
            if seen.insert(vals.clone()) {
                sols.push(slot_of.iter().map(|(k, _)| k.clone()).zip(vals).collect());
            }
            Ok(true)
        })?;
        let key = |s: &Vec<(String, Option<Val>)>| -> Vec<String> { s.iter().map(|(_, v)| v.as_ref().map(fmt_val).unwrap_or_default()).collect() };
        sols.sort_by_cached_key(key);
        Ok(sols.into_iter().map(|s| s.into_iter().filter_map(|(k, v)| v.map(|v| (k, v))).collect()).collect())
    }

    // ---------- provenance ----------

    pub fn derivation_log(&self, cap: usize) -> Vec<Derivation> {
        let mut out = Vec::new();
        for (k, row) in &self.log {
            if out.len() >= cap {
                out.push(Derivation { fact: String::new(), rule: usize::MAX, line: 0, premises: Vec::new() }); // truncated
                break;
            }
            if let Some(Prov::Rule(ri, prem, _)) = self.prov.get(&(*k, row.clone())) {
                let r = &self.rules[*ri];
                out.push(Derivation { fact: fmt_fact(*k, row), rule: *ri, line: r.line, premises: prem.iter().map(|(k, r)| fmt_fact(*k, r)).collect() });
            }
        }
        out
    }

    fn ground(&self, text: &str) -> Result<(PKey, Row), FactError> {
        let (t, _, names) = read_term(text).map_err(FactError::Pl)?;
        if !matches!(t, Term::Atom(_) | Term::Cmp(_)) {
            return Err(FactError::NotFact(text.into()));
        }
        let mut cp = Compiler { line: 0, text: short(text), names: &names, slots: Vec::new(), query: false };
        let (key, args) = cp.atom(&t, false).map_err(FactError::Pl)?;
        if args.iter().any(|a| !matches!(a, A::C(_))) {
            return Err(FactError::NotGround(text.into()));
        }
        Ok((key, args.iter().map(|a| if let A::C(v) = a { v.clone() } else { unreachable!() }).collect()))
    }

    /// The proof tree of `fact` as nodes in post-order (the last is the root), or None if it does not hold.
    pub fn explain(&mut self, fact: &str) -> Result<Option<Vec<Node>>, FactError> {
        self.ensure().map_err(FactError::Pl)?;
        let root = self.ground(fact)?;
        if !self.prov.contains_key(&root) {
            return Ok(None);
        }
        let mut nodes: Vec<Node> = Vec::new();
        let mut at: Map<(PKey, Row), usize> = Map::default();
        let mut stack = vec![(root.clone(), false)];
        while let Some((f, done)) = stack.pop() {
            // post-order, so no recursion on long derivation chains
            if at.contains_key(&f) {
                continue;
            }
            let p = self.prov[&f].clone();
            match p {
                Prov::Given(line, clause) => {
                    at.insert(f.clone(), nodes.len());
                    nodes.push(Node { fact: fmt_fact(f.0, &f.1), given: true, line, clause, rule: 0, premises: Vec::new(), absent: Vec::new() });
                }
                Prov::Rule(ri, prem, negs) => {
                    if !done {
                        stack.push((f.clone(), true));
                        for q in prem.iter() {
                            if !at.contains_key(q) {
                                stack.push((q.clone(), false));
                            }
                        }
                        continue;
                    }
                    let r = &self.rules[ri];
                    let premises = prem.iter().map(|q| at[q]).collect();
                    at.insert(f.clone(), nodes.len());
                    nodes.push(Node {
                        fact: fmt_fact(f.0, &f.1),
                        given: false,
                        line: r.line,
                        clause: r.text.clone(),
                        rule: r.index,
                        premises,
                        absent: negs.iter().map(|(k, r)| fmt_fact(*k, r)).collect(),
                    });
                }
            }
        }
        Ok(Some(nodes)) // the root completes last
    }

    /// True if one rule application derives `fact` from `from_facts` plus the program's facts. The
    /// premises in `from_facts` are taken as given; negated literals are checked against the model.
    pub fn follows(&mut self, fact: &str, from_facts: &[String]) -> Result<bool, FactError> {
        self.ensure().map_err(FactError::Pl)?;
        let (key, row) = self.ground(fact)?;
        let mut db: Model = Map::default();
        for k in &self.edb.keys {
            let rel = db.entry(*k).or_default();
            for (r, _, _) in &self.edb.rows[k] {
                rel.add(r.clone());
            }
        }
        for f in from_facts {
            let (k, r) = self.ground(f)?;
            db.entry(k).or_default().add(r);
        }
        for rule in &self.rules {
            if rule.key != key {
                continue;
            }
            let mut env: Vec<Option<Val>> = vec![None; rule.nvars];
            let mut ok = true;
            for (a, x) in rule.head.iter().zip(row.iter()) {
                match a {
                    A::C(v) => {
                        if v != x {
                            ok = false
                        }
                    }
                    A::V(i) => match &env[*i] {
                        None => env[*i] = Some(x.clone()),
                        Some(cur) => {
                            if cur != x {
                                ok = false
                            }
                        }
                    },
                    A::Anon => {}
                }
            }
            if !ok {
                continue;
            }
            let mut found = false;
            let mut b: i64 = 1_000_000_000;
            join(&rule.body, &db, None, None, &mut env, &mut b, Some(&self.model), &mut |_, _, _| {
                found = true;
                Ok(false)
            })
            .map_err(FactError::Pl)?;
            if found {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

fn stratify(edb: &Edb, rules: &[Rc<Rule>]) -> Res<Vec<Vec<PKey>>> {
    let mut keys: Vec<PKey> = edb.keys.clone();
    keys.extend(rules.iter().map(|r| r.key));
    let mut edges: Map<PKey, Vec<PKey>> = Map::default();
    let mut neg = Vec::new();
    for r in rules {
        for (k, is_neg) in &r.deps {
            edges.entry(r.key).or_default().push(*k);
            if *is_neg {
                neg.push((r.clone(), *k));
            }
        }
    }
    let mut nodes: Vec<PKey> = Vec::new();
    let mut seen: Set<PKey> = Set::default();
    for k in keys.iter().copied().chain(rules.iter().flat_map(|r| r.deps.iter().map(|d| d.0))) {
        if seen.insert(k) {
            nodes.push(k);
        }
    }
    let comps = sccs(&nodes, &edges);
    let mut where_: Map<PKey, usize> = Map::default();
    for (i, comp) in comps.iter().enumerate() {
        for k in comp {
            where_.insert(*k, i);
        }
    }
    for (r, k) in neg {
        if where_[&r.key] == where_[&k] {
            let mut cyc: Vec<PKey> = comps[where_[&k]].clone();
            cyc.sort_by(|a, b| atoms::name(a.0).cmp(&atoms::name(b.0)).then(a.1.cmp(&b.1)));
            let cyc: Vec<String> = cyc.iter().map(|k| kname(*k)).collect();
            return Err(PlError::new(
                "unstratified_negation",
                format!(
                    "line {}: `{}` negates {}, which depends on {} (recursion through negation among {})",
                    r.line,
                    r.text,
                    kname(k),
                    kname(r.key),
                    cyc.join(", ")
                ),
            )
            .with_int("line", r.line as i64)
            .with_str("predicate", kname(k)));
        }
    }
    Ok(comps)
}

fn head_row(r: &Rule, env: &[Option<Val>]) -> Row {
    r.head
        .iter()
        .map(|a| match a {
            A::C(v) => v.clone(),
            A::V(i) => env[*i].clone().expect("head variable bound"),
            A::Anon => unreachable!(),
        })
        .collect()
}

/// One semi-naive round: derive new facts from `rules`; with `delta`, each rule joins one literal
/// of the current stratum against the facts new in the last round.
fn round(
    rules: &[Rc<Rule>],
    model: &mut Model,
    delta: Option<&Model>,
    cset: &Set<PKey>,
    prov: &mut Map<(PKey, Row), Prov>,
    log: &mut Vec<(PKey, Row)>,
    budget: &mut i64,
) -> Res<Model> {
    let mut new_keys: Vec<PKey> = Vec::new();
    let mut new: Map<PKey, (Vec<Row>, Set<Row>)> = Map::default();
    for r in rules {
        let sources: Vec<Option<usize>> = match delta {
            None => vec![None],
            Some(dl) => r
                .body
                .iter()
                .enumerate()
                .filter_map(|(i, l)| match l {
                    Lit::Pos(k, _) if cset.contains(k) && dl.contains_key(k) => Some(Some(i)),
                    _ => None,
                })
                .collect(),
        };
        for d in sources {
            let mut env = vec![None; r.nvars];
            let m: &Model = model;
            join(&r.body, m, delta, d, &mut env, budget, None, &mut |env, prem, negs| {
                let row = head_row(r, env);
                if m[&r.key].set.contains(&row) || new.get(&r.key).is_some_and(|n| n.1.contains(&row)) {
                    return Ok(true);
                }
                if !new.contains_key(&r.key) {
                    new_keys.push(r.key);
                }
                let e = new.entry(r.key).or_default();
                e.0.push(row.clone());
                e.1.insert(row.clone());
                prov.insert((r.key, row.clone()), Prov::Rule(r.index, prem, negs));
                log.push((r.key, row));
                Ok(true)
            })?;
        }
    }
    let mut out: Model = Map::default();
    for k in new_keys {
        let rel = out.entry(k).or_default();
        for row in &new[&k].0 {
            model.get_mut(&k).unwrap().add(row.clone());
            rel.add(row.clone());
        }
    }
    Ok(out)
}

type JoinFn<'f> = dyn FnMut(&[Option<Val>], Vec<(PKey, Row)>, Vec<(PKey, Row)>) -> Res<bool> + 'f;

fn arg_val(a: &A, env: &[Option<Val>]) -> Option<Val> {
    match a {
        A::C(v) => Some(v.clone()),
        A::V(i) => env[*i].clone(),
        A::Anon => None,
    }
}

/// Call `f(env, premises, negated)` for each way to satisfy `body`; `f` returns false to stop.
/// Iterative over literals; each row examined costs one step of `budget`.
#[allow(clippy::too_many_arguments)]
fn join(
    body: &[Lit],
    model: &Model,
    delta: Option<&Model>,
    d: Option<usize>,
    env: &mut Vec<Option<Val>>,
    budget: &mut i64,
    neg_model: Option<&Model>,
    f: &mut JoinFn<'_>,
) -> Res<()> {
    let n = body.len();
    if n == 0 {
        f(env, Vec::new(), Vec::new())?;
        return Ok(());
    }
    let neg_model = neg_model.unwrap_or(model);
    let mut prem: Vec<Option<(PKey, Row)>> = vec![None; n];
    let mut iters: Vec<(Vec<Option<Row>>, usize)> = vec![(Vec::new(), 0); n];
    let mut bound_here: Vec<Vec<usize>> = vec![Vec::new(); n];
    let enter = |i: usize, env: &[Option<Val>]| -> Vec<Option<Row>> {
        match &body[i] {
            Lit::Pos(k, args) => {
                let src = if Some(i) == d { delta.unwrap() } else { model };
                match src.get(k) {
                    None => Vec::new(),
                    Some(rel) => {
                        let pos: Vec<usize> = (0..args.len()).filter(|&j| matches!(args[j], A::C(_)) || matches!(args[j], A::V(s) if env[s].is_some())).collect();
                        let vals: Vec<Val> = pos.iter().map(|&j| arg_val(&args[j], env).unwrap()).collect();
                        rel.lookup(&pos, &vals).into_iter().map(Some).collect()
                    }
                }
            }
            _ => vec![None],
        }
    };
    iters[0] = (enter(0, env), 0);
    let mut i: isize = 0;
    while i >= 0 {
        let iu = i as usize;
        for &v in &bound_here[iu] {
            env[v] = None;
        }
        bound_here[iu].clear();
        let l = &body[iu];
        let mut ok = false;
        while iters[iu].1 < iters[iu].0.len() {
            let row = iters[iu].0[iters[iu].1].clone();
            iters[iu].1 += 1;
            *budget -= 1;
            if *budget < 0 {
                let mut e = PlError::new("step_limit", "step limit exceeded while evaluating the Datalog program");
                e.limit = true;
                return Err(e);
            }
            if *budget & 0xFFFF == 0 && crate::solver::INTERRUPT.with(|h| h.borrow().as_ref().is_some_and(|f| f())) {
                let mut e = PlError::new("interrupted", "interrupted");
                e.limit = true;
                return Err(e);
            }
            let (m, newly) = match_lit(l, row.as_ref(), env, neg_model)?;
            if m {
                ok = true;
                bound_here[iu] = newly;
                prem[iu] = match l {
                    Lit::Pos(k, _) => Some((*k, row.unwrap())),
                    _ => None,
                };
                break;
            }
        }
        if !ok {
            i -= 1;
            continue;
        }
        if iu == n - 1 {
            let p: Vec<(PKey, Row)> = prem.iter().flatten().cloned().collect();
            let negs: Vec<(PKey, Row)> = body
                .iter()
                .filter_map(|l| match l {
                    Lit::Neg(k, a) if a.iter().all(|x| !matches!(x, A::Anon)) => Some((*k, a.iter().map(|x| arg_val(x, env).unwrap()).collect())),
                    _ => None,
                })
                .collect();
            if !f(env, p, negs)? {
                return Ok(());
            }
            continue;
        }
        i += 1;
        let nu = i as usize;
        iters[nu] = (enter(nu, env), 0);
    }
    Ok(())
}

/// Check literal `l` (with `row` for a positive literal); `(ok, newly bound slots)`.
fn match_lit(l: &Lit, row: Option<&Row>, env: &mut [Option<Val>], model: &Model) -> Res<(bool, Vec<usize>)> {
    match l {
        Lit::Pos(_, args) => {
            let row = row.unwrap();
            let mut newly = Vec::new();
            for (a, x) in args.iter().zip(row.iter()) {
                if let A::V(s) = a {
                    match &env[*s] {
                        None => {
                            env[*s] = Some(x.clone());
                            newly.push(*s);
                        }
                        Some(cur) => {
                            if cur != x {
                                for &v in &newly {
                                    env[v] = None;
                                }
                                return Ok((false, Vec::new()));
                            }
                        }
                    }
                }
            }
            Ok((true, newly))
        }
        Lit::Neg(k, args) => match model.get(k) {
            None => Ok((true, Vec::new())),
            Some(rel) => {
                let pos: Vec<usize> = (0..args.len()).filter(|&j| !matches!(args[j], A::Anon)).collect();
                let vals: Vec<Val> = pos.iter().map(|&j| arg_val(&args[j], env).unwrap()).collect();
                Ok((!rel.any(&pos, &vals), Vec::new()))
            }
        },
        Lit::Cmp(op, a, b) => {
            let (va, vb) = (arg_val(a, env), arg_val(b, env));
            if *op == "=" && (va.is_none() || vb.is_none()) {
                let (slot, val) = if va.is_none() { (a, vb) } else { (b, va) };
                if let A::V(s) = slot {
                    env[*s] = val;
                    return Ok((true, vec![*s]));
                }
                return Ok((true, Vec::new()));
            }
            Ok((cmp(op, &va, &vb)?, Vec::new()))
        }
    }
}

