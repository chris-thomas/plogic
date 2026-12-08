//! A knowledge base plus a query engine, in Prolog mode (a port of engine.py's `consult` and `check`).
use crate::fxhash::{Map, Set};
use crate::atoms::{self, NECK, QUERY};
use crate::error::{Info, PlError, Res};
use crate::reader::{read_program, read_term, Clause};
use crate::solver::{compile_clause, Builtin, Db, Machine, PKey, Pred, PredRef, PyCall, StoredClause, TraceEv};
use crate::tabling::{table_keys, tabled_name, wrapper_clause};
use crate::term::{Store, Term};
use crate::writer::fmt;
use std::cell::RefCell;
use std::rc::Rc;

const LIBRARY: &str = include_str!("../../plogic/library.pl");

thread_local! {
    static BUILTINS: Rc<Map<PKey, Builtin>> = {
        let mut b = Map::default();
        crate::builtins::register(&mut b);
        crate::database::register(&mut b);
        crate::text::register(&mut b);
        crate::tabling::register(&mut b);
        Rc::new(b)
    };
    static LIB: Rc<Map<PKey, PredRef>> = {
        let st = Store::default();
        let mut db: Map<PKey, Pred> = Map::default();
        for c in read_program(LIBRARY).expect("library.pl reads") {
            let sc = compile_clause(&st, &c.term, c.nvars, c.line, &c.text).expect("library.pl compiles");
            db.entry(sc.head.key().unwrap()).or_default().add(Rc::new(sc));
        }
        Rc::new(db.into_iter().map(|(k, p)| (k, Rc::new(RefCell::new(p)))).collect())
    };
}

pub struct Limits {
    pub max_steps: u64,
    pub max_depth: usize,
    pub max_trace_events: usize,
}

/// The outcome of `check`: status `ok`, `error` or `limit`.
pub struct CheckResult {
    pub status: &'static str,
    pub solutions: Vec<Vec<(String, String)>>,
    pub error: Option<PlError>,
    pub steps: u64,
    pub trace: Option<Vec<TraceEv>>,
}

pub struct Engine {
    pub db: Rc<RefCell<Db>>,
    pub tabled: Set<PKey>,
    pub limits: Limits,
    /// Calls registered Python predicates (set by the Python bindings).
    pub py: Option<Rc<dyn PyCall>>,
}

/// A running query: its machine and its named variables (names starting with `_` left out).
pub struct Query {
    pub m: Machine,
    pub names: Vec<(String, Term)>,
}

fn is_table_directive(st: &Store, t: &Term) -> Option<Term> {
    let c = t.as_cmp(NECK, 1).or_else(|| t.as_cmp(QUERY, 1))?;
    let d = st.dr(&c.args[0]);
    let dc = d.as_cmp(atoms::atom("table"), 1)?;
    Some(dc.args[0].clone())
}

impl Engine {
    pub fn new(limits: Limits) -> Engine {
        Engine {
            db: Rc::new(RefCell::new(Db { db: Map::default(), library: LIB.with(|l| l.clone()), builtins: BUILTINS.with(|b| b.clone()), pyfns: Map::default() })),
            tabled: Set::default(),
            limits,
            py: None,
        }
    }

    /// Add the clauses in `text`. On error nothing is added.
    pub fn consult(&mut self, text: &str) -> Res<()> {
        let clauses = read_program(text)?;
        self.add_prolog(&clauses)
    }

    /// Run a supported directive: `dynamic`, `discontiguous` or `set_prolog_flag(double_quotes, V)` (the reader applies it).
    fn directive(&mut self, st: &Store, d: &Term, c: &Clause) -> Res<()> {
        let d = st.dr(d);
        if let Some(x) = d.as_cmp(atoms::atom("dynamic"), 1) {
            return crate::database::declare_dynamic(&mut self.db.borrow_mut(), st, &x.args[0], c.line);
        }
        if d.as_cmp(atoms::atom("discontiguous"), 1).is_some() {
            return Ok(());
        }
        if let Some(x) = d.as_cmp(atoms::atom("set_prolog_flag"), 2) {
            if fmt(st, &x.args[0], true) == "double_quotes" && crate::reader::DoubleQuotes::from_name(&fmt(st, &x.args[1], true)).is_some() {
                return Ok(());
            }
        }
        Err(PlError::new(
            "unsupported_construct",
            format!(
                "line {}: `{}` is a directive plogic does not run; supported directives are `table`, `dynamic`, `discontiguous` and `set_prolog_flag(double_quotes, codes)` (or `chars`, `atom`, `string`)",
                c.line, c.text
            ),
        )
        .with_int("line", c.line as i64))
    }

    /// Make `key` tabled: its clauses go to `'$tbl name'/N` and `key` gets the wrapper clause.
    fn declare_table(&mut self, st: &Store, key: PKey, line: usize, new: &mut New) -> Res<()> {
        let k = format!("{}/{}", atoms::name(key.0), key.1);
        if self.db.borrow().is_builtin(&key) || self.db.borrow().library.contains_key(&key) {
            return Err(PlError::new("permission_error", format!("line {}: cannot table the built-in or library predicate {}", line, k))
                .with_int("line", line as i64)
                .with_str("predicate", k));
        }
        if self.tabled.contains(&key) {
            return Ok(());
        }
        if let Some(p) = self.db.borrow().db.get(&key) {
            if !p.borrow().clauses.is_empty() {
                return Err(PlError::new(
                    "permission_error",
                    format!("line {}: cannot table {}: an earlier consult defined it; declare it tabled in the same program text as its clauses", line, k),
                )
                .with_int("line", line as i64)
                .with_str("predicate", k));
            }
        }
        self.tabled.insert(key);
        let (w, n) = wrapper_clause(key);
        let sc = compile_clause(st, &w, n, line, &format!(":- table {}.", k))?;
        push_new(new, key, Some(sc));
        push_new(new, (atoms::atom(&tabled_name(&atoms::name(key.0))), key.1), None);
        Ok(())
    }

    /// Clause `t` with its head renamed to `'$tbl name'` if its predicate is tabled.
    fn rename_tabled(&self, st: &Store, t: &Term) -> Term {
        let rule = t.as_cmp(NECK, 2);
        let head = match rule {
            Some(c) => st.dr(&c.args[0]),
            None => t.clone(),
        };
        let k = match head.key() {
            Some(k) if self.tabled.contains(&k) => k,
            _ => return t.clone(),
        };
        let tn = atoms::atom(&tabled_name(&atoms::name(k.0)));
        let nh = match &head {
            Term::Cmp(c) => Term::cmp(tn, c.args.to_vec()),
            _ => Term::Atom(tn),
        };
        match rule {
            Some(c) => Term::cmp(NECK, vec![nh, c.args[1].clone()]),
            None => nh,
        }
    }

    fn add_prolog(&mut self, clauses: &[Clause]) -> Res<()> {
        let st = Store::default();
        let mut new = New::default();
        let saved = self.db.borrow().db.clone();
        let saved_tabled = self.tabled.clone();
        let r = (|| -> Res<()> {
            for c in clauses {
                // a `table` directive applies to the whole text, as in SWI-Prolog
                if let Some(spec) = is_table_directive(&st, &c.term) {
                    for key in table_keys(&st, &spec, c.line)? {
                        self.declare_table(&st, key, c.line, &mut new)?;
                    }
                }
            }
            for c in clauses {
                let t = &c.term;
                if let Some(d) = t.as_cmp(NECK, 1).or_else(|| t.as_cmp(QUERY, 1)) {
                    if is_table_directive(&st, t).is_none() {
                        self.directive(&st, &d.args[0], c)?;
                    }
                    continue;
                }
                let t = if self.tabled.is_empty() { t.clone() } else { self.rename_tabled(&st, t) };
                let sc = compile_clause(&st, &t, c.nvars, c.line, &c.text).map_err(|mut e| {
                    e.set_default("line", Info::Int(c.line as i64));
                    e
                })?;
                let key = sc.head.key().unwrap();
                if self.db.borrow().is_builtin(&key) {
                    let k = format!("{}/{}", atoms::name(key.0), key.1);
                    return Err(PlError::new("permission_error", format!("line {}: cannot redefine built-in predicate {}", c.line, k))
                        .with_int("line", c.line as i64)
                        .with_str("predicate", k));
                }
                push_new(&mut new, key, Some(sc));
            }
            for key in &self.tabled {
                if let Some(p) = self.db.borrow().db.get(key) {
                    if p.borrow().dynamic {
                        let k = format!("{}/{}", atoms::name(key.0), key.1);
                        return Err(PlError::new(
                            "unsupported_construct",
                            format!("{} is declared both `table` and `dynamic`; plogic does not support incremental tabling", k),
                        )
                        .with_str("predicate", k));
                    }
                }
            }
            Ok(())
        })();
        if let Err(e) = r {
            // consult is atomic: drop `dynamic` and `table` declarations too
            self.db.borrow_mut().db = saved;
            self.tabled = saved_tabled;
            return Err(e);
        }
        for (k, cs) in new.preds {
            let old = self.db.borrow().db.get(&k).cloned();
            let (mut all, dynamic) = match old {
                Some(p) => {
                    let p = p.borrow();
                    (p.clauses.clone(), p.dynamic)
                }
                None => (Vec::new(), false),
            };
            all.extend(cs.into_iter().map(Rc::new));
            self.db.borrow_mut().db.insert(k, Rc::new(RefCell::new(Pred::new(all, dynamic))));
        }
        Ok(())
    }

    /// Run `query`; never fails (errors are in the result).
    pub fn check(&mut self, query: &str, max_solutions: Option<usize>, trace: bool, max_steps: Option<u64>, max_depth: Option<usize>, max_trace_events: Option<usize>) -> CheckResult {
        let ms = max_steps.unwrap_or(self.limits.max_steps);
        let md = max_depth.unwrap_or(self.limits.max_depth);
        let mt = max_trace_events.unwrap_or(self.limits.max_trace_events);
        let mut r = CheckResult { status: "ok", solutions: Vec::new(), error: None, steps: 0, trace: None };
        let Query { mut m, names } = match self.start(query, ms, md, trace, mt) {
            Ok(q) => q,
            Err(e) => {
                r.status = "error";
                r.error = Some(e);
                if trace {
                    r.trace = Some(Vec::new());
                }
                return r;
            }
        };
        if max_solutions != Some(0) {
            loop {
                match m.solve() {
                    Ok(true) => {
                        let sol: Vec<(String, String)> = names
                            .iter()
                            .filter(|(_, v)| !matches!(m.store.dr(v), Term::Var(_)))
                            .map(|(k, v)| (k.clone(), fmt(&m.store, v, true)))
                            .collect();
                        r.solutions.push(sol);
                        if max_solutions.map_or(false, |x| r.solutions.len() >= x) {
                            break;
                        }
                    }
                    Ok(false) => break,
                    Err(e) => {
                        r.status = if e.limit { "limit" } else { "error" };
                        r.error = Some(e);
                        break;
                    }
                }
            }
        }
        r.steps = m.steps;
        r.trace = m.trace.take();
        if !trace {
            r.trace = None;
        }
        r
    }
}

/// The clauses a consult adds, by predicate in first-seen order.
#[derive(Default)]
struct New {
    preds: Vec<(PKey, Vec<StoredClause>)>,
    pos: Map<PKey, usize>,
}

impl Engine {
    /// Parse `query` and set up a machine for it.
    pub fn start(&self, query: &str, max_steps: u64, max_depth: usize, trace: bool, max_trace_events: usize) -> Res<Query> {
        let (tmpl, n, varnames) = read_term(query)?;
        let mut store = Store::default();
        let mut vs = vec![None; n];
        let goal = store.instantiate(&tmpl, &mut vs);
        let names: Vec<(String, Term)> = varnames
            .iter()
            .filter(|(k, _)| !k.starts_with('_'))
            .map(|(k, i)| (k.clone(), vs[*i as usize].clone().unwrap()))
            .collect();
        let mut m = Machine::new(self.db.clone(), store, goal, max_steps, max_depth, trace, max_trace_events);
        m.py = self.py.clone();
        Ok(Query { m, names })
    }
}

fn push_new(new: &mut New, key: PKey, c: Option<StoredClause>) {
    let i = *new.pos.entry(key).or_insert_with(|| {
        new.preds.push((key, Vec::new()));
        new.preds.len() - 1
    });
    if let Some(c) = c {
        new.preds[i].1.push(c);
    }
}
