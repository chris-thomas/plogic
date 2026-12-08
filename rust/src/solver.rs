//! SLD resolution with explicit stacks (a port of solver.py): no recursion per proof step.
//!
//! The continuation is an immutable linked list of frames (goal, cut barrier, next, depth, level).
//! Choicepoints save a frame, the trail height and the variable-store height. `if-then-else`, `\+`,
//! `call/N`, `findall/3` and `catch/3` reduce to stack heights and markers.
use crate::fxhash::Map;
use crate::atoms::{self, Atom, ARROW, CALL, CATCH, COMMA, CUT, FAIL, FALSE, FINDALL, NECK, NOT, SEMI, THROW, TRUE};
use crate::error::{Info, PlError, Res};
use crate::term::{mklist, nil, Store, Term};
use crate::writer::fmt;
use num_bigint::BigInt;
use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

pub type PKey = (Atom, usize);

/// First-argument indexing key.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Atom(Atom),
    Int(i64),
    Big(BigInt),
    Float(u64),
    Str(Rc<str>),
    Fun(Atom, usize),
}

pub fn arg_key(t: &Term) -> Option<Key> {
    Some(match t {
        Term::Var(_) | Term::Arg(_) => return None,
        Term::Atom(a) => Key::Atom(*a),
        Term::Int(i) => Key::Int(*i),
        Term::Big(b) => Key::Big((**b).clone()),
        // as Python: 0.0 and -0.0 share a key, and so does every NaN
        Term::Float(f) => Key::Float(if *f == 0.0 { 0 } else if f.is_nan() { f64::NAN.to_bits() } else { f.to_bits() }),
        Term::Str(s) => Key::Str(s.clone()),
        Term::Cmp(c) => Key::Fun(c.name, c.args.len()),
    })
}

pub struct StoredClause {
    pub head: Term,
    pub body: Vec<Term>,
    pub nvars: usize,
    pub key: Option<Key>,
    pub line: usize,
    pub text: String,
}

/// The clauses of one predicate, with a hash index on the first argument (used while no clause has
/// a variable first argument).
#[derive(Default)]
pub struct Pred {
    pub clauses: Vec<Rc<StoredClause>>,
    pub idx: Map<Key, Rc<RefCell<Vec<usize>>>>,
    pub nvar: usize,
    pub dynamic: bool,
}

pub type PredRef = Rc<RefCell<Pred>>;

impl Pred {
    pub fn new(clauses: Vec<Rc<StoredClause>>, dynamic: bool) -> Pred {
        let mut p = Pred { dynamic, ..Default::default() };
        for c in clauses {
            p.add(c);
        }
        p
    }
    pub fn add(&mut self, c: Rc<StoredClause>) {
        match &c.key {
            None => self.nvar += 1,
            Some(k) => self.idx.entry(k.clone()).or_default().borrow_mut().push(self.clauses.len()),
        }
        self.clauses.push(c);
    }
}

/// Turn a clause template (`nvars` variables) into a `StoredClause`.
pub fn compile_clause(store: &Store, term: &Term, nvars: usize, line: usize, text: &str) -> Res<StoredClause> {
    let term = store.dr(term);
    let (head, body) = match term.as_cmp(NECK, 2) {
        Some(c) => (store.dr(&c.args[0]), c.args[1].clone()),
        None => (term.clone(), Term::Atom(TRUE)),
    };
    match &head {
        Term::Var(_) | Term::Arg(_) => return Err(PlError::new("instantiation_error", "clause head is a variable").with_int("line", line as i64)),
        Term::Atom(_) | Term::Cmp(_) => {}
        _ => {
            return Err(PlError::new("type_error", format!("clause head `{}` is not callable", fmt(store, &head, true))).with_int("line", line as i64))
        }
    }
    let mut goals = Vec::new();
    let mut stack = vec![body];
    while let Some(g) = stack.pop() {
        let g = store.dr(&g);
        if let Some(c) = g.as_cmp(COMMA, 2) {
            stack.push(c.args[1].clone());
            stack.push(c.args[0].clone());
            continue;
        }
        match &g {
            Term::Var(_) | Term::Arg(_) => goals.push(Term::cmp(CALL, vec![g.clone()])),
            Term::Int(_) | Term::Big(_) | Term::Float(_) => {
                return Err(PlError::new("type_error", format!("clause body goal `{}` is not callable", fmt(store, &g, true))).with_int("line", line as i64))
            }
            _ => {
                if !g.is_atom(TRUE) {
                    goals.push(g.clone())
                }
            }
        }
    }
    let key = match &head {
        Term::Cmp(c) => arg_key(&c.args[0]),
        _ => None,
    };
    Ok(StoredClause { head, body: goals, nvars, key, line, text: text.to_string() })
}

pub type DetFn = fn(&mut Machine, &[Term]) -> Res<bool>;
pub type State = Rc<dyn Any>;
pub type NondetFn = fn(&mut Machine, &[Term], Option<State>) -> Res<(bool, Option<State>)>;

#[derive(Clone)]
pub enum Builtin {
    Det(DetFn),
    Nondet(NondetFn),
    Py(usize),
}

/// What a running query needs from its engine.
pub struct Db {
    pub db: Map<PKey, PredRef>,
    pub library: Rc<Map<PKey, PredRef>>,
    pub builtins: Rc<Map<PKey, Builtin>>,
    pub pyfns: Map<PKey, usize>,
}

impl Db {
    pub fn is_builtin(&self, k: &PKey) -> bool {
        is_control(k) || self.builtins.contains_key(k) || self.pyfns.contains_key(k)
    }
    pub fn existence_error(&self, name: Atom, n: usize) -> PlError {
        let nm = atoms::name(name);
        let mut msg = format!("unknown procedure {}/{}", nm, n);
        let mut others: Vec<usize> = self.db.keys().chain(self.library.keys()).filter(|k| k.0 == name && k.1 != n).map(|k| k.1).collect();
        others.sort();
        if !others.is_empty() {
            let s: Vec<String> = others.iter().map(|a| format!("{}/{}", nm, a)).collect();
            msg += &format!(" ({} exists)", s.join(", "));
        }
        PlError::new("existence_error", msg).with_str("predicate", format!("{}/{}", nm, n))
    }
}

pub fn is_control(k: &PKey) -> bool {
    let (a, n) = *k;
    match n {
        0 => a == CUT || a == TRUE || a == FAIL || a == FALSE,
        1 => a == NOT || a == THROW || a == CALL,
        2 => a == COMMA || a == SEMI || a == ARROW || a == CALL,
        3 => a == FINDALL || a == CATCH || a == CALL,
        4..=8 => a == CALL,
        _ => false,
    }
}

type Results = Rc<RefCell<Vec<(Term, usize)>>>;

pub enum Goal {
    T(Term),
    Cut(usize),
    Collect(Results, Term),
    Exit(Term, usize),
    CatchExit(usize, usize),
    Fail,
}

pub struct Frame {
    pub goal: Goal,
    pub cutb: usize,
    pub next: Link,
    pub depth: usize,
    pub level: usize,
}

pub type Link = Option<Rc<Frame>>;

#[derive(Clone)]
pub enum Next {
    Fail,
    Success,
    F(Rc<Frame>),
}

fn link_next(l: &Link) -> Next {
    match l {
        None => Next::Success,
        Some(f) => Next::F(f.clone()),
    }
}

fn depth_of(l: &Link) -> usize {
    l.as_ref().map(|f| f.depth).unwrap_or(0)
}

fn frame(goal: Goal, cutb: usize, next: Link, depth: usize, level: usize) -> Rc<Frame> {
    Rc::new(Frame { goal, cutb, next, depth, level })
}

/// A nondeterministic builtin: Rust, or a registered Python predicate (by index).
#[derive(Clone, Copy)]
pub enum Nd {
    Rust(NondetFn),
    Py(usize),
}

pub enum CP {
    Clauses { trail: usize, nvars: usize, goal: Term, pred: PredRef, seq: Option<Rc<RefCell<Vec<usize>>>>, j: usize, n: usize, next: Link, level: usize },
    Goals { trail: usize, nvars: usize, next: Next },
    Redo { trail: usize, nvars: usize, f: Nd, goal: Term, state: State, next: Link, level: usize },
    Findall { trail: usize, nvars: usize, results: Results, out: Term, next: Link },
    TraceFail { trail: usize, nvars: usize, goal: Term, level: usize },
    Catch { trail: usize, nvars: usize, catcher: Term, recovery: Term, next: Link, depth: usize, level: usize, flag: usize },
}

impl CP {
    fn marks(&self) -> (usize, usize) {
        match self {
            CP::Clauses { trail, nvars, .. }
            | CP::Goals { trail, nvars, .. }
            | CP::Redo { trail, nvars, .. }
            | CP::Findall { trail, nvars, .. }
            | CP::TraceFail { trail, nvars, .. }
            | CP::Catch { trail, nvars, .. } => (*trail, *nvars),
        }
    }
}

pub enum TraceEv {
    Port { port: &'static str, depth: usize, goal: String },
    Truncated,
}

pub struct Machine {
    pub db: Rc<RefCell<Db>>,
    pub store: Store,
    pub cps: Vec<CP>,
    pub steps: u64,
    pub max_steps: u64,
    pub max_depth: usize,
    pub trace: Option<Vec<TraceEv>>,
    pub max_trace_events: usize,
    pub truncated: bool,
    pub tables: Option<crate::tabling::Space>,
    pub py: Option<Rc<dyn PyCall>>,
    pending: Next,
}

/// Calls a registered Python predicate (implemented by the Python bindings), as a nondeterministic builtin.
pub trait PyCall {
    fn call(&self, m: &mut Machine, idx: usize, args: &[Term], state: Option<State>) -> Res<(bool, Option<State>)>;
}

thread_local! {
    /// Polled during long runs; returning true stops the run. The Python bindings set it to check for Ctrl-C.
    pub static INTERRUPT: RefCell<Option<Box<dyn Fn() -> bool>>> = RefCell::new(None);
}

fn limit(cat: &str, msg: String) -> PlError {
    let mut e = PlError::new(cat, msg);
    e.limit = true;
    e
}

impl Machine {
    pub fn new(db: Rc<RefCell<Db>>, store: Store, goal: Term, max_steps: u64, max_depth: usize, trace: bool, max_trace_events: usize) -> Machine {
        Machine {
            db,
            store,
            cps: Vec::new(),
            steps: 0,
            max_steps,
            max_depth,
            trace: if trace { Some(Vec::new()) } else { None },
            max_trace_events,
            truncated: false,
            tables: None,
            py: None,
            pending: Next::F(frame(Goal::T(goal), 0, None, 1, 1)),
        }
    }

    pub fn unify(&mut self, a: &Term, b: &Term) -> bool {
        self.store.unify(a, b)
    }

    fn event(&mut self, port: &'static str, goal: &Term, level: usize) {
        let text = fmt(&self.store, goal, true);
        let max = self.max_trace_events;
        let tr = self.trace.as_mut().unwrap();
        if tr.len() >= max {
            if !self.truncated {
                self.truncated = true;
                tr.push(TraceEv::Truncated);
            }
            return;
        }
        tr.push(TraceEv::Port { port, depth: level, goal: text });
    }

    /// Count one inference: a `step_limit` past `max_steps`, and every 65536 steps an
    /// `interrupted` limit if the `INTERRUPT` hook says so.
    fn tick(&mut self) -> Res<()> {
        self.steps += 1;
        if self.steps > self.max_steps {
            return Err(self.step_limit());
        }
        if self.steps & 0xFFFF == 0 && INTERRUPT.with(|h| h.borrow().as_ref().is_some_and(|f| f())) {
            return Err(limit("interrupted", "interrupted".into()));
        }
        Ok(())
    }

    fn step_limit(&self) -> PlError {
        limit("step_limit", format!("step limit exceeded ({} inferences); the program may loop forever or need a larger max_steps", self.max_steps))
    }

    fn lookup(&self, k: &PKey) -> Option<PredRef> {
        let db = self.db.borrow();
        db.db.get(k).or_else(|| db.library.get(k)).cloned()
    }

    fn call_pred(&mut self, goal: &Term, pred: PredRef, next: Link, level: usize) -> Res<Next> {
        let (seq, n) = {
            let p = pred.borrow();
            let mut seq = None;
            if p.nvar == 0 {
                if let Term::Cmp(c) = goal {
                    if let Some(k) = arg_key(&self.store.dr(&c.args[0])) {
                        seq = Some(p.idx.get(&k).cloned().unwrap_or_else(|| Rc::new(RefCell::new(Vec::new()))));
                    }
                }
            }
            (seq, p.clauses.len())
        };
        self.try_clauses(goal, pred, seq, 0, n, next, level)
    }

    /// Resolve `goal` against the first `n` clauses from candidate `i`.
    #[allow(clippy::too_many_arguments)]
    fn try_clauses(&mut self, goal: &Term, pred: PredRef, seq: Option<Rc<RefCell<Vec<usize>>>>, i: usize, n: usize, next: Link, level: usize) -> Res<Next> {
        let args: &[Term] = match goal {
            Term::Cmp(c) => &c.args,
            _ => &[],
        };
        let key = if seq.is_none() && !args.is_empty() { arg_key(&self.store.dr(&args[0])) } else { None };
        let p = pred.clone();
        let cand = |j: usize| -> Option<usize> {
            let pb = p.borrow();
            match &seq {
                Some(s) => {
                    let s = s.borrow();
                    if j < s.len() && s[j] < n { Some(j) } else { None }
                }
                None => {
                    if key.is_none() {
                        return if j < n { Some(j) } else { None };
                    }
                    let mut j = j;
                    while j < n {
                        match &pb.clauses[j].key {
                            None => return Some(j),
                            Some(k) if Some(k) == key.as_ref() => return Some(j),
                            _ => {}
                        }
                        j += 1;
                    }
                    None
                }
            }
        };
        let mut i = cand(i);
        while let Some(ci) = i {
            let j = cand(ci + 1);
            let h = self.cps.len();
            if let Some(j) = j {
                self.cps.push(CP::Clauses {
                    trail: self.store.trail.len(),
                    nvars: self.store.vals.len(),
                    goal: goal.clone(),
                    pred: pred.clone(),
                    seq: seq.clone(),
                    j,
                    n,
                    next: next.clone(),
                    level,
                });
            }
            let mark = self.store.trail.len();
            let nv = self.store.vals.len();
            let c = {
                let pb = pred.borrow();
                let idx = match &seq {
                    Some(s) => s.borrow()[ci],
                    None => ci,
                };
                pb.clauses[idx].clone()
            };
            let mut vs: Vec<Option<Term>> = vec![None; c.nvars];
            let mut ok = true;
            if let Term::Cmp(hc) = &c.head {
                for (pa, ta) in hc.args.iter().zip(args.iter()) {
                    if !self.store.unify_head(pa, ta, &mut vs) {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                let mut f: Link = next.clone();
                if self.trace.is_some() {
                    let d = depth_of(&f) + 1;
                    f = Some(frame(Goal::Exit(goal.clone(), level), 0, f, d, level));
                }
                for g in c.body.iter().rev() {
                    let t = self.store.instantiate(g, &mut vs);
                    let d = depth_of(&f) + 1;
                    f = Some(frame(Goal::T(t), h, f, d, level + 1));
                }
                return Ok(link_next(&f));
            }
            self.store.restore(mark, nv);
            if j.is_some() {
                self.cps.pop();
            }
            i = j;
        }
        Ok(Next::Fail)
    }

    fn call_nondet(&mut self, f: Nd, goal: &Term, state: Option<State>, next: Link, level: usize) -> Res<Next> {
        let args: &[Term] = match goal {
            Term::Cmp(c) => &c.args,
            _ => &[],
        };
        let h = self.cps.len();
        let mark = self.store.trail.len();
        let nv = self.store.vals.len();
        let (ok, st) = match f {
            Nd::Rust(f) => f(self, &args, state)?,
            Nd::Py(i) => match self.py.clone() {
                Some(py) => py.call(self, i, &args, state)?,
                None => return Err(PlError::new("internal_error", "plogic bug: no Python bridge for a Python predicate")),
            },
        };
        if !ok {
            self.store.restore(mark, nv);
            if self.trace.is_some() {
                self.event("fail", goal, level);
            }
            return Ok(Next::Fail);
        }
        if let Some(st) = st {
            self.cps.insert(h, CP::Redo { trail: mark, nvars: nv, f, goal: goal.clone(), state: st, next: next.clone(), level });
        }
        if self.trace.is_some() {
            self.event("exit", goal, level);
        }
        Ok(link_next(&next))
    }

    /// Pop choicepoints until one yields a frame.
    fn backtrack(&mut self) -> Res<Next> {
        while let Some(cp) = self.cps.pop() {
            let (t, nv) = cp.marks();
            self.store.restore(t, nv);
            match cp {
                CP::Goals { next, .. } => return Ok(next),
                CP::Clauses { goal, pred, seq, j, n, next, level, .. } => {
                    self.tick()?;
                    if self.trace.is_some() {
                        self.event("redo", &goal, level);
                    }
                    let f = self.try_clauses(&goal, pred, seq, j, n, next, level)?;
                    if !matches!(f, Next::Fail) {
                        return Ok(f);
                    }
                }
                CP::Redo { f, goal, state, next, level, .. } => {
                    self.tick()?;
                    if self.trace.is_some() {
                        self.event("redo", &goal, level);
                    }
                    let r = self.call_nondet(f, &goal, Some(state), next, level)?;
                    if !matches!(r, Next::Fail) {
                        return Ok(r);
                    }
                }
                CP::Findall { results, out, next, .. } => {
                    let items: Vec<Term> = {
                        let rs = results.borrow();
                        rs.iter().map(|(t, n)| {
                            let mut vs = vec![None; *n];
                            self.store.instantiate(t, &mut vs)
                        }).collect()
                    };
                    let l = mklist(items, nil());
                    if self.unify(&out, &l) {
                        return Ok(link_next(&next));
                    }
                }
                CP::TraceFail { goal, level, .. } => self.event("fail", &goal, level),
                CP::Catch { .. } => {}
            }
        }
        Ok(Next::Fail)
    }

    /// The next solution: Ok(true) when one is found (the bindings are in `store`), Ok(false) when none remain.
    pub fn solve(&mut self) -> Res<bool> {
        loop {
            let start = std::mem::replace(&mut self.pending, Next::Fail);
            match self.run(start) {
                Ok(found) => return Ok(found),
                Err(e) if e.limit => return Err(e),
                Err(e) => match self.recover(e)? {
                    Some(f) => self.pending = f,
                    None => unreachable!(),
                },
            }
        }
    }

    /// Find the innermost active `catch/3` whose catcher unifies with the ball for `e`.
    fn recover(&mut self, e: PlError) -> Res<Option<Next>> {
        let ball = error_ball(&e);
        let mut i = self.cps.len();
        while i > 0 {
            i -= 1;
            let (trail, nvars, catcher, recovery, next, depth, level, flag) = match &self.cps[i] {
                CP::Catch { trail, nvars, catcher, recovery, next, depth, level, flag } => {
                    if self.store.vals.len() > *flag && self.store.vals[*flag].is_some() {
                        continue;
                    }
                    (*trail, *nvars, catcher.clone(), recovery.clone(), next.clone(), *depth, *level, *flag)
                }
                _ => continue,
            };
            let _ = flag;
            self.cps.truncate(i);
            self.store.restore(trail, nvars);
            crate::tabling::abandon(self, i);
            let mark = self.store.trail.len();
            let nv = self.store.vals.len();
            let mut vs = vec![None; ball.1];
            let b = self.store.instantiate(&ball.0, &mut vs);
            if self.unify(&catcher, &b) {
                if self.trace.is_some() {
                    self.event("exception", &b, level);
                }
                return Ok(Some(Next::F(frame(Goal::T(recovery), self.cps.len(), next, depth, level))));
            }
            self.store.restore(mark, nv);
        }
        Err(e)
    }

    fn run(&mut self, start: Next) -> Res<bool> {
        let mut cur = start;
        loop {
            let fr = match cur {
                Next::Fail => {
                    cur = self.backtrack()?;
                    if matches!(cur, Next::Fail) {
                        return Ok(false);
                    }
                    continue;
                }
                Next::Success => {
                    // resume by backtracking next time
                    self.pending = Next::Fail;
                    return Ok(true);
                }
                Next::F(f) => f,
            };
            let (cutb, depth, level) = (fr.cutb, fr.depth, fr.level);
            let next = fr.next.clone();
            let succ = link_next(&next);
            let goal = match &fr.goal {
                Goal::Cut(h) => {
                    self.cps.truncate(*h);
                    cur = succ;
                    continue;
                }
                Goal::Collect(results, tmpl) => {
                    let r = self.store.to_template(tmpl);
                    results.borrow_mut().push(r);
                    cur = Next::Fail;
                    continue;
                }
                Goal::Exit(g, l) => {
                    let (g, l) = (g.clone(), *l);
                    self.event("exit", &g, l);
                    cur = succ;
                    continue;
                }
                Goal::CatchExit(h, flag) => {
                    let (h, flag) = (*h, *flag);
                    let det = self.cps.len() == h + 1 && matches!(&self.cps[h], CP::Catch { flag: f, .. } if *f == flag);
                    if det {
                        self.cps.truncate(h); // deterministic exit
                    } else {
                        self.store.bind(flag, Term::Atom(TRUE)); // goal left choicepoints: deactivate until backtracked into
                    }
                    cur = succ;
                    continue;
                }
                Goal::Fail => {
                    self.tick()?;
                    cur = Next::Fail;
                    continue;
                }
                Goal::T(t) => t.clone(),
            };
            self.tick()?;
            if depth > self.max_depth {
                return Err(limit("depth_limit", format!("depth limit exceeded ({} pending goals); possibly infinite or left recursion", self.max_depth)));
            }
            let goal = self.store.dr(&goal);
            let (name, n, args): (Atom, usize, &[Term]) = match &goal {
                Term::Atom(a) => (*a, 0, &[]),
                Term::Cmp(c) => (c.name, c.args.len(), &c.args),
                Term::Var(_) | Term::Arg(_) => return Err(PlError::new("instantiation_error", "goal is an unbound variable")),
                _ => {
                    let g = fmt(&self.store, &goal, true);
                    return Err(PlError::new("type_error", format!("goal `{}` is not callable", g))
                        .formal(Term::cmp(atoms::atom("type_error"), vec![Term::atom("callable"), goal.clone()]))
                        .with_str("expected", "callable")
                        .with_str("culprit", g));
                }
            };
            let tl = self.store.trail.len();
            let nv = self.store.vals.len();
            // ---- control constructs ----
            if n == 2 && name == COMMA {
                let second = frame(Goal::T(args[1].clone()), cutb, next.clone(), depth, level);
                cur = Next::F(frame(Goal::T(args[0].clone()), cutb, Some(second), depth + 1, level));
                continue;
            }
            if n == 0 {
                if name == TRUE {
                    cur = succ;
                    continue;
                }
                if name == FAIL || name == FALSE {
                    cur = Next::Fail;
                    continue;
                }
                if name == CUT {
                    self.cps.truncate(cutb);
                    cur = succ;
                    continue;
                }
            }
            if n == 2 && name == SEMI {
                let c = self.store.dr(&args[0]);
                let alt = Next::F(frame(Goal::T(args[1].clone()), cutb, next.clone(), depth, level));
                if let Some(ite) = c.as_cmp(ARROW, 2) {
                    let h = self.cps.len();
                    self.cps.push(CP::Goals { trail: tl, nvars: nv, next: alt });
                    let then = frame(Goal::T(ite.args[1].clone()), cutb, next.clone(), depth, level);
                    let cut = frame(Goal::Cut(h), 0, Some(then), depth + 1, level);
                    cur = Next::F(frame(Goal::T(ite.args[0].clone()), h + 1, Some(cut), depth + 2, level));
                } else {
                    self.cps.push(CP::Goals { trail: tl, nvars: nv, next: alt });
                    cur = Next::F(frame(Goal::T(args[0].clone()), cutb, next.clone(), depth, level));
                }
                continue;
            }
            if n == 2 && name == ARROW {
                let h = self.cps.len();
                self.cps.push(CP::Goals { trail: tl, nvars: nv, next: Next::F(frame(Goal::Fail, cutb, None, depth, level)) });
                let then = frame(Goal::T(args[1].clone()), cutb, next.clone(), depth, level);
                let cut = frame(Goal::Cut(h), 0, Some(then), depth + 1, level);
                cur = Next::F(frame(Goal::T(args[0].clone()), h + 1, Some(cut), depth + 2, level));
                continue;
            }
            if n == 1 && name == NOT {
                let h = self.cps.len();
                self.cps.push(CP::Goals { trail: tl, nvars: nv, next: succ.clone() });
                let failf = frame(Goal::Fail, 0, None, depth, level);
                let cut = frame(Goal::Cut(h), 0, Some(failf), depth + 1, level);
                cur = Next::F(frame(Goal::T(args[0].clone()), h + 1, Some(cut), depth + 2, level));
                continue;
            }
            if name == CALL && (1..=8).contains(&n) {
                let mut g = self.store.dr(&args[0]);
                if n > 1 {
                    g = match &g {
                        Term::Atom(a) => Term::cmp(*a, args[1..].to_vec()),
                        Term::Cmp(c) => {
                            let mut v = c.args.to_vec();
                            v.extend_from_slice(&args[1..]);
                            Term::cmp(c.name, v)
                        }
                        _ => g,
                    };
                }
                match &g {
                    Term::Var(_) => return Err(PlError::new("instantiation_error", "call/N: goal is an unbound variable")),
                    Term::Atom(_) | Term::Cmp(_) => {}
                    _ => {
                        let s = fmt(&self.store, &g, true);
                        return Err(PlError::new("type_error", format!("call/N: `{}` is not callable", s))
                            .formal(Term::cmp(atoms::atom("type_error"), vec![Term::atom("callable"), g.clone()]))
                            .with_str("expected", "callable")
                            .with_str("culprit", s));
                    }
                }
                cur = Next::F(frame(Goal::T(g), self.cps.len(), next.clone(), depth, level));
                continue;
            }
            if n == 3 && name == FINDALL {
                let h = self.cps.len();
                let results: Results = Rc::new(RefCell::new(Vec::new()));
                self.cps.push(CP::Findall { trail: tl, nvars: nv, results: results.clone(), out: args[2].clone(), next: next.clone() });
                let coll = frame(Goal::Collect(results, args[0].clone()), 0, None, depth + 1, level);
                cur = Next::F(frame(Goal::T(args[1].clone()), h + 1, Some(coll), depth + 1, level));
                continue;
            }
            if n == 3 && name == CATCH {
                let h = self.cps.len();
                let flag = match self.store.new_var() {
                    Term::Var(v) => v,
                    _ => unreachable!(),
                };
                self.cps.push(CP::Catch {
                    trail: self.store.trail.len(),
                    nvars: self.store.vals.len(),
                    catcher: args[1].clone(),
                    recovery: args[2].clone(),
                    next: next.clone(),
                    depth,
                    level,
                    flag,
                });
                let ex = frame(Goal::CatchExit(h, flag), 0, next.clone(), depth + 1, level);
                cur = Next::F(frame(Goal::T(args[0].clone()), h + 1, Some(ex), depth + 1, level));
                continue;
            }
            if n == 1 && name == THROW {
                let ball = self.store.dr(&args[0]);
                if matches!(ball, Term::Var(_)) {
                    return Err(PlError::new("instantiation_error", "throw/1: the ball is an unbound variable").with_str("predicate", "throw/1"));
                }
                return Err(thrown(&self.store, &ball));
            }
            let key = (name, n);
            // ---- user predicates ----
            if let Some(pred) = self.lookup(&key) {
                if self.trace.is_some() {
                    self.event("call", &goal, level);
                    self.cps.push(CP::TraceFail { trail: tl, nvars: nv, goal: goal.clone(), level });
                }
                cur = self.call_pred(&goal, pred, next.clone(), level)?;
                continue;
            }
            // ---- builtins ----
            let b = {
                let db = self.db.borrow();
                db.builtins.get(&key).cloned().or_else(|| db.pyfns.get(&key).map(|i| Builtin::Py(*i)))
            };
            match b {
                Some(Builtin::Det(f)) => {
                    if self.trace.is_some() {
                        self.event("call", &goal, level);
                    }
                    let ok = match f(self, &args) {
                        Ok(ok) => ok,
                        Err(mut e) => {
                            e.set_default("predicate", Info::Str(format!("{}/{}", atoms::name(name), n)));
                            return Err(e);
                        }
                    };
                    if self.trace.is_some() {
                        self.event(if ok { "exit" } else { "fail" }, &goal, level);
                    }
                    cur = if ok { succ } else { Next::Fail };
                }
                Some(Builtin::Nondet(f)) => {
                    if self.trace.is_some() {
                        self.event("call", &goal, level);
                    }
                    cur = match self.call_nondet(Nd::Rust(f), &goal, None, next.clone(), level) {
                        Ok(c) => c,
                        Err(mut e) => {
                            e.set_default("predicate", Info::Str(format!("{}/{}", atoms::name(name), n)));
                            return Err(e);
                        }
                    };
                }
                Some(Builtin::Py(i)) => {
                    if self.trace.is_some() {
                        self.event("call", &goal, level);
                    }
                    cur = match self.call_nondet(Nd::Py(i), &goal, None, next.clone(), level) {
                        Ok(c) => c,
                        Err(mut e) => {
                            e.set_default("predicate", Info::Str(format!("{}/{}", atoms::name(name), n)));
                            return Err(e);
                        }
                    };
                }
                None => return Err(self.db.borrow().existence_error(name, n)),
            }
        }
    }
}

/// `throw(Ball)` as an error: `error(Formal, _)` balls take the category of `Formal`.
pub fn thrown(store: &Store, ball: &Term) -> PlError {
    let b = fmt(store, ball, true);
    let (tmpl, _) = store.to_template(ball);
    let f = ball.as_cmp(atoms::ERROR, 2).map(|c| store.dr(&c.args[0]));
    let mut e = match f {
        Some(f @ (Term::Atom(_) | Term::Cmp(_))) => {
            let (name, _) = f.key().unwrap();
            PlError::new(&atoms::name(name), format!("uncaught error `{}`", fmt(store, &f, true)))
        }
        _ => PlError::new("uncaught_exception", format!("uncaught exception `{}` (thrown by throw/1 and not caught)", b)),
    };
    e = e.with_str("ball", b);
    e.ball = Some(tmpl);
    e
}

fn pind(p: &str) -> Term {
    let (name, n) = p.rsplit_once('/').unwrap_or((p, "0"));
    Term::cmp(atoms::SLASH, vec![Term::atom(name), Term::Int(n.parse().unwrap_or(0))])
}

/// The ISO ball `error(Formal, context(Pred, Message))` for an error, as a template.
pub fn error_ball(e: &PlError) -> (Term, usize) {
    if let Some(b) = &e.ball {
        return (b.clone(), count_args(b));
    }
    let cat = e.category.as_str();
    let culprit = || -> Term {
        match e.get_str("culprit") {
            None => Term::Arg(0),
            Some(c) => match crate::reader::read_term(c) {
                Ok((t, _, _)) => t,
                Err(_) => Term::atom(c),
            },
        }
    };
    let f = if let Some(f) = &e.formal {
        f.clone()
    } else if cat == "instantiation_error" {
        Term::atom("instantiation_error")
    } else if cat == "existence_error" && e.has("predicate") {
        Term::cmp_s("existence_error", vec![Term::atom("procedure"), pind(e.get_str("predicate").unwrap())])
    } else if cat == "type_error" {
        Term::cmp_s("type_error", vec![Term::atom(e.get_str("expected").unwrap_or("callable")), culprit()])
    } else if cat == "evaluation_error" {
        Term::cmp_s("evaluation_error", vec![Term::atom(e.get_str("culprit").unwrap_or("undefined"))])
    } else {
        Term::cmp_s(cat, vec![Term::atom(&e.message)])
    };
    // renumber: the formal may hold Args (culprit vars); the context var gets the next one
    // formals are templates (see PlError::formal); the context variable takes the next Arg
    let n = count_args(&f);
    let ctx_pred = match e.get_str("predicate") {
        Some(p) if cat != "existence_error" => pind(p),
        _ => Term::Arg(n as u32),
    };
    let n2 = if matches!(ctx_pred, Term::Arg(_)) { n + 1 } else { n };
    let ctx = Term::cmp(atoms::CONTEXT, vec![ctx_pred, Term::atom(&e.message)]);
    (Term::cmp(atoms::ERROR, vec![f, ctx]), n2)
}

fn count_args(t: &Term) -> usize {
    let mut m = 0usize;
    let mut stack = vec![t.clone()];
    while let Some(x) = stack.pop() {
        match x {
            Term::Arg(i) => m = m.max(i as usize + 1),
            Term::Cmp(c) if c.tmpl => stack.extend(c.args.iter().cloned()),
            _ => {}
        }
    }
    m
}

pub fn clause_body(store: &mut Store, c: &StoredClause, vs: &mut Vec<Option<Term>>) -> Term {
    if c.body.is_empty() {
        return Term::Atom(TRUE);
    }
    let mut t = store.instantiate(c.body.last().unwrap(), vs);
    for g in c.body[..c.body.len() - 1].iter().rev() {
        let x = store.instantiate(g, vs);
        t = Term::cmp(COMMA, vec![x, t]);
    }
    t
}
