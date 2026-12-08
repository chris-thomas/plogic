//! Python bindings (`plogic_rs`): `Engine` with `consult`, `check`, `query` and `register`, as the
//! Prolog-mode backend of `plogic.Engine` (`PLOGIC_BACKEND=rust`), plus `roundtrip` and
//! `read_program` for checking the reader and writer against Python's.
use crate::atoms::{self, NIL};
use crate::builtins::list_items;
use crate::engine::{Engine, Limits, Query};
use crate::error::{Info, PlError, Res};
use crate::solver::{Machine, PyCall, State, TraceEv};
use crate::term::{mklist, Store, Term};
use num_bigint::BigInt;
use pyo3::exceptions::PyTypeError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyFloat, PyInt, PyList, PyString, PyTuple};
use std::cell::RefCell;
use std::rc::Rc;

pub fn err_dict<'py>(py: Python<'py>, e: &PlError) -> PyResult<Bound<'py, PyDict>> {
    let d = PyDict::new(py);
    d.set_item("category", &e.category)?;
    d.set_item("message", &e.message)?;
    for (k, v) in &e.info {
        match v {
            Info::Str(s) => d.set_item(k, s)?,
            Info::Int(i) => d.set_item(k, i)?,
        }
    }
    Ok(d)
}

/// `fmt(read_term(text))`, or the syntax error as a dict (for checking the port against Python).
#[pyfunction]
fn roundtrip(py: Python<'_>, text: &str) -> PyResult<PyObject> {
    match crate::reader::read_term(text) {
        Ok((t, n, _)) => {
            let mut st = Store::default();
            let mut vs = vec![None; n];
            let r = st.instantiate(&t, &mut vs);
            Ok(crate::writer::fmt(&st, &r, true).into_pyobject(py)?.into_any().unbind())
        }
        Err(e) => Ok(err_dict(py, &e)?.into_any().unbind()),
    }
}

/// The clauses of `text` as (written term, line, text) triples, or the syntax error as a dict.
#[pyfunction]
fn read_program(py: Python<'_>, text: &str) -> PyResult<PyObject> {
    match crate::reader::read_program(text) {
        Ok(cs) => {
            let st = Store::default();
            let v: Vec<(String, usize, String)> = cs.iter().map(|c| (crate::writer::fmt(&st, &c.term, true), c.line, c.text.clone())).collect();
            Ok(v.into_pyobject(py)?.into_any().unbind())
        }
        Err(e) => Ok(err_dict(py, &e)?.into_any().unbind()),
    }
}

// ---------- terms between Rust and Python ----------

/// plogic's Python term classes.
struct Cls<'py> {
    atom: Bound<'py, PyAny>,
    string: Bound<'py, PyAny>,
    var: Bound<'py, PyAny>,
    strct: Bound<'py, PyAny>,
    plerr: Bound<'py, PyAny>,
}

fn classes(py: Python<'_>) -> PyResult<Cls<'_>> {
    let t = py.import("plogic.terms")?;
    Ok(Cls { atom: t.getattr("Atom")?, string: t.getattr("String")?, var: t.getattr("Var")?, strct: t.getattr("Struct")?, plerr: py.import("plogic.errors")?.getattr("PlogicError")? })
}

/// Rust variables and the Python `Var`s that stand for them, so a `Var` passed out comes back as the same variable.
type VarMap = Vec<(usize, Py<PyAny>)>;

fn int_py<'py>(py: Python<'py>, t: &Term) -> PyResult<Bound<'py, PyAny>> {
    Ok(match t {
        Term::Int(i) => i.into_pyobject(py)?.into_any(),
        Term::Big(b) => (**b).clone().into_pyobject(py)?.into_any(),
        _ => unreachable!(),
    })
}

/// A term as plogic Python terms (`Atom`, `int`, `float`, `Var`, `Struct`), built iteratively.
fn to_pyterm<'py>(py: Python<'py>, cls: &Cls<'py>, st: &Store, t: &Term, vars: &mut VarMap) -> PyResult<Bound<'py, PyAny>> {
    enum It {
        T(Term),
        S(u32, usize),
    }
    let mut out: Vec<Bound<'py, PyAny>> = Vec::new();
    let mut stack = vec![It::T(t.clone())];
    while let Some(it) = stack.pop() {
        match it {
            It::S(name, n) => {
                let args = out.split_off(out.len() - n);
                let tup = PyTuple::new(py, args)?;
                out.push(cls.strct.call1((atoms::name(name).to_string(), tup))?);
            }
            It::T(x) => match st.dr(&x) {
                Term::Atom(a) => out.push(cls.atom.call1((atoms::name(a).to_string(),))?),
                x @ (Term::Int(_) | Term::Big(_)) => out.push(int_py(py, &x)?),
                Term::Float(f) => out.push(PyFloat::new(py, f).into_any()),
                Term::Str(s) => out.push(cls.string.call1((&*s,))?),
                Term::Var(v) => {
                    let o = match vars.iter().find(|(k, _)| *k == v) {
                        Some((_, o)) => o.bind(py).clone(),
                        None => {
                            let o = cls.var.call0()?;
                            vars.push((v, o.clone().unbind()));
                            o
                        }
                    };
                    out.push(o);
                }
                Term::Arg(_) => unreachable!(),
                Term::Cmp(c) => {
                    stack.push(It::S(c.name, c.args.len()));
                    for a in c.args.iter().rev() {
                        stack.push(It::T(a.clone()));
                    }
                }
            },
        }
    }
    Ok(out.pop().unwrap())
}

/// An argument for a Python predicate, as `plogic.to_python`: atom -> str, number -> number,
/// proper list -> list, others as Python terms.
fn to_python<'py>(py: Python<'py>, cls: &Cls<'py>, st: &Store, t: &Term, vars: &mut VarMap) -> PyResult<Bound<'py, PyAny>> {
    crate::grow(|| to_python_level(py, cls, st, t, vars))
}

fn to_python_level<'py>(py: Python<'py>, cls: &Cls<'py>, st: &Store, t: &Term, vars: &mut VarMap) -> PyResult<Bound<'py, PyAny>> {
    let t = st.dr(t);
    match &t {
        Term::Atom(a) if *a == NIL => Ok(PyList::empty(py).into_any()),
        Term::Atom(a) => Ok(PyString::new(py, &atoms::name(*a)).into_any()),
        Term::Cmp(_) if t.as_cmp(atoms::DOT, 2).is_some() => {
            let (items, tail) = list_items(st, &t);
            if tail.is_atom(NIL) {
                let l = PyList::empty(py);
                for x in items {
                    l.append(to_python(py, cls, st, &x, vars)?)?;
                }
                return Ok(l.into_any());
            }
            to_pyterm(py, cls, st, &t, vars)
        }
        _ => to_pyterm(py, cls, st, &t, vars),
    }
}

/// A Python value as a term, as `plogic.from_python`: str -> atom, list/tuple -> list, numbers and
/// plogic terms as they are.
fn from_python(py: Python<'_>, cls: &Cls<'_>, st: &mut Store, x: &Bound<'_, PyAny>, vars: &mut VarMap) -> PyResult<Term> {
    crate::grow(|| from_python_level(py, cls, st, x, vars))
}

fn from_python_level(py: Python<'_>, cls: &Cls<'_>, st: &mut Store, x: &Bound<'_, PyAny>, vars: &mut VarMap) -> PyResult<Term> {
    if x.is_instance_of::<pyo3::types::PyBool>() {
        return Err(PyTypeError::new_err("booleans are not Prolog terms"));
    }
    if let Ok(s) = x.downcast::<PyString>() {
        return Ok(Term::atom(s.to_str()?));
    }
    if x.is_instance_of::<PyInt>() {
        return Ok(match x.extract::<i64>() {
            Ok(i) => Term::Int(i),
            Err(_) => Term::big(x.extract::<BigInt>()?),
        });
    }
    if let Ok(f) = x.downcast::<PyFloat>() {
        return Ok(Term::Float(f.value()));
    }
    if x.is_instance(&cls.atom)? {
        return Ok(Term::atom(&x.getattr("name")?.extract::<String>()?));
    }
    if x.is_instance(&cls.var)? {
        let r = x.getattr("ref")?;
        if !r.is_none() {
            return from_python(py, cls, st, &r, vars);
        }
        if let Some((v, _)) = vars.iter().find(|(_, o)| o.bind(py).is(x)) {
            return Ok(Term::Var(*v));
        }
        let v = st.new_var();
        if let Term::Var(i) = v {
            vars.push((i, x.clone().unbind()));
        }
        return Ok(v);
    }
    if x.is_instance(&cls.strct)? {
        let name: String = x.getattr("name")?.extract()?;
        let mut args = Vec::new();
        for a in x.getattr("args")?.try_iter()? {
            args.push(from_python(py, cls, st, &a?, vars)?);
        }
        return Ok(if args.is_empty() { Term::atom(&name) } else { Term::cmp_s(&name, args) });
    }
    if x.is_instance_of::<PyList>() || x.is_instance_of::<PyTuple>() {
        let mut items = Vec::new();
        for a in x.try_iter()? {
            items.push(from_python(py, cls, st, &a?, vars)?);
        }
        return Ok(mklist(items, Term::Atom(NIL)));
    }
    Err(PyTypeError::new_err(format!("cannot convert {} to a Prolog term", x.get_type().name()?)))
}

// ---------- Python predicates ----------

/// The registered Python predicates: (name, arity, function), by index.
#[derive(Default)]
struct Bridge {
    fns: RefCell<Vec<(String, usize, Py<PyAny>)>>,
}

/// The state of a Python predicate between solutions: its iterator and the variables it has seen.
struct PyState {
    it: Py<PyAny>,
    vars: RefCell<VarMap>,
}

fn py_error(py: Python<'_>, e: PyErr, pred: &str) -> PlError {
    // a PlogicError raised by the predicate keeps its category; any other exception is a python_error
    if let Ok(cls) = classes(py) {
        let v = e.value(py);
        if v.is_instance(&cls.plerr).unwrap_or(false) {
            let cat: String = v.getattr("category").and_then(|x| x.extract()).unwrap_or_else(|_| "python_error".into());
            let msg: String = v.getattr("message").and_then(|x| x.extract()).unwrap_or_default();
            let mut pe = PlError::new(&cat, msg);
            if let Ok(info) = v.getattr("info").and_then(|d| d.downcast_into::<PyDict>().map_err(PyErr::from)) {
                for (k, val) in info.iter() {
                    let k: String = k.extract().unwrap_or_default();
                    if let Ok(i) = val.extract::<i64>() {
                        pe.set(&k, Info::Int(i));
                    } else if let Ok(s) = val.str() {
                        pe.set(&k, Info::Str(s.to_string()));
                    }
                }
            }
            return pe;
        }
    }
    let tname = e.get_type(py).name().map(|n| n.to_string()).unwrap_or_else(|_| "Exception".into());
    let msg = e.value(py).str().map(|s| s.to_string()).unwrap_or_default();
    PlError::new("python_error", format!("{}: {}", tname, msg)).with_str("predicate", pred)
}

impl Bridge {
    fn call_py(&self, py: Python<'_>, m: &mut Machine, idx: usize, args: &[Term], state: Option<State>) -> PyResult<Res<(bool, Option<State>)>> {
        let (name, n, f) = {
            let fns = self.fns.borrow();
            let (name, n, f) = &fns[idx];
            (name.clone(), *n, f.clone_ref(py))
        };
        let cls = classes(py)?;
        let state: Rc<PyState> = match state {
            Some(s) => match s.downcast::<PyState>() {
                Ok(s) => s,
                Err(_) => unreachable!(),
            },
            None => {
                let mut vars = VarMap::new();
                let mut pargs = Vec::new();
                for a in args {
                    pargs.push(to_python(py, &cls, &m.store, a, &mut vars)?);
                }
                let res = f.bind(py).call1(PyTuple::new(py, pargs)?)?;
                if res.is_none() || (res.is_instance_of::<pyo3::types::PyBool>() && !res.is_truthy()?) {
                    return Ok(Ok((false, None)));
                }
                if res.is_instance_of::<pyo3::types::PyBool>() {
                    return Ok(Ok((true, None)));
                }
                Rc::new(PyState { it: res.try_iter()?.into_any().unbind(), vars: RefCell::new(vars) })
            }
        };
        let it = state.it.bind(py).clone();
        loop {
            let item = match it.call_method0("__next__") {
                Ok(x) => x,
                Err(e) if e.is_instance_of::<pyo3::exceptions::PyStopIteration>(py) => return Ok(Ok((false, None))),
                Err(e) => return Err(e),
            };
            let item: Vec<Bound<'_, PyAny>> = match item.downcast::<PyTuple>() {
                Ok(t) => t.iter().collect(),
                Err(_) => vec![item],
            };
            if item.len() != n {
                return Ok(Err(PlError::new("python_error", format!("{}/{} yielded {} values, expected {}", name, n, item.len(), n)).with_str("predicate", format!("{}/{}", name, n))));
            }
            let (mark, nv) = (m.store.trail.len(), m.store.vals.len());
            let mut ok = true;
            for (a, v) in args.iter().zip(item.iter()) {
                let t = {
                    let mut vars = state.vars.borrow_mut();
                    from_python(py, &cls, &mut m.store, v, &mut vars)?
                };
                if !m.unify(a, &t) {
                    ok = false;
                    break;
                }
            }
            if ok {
                return Ok(Ok((true, Some(state.clone() as State))));
            }
            m.store.restore(mark, nv);
        }
    }
}

impl PyCall for Bridge {
    fn call(&self, m: &mut Machine, idx: usize, args: &[Term], state: Option<State>) -> Res<(bool, Option<State>)> {
        Python::with_gil(|py| {
            let pred = {
                let fns = self.fns.borrow();
                format!("{}/{}", fns[idx].0, fns[idx].1)
            };
            match self.call_py(py, m, idx, args, state) {
                Ok(r) => r,
                Err(e) => Err(py_error(py, e, &pred)),
            }
        })
    }
}

// ---------- Engine and Query ----------

/// A Prolog-mode knowledge base and query engine: `consult(text)` returns None or an error dict;
/// `check(query, ...)` returns the dict of `plogic.Result.to_dict()`.
#[pyclass(unsendable, name = "Engine")]
struct PyEngine {
    eng: Engine,
    bridge: Rc<Bridge>,
}

fn trace_list<'py>(py: Python<'py>, tr: &[TraceEv]) -> PyResult<Bound<'py, PyList>> {
    let l = PyList::empty(py);
    for ev in tr {
        let e = PyDict::new(py);
        match ev {
            TraceEv::Port { port, depth, goal } => {
                e.set_item("port", *port)?;
                e.set_item("depth", *depth)?;
                e.set_item("goal", goal)?;
            }
            TraceEv::Truncated => e.set_item("truncated", true)?,
        }
        l.append(e)?;
    }
    Ok(l)
}

#[pymethods]
impl PyEngine {
    #[new]
    #[pyo3(signature = (max_steps=1_000_000, max_depth=100_000, max_trace_events=10_000))]
    fn new(max_steps: u64, max_depth: usize, max_trace_events: usize) -> Self {
        let bridge = Rc::new(Bridge::default());
        let mut eng = Engine::new(Limits { max_steps, max_depth, max_trace_events });
        eng.py = Some(bridge.clone() as Rc<dyn PyCall>);
        PyEngine { eng, bridge }
    }

    fn consult(&mut self, py: Python<'_>, text: &str) -> PyResult<Option<PyObject>> {
        match self.eng.consult(text) {
            Ok(()) => Ok(None),
            Err(e) => Ok(Some(err_dict(py, &e)?.into_any().unbind())),
        }
    }

    /// Register Python function `f` as predicate `name/arity` (the caller checks it is not a builtin).
    fn register(&mut self, name: &str, arity: usize, f: PyObject) {
        let key = (atoms::atom(name), arity);
        let mut fns = self.bridge.fns.borrow_mut();
        let mut db = self.eng.db.borrow_mut();
        match db.pyfns.get(&key) {
            Some(&i) => fns[i] = (name.to_string(), arity, f),
            None => {
                db.pyfns.insert(key, fns.len());
                fns.push((name.to_string(), arity, f));
            }
        }
    }

    #[pyo3(signature = (query, max_solutions=None, trace=false, max_steps=None, max_depth=None, max_trace_events=None))]
    #[allow(clippy::too_many_arguments)]
    fn check<'py>(
        &mut self,
        py: Python<'py>,
        query: &str,
        max_solutions: Option<i64>,
        trace: bool,
        max_steps: Option<u64>,
        max_depth: Option<usize>,
        max_trace_events: Option<usize>,
    ) -> PyResult<Bound<'py, PyDict>> {
        let ms = max_solutions.map(|x| x.max(0) as usize);
        let r = self.eng.check(query, ms, trace, max_steps, max_depth, max_trace_events);
        raise_pending()?;
        let d = PyDict::new(py);
        d.set_item("status", r.status)?;
        let sols = PyList::empty(py);
        for s in &r.solutions {
            let sd = PyDict::new(py);
            for (k, v) in s {
                sd.set_item(k, v)?;
            }
            sols.append(sd)?;
        }
        d.set_item("solutions", sols)?;
        match &r.error {
            Some(e) => d.set_item("error", err_dict(py, e)?)?,
            None => d.set_item("error", py.None())?,
        }
        d.set_item("steps", r.steps)?;
        if let Some(tr) = &r.trace {
            d.set_item("trace", trace_list(py, tr)?)?;
        }
        Ok(d)
    }

    /// Start `query`; iterate the returned `Query` for its solutions.
    #[pyo3(signature = (query, max_steps=None, max_depth=None))]
    fn query(&mut self, query: &str, max_steps: Option<u64>, max_depth: Option<usize>) -> PyQuery {
        let ms = max_steps.unwrap_or(self.eng.limits.max_steps);
        let md = max_depth.unwrap_or(self.eng.limits.max_depth);
        match self.eng.start(query, ms, md, false, 0) {
            Ok(q) => PyQuery { q: Some(q), err: None },
            Err(e) => PyQuery { q: None, err: Some(e) },
        }
    }
}

/// A running query. `next()` returns `('solution', {name: term})`, `('done', steps)`, or
/// `(status, error dict, steps)` with status `error` or `limit`.
#[pyclass(unsendable, name = "Query")]
struct PyQuery {
    q: Option<Query>,
    err: Option<PlError>,
}

#[pymethods]
impl PyQuery {
    fn next(&mut self, py: Python<'_>) -> PyResult<PyObject> {
        if let Some(e) = self.err.take() {
            return Ok(("error", err_dict(py, &e)?, 0u64).into_pyobject(py)?.into_any().unbind());
        }
        let q = match self.q.as_mut() {
            Some(q) => q,
            None => return Ok(("done", 0u64).into_pyobject(py)?.into_any().unbind()),
        };
        let r = q.m.solve();
        raise_pending()?;
        match r {
            Ok(true) => {
                let cls = classes(py)?;
                let d = PyDict::new(py);
                let mut vars = VarMap::new();
                for (k, v) in &q.names {
                    if !matches!(q.m.store.dr(v), Term::Var(_)) {
                        d.set_item(k, to_pyterm(py, &cls, &q.m.store, v, &mut vars)?)?;
                    }
                }
                Ok(("solution", d).into_pyobject(py)?.into_any().unbind())
            }
            Ok(false) => {
                let steps = q.m.steps;
                self.q = None;
                Ok(("done", steps).into_pyobject(py)?.into_any().unbind())
            }
            Err(e) => {
                let steps = q.m.steps;
                self.q = None;
                let status = if e.limit { "limit" } else { "error" };
                Ok((status, err_dict(py, &e)?, steps).into_pyobject(py)?.into_any().unbind())
            }
        }
    }
}

// ---------- Datalog ----------

/// A Datalog-mode program: `consult`, `check` (the dict of `plogic.Result.to_dict()`), `query`,
/// `explain` and `follows`, as `plogic.Engine(mode='datalog')` offers them.
#[pyclass(unsendable, name = "Datalog")]
struct PyDatalog {
    dl: crate::datalog::Datalog,
    max_steps: i64,
    max_trace_events: usize,
}

fn derivations<'py>(py: Python<'py>, tr: &[crate::datalog::Derivation]) -> PyResult<Bound<'py, PyList>> {
    let l = PyList::empty(py);
    for d in tr {
        let e = PyDict::new(py);
        if d.rule == usize::MAX {
            e.set_item("truncated", true)?;
        } else {
            e.set_item("fact", &d.fact)?;
            e.set_item("rule", d.rule)?;
            e.set_item("line", d.line)?;
            e.set_item("premises", &d.premises)?;
        }
        l.append(e)?;
    }
    Ok(l)
}

/// A Rust error as the Python exception plogic raises for it.
fn fact_error(py: Python<'_>, e: crate::datalog::FactError) -> PyErr {
    use crate::datalog::FactError;
    let repr = |t: &str| PyString::new(py, t).repr().map(|r| r.to_string()).unwrap_or_default();
    match e {
        FactError::NotFact(t) => pyo3::exceptions::PyValueError::new_err(format!("not a fact: {}", repr(&t))),
        FactError::NotGround(t) => pyo3::exceptions::PyValueError::new_err(format!("fact must be ground: {}", repr(&t))),
        FactError::Pl(e) => match (|| -> PyResult<PyErr> {
            let cls = py.import("plogic.errors")?.getattr("PlogicError")?;
            let kw = err_dict(py, &e)?;
            kw.del_item("category")?;
            kw.del_item("message")?;
            let obj = cls.call((e.category.clone(), e.message.clone()), Some(&kw))?;
            Ok(PyErr::from_value(obj))
        })() {
            Ok(err) => err,
            Err(err) => err,
        },
    }
}

#[pymethods]
impl PyDatalog {
    #[new]
    #[pyo3(signature = (max_steps=1_000_000, max_trace_events=10_000))]
    fn new(max_steps: i64, max_trace_events: usize) -> Self {
        PyDatalog { dl: crate::datalog::Datalog::new(), max_steps, max_trace_events }
    }

    fn consult(&mut self, py: Python<'_>, text: &str) -> PyResult<Option<PyObject>> {
        let r = crate::reader::read_program(text).and_then(|cs| self.dl.add(&cs));
        match r {
            Ok(()) => Ok(None),
            Err(e) => Ok(Some(err_dict(py, &e)?.into_any().unbind())),
        }
    }

    #[pyo3(signature = (query, max_solutions=None, trace=false, max_steps=None, max_trace_events=None))]
    fn check<'py>(&mut self, py: Python<'py>, query: &str, max_solutions: Option<i64>, trace: bool, max_steps: Option<i64>, max_trace_events: Option<usize>) -> PyResult<Bound<'py, PyDict>> {
        let d = PyDict::new(py);
        let sols = PyList::empty(py);
        let (mut status, mut error, mut steps, mut tr): (&str, Option<PlError>, i64, Option<Vec<crate::datalog::Derivation>>) = ("ok", None, 0, None);
        if max_solutions.map_or(true, |m| m > 0) {
            let (r, st, t) = self.dl.query(query, max_steps.unwrap_or(self.max_steps), trace, max_trace_events.unwrap_or(self.max_trace_events));
            raise_pending()?;
            tr = t;
            steps = st;
            match r {
                Ok(solutions) => {
                    for s in solutions.iter().take(max_solutions.map_or(usize::MAX, |m| m as usize)) {
                        let sd = PyDict::new(py);
                        for (k, v) in s {
                            sd.set_item(k, crate::writer::fmt(&Store::default(), &v.to_term(), true))?;
                        }
                        sols.append(sd)?;
                    }
                }
                Err(e) => {
                    status = if e.limit { "limit" } else { "error" };
                    error = Some(e);
                }
            }
        }
        d.set_item("status", status)?;
        d.set_item("solutions", sols)?;
        match &error {
            Some(e) => d.set_item("error", err_dict(py, e)?)?,
            None => d.set_item("error", py.None())?,
        }
        d.set_item("steps", steps)?;
        if trace {
            d.set_item("trace", derivations(py, tr.as_deref().unwrap_or(&[]))?)?;
        }
        Ok(d)
    }

    /// `('solutions', [dict], steps)` or `(status, error dict, steps)`.
    #[pyo3(signature = (query, max_steps=None))]
    fn query(&mut self, py: Python<'_>, query: &str, max_steps: Option<i64>) -> PyResult<PyObject> {
        let ms = max_steps.unwrap_or(self.max_steps);
        let (r, steps, _) = self.dl.query(query, ms, false, 0);
        raise_pending()?;
        match r {
            Ok(solutions) => {
                let cls = classes(py)?;
                let l = PyList::empty(py);
                for s in &solutions {
                    let sd = PyDict::new(py);
                    for (k, v) in s {
                        sd.set_item(k, to_pyterm(py, &cls, &Store::default(), &v.to_term(), &mut VarMap::new())?)?;
                    }
                    l.append(sd)?;
                }
                Ok(("solutions", l, steps).into_pyobject(py)?.into_any().unbind())
            }
            Err(e) => {
                let status = if e.limit { "limit" } else { "error" };
                Ok((status, err_dict(py, &e)?, steps).into_pyobject(py)?.into_any().unbind())
            }
        }
    }

    /// The proof tree of `fact` as nested dicts, or None if it does not hold.
    fn explain(&mut self, py: Python<'_>, fact: &str) -> PyResult<PyObject> {
        let nodes = match self.dl.explain(fact) {
            Ok(Some(n)) => n,
            Ok(None) => return Ok(py.None()),
            Err(e) => return Err(fact_error(py, e)),
        };
        let mut built: Vec<Bound<'_, PyDict>> = Vec::with_capacity(nodes.len());
        for n in &nodes {
            let d = PyDict::new(py);
            d.set_item("fact", &n.fact)?;
            if n.given {
                d.set_item("given", true)?;
                d.set_item("line", n.line)?;
                d.set_item("clause", &n.clause)?;
            } else {
                d.set_item("rule", n.rule)?;
                d.set_item("line", n.line)?;
                d.set_item("clause", &n.clause)?;
                let prem = PyList::empty(py);
                for &i in &n.premises {
                    prem.append(&built[i])?;
                }
                d.set_item("premises", prem)?;
                d.set_item("absent", &n.absent)?;
            }
            built.push(d);
        }
        Ok(built.pop().unwrap().into_any().unbind())
    }

    #[pyo3(signature = (fact, from_facts=Vec::new()))]
    fn follows(&mut self, py: Python<'_>, fact: &str, from_facts: Vec<String>) -> PyResult<bool> {
        self.dl.follows(fact, &from_facts).map_err(|e| fact_error(py, e))
    }
}

thread_local! {
    /// The KeyboardInterrupt (or other signal error) that stopped the last run, raised once the run returns.
    static PENDING: std::cell::RefCell<Option<PyErr>> = const { std::cell::RefCell::new(None) };
}

/// Let Ctrl-C stop a long query: the solver polls this hook, which runs Python's signal handlers.
fn install_interrupt_hook() {
    crate::solver::INTERRUPT.with(|h| {
        *h.borrow_mut() = Some(Box::new(|| {
            Python::with_gil(|py| match py.check_signals() {
                Ok(()) => false,
                Err(e) => {
                    PENDING.with(|p| *p.borrow_mut() = Some(e));
                    true
                }
            })
        }))
    });
}

fn raise_pending() -> PyResult<()> {
    match PENDING.with(|p| p.borrow_mut().take()) {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

#[pymodule]
fn plogic_rs(m: &Bound<'_, PyModule>) -> PyResult<()> {
    install_interrupt_hook();
    m.add_class::<PyDatalog>()?;
    m.add_function(wrap_pyfunction!(roundtrip, m)?)?;
    m.add_function(wrap_pyfunction!(read_program, m)?)?;
    m.add_class::<PyEngine>()?;
    m.add_class::<PyQuery>()?;
    Ok(())
}
