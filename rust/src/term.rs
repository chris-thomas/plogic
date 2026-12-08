//! Terms, the binding store, unification and the standard order of terms.
//!
//! Runtime terms are reference-counted trees. A variable is an index into `Store::vals`; stored
//! clauses (and other terms kept across backtracking: `findall/3` results, table answers, balls)
//! are templates in which `Arg(i)` stands for the template's `i`-th variable. A compound term
//! records whether it contains an `Arg` (`tmpl`), so ground subterms are shared, never copied.
use crate::atoms::{self, Atom, DOT, NIL};
use num_bigint::BigInt;
use num_traits::{FromPrimitive, ToPrimitive, Zero};
use std::cmp::Ordering;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub enum Term {
    Var(usize),
    Arg(u32),
    Atom(Atom),
    Int(i64),
    Big(Rc<BigInt>),
    Float(f64),
    /// A string, as SWI-Prolog 7 has: `"abc"` reads as one.
    Str(Rc<str>),
    Cmp(Rc<Cmp>),
}

#[derive(Debug)]
pub struct Cmp {
    pub name: Atom,
    pub args: Box<[Term]>,
    /// Contains an `Arg` (a template subterm that must be instantiated).
    pub tmpl: bool,
}

/// How deep the recursive fast paths go before handing a subterm to the iterative versions.
const MAX_REC: usize = 128;

impl Drop for Cmp {
    // Iterative, so dropping a list of a million elements doesn't overflow the stack.
    fn drop(&mut self) {
        // nothing to do unless a child compound dies with this one (the common case is shared children)
        if !self.args.iter().any(|a| matches!(a, Term::Cmp(c) if Rc::strong_count(c) == 1)) {
            return;
        }
        let mut stack: Vec<Rc<Cmp>> = Vec::new();
        for a in std::mem::take(&mut self.args).into_vec() {
            if let Term::Cmp(c) = a {
                stack.push(c);
            }
        }
        while let Some(c) = stack.pop() {
            if let Ok(mut inner) = Rc::try_unwrap(c) {
                for a in std::mem::take(&mut inner.args).into_vec() {
                    if let Term::Cmp(c2) = a {
                        stack.push(c2);
                    }
                }
            }
        }
    }
}

impl Term {
    pub fn atom(s: &str) -> Term {
        Term::Atom(atoms::atom(s))
    }
    pub fn string(s: &str) -> Term {
        Term::Str(Rc::from(s))
    }
    pub fn cmp(name: Atom, args: Vec<Term>) -> Term {
        let tmpl = args.iter().any(|a| match a {
            Term::Arg(_) => true,
            Term::Cmp(c) => c.tmpl,
            _ => false,
        });
        Term::Cmp(Rc::new(Cmp { name, args: args.into_boxed_slice(), tmpl }))
    }
    pub fn cmp_s(name: &str, args: Vec<Term>) -> Term {
        Term::cmp(atoms::atom(name), args)
    }
    pub fn big(b: BigInt) -> Term {
        match b.to_i64() {
            Some(i) => Term::Int(i),
            None => Term::Big(Rc::new(b)),
        }
    }
    pub fn is_atom(&self, a: Atom) -> bool {
        matches!(self, Term::Atom(x) if *x == a)
    }
    pub fn is_int(&self) -> bool {
        matches!(self, Term::Int(_) | Term::Big(_))
    }
    pub fn is_number(&self) -> bool {
        matches!(self, Term::Int(_) | Term::Big(_) | Term::Float(_))
    }
    pub fn is_callable(&self) -> bool {
        matches!(self, Term::Atom(_) | Term::Cmp(_))
    }
    /// `(name, arity)` of an atom or compound term.
    pub fn key(&self) -> Option<(Atom, usize)> {
        match self {
            Term::Atom(a) => Some((*a, 0)),
            Term::Cmp(c) => Some((c.name, c.args.len())),
            _ => None,
        }
    }
    pub fn as_cmp(&self, name: Atom, n: usize) -> Option<&Cmp> {
        match self {
            Term::Cmp(c) if c.name == name && c.args.len() == n => Some(c),
            _ => None,
        }
    }
    pub fn to_bigint(&self) -> Option<BigInt> {
        match self {
            Term::Int(i) => Some(BigInt::from(*i)),
            Term::Big(b) => Some((**b).clone()),
            _ => None,
        }
    }
}

pub fn mklist(items: Vec<Term>, tail: Term) -> Term {
    let mut t = tail;
    for x in items.into_iter().rev() {
        t = Term::cmp(DOT, vec![x, t]);
    }
    t
}

pub fn nil() -> Term {
    Term::Atom(NIL)
}

/// The variable store and trail.
#[derive(Default)]
pub struct Store {
    pub vals: Vec<Option<Term>>,
    pub trail: Vec<usize>,
}

impl Store {
    pub fn new_var(&mut self) -> Term {
        self.vals.push(None);
        Term::Var(self.vals.len() - 1)
    }
    pub fn bind(&mut self, v: usize, t: Term) {
        self.vals[v] = Some(t);
        self.trail.push(v);
    }
    pub fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let v = self.trail.pop().unwrap();
            self.vals[v] = None;
        }
    }
    /// Undo bindings to `mark` and forget the variables made since `nvars`.
    pub fn restore(&mut self, mark: usize, nvars: usize) {
        self.undo(mark);
        if self.vals.len() > nvars {
            self.vals.truncate(nvars);
        }
    }
    pub fn deref<'a>(&'a self, mut t: &'a Term) -> &'a Term {
        while let Term::Var(v) = t {
            match &self.vals[*v] {
                Some(x) => t = x,
                None => return t,
            }
        }
        t
    }
    pub fn dr(&self, t: &Term) -> Term {
        self.deref(t).clone()
    }

    /// Unify `a` and `b` (no occurs check), recording bindings on the trail. Arguments are unified
    /// right to left, depth first, as Python's explicit stack does, so a failed unification leaves the
    /// same partial bindings (which traces show).
    pub fn unify(&mut self, a: &Term, b: &Term) -> bool {
        self.unify_rec(a, b, 0)
    }

    fn unify_rec(&mut self, a: &Term, b: &Term, depth: usize) -> bool {
        let (x, y) = (self.deref(a), self.deref(b));
        match (x, y) {
            (Term::Cmp(p), Term::Cmp(q)) => {
                if Rc::ptr_eq(p, q) {
                    return true;
                }
                if p.name != q.name || p.args.len() != q.args.len() {
                    return false;
                }
                if depth >= MAX_REC {
                    return self.unify_iter(a, b);
                }
                let (p, q) = (p.clone(), q.clone());
                for (x, y) in p.args.iter().zip(q.args.iter()).rev() {
                    if !self.unify_rec(x, y, depth + 1) {
                        return false;
                    }
                }
                true
            }
            _ => self.unify_iter(a, b),
        }
    }

    fn unify_iter(&mut self, a: &Term, b: &Term) -> bool {
        // fast path: no allocation unless both sides are compound
        {
            let (x, y) = (self.deref(a), self.deref(b));
            match (x, y) {
                (Term::Var(i), Term::Var(j)) => {
                    let (i, j) = (*i, *j);
                    if i != j {
                        // bind the younger variable to the older one
                        if j > i { self.bind(j, Term::Var(i)) } else { self.bind(i, Term::Var(j)) }
                    }
                    return true;
                }
                (Term::Var(i), _) => {
                    let (i, y) = (*i, y.clone());
                    self.bind(i, y);
                    return true;
                }
                (_, Term::Var(j)) => {
                    let (j, x) = (*j, x.clone());
                    self.bind(j, x);
                    return true;
                }
                (Term::Cmp(_), Term::Cmp(_)) => {}
                _ => return atomic_eq(x, y),
            }
        }
        let mut stack: Vec<(Term, Term)> = vec![(a.clone(), b.clone())];
        while let Some((a, b)) = stack.pop() {
            let a = self.dr(&a);
            let b = self.dr(&b);
            match (&a, &b) {
                (Term::Var(x), Term::Var(y)) => {
                    if x == y {
                        continue;
                    }
                    // bind the younger variable to the older one
                    if y > x { self.bind(*y, a.clone()) } else { self.bind(*x, b.clone()) }
                }
                (Term::Var(x), _) => self.bind(*x, b.clone()),
                (_, Term::Var(y)) => self.bind(*y, a.clone()),
                (Term::Cmp(p), Term::Cmp(q)) => {
                    if Rc::ptr_eq(p, q) {
                        continue;
                    }
                    if p.name != q.name || p.args.len() != q.args.len() {
                        return false;
                    }
                    // pairs pop last first, as in Python (a failed unification leaves the same partial bindings)
                    for (x, y) in p.args.iter().zip(q.args.iter()) {
                        stack.push((x.clone(), y.clone()));
                    }
                }
                _ => {
                    if !atomic_eq(&a, &b) {
                        return false;
                    }
                }
            }
        }
        true
    }

    pub fn is_ground(&self, t: &Term) -> bool {
        let mut stack = vec![t.clone()];
        while let Some(x) = stack.pop() {
            match self.dr(&x) {
                Term::Var(_) => return false,
                Term::Cmp(c) => stack.extend(c.args.iter().cloned()),
                _ => {}
            }
        }
        true
    }

    /// `t` with bound variables replaced by their values.
    pub fn resolve(&self, t: &Term) -> Term {
        map_term(t, &mut |x| Leaf::Keep(self.dr(x)), self)
    }

    /// Unbound variables of `t`, depth-first left to right, without duplicates.
    pub fn term_vars(&self, t: &Term) -> Vec<usize> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![t.clone()];
        while let Some(x) = stack.pop() {
            match self.dr(&x) {
                Term::Var(v) => {
                    if seen.insert(v) {
                        out.push(v)
                    }
                }
                Term::Cmp(c) => stack.extend(c.args.iter().rev().cloned()),
                _ => {}
            }
        }
        out
    }

    /// Copy `t` into a template: unbound variables become `Arg(0..n)` in order of first occurrence.
    pub fn to_template(&self, t: &Term) -> (Term, usize) {
        let mut map: std::collections::HashMap<usize, u32> = std::collections::HashMap::new();
        let r = map_term(
            t,
            &mut |x| match self.dr(x) {
                Term::Var(v) => {
                    let n = map.len() as u32;
                    Leaf::Keep(Term::Arg(*map.entry(v).or_insert(n)))
                }
                y => Leaf::Keep(y),
            },
            self,
        );
        (r, map.len())
    }

    /// A runtime term from template `p`; unset `vs[i]` become fresh variables.
    pub fn instantiate(&mut self, p: &Term, vs: &mut Vec<Option<Term>>) -> Term {
        self.inst_rec(p, vs, 0)
    }

    fn inst_rec(&mut self, p: &Term, vs: &mut Vec<Option<Term>>, depth: usize) -> Term {
        match p {
            Term::Arg(i) => self.arg_var(*i, vs),
            Term::Cmp(c) if c.tmpl => {
                if depth >= MAX_REC {
                    return self.inst_iter(p, vs);
                }
                let args: Vec<Term> = c.args.iter().map(|a| self.inst_rec(a, vs, depth + 1)).collect();
                Term::Cmp(Rc::new(Cmp { name: c.name, args: args.into_boxed_slice(), tmpl: false }))
            }
            _ => p.clone(),
        }
    }

    fn inst_iter(&mut self, p: &Term, vs: &mut Vec<Option<Term>>) -> Term {
        match p {
            Term::Arg(i) => self.arg_var(*i, vs),
            Term::Cmp(c) if c.tmpl => {
                // explicit stack: (subterm, done)
                let mut out: Vec<Term> = Vec::new();
                let mut stack: Vec<(Term, bool)> = vec![(p.clone(), false)];
                while let Some((x, done)) = stack.pop() {
                    if done {
                        if let Term::Cmp(c) = &x {
                            let n = c.args.len();
                            let args: Vec<Term> = out.split_off(out.len() - n);
                            out.push(Term::Cmp(Rc::new(Cmp { name: c.name, args: args.into_boxed_slice(), tmpl: false })));
                        }
                        continue;
                    }
                    match &x {
                        Term::Cmp(c) if c.tmpl => {
                            stack.push((x.clone(), true));
                            for a in c.args.iter().rev() {
                                stack.push((a.clone(), false));
                            }
                        }
                        Term::Arg(i) => {
                            let v = self.arg_var(*i, vs);
                            out.push(v)
                        }
                        _ => out.push(x.clone()),
                    }
                }
                out.pop().unwrap()
            }
            _ => p.clone(),
        }
    }

    fn arg_var(&mut self, i: u32, vs: &mut Vec<Option<Term>>) -> Term {
        let i = i as usize;
        if let Some(v) = &vs[i] {
            return v.clone();
        }
        let v = self.new_var();
        vs[i] = Some(v.clone());
        v
    }

    /// Unify template `p` with runtime term `t`, binding `vs` lazily.
    pub fn unify_head(&mut self, p: &Term, t: &Term, vs: &mut Vec<Option<Term>>) -> bool {
        self.head_rec(p, t, vs, 0)
    }

    fn head_rec(&mut self, p: &Term, t: &Term, vs: &mut Vec<Option<Term>>, depth: usize) -> bool {
        match p {
            Term::Arg(i) => {
                let i = *i as usize;
                match vs[i].clone() {
                    None => {
                        vs[i] = Some(t.clone());
                        true
                    }
                    Some(v) => self.unify(&v, t),
                }
            }
            Term::Cmp(c) if c.tmpl => {
                let t = self.dr(t);
                match &t {
                    Term::Var(v) => {
                        let x = self.instantiate(p, vs);
                        self.bind(*v, x);
                        true
                    }
                    Term::Cmp(d) if d.name == c.name && d.args.len() == c.args.len() => {
                        if depth >= MAX_REC {
                            return self.head_iter(p, &t, vs);
                        }
                        for (x, y) in c.args.iter().zip(d.args.iter()).rev() {
                            if !self.head_rec(x, y, vs, depth + 1) {
                                return false;
                            }
                        }
                        true
                    }
                    _ => false,
                }
            }
            Term::Cmp(_) => self.unify(p, t),
            _ => {
                let t = self.deref(t);
                match t {
                    Term::Var(v) => {
                        let v = *v;
                        self.bind(v, p.clone());
                        true
                    }
                    _ => atomic_eq(p, t),
                }
            }
        }
    }

    fn head_iter(&mut self, p: &Term, t: &Term, vs: &mut Vec<Option<Term>>) -> bool {
        let mut stack: Vec<(Term, Term)> = vec![(p.clone(), t.clone())];
        while let Some((p, t)) = stack.pop() {
            match &p {
                Term::Arg(i) => {
                    let i = *i as usize;
                    match vs[i].clone() {
                        None => vs[i] = Some(t),
                        Some(v) => {
                            if !self.unify(&v, &t) {
                                return false;
                            }
                        }
                    }
                }
                Term::Cmp(c) if c.tmpl => {
                    let t = self.dr(&t);
                    match &t {
                        Term::Var(v) => {
                            let x = self.instantiate(&p, vs);
                            self.bind(*v, x)
                        }
                        Term::Cmp(d) if d.name == c.name && d.args.len() == c.args.len() => {
                            for (x, y) in c.args.iter().zip(d.args.iter()) {
                                stack.push((x.clone(), y.clone()));
                            }
                        }
                        _ => return false,
                    }
                }
                Term::Cmp(_) => {
                    if !self.unify(&p, &t) {
                        return false;
                    }
                }
                _ => {
                    let t = self.dr(&t);
                    match &t {
                        Term::Var(v) => self.bind(*v, p.clone()),
                        _ => {
                            if !atomic_eq(&p, &t) {
                                return false;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    /// Standard order: Var < Number < String < Atom < Compound, as SWI-Prolog orders them.
    pub fn compare(&self, a: &Term, b: &Term) -> Ordering {
        let mut stack: Vec<(Term, Term)> = vec![(a.clone(), b.clone())];
        while let Some((a, b)) = stack.pop() {
            let a = self.dr(&a);
            let b = self.dr(&b);
            let (ra, rb) = (rank(&a), rank(&b));
            if ra != rb {
                return ra.cmp(&rb);
            }
            match (&a, &b) {
                (Term::Var(x), Term::Var(y)) => {
                    if x != y {
                        return x.cmp(y);
                    }
                }
                (Term::Atom(x), Term::Atom(y)) => {
                    if x != y {
                        return atoms::name(*x).cmp(&atoms::name(*y));
                    }
                }
                (Term::Str(x), Term::Str(y)) => {
                    if x != y {
                        return x.cmp(y);
                    }
                }
                (Term::Cmp(p), Term::Cmp(q)) => {
                    if Rc::ptr_eq(p, q) {
                        continue;
                    }
                    if p.args.len() != q.args.len() {
                        return p.args.len().cmp(&q.args.len());
                    }
                    if p.name != q.name {
                        // a list cell orders as '[|]', as in SWI-Prolog 7
                        let n = p.args.len();
                        return atoms::name(crate::builtins::cmp_name(p.name, n)).cmp(&atoms::name(crate::builtins::cmp_name(q.name, n)));
                    }
                    for (x, y) in p.args.iter().zip(q.args.iter()).rev() {
                        stack.push((x.clone(), y.clone()));
                    }
                }
                _ => {
                    let o = num_order(&a, &b);
                    if o != Ordering::Equal {
                        return o;
                    }
                }
            }
        }
        Ordering::Equal
    }
}

fn rank(t: &Term) -> u8 {
    match t {
        Term::Var(_) | Term::Arg(_) => 0,
        Term::Int(_) | Term::Big(_) | Term::Float(_) => 1,
        Term::Str(_) => 3, // strings sort before atoms, as in SWI-Prolog
        Term::Atom(_) => 4,
        Term::Cmp(_) => 5,
    }
}

/// Equality of two non-variable, non-compound terms, as unification sees it: 1 and 1.0 differ,
/// and so do -0.0 and 0.0.
pub fn atomic_eq(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Atom(x), Term::Atom(y)) => x == y,
        (Term::Str(x), Term::Str(y)) => x == y,
        (Term::Int(x), Term::Int(y)) => x == y,
        (Term::Big(x), Term::Big(y)) => x == y,
        (Term::Float(x), Term::Float(y)) => (x == y && x.is_sign_negative() == y.is_sign_negative()) || (x.is_nan() && y.is_nan()), // NaN = NaN, as SWI
        _ => false,
    }
}

/// Exact comparison of an integer with a float (NaN: Greater, as Python's `a != b and not a < b`).
pub fn cmp_int_float(i: &BigInt, f: f64) -> Ordering {
    if f.is_nan() {
        return Ordering::Greater;
    }
    if f.is_infinite() {
        return if f > 0.0 { Ordering::Less } else { Ordering::Greater };
    }
    let t = f.trunc();
    let ti = BigInt::from_f64(t).unwrap_or_else(BigInt::zero);
    match i.cmp(&ti) {
        Ordering::Equal => {
            let frac = f - t;
            if frac > 0.0 { Ordering::Less } else if frac < 0.0 { Ordering::Greater } else { Ordering::Equal }
        }
        o => o,
    }
}

/// Numeric order of two numbers (exact across int and float); for equal values, as standard order:
/// float before int, -0.0 before 0.0.
pub fn num_order(a: &Term, b: &Term) -> Ordering {
    // NaN equals NaN and sorts before every other number, as in SWI-Prolog
    let (an, bn) = (matches!(a, Term::Float(x) if x.is_nan()), matches!(b, Term::Float(y) if y.is_nan()));
    if an || bn {
        return bn.cmp(&an);
    }
    let o = num_cmp(a, b);
    if o != Ordering::Equal {
        return o;
    }
    match (a, b) {
        (Term::Float(_), Term::Int(_) | Term::Big(_)) => Ordering::Less,
        (Term::Int(_) | Term::Big(_), Term::Float(_)) => Ordering::Greater,
        (Term::Float(x), Term::Float(y)) if *x == 0.0 => y.is_sign_negative().cmp(&x.is_sign_negative()),
        _ => Ordering::Equal,
    }
}

/// Numeric comparison, as Python compares int and float values (exactly). NaN compares Greater.
pub fn num_cmp(a: &Term, b: &Term) -> Ordering {
    match (a, b) {
        (Term::Int(x), Term::Int(y)) => x.cmp(y),
        (Term::Float(x), Term::Float(y)) => x.partial_cmp(y).unwrap_or(Ordering::Greater),
        (Term::Float(x), _) => {
            let o = cmp_int_float(&b.to_bigint().unwrap(), *x).reverse();
            if x.is_nan() { Ordering::Greater } else { o }
        }
        (_, Term::Float(y)) => cmp_int_float(&a.to_bigint().unwrap(), *y),
        _ => a.to_bigint().unwrap().cmp(&b.to_bigint().unwrap()),
    }
}

pub enum Leaf {
    Keep(Term),
}

/// Rebuild `t`, replacing each non-compound subterm `x` by `leaf(x)`; a compound that `leaf`
/// returns (a variable's value) is walked too. Unchanged subterms are shared, not rebuilt.
pub fn map_term(t: &Term, leaf: &mut dyn FnMut(&Term) -> Leaf, _store: &Store) -> Term {
    // stack items: (term, done, forced): `forced` marks a compound that replaced a leaf
    let mut out: Vec<(Term, bool)> = Vec::new(); // (term, changed)
    let mut stack: Vec<(Term, bool, bool)> = vec![(t.clone(), false, false)];
    while let Some((x, done, forced)) = stack.pop() {
        if done {
            if let Term::Cmp(c) = &x {
                let parts = out.split_off(out.len() - c.args.len());
                if parts.iter().any(|(_, ch)| *ch) {
                    out.push((Term::cmp(c.name, parts.into_iter().map(|(t, _)| t).collect()), true));
                } else {
                    out.push((x.clone(), forced));
                }
            }
            continue;
        }
        let (y, forced) = match &x {
            Term::Cmp(_) => (x.clone(), false),
            _ => match leaf(&x) {
                Leaf::Keep(y) => {
                    let f = matches!(y, Term::Cmp(_));
                    (y, f)
                }
            },
        };
        match &y {
            Term::Cmp(c) => {
                stack.push((y.clone(), true, forced));
                for a in c.args.iter().rev() {
                    stack.push((a.clone(), false, false));
                }
            }
            _ => {
                let changed = !same_leaf(&x, &y);
                out.push((y, changed));
            }
        }
    }
    out.pop().unwrap().0
}

fn same_leaf(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Term::Var(x), Term::Var(y)) => x == y,
        (Term::Arg(x), Term::Arg(y)) => x == y,
        (Term::Atom(_), Term::Atom(_)) | (Term::Str(_), Term::Str(_)) | (Term::Int(_), Term::Int(_)) | (Term::Big(_), Term::Big(_)) | (Term::Float(_), Term::Float(_)) => atomic_eq(a, b),
        _ => false,
    }
}
