//! Arithmetic (`is/2` and comparison), with SWI-Prolog's semantics (a port of builtins.py).
use crate::atoms::{self, Atom, ABS, CARET, FLOAT, GCD, INTDIV, INTEGER, MAX, MIN, MINUS, MOD, MSB, PLUS, POW, REM, SIGN, SLASH, STAR, TRUNCATE};
use crate::error::{PlError, Res};
use crate::term::{cmp_int_float, Store, Term};
use crate::writer::fmt;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{FromPrimitive, One, Signed, ToPrimitive, Zero};
use std::cmp::Ordering;

pub const MAX_INT_BITS: u64 = 1 << 23; // about 2.5 million decimal digits

/// A number during evaluation.
#[derive(Clone, Debug)]
pub enum N {
    I(i64),
    B(BigInt),
    F(f64),
}

impl N {
    pub fn from_term(t: &Term) -> Option<N> {
        match t {
            Term::Int(i) => Some(N::I(*i)),
            Term::Big(b) => Some(N::B((**b).clone())),
            Term::Float(f) => Some(N::F(*f)),
            _ => None,
        }
    }
    pub fn to_term(self) -> Term {
        match self {
            N::I(i) => Term::Int(i),
            N::B(b) => Term::big(b),
            N::F(f) => Term::Float(f),
        }
    }
    fn big(&self) -> Option<BigInt> {
        match self {
            N::I(i) => Some(BigInt::from(*i)),
            N::B(b) => Some(b.clone()),
            N::F(_) => None,
        }
    }
    fn is_float(&self) -> bool {
        matches!(self, N::F(_))
    }
    fn norm(b: BigInt) -> N {
        match b.to_i64() {
            Some(i) => N::I(i),
            None => N::B(b),
        }
    }
    fn is_zero(&self) -> bool {
        match self {
            N::I(i) => *i == 0,
            N::B(b) => b.is_zero(),
            N::F(f) => *f == 0.0,
        }
    }
}

pub fn type_error(store: &Store, kind: &str, culprit: &Term) -> PlError {
    let c = fmt(store, culprit, true);
    let (formal, _) = store.to_template(&Term::cmp(atoms::atom("type_error"), vec![Term::atom(kind), culprit.clone()]));
    PlError::new("type_error", format!("expected {}, found `{}`", kind, c)).formal(formal).with_str("expected", kind).with_str("culprit", c)
}

pub fn inst_error(msg: &str) -> PlError {
    PlError::new("instantiation_error", msg)
}

pub fn eval_error(what: &str) -> PlError {
    PlError::new("evaluation_error", format!("arithmetic: {}", what)).with_str("culprit", what)
}

pub fn domain_error(store: &Store, domain: &str, culprit: &Term) -> PlError {
    let c = fmt(store, culprit, true);
    let (formal, _) = store.to_template(&Term::cmp(atoms::atom("domain_error"), vec![Term::atom(domain), culprit.clone()]));
    PlError::new("domain_error", format!("expected {}, found `{}`", domain, c)).formal(formal).with_str("domain", domain).with_str("culprit", c)
}

fn too_big(bits: u64) -> Res<()> {
    if bits > MAX_INT_BITS {
        return Err(PlError::new(
            "resource_error",
            format!("arithmetic: the result would have about {} bits (the limit is {})", group(bits), group(MAX_INT_BITS)),
        )
        .formal(Term::cmp(atoms::atom("resource_error"), vec![Term::atom("memory")])));
    }
    Ok(())
}

fn group(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn to_f64(n: &N) -> Res<f64> {
    match n {
        N::I(i) => Ok(*i as f64),
        N::B(b) => match b.to_f64() {
            Some(f) if f.is_finite() => Ok(f),
            _ => Err(eval_error("float_overflow")),
        },
        N::F(f) => Ok(*f),
    }
}

fn int_arg(store: &Store, n: &N) -> Res<BigInt> {
    match n.big() {
        Some(b) => Ok(b),
        None => Err(type_error(store, "integer", &n.clone().to_term())),
    }
}

fn add(a: N, b: N, sub: bool) -> Res<N> {
    Ok(match (&a, &b) {
        (N::I(x), N::I(y)) => match if sub { x.checked_sub(*y) } else { x.checked_add(*y) } {
            Some(r) => N::I(r),
            None => N::norm(if sub { BigInt::from(*x) - y } else { BigInt::from(*x) + y }),
        },
        (N::F(_), _) | (_, N::F(_)) => {
            let (x, y) = (to_f64(&a)?, to_f64(&b)?);
            N::F(if sub { x - y } else { x + y })
        }
        _ => {
            let (x, y) = (a.big().unwrap(), b.big().unwrap());
            N::norm(if sub { x - y } else { x + y })
        }
    })
}

fn mul(a: N, b: N) -> Res<N> {
    Ok(match (&a, &b) {
        (N::I(x), N::I(y)) => match x.checked_mul(*y) {
            Some(r) => N::I(r),
            None => N::norm(BigInt::from(*x) * y),
        },
        (N::F(_), _) | (_, N::F(_)) => N::F(to_f64(&a)? * to_f64(&b)?),
        _ => {
            let (x, y) = (a.big().unwrap(), b.big().unwrap());
            if !x.is_zero() && !y.is_zero() {
                too_big(x.bits() + y.bits() - 1)?;
            }
            N::norm(x * y)
        }
    })
}

/// Correctly rounded `a / b` for integers.
fn int_div_float(a: &BigInt, b: &BigInt) -> Res<f64> {
    if let (Some(x), Some(y)) = (a.to_i64(), b.to_i64()) {
        if x.unsigned_abs() < (1 << 53) && y.unsigned_abs() < (1 << 53) {
            return Ok(x as f64 / y as f64);
        }
    }
    // scale so the quotient has 64+ significant bits, then round once
    let neg = a.is_negative() != b.is_negative();
    let (a, b) = (a.abs(), b.abs());
    let shift = 70i64 - (a.bits() as i64 - b.bits() as i64);
    let (num, den) = if shift >= 0 { (a << (shift as usize), b.clone()) } else { (a.clone(), b << ((-shift) as usize)) };
    let (q, r) = num.div_rem(&den);
    let q = if r.is_zero() { q } else { q | BigInt::one() }; // sticky bit
    let f = q.to_f64().unwrap_or(f64::INFINITY) * 2f64.powi(-(shift as i32));
    if !f.is_finite() {
        return Err(eval_error("float_overflow"));
    }
    Ok(if neg { -f } else { f })
}

fn div(a: N, b: N) -> Res<N> {
    if b.is_zero() {
        return Err(eval_error("zero_divisor"));
    }
    if let (Some(x), Some(y)) = (a.big(), b.big()) {
        if (&x % &y).is_zero() {
            return Ok(N::norm(x / y));
        }
        return Ok(N::F(int_div_float(&x, &y)?));
    }
    let r = to_f64(&a)? / to_f64(&b)?;
    Ok(N::F(r))
}

fn tdiv(a: &BigInt, b: &BigInt) -> BigInt {
    let q = a.abs() / b.abs();
    if a.is_negative() == b.is_negative() { q } else { -q }
}

fn ipow(a: &BigInt, b: &BigInt) -> Res<N> {
    if *a == -BigInt::one() {
        return Ok(N::I(if b.is_even() { 1 } else { -1 }));
    }
    if a.abs() > BigInt::one() {
        let e = b.to_u64().unwrap_or(u64::MAX);
        too_big(e.saturating_mul(a.abs().bits() - 1))?;
    }
    let e = b.to_u32().unwrap_or(0);
    Ok(N::norm(num_traits::pow::pow(a.clone(), e as usize)))
}

fn fpow(a: &N, b: &N) -> Res<N> {
    let x = to_f64(a)?;
    let y = to_f64(b)?;
    if x == 0.0 && y < 0.0 {
        return Err(eval_error("zero_divisor"));
    }
    Ok(N::F(x.powf(y))) // eval checks for NaN and infinity
}

fn num_sign_cmp_zero(n: &N) -> Ordering {
    match n {
        N::I(i) => i.cmp(&0),
        N::B(b) => b.sign().cmp(&num_bigint::Sign::NoSign),
        N::F(f) => f.partial_cmp(&0.0).unwrap_or(Ordering::Greater),
    }
}

fn pow(a: N, b: N) -> Res<N> {
    // SWI-Prolog's integer results with a float involved: x**0 is 1, 1**y is 1, 0**y is 0 (y > 0)
    if b.is_zero() {
        return Ok(N::I(1));
    }
    if let N::I(1) = a {
        return Ok(N::I(1));
    }
    if let N::I(0) = a {
        if matches!(b, N::F(f) if f.is_nan()) {
            return fpow(&a, &b); // 0 ^ NaN is undefined, as in SWI-Prolog
        }
        if num_sign_cmp_zero(&b) == Ordering::Greater {
            return Ok(N::I(0));
        }
        return Err(eval_error("zero_divisor"));
    }
    if let (Some(x), Some(y)) = (a.big(), b.big()) {
        if !y.is_negative() {
            return ipow(&x, &y);
        }
        if x == -BigInt::one() {
            return Ok(N::I(if y.is_even() { 1 } else { -1 }));
        }
        return fpow(&a, &b); // SWI (prefer_rationals=false): 2 ^ -1 =:= 0.5
    }
    fpow(&a, &b)
}

/// Sort key for min/max: the value, with -0.0 just below 0 and 0.0.
fn order(a: &N, b: &N) -> Ordering {
    let o = ncmp(a, b).unwrap_or(Ordering::Equal);
    if o != Ordering::Equal {
        return o;
    }
    let negz = |n: &N| matches!(n, N::F(f) if *f == 0.0 && f.is_sign_negative());
    negz(b).cmp(&negz(a))
}

fn minmax(a: N, b: N, want_max: bool) -> N {
    // NaN wins, as in SWI-Prolog
    if matches!(a, N::F(f) if f.is_nan()) {
        return a;
    }
    if matches!(b, N::F(f) if f.is_nan()) {
        return b;
    }
    match order(&a, &b) {
        Ordering::Equal => {
            if a.is_float() { a } else { b } // equal mixed int/float: SWI returns the float
        }
        Ordering::Greater => {
            if want_max { a } else { b }
        }
        Ordering::Less => {
            if want_max { b } else { a }
        }
    }
}

/// Numeric comparison, exact across int and float; None if a NaN is involved.
pub fn ncmp(a: &N, b: &N) -> Option<Ordering> {
    match (a, b) {
        (N::I(x), N::I(y)) => Some(x.cmp(y)),
        (N::F(x), N::F(y)) => x.partial_cmp(y),
        (N::F(x), _) => {
            if x.is_nan() { None } else { Some(cmp_int_float(&b.big().unwrap(), *x).reverse()) }
        }
        (_, N::F(y)) => {
            if y.is_nan() { None } else { Some(cmp_int_float(&a.big().unwrap(), *y)) }
        }
        _ => Some(a.big().unwrap().cmp(&b.big().unwrap())),
    }
}

fn float_to_int(f: f64) -> Res<N> {
    if f.is_infinite() || f.is_nan() {
        return Err(eval_error("undefined"));
    }
    Ok(N::norm(BigInt::from_f64(f).unwrap()))
}

fn apply(store: &Store, name: Atom, a: N, b: Option<N>) -> Res<N> {
    match (name, b) {
        (PLUS, Some(b)) => add(a, b, false),
        (MINUS, Some(b)) => add(a, b, true),
        (STAR, Some(b)) => mul(a, b),
        (SLASH, Some(b)) => div(a, b),
        (INTDIV, Some(b)) => {
            let (x, y) = (int_arg(store, &a)?, int_arg(store, &b)?);
            if y.is_zero() {
                return Err(eval_error("zero_divisor"));
            }
            Ok(N::norm(tdiv(&x, &y)))
        }
        (MOD, Some(b)) => {
            let (x, y) = (int_arg(store, &a)?, int_arg(store, &b)?);
            if y.is_zero() {
                return Err(eval_error("zero_divisor"));
            }
            Ok(N::norm(x.mod_floor(&y)))
        }
        (REM, Some(b)) => {
            let (x, y) = (int_arg(store, &a)?, int_arg(store, &b)?);
            if y.is_zero() {
                return Err(eval_error("zero_divisor"));
            }
            let q = tdiv(&x, &y);
            Ok(N::norm(x - y * q))
        }
        (CARET, Some(b)) | (POW, Some(b)) => pow(a, b),
        (MIN, Some(b)) => Ok(minmax(a, b, false)),
        (MAX, Some(b)) => Ok(minmax(a, b, true)),
        (GCD, Some(b)) => {
            let (x, y) = (int_arg(store, &a)?, int_arg(store, &b)?);
            Ok(N::norm(x.gcd(&y)))
        }
        (MINUS, None) => Ok(match a {
            N::I(i) => match i.checked_neg() {
                Some(r) => N::I(r),
                None => N::norm(-BigInt::from(i)),
            },
            N::B(b) => N::norm(-b),
            N::F(f) => N::F(-f),
        }),
        (PLUS, None) => Ok(a),
        (ABS, None) => Ok(match a {
            N::I(i) => match i.checked_abs() {
                Some(r) => N::I(r),
                None => N::norm(BigInt::from(i).abs()),
            },
            N::B(b) => N::norm(b.abs()),
            N::F(f) => N::F(f.abs()),
        }),
        (SIGN, None) => Ok(match a {
            N::F(f) => N::F(if f.is_nan() { f } else if f != 0.0 { 1f64.copysign(f) } else { 0.0 }),
            n => N::I(match num_sign_cmp_zero(&n) {
                Ordering::Less => -1,
                Ordering::Equal => 0,
                Ordering::Greater => 1,
            }),
        }),
        (MSB, None) => {
            let x = int_arg(store, &a)?;
            if !x.is_positive() {
                return Err(domain_error(store, "not_less_than_one", &a.to_term()));
            }
            Ok(N::I(x.bits() as i64 - 1))
        }
        (TRUNCATE, None) => match a {
            N::F(f) if f.is_infinite() || f.is_nan() => Ok(a), // SWI passes infinity and NaN through
            N::F(f) => float_to_int(f.trunc()),
            n => Ok(n),
        },
        (INTEGER, None) => match a {
            N::F(f) if f.is_infinite() || f.is_nan() => Ok(a),
            N::F(f) => {
                float_to_int(if f >= 0.0 { (f + 0.5).floor() } else { -((-f + 0.5).floor()) })
            }
            n => Ok(n),
        },
        (FLOAT, None) => Ok(N::F(to_f64(&a)?)),
        _ => unreachable!(),
    }
}

fn known(name: Atom, n: usize) -> bool {
    match n {
        2 => matches!(name, PLUS | MINUS | STAR | SLASH | INTDIV | MOD | REM | CARET | POW | MIN | MAX | GCD),
        1 => matches!(name, MINUS | PLUS | ABS | SIGN | MSB | TRUNCATE | INTEGER | FLOAT),
        _ => false,
    }
}

/// Apply `name/n` to evaluated arguments, then check float results as SWI-Prolog does
/// (float_overflow=error, float_undefined=error) for `+ - * / ^ **`.
fn apply_checked(store: &Store, name: Atom, a: N, b: Option<N>) -> Res<N> {
    let binary = b.is_some();
    let r = apply(store, name, a, b)?;
    if let N::F(f) = r {
        if binary && matches!(name, PLUS | MINUS | STAR | SLASH | CARET | POW) {
            if f.is_nan() {
                return Err(eval_error("undefined"));
            }
            if f.is_infinite() {
                return Err(eval_error("float_overflow"));
            }
        }
    }
    Ok(r)
}

fn evaluable_error(name: &str, n: usize) -> PlError {
    // no formal term: as in Python, catch/3 sees the culprit read back from this text
    let c = format!("{}/{}", name, n);
    PlError::new("type_error", format!("expected evaluable, found `{}`", c)).with_str("expected", "evaluable").with_str("culprit", c)
}

/// Evaluate an arithmetic expression, iteratively. As in SWI-Prolog, arguments are evaluated right
/// to left, and an unknown function is reported after its arguments.
pub fn eval(store: &Store, t: &Term) -> Res<N> {
    // fast paths: a number, or a known function of numbers
    match store.deref(t) {
        Term::Int(i) => return Ok(N::I(*i)),
        Term::Float(f) => return Ok(N::F(*f)),
        Term::Cmp(c) if known(c.name, c.args.len()) => {
            let nums: Option<Vec<N>> = c.args.iter().map(|x| N::from_term(store.deref(x))).collect();
            if let Some(mut nums) = nums {
                let b = if nums.len() == 2 { nums.pop() } else { None };
                return apply_checked(store, c.name, nums.pop().unwrap(), b);
            }
        }
        _ => {}
    }
    enum Item {
        T(Term),
        F(u32, usize),
    }
    let mut vals: Vec<N> = Vec::new();
    let mut stack = vec![Item::T(t.clone())];
    while let Some(it) = stack.pop() {
        match it {
            Item::F(name, n) => {
                if !known(name, n) {
                    return Err(evaluable_error(&atoms::name(name), n));
                }
                // arguments were evaluated right to left, so the first is on top
                let a = vals.pop().unwrap();
                let b = if n == 2 { vals.pop() } else { None };
                vals.push(apply_checked(store, name, a, b)?);
            }
            Item::T(x) => match store.dr(&x) {
                Term::Int(i) => vals.push(N::I(i)),
                Term::Big(b) => vals.push(N::B((*b).clone())),
                Term::Float(f) => vals.push(N::F(f)),
                Term::Var(_) | Term::Arg(_) => return Err(inst_error("arithmetic expression is not sufficiently instantiated")),
                Term::Cmp(c) => {
                    stack.push(Item::F(c.name, c.args.len()));
                    for a in c.args.iter() {
                        stack.push(Item::T(a.clone()));
                    }
                }
                Term::Atom(a) => return Err(evaluable_error(&atoms::name(a), 0)),
                Term::Str(s) => {
                    // "a" evaluates to its code, as in SWI-Prolog
                    let mut cs = s.chars();
                    match (cs.next(), cs.next()) {
                        (Some(c), None) => vals.push(N::I(c as i64)),
                        _ => return Err(type_error(store, "character", &Term::Str(s.clone()))),
                    }
                }
            },
        }
    }
    Ok(vals.pop().unwrap())
}
