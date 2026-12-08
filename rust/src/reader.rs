//! Tokenizer and operator-precedence parser for standard Prolog syntax (a port of reader.py).
//!
//! Terms come back as templates: variable `i` of a clause or query is `Arg(i)`.
use crate::atoms::{self, NIL};
use crate::error::{Info, PlError, Res};
use crate::term::{mklist, Term};
use num_bigint::BigInt;
use num_traits::Num;
use unicode_general_category::{get_general_category, GeneralCategory as G};

/// (priority, type) of an infix operator.
pub fn infix_op(name: &str) -> Option<(u32, &'static str)> {
    Some(match name {
        ":-" | "-->" => (1200, "xfx"),
        ";" | "|" => (1100, "xfy"),
        "->" | "*->" => (1050, "xfy"),
        "," => (1000, "xfy"),
        "=" | "\\=" | "==" | "\\==" | "@<" | "@>" | "@=<" | "@>=" | "=.." | "is" | "=:=" | "=\\=" | "<" | ">" | "=<" | ">=" => (700, "xfx"),
        ":" => (600, "xfy"),
        "+" | "-" | "/\\" | "\\/" => (500, "yfx"),
        "xor" | "*" | "/" | "//" | "rem" | "mod" | "div" | "<<" | ">>" => (400, "yfx"),
        "**" => (200, "xfx"),
        "^" => (200, "xfy"),
        _ => return None,
    })
}

/// (priority, type) of a prefix operator.
pub fn prefix_op(name: &str) -> Option<(u32, &'static str)> {
    Some(match name {
        ":-" | "?-" => (1200, "fx"),
        "\\+" => (900, "fy"),
        "-" | "+" | "\\" => (200, "fy"),
        "dynamic" | "discontiguous" | "initialization" | "multifile" | "table" => (1150, "fx"),
        _ => return None,
    })
}

pub fn is_symbol_char(c: char) -> bool {
    "#$&*+-./:<=>?@^~\\".contains(c)
}

/// A non-ASCII symbol or punctuation char (`☺`, `→`, `±`): as in SWI-Prolog, an atom on its own.
pub fn is_solo(c: char) -> bool {
    (c as u32) > 127
        && matches!(
            get_general_category(c),
            G::MathSymbol | G::CurrencySymbol | G::ModifierSymbol | G::OtherSymbol | G::ConnectorPunctuation
                | G::DashPunctuation | G::OpenPunctuation | G::ClosePunctuation | G::InitialPunctuation
                | G::FinalPunctuation | G::OtherPunctuation
        )
}

fn is_alnum(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

fn escape(c: char) -> Option<char> {
    Some(match c {
        'n' => '\n', 't' => '\t', 'r' => '\r', 'a' => '\x07', 'b' => '\x08', 'f' => '\x0c', 'v' => '\x0b',
        '0' => '\0', '\\' => '\\', '\'' => '\'', '"' => '"', '`' => '`', 'e' => '\x1b', 's' => ' ',
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind {
    Atom,
    QAtom,
    Var,
    Num,
    /// `"..."`: a string, or codes, chars or an atom (see `Parser::double_quotes`)
    Str,
    /// `` `...` ``: always codes
    Bq,
    Punct,
    End,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub kind: Kind,
    pub text: String,       // atom/var name, quoted text, punctuation char
    pub num: Option<Term>,  // value of a number token
    pub line: usize,
    pub col: usize,
    pub layout: bool,
    pub pos: usize,
}

fn line_col(src: &[char], p: usize) -> (usize, usize) {
    let p = p.min(src.len());
    let line = src[..p].iter().filter(|&&c| c == '\n').count() + 1;
    let last_nl = src[..p].iter().rposition(|&c| c == '\n').map(|x| x as i64).unwrap_or(-1);
    (line, (p as i64 - last_nl) as usize)
}

fn syn_err(src: &[char], msg: impl Into<String>, p: usize) -> PlError {
    let (line, col) = line_col(src, p);
    PlError::new("syntax_error", msg).with_int("line", line as i64).with_int("col", col as i64).with_int("pos", p as i64)
}

fn starts_with(src: &[char], i: usize, s: &str) -> bool {
    let mut j = i;
    for c in s.chars() {
        if j >= src.len() || src[j] != c {
            return false;
        }
        j += 1;
    }
    true
}

fn find(src: &[char], from: usize, s: &str) -> Option<usize> {
    (from..src.len()).find(|&j| starts_with(src, j, s))
}

pub fn tokenize(src: &[char]) -> Res<Vec<Token>> {
    let n = src.len();
    let mut toks = Vec::new();
    let mut i = 0;
    // line and column of `i`, kept up to date as `i` advances (`line_col` from the start each time
    // would make tokenizing quadratic)
    let (mut at, mut line, mut last_nl): (usize, usize, i64) = (0, 1, -1);
    loop {
        let mut layout = false;
        while i < n {
            let c = src[i];
            if " \t\r\n".contains(c) {
                i += 1;
                layout = true;
            } else if c == '%' {
                i = find(src, i, "\n").unwrap_or(n);
                layout = true;
            } else if c == '/' && starts_with(src, i, "/*") {
                match find(src, i + 2, "*/") {
                    None => return Err(syn_err(src, "unterminated block comment", i)),
                    Some(j) => i = j + 2,
                }
                layout = true;
            } else {
                break;
            }
        }
        while at < i.min(n) {
            if src[at] == '\n' {
                line += 1;
                last_nl = at as i64;
            }
            at += 1;
        }
        let col = (i.min(n) as i64 - last_nl) as usize;
        let tok = |kind, text: String, num, pos| Token { kind, text, num, line, col, layout, pos };
        if i >= n {
            toks.push(tok(Kind::Eof, String::new(), None, i));
            return Ok(toks);
        }
        let start = i;
        let c = src[i];
        if c.is_ascii_digit() {
            let (j, v) = number(src, i)?;
            i = j;
            toks.push(tok(Kind::Num, String::new(), Some(v), start));
        } else if c == '_' || c.is_uppercase() {
            while i < n && is_alnum(src[i]) {
                i += 1;
            }
            toks.push(tok(Kind::Var, src[start..i].iter().collect(), None, start));
        } else if c.is_alphabetic() {
            while i < n && is_alnum(src[i]) {
                i += 1;
            }
            toks.push(tok(Kind::Atom, src[start..i].iter().collect(), None, start));
        } else if c == '\'' || c == '"' || c == '`' {
            let (j, s) = quoted(src, i)?;
            i = j;
            toks.push(tok(if c == '\'' { Kind::QAtom } else if c == '"' { Kind::Str } else { Kind::Bq }, s, None, start));
        } else if "()[]{},|".contains(c) {
            i += 1;
            if c == '|' && i < n && src[i] == '|' {
                return Err(syn_err(src, "`||` is not supported", i));
            }
            toks.push(tok(Kind::Punct, c.to_string(), None, start));
        } else if c == '!' || c == ';' {
            i += 1;
            toks.push(tok(Kind::Atom, c.to_string(), None, start));
        } else if is_symbol_char(c) {
            while i < n && is_symbol_char(src[i]) {
                i += 1;
            }
            if i - start == 1 && c == '.' && (i >= n || " \t\r\n%".contains(src[i])) {
                toks.push(tok(Kind::End, ".".into(), None, start));
            } else {
                toks.push(tok(Kind::Atom, src[start..i].iter().collect(), None, start));
            }
        } else if is_solo(c) {
            i += 1;
            toks.push(tok(Kind::Atom, c.to_string(), None, start));
        } else {
            return Err(syn_err(src, format!("unexpected character {}", py_repr_char(c)), i));
        }
    }
}

/// Python's `repr` of a one-char string, for messages.
fn py_repr_char(c: char) -> String {
    match c {
        '\'' => "\"'\"".into(),
        '\\' => "'\\\\'".into(),
        '\t' => "'\\t'".into(),
        '\n' => "'\\n'".into(),
        '\r' => "'\\r'".into(),
        c if (c as u32) < 32 || c as u32 == 127 => format!("'\\x{:02x}'", c as u32),
        c => format!("'{}'", c),
    }
}

pub fn parse_int(s: &str, base: u32) -> Option<Term> {
    if s.is_empty() {
        return None;
    }
    if base == 10 {
        if let Ok(i) = s.parse::<i64>() {
            return Some(Term::Int(i));
        }
    }
    BigInt::from_str_radix(s, base).ok().map(Term::big)
}

fn number(src: &[char], mut i: usize) -> Res<(usize, Term)> {
    let n = src.len();
    let start = i;
    if src[i] == '0' && i + 1 < n {
        let c = src[i + 1];
        if c == '\'' {
            i += 2;
            if i >= n {
                return Err(syn_err(src, "incomplete character code", i));
            }
            if src[i] == '\\' {
                if i + 1 < n {
                    if let Some(e) = escape(src[i + 1]) {
                        return Ok((i + 2, Term::Int(e as i64)));
                    }
                }
                return Err(syn_err(src, "unknown escape in character code", i));
            }
            if src[i] == '\'' && starts_with(src, i, "''") {
                return Ok((i + 2, Term::Int(39)));
            }
            return Ok((i + 1, Term::Int(src[i] as i64)));
        }
        let base = match c {
            'x' => 16,
            'o' => 8,
            'b' => 2,
            _ => 0,
        };
        if base != 0 {
            let mut j = i + 2;
            while j < n && (src[j].is_alphanumeric() || src[j] == '_') {
                j += 1;
            }
            let digits: String = src[i + 2..j].iter().filter(|&&c| c != '_').collect();
            return match parse_int(&digits, base) {
                Some(v) => Ok((j, v)),
                None => Err(syn_err(src, format!("bad number '{}'", src[i..j].iter().collect::<String>()), i)),
            };
        }
    }
    let digits = |mut j: usize| {
        while j < n && (src[j].is_ascii_digit() || (src[j] == '_' && j + 1 < n && src[j + 1].is_ascii_digit())) {
            j += 1;
        }
        j
    };
    i = digits(i);
    let mut is_float = false;
    if i + 1 < n && src[i] == '.' && src[i + 1].is_ascii_digit() {
        i = digits(i + 1);
        is_float = true;
    }
    if i < n && (src[i] == 'e' || src[i] == 'E') {
        let mut j = i + 1;
        if j < n && (src[j] == '+' || src[j] == '-') {
            j += 1;
        }
        if j < n && src[j].is_ascii_digit() {
            i = digits(j);
            is_float = true;
        }
    }
    let text: String = src[start..i].iter().filter(|&&c| c != '_').collect();
    if is_float && starts_with(src, i, "Inf") {
        return Ok((i + 3, Term::Float(f64::INFINITY)));
    }
    if is_float && starts_with(src, i, "NaN") {
        return Ok((i + 3, Term::Float(f64::NAN)));
    }
    if is_float {
        return Ok((i, Term::Float(text.parse::<f64>().unwrap_or(f64::INFINITY))));
    }
    Ok((i, parse_int(&text, 10).unwrap()))
}

fn quoted(src: &[char], mut i: usize) -> Res<(usize, String)> {
    let q = src[i];
    let n = src.len();
    let start = i;
    i += 1;
    let mut out = String::new();
    loop {
        if i >= n {
            return Err(syn_err(src, "unterminated quoted text", start));
        }
        let c = src[i];
        if c == q {
            if i + 1 < n && src[i + 1] == q {
                out.push(q);
                i += 2;
                continue;
            }
            return Ok((i + 1, out));
        }
        if c == '\\' {
            if i + 1 >= n {
                return Err(syn_err(src, "unterminated quoted text", start));
            }
            let e = src[i + 1];
            if e == '\n' {
                i += 2;
                continue;
            }
            if e == 'x' || ('0'..='7').contains(&e) {
                let (from, base, what) = if e == 'x' { (i + 2, 16, "bad \\x escape") } else { (i + 1, 8, "bad octal escape") };
                let j = find(src, from, "\\");
                let ch = j.and_then(|j| {
                    let s: String = src[from..j].iter().collect();
                    u32::from_str_radix(&s, base).ok().and_then(char::from_u32).map(|c| (j, c))
                });
                match ch {
                    Some((j, c)) => {
                        out.push(c);
                        i = j + 1;
                        continue;
                    }
                    None => return Err(syn_err(src, what, i)),
                }
            }
            match escape(e) {
                None => return Err(syn_err(src, format!("unknown escape \\{}", e), i)),
                Some(x) => {
                    out.push(x);
                    i += 2;
                    continue;
                }
            }
        }
        if c == '\n' && q == '\'' {
            return Err(syn_err(src, "quoted atom is not closed on this line (close it with `'`, or write `\\n` for a newline)", start));
        }
        out.push(c);
        i += 1;
    }
}

/// A clause as read: the term (a template), its variable names (index, name), line and source text.
pub struct Clause {
    pub term: Term,
    pub nvars: usize,
    pub varnames: Vec<(String, u32)>,
    pub line: usize,
    pub text: String,
}

/// What `"abc"` reads as: a string (SWI-Prolog 7's default), codes, chars or an atom.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DoubleQuotes {
    String,
    Codes,
    Chars,
    Atom,
}

impl DoubleQuotes {
    pub fn from_name(s: &str) -> Option<DoubleQuotes> {
        Some(match s {
            "string" => DoubleQuotes::String,
            "codes" => DoubleQuotes::Codes,
            "chars" => DoubleQuotes::Chars,
            "atom" => DoubleQuotes::Atom,
            _ => return None,
        })
    }
}

struct Parser<'a> {
    src: &'a [char],
    toks: Vec<Token>,
    i: usize,
    varmap: Vec<(String, u32)>,
    nvars: u32,
    depth: usize,
    double_quotes: DoubleQuotes,
}

/// The value `t` sets if it is `:- set_prolog_flag(double_quotes, V)` with a valid `V`.
fn double_quotes_directive(t: &Term) -> Option<DoubleQuotes> {
    let d = t.as_cmp(atoms::NECK, 1)?;
    let f = d.args[0].as_cmp(atoms::atom("set_prolog_flag"), 2)?;
    match (&f.args[0], &f.args[1]) {
        (Term::Atom(k), Term::Atom(v)) if &*atoms::name(*k) == "double_quotes" => DoubleQuotes::from_name(&atoms::name(*v)),
        _ => None,
    }
}

const MAX_DEPTH: usize = 20_000;

impl<'a> Parser<'a> {
    fn peek(&self) -> &Token {
        &self.toks[self.i]
    }
    fn next(&mut self) -> Token {
        self.i += 1;
        self.toks[self.i - 1].clone()
    }
    fn err_at(&self, msg: impl Into<String>, t: &Token) -> PlError {
        let near = match t.kind {
            Kind::Eof => "the end of the input".to_string(),
            Kind::End => "the end of the clause".to_string(),
            _ => format!("`{}`", tok_text(self.src, t)),
        };
        PlError::new("syntax_error", msg)
            .with_int("line", t.line as i64)
            .with_int("col", t.col as i64)
            .with_int("pos", t.pos as i64)
            .with_str("near", near)
    }
    fn err(&self, msg: impl Into<String>) -> PlError {
        self.err_at(msg, self.peek())
    }
    fn is_punct(&self, v: &str) -> bool {
        let t = self.peek();
        t.kind == Kind::Punct && t.text == v
    }
    fn expect(&mut self, v: &str) -> Res<()> {
        if !self.is_punct(v) {
            return Err(self.err(format!("expected `{}`", v)));
        }
        self.i += 1;
        Ok(())
    }
    fn var(&mut self, name: &str) -> Term {
        if name == "_" {
            self.nvars += 1;
            return Term::Arg(self.nvars - 1);
        }
        if let Some((_, i)) = self.varmap.iter().find(|(n, _)| n == name) {
            return Term::Arg(*i);
        }
        self.varmap.push((name.to_string(), self.nvars));
        self.nvars += 1;
        Term::Arg(self.nvars - 1)
    }
    fn starts_term(&self, t: &Token) -> bool {
        match t.kind {
            Kind::End | Kind::Eof => false,
            Kind::Punct => "([{".contains(t.text.as_str()),
            Kind::Atom if infix_op(&t.text).is_some() && prefix_op(&t.text).is_none() => {
                let nt = &self.toks[self.i + 1];
                nt.kind == Kind::Punct && nt.text == "(" && !nt.layout
            }
            _ => true,
        }
    }

    fn parse(&mut self, maxp: u32, arg: bool) -> Res<(Term, u32)> {
        crate::grow(|| self.parse_level(maxp, arg))
    }

    fn parse_level(&mut self, maxp: u32, arg: bool) -> Res<(Term, u32)> {
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            return Err(PlError::new("resource_error", "term too deeply nested"));
        }
        let (mut left, mut lp) = self.primary(maxp)?;
        loop {
            let t = self.peek();
            let name = if t.kind == Kind::Atom && infix_op(&t.text).is_some() {
                t.text.clone()
            } else if t.kind == Kind::Punct && (t.text == "," || t.text == "|") && !arg {
                t.text.clone()
            } else {
                break;
            };
            let (p, typ) = infix_op(&name).unwrap();
            let lmax = if typ.as_bytes()[0] == b'x' { p - 1 } else { p };
            let rmax = if typ.as_bytes()[2] == b'x' { p - 1 } else { p };
            if p > maxp || lp > lmax {
                break;
            }
            self.i += 1;
            let (right, _) = self.parse(rmax, arg)?;
            left = Term::cmp_s(if name == "|" { ";" } else { &name }, vec![left, right]);
            lp = p;
        }
        self.depth -= 1;
        Ok((left, lp))
    }

    fn args(&mut self) -> Res<Vec<Term>> {
        let mut out = vec![self.parse(1200, true)?.0];
        while self.is_punct(",") {
            self.i += 1;
            out.push(self.parse(1200, true)?.0);
        }
        if !self.is_punct(")") {
            return Err(self.err("expected `,` or `)`"));
        }
        self.i += 1;
        Ok(out)
    }

    fn primary(&mut self, maxp: u32) -> Res<(Term, u32)> {
        let t = self.next();
        match t.kind {
            Kind::Num => Ok((t.num.clone().unwrap(), 0)),
            Kind::Var => Ok((self.var(&t.text), 0)),
            Kind::Str => Ok((
                match self.double_quotes {
                    DoubleQuotes::Codes => mklist(t.text.chars().map(|c| Term::Int(c as i64)).collect(), Term::Atom(NIL)),
                    DoubleQuotes::Chars => mklist(t.text.chars().map(|c| Term::atom(&c.to_string())).collect(), Term::Atom(NIL)),
                    DoubleQuotes::Atom => Term::atom(&t.text),
                    DoubleQuotes::String => Term::string(&t.text),
                },
                0,
            )),
            // `abc` is codes, as SWI's back_quotes=codes
            Kind::Bq => Ok((mklist(t.text.chars().map(|c| Term::Int(c as i64)).collect(), Term::Atom(NIL)), 0)),
            Kind::Punct => match t.text.as_str() {
                "(" => {
                    let x = self.parse(1200, false)?.0;
                    self.expect(")")?;
                    Ok((x, 0))
                }
                "[" => {
                    if self.is_punct("]") {
                        self.i += 1;
                        return self.after_atom("[]", maxp, false);
                    }
                    let mut items = vec![self.parse(1200, true)?.0];
                    while self.is_punct(",") {
                        self.i += 1;
                        items.push(self.parse(1200, true)?.0);
                    }
                    let mut tail = Term::Atom(NIL);
                    if self.is_punct("|") {
                        self.i += 1;
                        tail = self.parse(1200, true)?.0;
                        self.expect("]")?;
                    } else if !self.is_punct("]") {
                        return Err(self.err("expected `,`, `|` or `]`"));
                    } else {
                        self.i += 1;
                    }
                    Ok((mklist(items, tail), 0))
                }
                "{" => {
                    if self.is_punct("}") {
                        self.i += 1;
                        return self.after_atom("{}", maxp, false);
                    }
                    let x = self.parse(1200, false)?.0;
                    self.expect("}")?;
                    Ok((Term::cmp(atoms::CURLY, vec![x]), 0))
                }
                _ => Err(self.err_at(format!("unexpected `{}`", t.text), &t)),
            },
            Kind::Atom | Kind::QAtom => self.after_atom(&t.text, maxp, t.kind == Kind::Atom),
            Kind::End => Err(self.err_at("a term is missing", &t)),
            Kind::Eof => Err(self.err_at("the input ends inside a term", &t)),
        }
    }

    fn after_atom(&mut self, name: &str, maxp: u32, can_be_op: bool) -> Res<(Term, u32)> {
        let nt = self.peek().clone();
        if nt.kind == Kind::Punct && nt.text == "(" && !nt.layout {
            self.i += 1;
            let args = self.args()?;
            let name = if name == "[|]" && args.len() == 2 { "." } else { name }; // '[|]'(H, T) is a list cell, as in SWI-Prolog 7
            return Ok((Term::cmp_s(name, args), 0));
        }
        if can_be_op && name == "-" && nt.kind == Kind::Num && !nt.layout {
            self.i += 1;
            return Ok((negate(nt.num.as_ref().unwrap()), 0));
        }
        if can_be_op && prefix_op(name).is_some() && self.starts_term(&nt) {
            let (p, typ) = prefix_op(name).unwrap();
            if p > maxp {
                return Err(self.err(format!(
                    "operator priority clash: `{}` (priority {}) is an operand of an operator that allows at most {} here; add parentheses, e.g. `({} ...)`",
                    name, p, maxp, name
                )));
            }
            let (arg, _) = self.parse(if typ == "fx" { p - 1 } else { p }, false)?;
            return Ok((Term::cmp_s(name, vec![arg]), p));
        }
        let mut prec = 0;
        if can_be_op && (prefix_op(name).is_some() || infix_op(name).is_some()) {
            prec = prefix_op(name).map(|x| x.0).unwrap_or(0).max(infix_op(name).map(|x| x.0).unwrap_or(0));
            if prec > maxp {
                prec = 0;
            }
        }
        Ok((Term::atom(name), prec))
    }

    fn clause(&mut self) -> Res<Clause> {
        self.varmap.clear();
        self.nvars = 0;
        self.depth = 0;
        let start = self.peek().clone();
        let term = self.parse(1200, false)?.0;
        let t = self.peek().clone();
        if t.kind != Kind::End {
            return Err(self.err(if t.kind != Kind::Eof { "operator expected" } else { "missing `.` at the end of the clause" }));
        }
        self.i += 1;
        Ok(Clause {
            term,
            nvars: self.nvars as usize,
            varnames: self.varmap.clone(),
            line: start.line,
            text: self.src[start.pos..t.pos + 1].iter().collect(),
        })
    }
}

pub fn negate(t: &Term) -> Term {
    match t {
        Term::Int(i) => match i.checked_neg() {
            Some(x) => Term::Int(x),
            None => Term::big(-BigInt::from(*i)),
        },
        Term::Big(b) => Term::big(-(**b).clone()),
        Term::Float(f) => Term::Float(-f),
        _ => t.clone(),
    }
}

/// Source text of token `t`, as written (quoted text keeps its quotes).
fn tok_text(src: &[char], t: &Token) -> String {
    let end = match t.kind {
        Kind::QAtom | Kind::Str | Kind::Bq => quoted(src, t.pos).ok().map(|x| x.0),
        Kind::Num => number(src, t.pos).ok().map(|x| x.0),
        _ => return t.text.clone(),
    };
    let end = end.unwrap_or((t.pos + 20).min(src.len()));
    src[t.pos..end.min(src.len())].iter().collect()
}

/// Offsets just after each clause-ending `.` (a `.` followed by layout, `%` or the end).
fn is_end_dot(src: &[char], j: usize) -> bool {
    src[j] == '.' && (j + 1 >= src.len() || src[j + 1].is_whitespace() || src[j + 1] == '%')
}

/// The clause around offset `pos`, from `start` (or the previous clause end) to the next end `.`.
fn clause_text(src: &[char], start: Option<usize>, pos: usize) -> String {
    let start = match start {
        Some(s) => s,
        None => {
            let mut st = 0;
            for j in 0..pos.min(src.len()) {
                // as reader.py's `finditer(src, 0, pos)`: a `.` just before `pos` ends a clause too
                if is_end_dot(src, j) || (src[j] == '.' && j + 1 == pos) {
                    st = j + 1;
                }
            }
            let seg: String = src[st..pos.min(src.len())].iter().collect();
            let mut lines: Vec<&str> = seg.split('\n').collect();
            while lines.len() > 1 && (lines[0].trim().is_empty() || lines[0].trim_start().starts_with('%')) {
                lines.remove(0);
            }
            pos - lines.join("\n").chars().count()
        }
    };
    let from = pos.max(start);
    let end = (from..src.len()).find(|&j| is_end_dot(src, j)).map(|j| j + 1).unwrap_or(src.len());
    let raw: String = src[start..end].iter().collect();
    let text = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    if text.chars().count() <= 160 { text } else { format!("{}...", text.chars().take(157).collect::<String>()) }
}

/// Rewrite a syntax error to quote the clause (or query), as reader.py's `_locate` does.
fn locate(mut e: PlError, src: &[char], start: Option<usize>, query: bool) -> PlError {
    let pos = match e.take("pos") {
        Some(Info::Int(p)) => p as usize,
        _ => return e,
    };
    let near = match e.take("near") {
        Some(Info::Str(s)) => s,
        _ => String::new(),
    };
    let at = if near.is_empty() { String::new() } else { format!(" at {}", near) };
    let col = match e.info.iter().find(|(k, _)| k == "col") {
        Some((_, Info::Int(c))) => *c,
        _ => 0,
    };
    if query {
        e.take("line");
        let q: String = src.iter().collect::<String>().split_whitespace().collect::<Vec<_>>().join(" ");
        e.message = format!("query `{}` has a syntax error{} (column {}): {}", q, at, col, e.message);
    } else {
        let clause = clause_text(src, start, pos);
        let line = match e.info.iter().find(|(k, _)| k == "line") {
            Some((_, Info::Int(l))) => *l,
            _ => 0,
        };
        e.set("clause", Info::Str(clause.clone()));
        e.message = format!("line {}: `{}` has a syntax error{} (column {}): {}", line, clause, at, col, e.message);
    }
    e
}

/// Parse program text into clauses.
pub fn read_program(text: &str) -> Res<Vec<Clause>> {
    let src: Vec<char> = text.chars().collect();
    let toks = tokenize(&src).map_err(|e| locate(e, &src, None, false))?;
    let mut p = Parser { src: &src, toks, i: 0, varmap: Vec::new(), nvars: 0, depth: 0, double_quotes: DoubleQuotes::String };
    let mut out = Vec::new();
    while p.peek().kind != Kind::Eof {
        let start = p.peek().pos;
        match p.clause() {
            Ok(c) => {
                if let Some(dq) = double_quotes_directive(&c.term) {
                    p.double_quotes = dq; // for the rest of this text, as SWI scopes the flag to the file
                }
                out.push(c)
            }
            Err(e) => return Err(locate(e, &src, Some(start), false)),
        }
    }
    Ok(out)
}

/// Parse one term (a query; the final `.` is optional). Returns the template, its variable count
/// and its named variables.
pub fn read_term(text: &str) -> Res<(Term, usize, Vec<(String, u32)>)> {
    let src: Vec<char> = text.chars().collect();
    let r = (|| {
        let mut toks = tokenize(&src)?;
        if toks.len() >= 2 && toks[toks.len() - 2].kind == Kind::End {
            let k = toks.len() - 2;
            toks.remove(k);
        }
        let mut p = Parser { src: &src, toks, i: 0, varmap: Vec::new(), nvars: 0, depth: 0, double_quotes: DoubleQuotes::String };
        if p.peek().kind == Kind::Eof {
            return Err(p.err("empty term"));
        }
        let term = p.parse(1200, false)?.0;
        if p.peek().kind != Kind::Eof {
            return Err(p.err("operator expected"));
        }
        Ok((term, p.nvars as usize, p.varmap))
    })();
    r.map_err(|e| locate(e, &src, None, true))
}
