//! Errors raised inside the engine; the Python layer turns them into `Result.error` dicts.
use crate::term::Term;

#[derive(Clone, Debug)]
pub enum Info {
    Str(String),
    Int(i64),
}

/// An error result. `category` is a README category (`type_error`, ...). `formal` is the ISO formal
/// term that `catch/3` sees, if the raiser built one, as a template (variables are `Arg`s, numbered
/// from 0). `ball` is set for `throw/1`, also as a template.
#[derive(Clone, Debug)]
pub struct PlError {
    pub category: String,
    pub message: String,
    pub info: Vec<(String, Info)>,
    pub formal: Option<Term>,
    pub ball: Option<Term>,
    pub limit: bool,
}

impl PlError {
    pub fn new(category: &str, message: impl Into<String>) -> PlError {
        PlError { category: category.into(), message: message.into(), info: Vec::new(), formal: None, ball: None, limit: false }
    }
    pub fn formal(mut self, f: Term) -> PlError {
        self.formal = Some(f);
        self
    }
    pub fn with(mut self, k: &str, v: Info) -> PlError {
        self.set(k, v);
        self
    }
    pub fn with_str(self, k: &str, v: impl Into<String>) -> PlError {
        self.with(k, Info::Str(v.into()))
    }
    pub fn with_int(self, k: &str, v: i64) -> PlError {
        self.with(k, Info::Int(v))
    }
    /// Set `k`, replacing an earlier value.
    pub fn set(&mut self, k: &str, v: Info) {
        if let Some(e) = self.info.iter_mut().find(|(n, _)| n == k) {
            e.1 = v;
        } else {
            self.info.push((k.into(), v));
        }
    }
    /// Set `k` unless it is already set (Python's `setdefault`).
    pub fn set_default(&mut self, k: &str, v: Info) {
        if !self.has(k) {
            self.info.push((k.into(), v));
        }
    }
    pub fn has(&self, k: &str) -> bool {
        self.info.iter().any(|(n, _)| n == k)
    }
    pub fn get_str(&self, k: &str) -> Option<&str> {
        self.info.iter().find(|(n, _)| n == k).and_then(|(_, v)| if let Info::Str(s) = v { Some(s.as_str()) } else { None })
    }
    pub fn take(&mut self, k: &str) -> Option<Info> {
        let i = self.info.iter().position(|(n, _)| n == k)?;
        Some(self.info.remove(i).1)
    }
}

pub type Res<T> = Result<T, PlError>;
