"""Errors raised inside the engine. `Engine.check` turns them into `Result.error` dicts.

Inside a running query, `catch/3` sees each error as an ISO term `error(Formal, Context)`
(see `error_term`); `throw/1` raises `Thrown`, which carries the ball.
"""

__all__ = ['PlogicError', 'LimitExceeded', 'Thrown', 'error_term']


class PlogicError(Exception):
    """An error result. `category` is one of the categories in the README (e.g. `type_error`).

    `formal`, if set, is the ISO formal term (`type_error(integer, a)`) that `catch/3` sees.
    """
    def __init__(self, category, message, formal=None, **info):
        super().__init__(message)
        self.category, self.message, self.info, self.formal = category, message, info, formal

    def to_dict(self): return {'category': self.category, 'message': self.message, **self.info}


class LimitExceeded(PlogicError):
    "A step or depth budget ran out (`step_limit` or `depth_limit`). `catch/3` cannot catch it."


class Thrown(PlogicError):
    """`throw(Ball)`. Uncaught, it becomes an error result: `error(Formal, _)` balls take
    the category of `Formal` (`type_error`, ...), other balls `uncaught_exception`."""
    def __init__(self, ball):
        from .terms import Atom, Struct, deref
        from .writer import fmt
        self.ball = ball
        f = deref(ball.args[0]) if type(ball) is Struct and ball.name == 'error' and len(ball.args) == 2 else None
        if type(f) in (Atom, Struct):
            super().__init__(f.name, f'uncaught error `{fmt(f)}`', ball=fmt(ball))
        else:
            super().__init__('uncaught_exception', f'uncaught exception `{fmt(ball)}` (thrown by throw/1 and not caught)',
                             ball=fmt(ball))


def error_term(e):
    "The ISO ball `error(Formal, context(Pred, Message))` for a `PlogicError`."
    from .terms import Atom, Var, Struct, copy_term
    from .reader import read_term
    if isinstance(e, Thrown): return e.ball
    info, cat = e.info, e.category
    def culprit():
        c = info.get('culprit')
        if c is None: return Var()
        try: return read_term(c)
        except PlogicError: return Atom(c)
    def pind(p):
        name, _, n = p.rpartition('/')
        return Struct('/', (Atom(name), int(n)))
    f = e.formal
    if f is not None: f = copy_term(f)
    elif cat == 'instantiation_error': f = Atom('instantiation_error')
    elif cat == 'existence_error' and 'predicate' in info: f = Struct('existence_error', (Atom('procedure'), pind(info['predicate'])))
    elif cat == 'type_error': f = Struct('type_error', (Atom(info.get('expected', 'callable')), culprit()))
    elif cat == 'evaluation_error': f = Struct('evaluation_error', (Atom(info.get('culprit', 'undefined')),))
    else: f = Struct(cat, (Atom(e.message),))
    p = info.get('predicate')
    ctx = Struct('context', (pind(p) if p and cat != 'existence_error' else Var(), Atom(e.message)))
    return Struct('error', (f, ctx))
