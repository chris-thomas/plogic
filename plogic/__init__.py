"A small, dependency-free Prolog and Datalog engine for Python, built as an exact verifier"
__version__ = "0.2.1"

from .terms import Atom, String, Var, Struct
from .errors import PlogicError
from .engine import Engine, Result, check, QueryError, to_term

__all__ = ['Engine', 'Result', 'check', 'QueryError', 'PlogicError', 'Atom', 'String', 'Var', 'Struct', 'to_term']


def load_ipython_extension(ip):
    from .magics import load_ipython_extension as load
    load(ip)
