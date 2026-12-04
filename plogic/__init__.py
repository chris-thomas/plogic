"A small, dependency-free Prolog and Datalog engine for Python, built as an exact verifier"
__version__ = "0.1.1"

from .terms import Atom, Var, Struct
from .errors import PlogicError
from .engine import Engine, Result, check, QueryError

__all__ = ['Engine', 'Result', 'check', 'QueryError', 'PlogicError', 'Atom', 'Var', 'Struct']


def load_ipython_extension(ip):
    from .magics import load_ipython_extension as load
    load(ip)
