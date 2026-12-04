"""Errors raised inside the engine. `Engine.check` turns them into `Result.error` dicts."""

__all__ = ['PlogicError', 'LimitExceeded']


class PlogicError(Exception):
    "An error result. `category` is one of the categories in the README (e.g. `type_error`)."
    def __init__(self, category, message, **info):
        super().__init__(message)
        self.category, self.message, self.info = category, message, info

    def to_dict(self): return {'category': self.category, 'message': self.message, **self.info}


class LimitExceeded(PlogicError):
    "A step or depth budget ran out (`step_limit` or `depth_limit`)."
