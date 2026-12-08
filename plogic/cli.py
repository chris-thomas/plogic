"""Command line: `plogic check prog.pl "query"` prints the `Result` as JSON.

The exit code is 0 for `ok`, 1 for `error` and 2 for `limit`. Use `-` as the
program path to read the program from stdin. Programs and the JSON output are
UTF-8 on every platform, whatever the console's encoding (cp1252 on Windows).
"""
import argparse, sys
from .engine import check

__all__ = ['main']


def main(argv=None):
    p = argparse.ArgumentParser(prog='plogic', description='Prolog and Datalog checker with JSON output.')
    sub = p.add_subparsers(dest='cmd', required=True)
    c = sub.add_parser('check', help='consult a program and check one query')
    c.add_argument('program', help='program file, or - for stdin')
    c.add_argument('query', help='goal text, without the final `.`')
    c.add_argument('-m', '--mode', choices=['prolog', 'datalog'], default='prolog')
    c.add_argument('--max-steps', type=int, default=1_000_000)
    c.add_argument('--max-depth', type=int, default=100_000)
    c.add_argument('--max-solutions', type=int, default=None)
    c.add_argument('--trace', action='store_true', help='include trace events (Prolog) or derivations (Datalog)')
    c.add_argument('--indent', type=int, default=None, help='pretty-print the JSON')
    a = p.parse_args(argv)
    if a.program != '-': text = open(a.program, encoding='utf-8').read()
    elif hasattr(sys.stdin, 'buffer'): text = sys.stdin.buffer.read().decode('utf-8')
    else: text = sys.stdin.read()  # a replaced stdin (a notebook, a test) is already text
    r = check(text, a.query, mode=a.mode, max_steps=a.max_steps, max_depth=a.max_depth,
              max_solutions=a.max_solutions, trace=a.trace)
    if hasattr(sys.stdout, 'reconfigure'): sys.stdout.reconfigure(encoding='utf-8')
    print(r.to_json(indent=a.indent))
    return {'ok': 0, 'error': 1, 'limit': 2}[r.status]


if __name__ == '__main__': sys.exit(main())
