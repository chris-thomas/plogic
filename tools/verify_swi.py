"""Check conformance expectations against SWI-Prolog (reference only, not part of the package)."""
import tomllib, subprocess, tempfile, sys, re, pathlib, json, os
from difftest import _strip_context

PL_DRIVER = r'''
:- initialization(main, main).
norm(T, S) :- copy_term(T, T2), term_variables(T2, Vs), maplist(=('$VAR'('_')), Vs),  % variables print as `_`, as plogic's
    with_output_to(string(S0), write_term(T2, [quoted(true), numbervars(true), ignore_ops(false), spacing(standard)])),
    S = S0.
main :- read_term(user_input, Max-Q, [variable_names(Vs0)]),  % Max: the case's max_solutions, or inf
    include([N=_]>>(\+ sub_atom(N, 0, 1, _, '_')), Vs0, Vs),
    catch(( forall(limit(Max, call(Q)), ( maplist([N=V, N-S]>>(var(V) -> S = unbound ; norm(V, S)), Vs, Ps), print_sol(Ps) )), writeln('END ok') ),
          E, ( E = error(F, _) -> functor(F, Cat, _), format("END error ~w ~q~n", [Cat, F]) ; format("END error uncaught_exception ~q~n", [E]) )).
:- set_prolog_flag(double_quotes, codes).
print_sol(Ps) :- format("SOL"), forall(member(N-S, Ps), format("\t~w=~w", [N, S])), nl.
'''

def run(case, mode):
    prog = case["program"]
    if mode == "datalog":
        heads = set(re.findall(r'^(\w+)\(([^)]*)\)\s*:-', prog, re.M))
        prog = "".join(f":- table {h}/{len(a.split(','))}.\n" for h, a in heads) + prog
    d = pathlib.Path(tempfile.mkdtemp())
    (d / "prog.pl").write_text(prog, encoding="utf-8")
    (d / "drv.pl").write_text(PL_DRIVER, encoding="utf-8")
    # plogic reads "..." as code lists (ISO double_quotes=codes); SWI's default is strings
    r = subprocess.run(["swipl", "-q", "-g", "set_prolog_flag(double_quotes, codes)", "-g", f"consult('{d}/prog.pl')", str(d / "drv.pl")],
                       input=f"{case.get('options', {}).get('max_solutions', 'inf')}-(" + case["query"] + "\n) .\n", capture_output=True, text=True, encoding="utf-8", env={**os.environ, "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}, timeout=60)
    return r.stdout, r.stderr

def parse(out, ignore, strip=False):
    sols, status, cat = [], None, None
    for line in out.splitlines():
        if line.startswith("SOL"):
            d = {}
            for kv in line.split("\t")[1:]:
                k, v = kv.split("=", 1)
                if v == "unbound" or k in ignore: continue
                d[k] = _strip_context(v) if strip else v
            sols.append(d)
        elif line.startswith("END"):
            parts = line.split()
            status = parts[1]; cat = parts[2] if len(parts) > 2 else None
    return status, cat, sols

bad = 0
for f in sys.argv[1:]:
    for case in tomllib.loads(pathlib.Path(f).read_text(encoding="utf-8"))["case"]:
        exp = case["expect"]
        if exp["status"] == "limit": continue
        for mode in case["modes"]:
            if mode == "datalog" and exp["status"] == "error" and exp["category"] != "syntax_error": continue
            out, err = run(case, mode)
            if exp.get("category") == "syntax_error" and "line" in exp:  # a syntax error in the program text
                ok = "Syntax error" in err and f":{exp['line']}:" in err
                print(("OK  " if ok else "BAD ") + case["name"], mode, "" if ok else err[:300]); bad += not ok; continue
            status, cat, sols = parse(out, set(case.get("ignore_vars", [])), case.get("strip_context", False))
            want = exp.get("solutions", [])
            same = (sols == want) if case.get("order", "exact") == "exact" else (
                sorted(map(json.dumps, sols)) == sorted(map(json.dumps, want)))
            ok = status == exp["status"] and same and (exp["status"] != "error" or cat == exp["category"])
            bad += not ok
            print(("OK  " if ok else "BAD ") + case["name"], mode, "" if ok else f"\n   got {status} {cat} {sols}\n   err {err[:300]}")
print("mismatches:", bad)
