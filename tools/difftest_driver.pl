% Batch driver for tools/difftest.py: reads case(Id, Program, Query, Tabled) terms on stdin, runs each in its own module,
% and prints SOL lines and an END line per case. Up to Max solutions; 20M inferences or 10 s count as a limit.
:- use_module(library(time)).
:- set_prolog_flag(double_quotes, codes).
:- dynamic load_error/1.
:- set_prolog_flag(debug_on_error, false).  % never stop in the interactive debugger
:- set_prolog_flag(on_error, print).
:- initialization(main, main).

user:message_hook(Term, Kind, _) :-
    nb_current(dt_loading, true), !,
    ( Kind == error, \+ load_error(_) -> assertz(load_error(Term)) ; true ).

main :- repeat, read_term(user_input, T, [double_quotes(string)]),
    ( T == end_of_file -> ! ; catch(run_case(T), E, (format("END error driver ~q~nENDCASE~n", [E]), flush_output)), fail ).

run_case(case(Id, Prog, QText, Tabled, Max)) :-
    format("CASE ~w~n", [Id]),
    atom_concat(m_, Id, M),
    retractall(load_error(_)),
    nb_setval(dt_loading, true),
    catch(( forall(member(P, Tabled), M:table(P)),
            string_concat(':- set_prolog_flag(double_quotes, codes).\n', Prog, Prog1), open_string(Prog1, S), load_files(M:M, [stream(S), silent(true)]), close(S) ), E0, assertz(load_error(E0))),
    nb_setval(dt_loading, false),
    (   load_error(E) -> report_error(E)
    ;   catch(run_query(M, QText, Max), E2, report_error(E2)) ),
    format("ENDCASE~n"), flush_output.

report_error(E) :- ( E = error(F, _), callable(F) -> functor(F, C, _) ; C = uncaught_exception ),
    format("END error ~w~n", [C]).

run_query(M, QText, Max) :-
    term_string(Q, QText, [variable_names(Vs0), module(M), double_quotes(codes), back_quotes(codes)]),
    exclude([N=_]>>sub_atom(N, 0, 1, _, '_'), Vs0, Vs),
    catch(call_with_time_limit(10, call_with_inference_limit(sols(M, Q, Vs, Max), 20000000, R)), time_limit_exceeded, R = time),
    ( memberchk(R, [inference_limit_exceeded, time]) -> format("END limit~n") ; format("END ok~n") ).

sols(M, Q, Vs, Max) :- nb_setval(dt_n, 0),
    ( M:Q, print_sol(Vs), nb_getval(dt_n, N0), N is N0 + 1, nb_setval(dt_n, N), N >= Max -> true ; true ).

print_sol(Vs) :- format("SOL"),
    forall(( member(N=V, Vs), nonvar(V) ),
           ( copy_term(V, V2), term_variables(V2, TVs), maplist(=('$VAR'('_')), TVs),
             with_output_to(string(S), write_term(V2, [quoted(true), numbervars(true), spacing(standard)])),
             format("\t~w=~w", [N, S]) )),
    nl.
