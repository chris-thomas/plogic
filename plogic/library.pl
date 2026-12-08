% List library, written in Prolog. Helper predicates start with '$'.

member(X, [X|_]).
member(X, [_|T]) :- member(X, T).

memberchk(X, L) :- member(X, L), !.

append([], L, L).
append([H|T], L, [H|R]) :- append(T, L, R).

reverse(L, R) :- '$reverse'(L, [], R).
'$reverse'([], A, A).
'$reverse'([H|T], A, R) :- '$reverse'(T, [H|A], R).

nth0(I, L, E) :- integer(I), !, I >= 0, '$nth'(I, L, E).
nth0(I, L, E) :- var(I), '$nth_gen'(L, E, 0, I).
nth1(I, L, E) :- integer(I), !, I >= 1, I0 is I - 1, '$nth'(I0, L, E).
nth1(I, L, E) :- var(I), '$nth_gen'(L, E, 1, I).
'$nth'(0, [E|_], E) :- !.
'$nth'(I, [_|T], E) :- I1 is I - 1, '$nth'(I1, T, E).
'$nth_gen'([E|_], E, B, B).
'$nth_gen'([_|T], E, B0, B) :- B1 is B0 + 1, '$nth_gen'(T, E, B1, B).

last([X|Xs], Last) :- '$last'(Xs, X, Last).
'$last'([], Last, Last).
'$last'([X|Xs], _, Last) :- '$last'(Xs, X, Last).

sum_list(Xs, Sum) :- '$sum_list'(Xs, 0, Sum).
'$sum_list'([], Sum, Sum).
'$sum_list'([X|Xs], Sum0, Sum) :- Sum1 is Sum0 + X, '$sum_list'(Xs, Sum1, Sum).

max_list([H|T], Max) :- '$max_list'(T, H, Max).
'$max_list'([], Max, Max).
'$max_list'([H|T], Max0, Max) :- Max1 is max(Max0, H), '$max_list'(T, Max1, Max).

min_list([H|T], Min) :- '$min_list'(T, H, Min).
'$min_list'([], Min, Min).
'$min_list'([H|T], Min0, Min) :- Min1 is min(Min0, H), '$min_list'(T, Min1, Min).

include(_, [], []).
include(P, [X|Xs], R) :- ( call(P, X) -> R = [X|R1] ; R = R1 ), include(P, Xs, R1).

exclude(_, [], []).
exclude(P, [X|Xs], R) :- ( call(P, X) -> R = R1 ; R = [X|R1] ), exclude(P, Xs, R1).

maplist(_, []).
maplist(G, [X|Xs]) :- call(G, X), maplist(G, Xs).
maplist(_, [], []).
maplist(G, [X|Xs], [Y|Ys]) :- call(G, X, Y), maplist(G, Xs, Ys).
maplist(_, [], [], []).
maplist(G, [X|Xs], [Y|Ys], [Z|Zs]) :- call(G, X, Y, Z), maplist(G, Xs, Ys, Zs).

foldl(G, Xs, V0, V) :- '$foldl'(Xs, G, V0, V).
'$foldl'([], _, V, V).
'$foldl'([X|Xs], G, V0, V) :- call(G, X, V0, V1), '$foldl'(Xs, G, V1, V).
foldl(G, Xs, Ys, V0, V) :- '$foldl'(Xs, Ys, G, V0, V).
'$foldl'([], [], _, V, V).
'$foldl'([X|Xs], [Y|Ys], G, V0, V) :- call(G, X, Y, V0, V1), '$foldl'(Xs, Ys, G, V1, V).
foldl(G, Xs, Ys, Zs, V0, V) :- '$foldl'(Xs, Ys, Zs, G, V0, V).
'$foldl'([], [], [], _, V, V).
'$foldl'([X|Xs], [Y|Ys], [Z|Zs], G, V0, V) :- call(G, X, Y, Z, V0, V1), '$foldl'(Xs, Ys, Zs, G, V1, V).

% Control.

once(G) :- call(G), !.
ignore(G) :- ( call(G) -> true ; true ).
not(G) :- \+ call(G).
forall(Cond, Action) :- \+ ( call(Cond), \+ call(Action) ).

% Errors, as library(error) raises them.

'$must_be_int'(X) :- integer(X), !.
'$must_be_int'(X) :- var(X), !, throw(error(instantiation_error, _)).
'$must_be_int'(X) :- throw(error(type_error(integer, X), _)).

'$must_be_list'(L) :- '$list_tail'(L, T), ( T == [] -> true ; var(T) -> throw(error(instantiation_error, _)) ; throw(error(type_error(list, L), _)) ).
'$list_tail'(L, T) :- ( nonvar(L), L = [_|R] -> '$list_tail'(R, T) ; T = L ).

% More lists.

sumlist(Xs, Sum) :- '$sum_list'(Xs, 0, Sum).

numlist(L, H, R) :- '$must_be_int'(L), '$must_be_int'(H), L =< H, '$numlist'(L, H, R).
'$numlist'(L, H, R) :- ( L =:= H -> R = [L] ; R = [L|T], L1 is L + 1, '$numlist'(L1, H, T) ).

select(X, [X|T], T).
select(X, [H|T], [H|R]) :- select(X, T, R).
selectchk(X, L, R) :- select(X, L, R), !.
select(X, Xs, Y, Ys) :- '$select4'(Xs, X, Y, Ys).
'$select4'([X|T], X, Y, [Y|T]).
'$select4'([H|T], X, Y, [H|T2]) :- '$select4'(T, X, Y, T2).

nextto(X, Y, [X,Y|_]).
nextto(X, Y, [_|T]) :- nextto(X, Y, T).

subtract([], _, []) :- !.
subtract([E|T], D, R) :- ( memberchk(E, D) -> R = R1 ; R = [E|R1] ), subtract(T, D, R1).
intersection([], _, []) :- !.
intersection([X|T], L, I) :- ( memberchk(X, L) -> I = [X|R] ; I = R ), intersection(T, L, R).
union([], L, L) :- !.
union([H|T], L, R) :- ( memberchk(H, L) -> R = R1 ; R = [H|R1] ), union(T, L, R1).

delete([], _, []).
delete([E|T], D, R) :- ( E \= D -> R = [E|R1] ; R = R1 ), delete(T, D, R1).

partition(P, L, I, E) :- '$partition'(L, P, I, E).
'$partition'([], _, [], []).
'$partition'([H|T], P, I, E) :- ( call(P, H) -> I = [H|I1], E = E1 ; I = I1, E = [H|E1] ), '$partition'(T, P, I1, E1).
partition(P, L, Ls, Es, Gs) :- '$partition'(L, P, Ls, Es, Gs).
'$partition'([], _, [], [], []).
'$partition'([H|T], P, L, E, G) :- call(P, H, O), '$partition'(O, H, P, T, L, E, G).
'$partition'(<, H, P, T, [H|L], E, G) :- !, '$partition'(T, P, L, E, G).
'$partition'(=, H, P, T, L, [H|E], G) :- !, '$partition'(T, P, L, E, G).
'$partition'(>, H, P, T, L, E, [H|G]) :- !, '$partition'(T, P, L, E, G).
'$partition'(O, _, _, _, _, _, _) :- throw(error(type_error(oneof([<,=,>]), O), _)).

max_member(Max, [H|T]) :- '$max_member'(T, H, Max).
'$max_member'([], M, M).
'$max_member'([H|T], M0, M) :- ( H @=< M0 -> M1 = M0 ; M1 = H ), '$max_member'(T, M1, M).
min_member(Min, [H|T]) :- '$min_member'(T, H, Min).
'$min_member'([], M, M).
'$min_member'([H|T], M0, M) :- ( H @>= M0 -> M1 = M0 ; M1 = H ), '$min_member'(T, M1, M).

% Duplicates (by ==) removed, keeping the first of each, in O(n log n).
list_to_set(L, S) :-
    '$must_be_list'(L), '$number_list'(L, 1, Numbered), sort(1, @=<, Numbered, ByElem),
    '$first_of_each'(ByElem, Firsts), sort(2, @=<, Firsts, InOrder), '$pairs_keys'(InOrder, S).
'$number_list'([], _, []).
'$number_list'([H|T], N, [H-N|R]) :- N1 is N + 1, '$number_list'(T, N1, R).
'$first_of_each'([], []).
'$first_of_each'([P|T], [P|R]) :- P = E-_, '$skip_same'(T, E, T1), '$first_of_each'(T1, R).
'$skip_same'([E1-_|T], E, R) :- E1 == E, !, '$skip_same'(T, E, R).
'$skip_same'(L, _, L).

permutation(Xs, Ys) :-
    ( is_list(Xs) -> length(Xs, N), length(Ys, N) ; is_list(Ys) -> length(Ys, N), length(Xs, N) ; true ),
    '$perm'(Xs, Ys).
'$perm'([], []).
'$perm'(L, [H|T]) :- select(H, L, R), '$perm'(R, T).

flatten(L, F) :- '$flatten'(L, [], F0), !, F = F0.
'$flatten'(V, T, [V|T]) :- var(V), !.
'$flatten'([], T, T) :- !.
'$flatten'([H|T], Tail, L) :- !, '$flatten'(H, L1, L), '$flatten'(T, Tail, L1).
'$flatten'(X, T, [X|T]).

% Sort with a comparison predicate call(P, Order, A, B); elements comparing `=` to one before them are dropped.
predsort(P, L, Sorted) :- length(L, N), '$predsort'(N, P, L, _, S), !, Sorted = S.
'$predsort'(0, _, L, L, []) :- !.
'$predsort'(1, _, [X|L], L, [X]) :- !.
'$predsort'(2, P, [X1,X2|L], L, R) :- !, call(P, O, X1, X2), '$predsort2'(O, X1, X2, R).
'$predsort'(N, P, L1, L3, R) :-
    N1 is N // 2, N2 is N - N1, '$predsort'(N1, P, L1, L2, R1), '$predsort'(N2, P, L2, L3, R2), '$predmerge'(R1, R2, P, R).
'$predsort2'(<, X1, X2, [X1,X2]).
'$predsort2'(=, X1, _, [X1]).
'$predsort2'(>, X1, X2, [X2,X1]).
'$predmerge'([], R, _, R) :- !.
'$predmerge'(R, [], _, R) :- !.
'$predmerge'([H1|T1], [H2|T2], P, R) :- call(P, O, H1, H2), !, '$predmerge'(O, H1, T1, H2, T2, P, R).
'$predmerge'(<, H1, T1, H2, T2, P, [H1|R]) :- '$predmerge'(T1, [H2|T2], P, R).
'$predmerge'(=, H1, T1, _, T2, P, [H1|R]) :- '$predmerge'(T1, T2, P, R).
'$predmerge'(>, H1, T1, H2, T2, P, [H2|R]) :- '$predmerge'([H1|T1], T2, P, R).

% Runs of equal (==) adjacent elements, as Elem-Count pairs.
clumped([], []).
clumped([H|T0], [H-C|T]) :- '$clump'(T0, H, 1, C, T1), clumped(T1, T).
'$clump'([H|T0], E, C0, C, T) :- H == E, !, C1 is C0 + 1, '$clump'(T0, E, C1, C, T).
'$clump'(L, _, C, C, L).

plus(X, Y, Z) :- integer(X), integer(Y), !, Z is X + Y.
plus(X, Y, Z) :- integer(X), integer(Z), !, Y is Z - X.
plus(X, Y, Z) :- integer(Y), integer(Z), !, X is Z - Y.
plus(_, _, _) :- throw(error(instantiation_error, _)).

% Pairs.

pairs_keys_values(Ps, Ks, Vs) :- '$pairs_keys_values'(Ps, Ks, Vs).
'$pairs_keys_values'([], [], []).
'$pairs_keys_values'([K-V|T], [K|Ks], [V|Vs]) :- '$pairs_keys_values'(T, Ks, Vs).
pairs_keys(Ps, Ks) :- '$pairs_keys'(Ps, Ks).
'$pairs_keys'([], []).
'$pairs_keys'([K-_|T], [K|Ks]) :- '$pairs_keys'(T, Ks).
pairs_values(Ps, Vs) :- '$pairs_values'(Ps, Vs).
'$pairs_values'([], []).
'$pairs_values'([_-V|T], [V|Vs]) :- '$pairs_values'(T, Vs).
transpose_pairs(Ps, Ts) :- '$flip_pairs'(Ps, Fs), keysort(Fs, Ts).
'$flip_pairs'([], []).
'$flip_pairs'([K-V|T], [V-K|R]) :- '$flip_pairs'(T, R).
map_list_to_pairs(F, L, Ps) :- '$map_pairs'(L, F, Ps).
'$map_pairs'([], _, []).
'$map_pairs'([H|T], F, [K-H|R]) :- call(F, H, K), '$map_pairs'(T, F, R).

% Ordered sets: sorted lists without duplicates.

list_to_ord_set(L, S) :- sort(L, S).
ord_memberchk(X, [H|T]) :- compare(O, X, H), ( O = (=) -> true ; O = (>), ord_memberchk(X, T) ).
ord_union(A, B, U) :- '$ord_union'(A, B, U).
'$ord_union'([], B, B) :- !.
'$ord_union'(A, [], A) :- !.
'$ord_union'([H1|T1], [H2|T2], U) :- compare(O, H1, H2), '$ord_union'(O, H1, T1, H2, T2, U).
'$ord_union'(<, H1, T1, H2, T2, [H1|U]) :- '$ord_union'(T1, [H2|T2], U).
'$ord_union'(=, H1, T1, _, T2, [H1|U]) :- '$ord_union'(T1, T2, U).
'$ord_union'(>, H1, T1, H2, T2, [H2|U]) :- '$ord_union'([H1|T1], T2, U).
ord_subtract(A, B, D) :- '$ord_subtract'(A, B, D).
'$ord_subtract'([], _, []) :- !.
'$ord_subtract'(A, [], A) :- !.
'$ord_subtract'([H1|T1], [H2|T2], D) :- compare(O, H1, H2), '$ord_subtract'(O, H1, T1, H2, T2, D).
'$ord_subtract'(<, H1, T1, H2, T2, [H1|D]) :- '$ord_subtract'(T1, [H2|T2], D).
'$ord_subtract'(=, _, T1, _, T2, D) :- '$ord_subtract'(T1, T2, D).
'$ord_subtract'(>, H1, T1, _, T2, D) :- '$ord_subtract'([H1|T1], T2, D).
ord_intersection(A, B, I) :- '$ord_intersection'(A, B, I).
'$ord_intersection'([], _, []) :- !.
'$ord_intersection'(_, [], []) :- !.
'$ord_intersection'([H1|T1], [H2|T2], I) :- compare(O, H1, H2), '$ord_intersection'(O, H1, T1, H2, T2, I).
'$ord_intersection'(<, _, T1, H2, T2, I) :- '$ord_intersection'(T1, [H2|T2], I).
'$ord_intersection'(=, H1, T1, _, T2, [H1|I]) :- '$ord_intersection'(T1, T2, I).
'$ord_intersection'(>, H1, T1, _, T2, I) :- '$ord_intersection'([H1|T1], T2, I).
ord_subset(A, B) :- '$ord_subtract'(A, B, []).
ord_add_element(S, E, S2) :- '$ord_union'(S, [E], S2).
ord_del_element(S, E, S2) :- '$ord_subtract'(S, [E], S2).

% aggregate_all/3, as library(aggregate): count, sum(E), max(E), min(E), max(E, W), min(E, W),
% bag(T), set(T), and compound templates such as r(count, sum(E)). max and min fail with no solutions.

aggregate_all(T, _, _) :- var(T), !, throw(error(instantiation_error, _)).
aggregate_all(count, G, C) :- !, findall(x, G, L), length(L, C).
aggregate_all(sum(X), G, S) :- !, findall(X, G, L), '$agg_sum'(L, 0, S).
aggregate_all(max(X), G, M) :- !, findall(X, G, L), ( L = [H|T] -> M0 is max(H, H), '$agg_max'(T, M0, M) ; nonvar(X), M = X ).
aggregate_all(min(X), G, M) :- !, findall(X, G, L), ( L = [H|T] -> M0 is min(H, H), '$agg_min'(T, M0, M) ; nonvar(X), M = X ).
% (with no solutions SWI-Prolog returns a non-variable template unevaluated, so max(X+1) gives X+1)
aggregate_all(max(X, W), G, max(M, Wit)) :- !, findall(X-W, G, [X0-W0|T]), '$agg_number'(X0), '$agg_maxw'(T, X0, W0, M, Wit).
aggregate_all(min(X, W), G, min(M, Wit)) :- !, findall(X-W, G, [X0-W0|T]), '$agg_number'(X0), '$agg_minw'(T, X0, W0, M, Wit).
aggregate_all(bag(X), G, L) :- !, findall(X, G, L).
aggregate_all(set(X), G, S) :- !, findall(X, G, L), sort(L, S).
aggregate_all(T, G, R) :-
    compound(T), !, T =.. [F|Ts], '$agg_templs'(Ts, Ps, Post, Ops), P =.. [F|Ps],
    findall(P, (call(G), call(Post)), Rows), '$agg_cols'(Ops, 1, Rows, Rs), R =.. [F|Rs].
aggregate_all(T, _, _) :- '$agg_bad'(T).

'$agg_number'(X) :- ( number(X) -> true ; throw(error(type_error(number, X), _)) ).
'$agg_sum'([], S, S).
'$agg_sum'([X|Xs], S0, S) :- S1 is S0 + X, '$agg_sum'(Xs, S1, S).
'$agg_max'([], M, M).
'$agg_max'([X|Xs], M0, M) :- M1 is max(M0, X), '$agg_max'(Xs, M1, M).
'$agg_min'([], M, M).
'$agg_min'([X|Xs], M0, M) :- M1 is min(M0, X), '$agg_min'(Xs, M1, M).
'$agg_maxw'([], M, W, M, W).
'$agg_maxw'([X-W|T], M0, W0, M, Wit) :- ( X > M0 -> '$agg_maxw'(T, X, W, M, Wit) ; '$agg_maxw'(T, M0, W0, M, Wit) ).
'$agg_minw'([], M, W, M, W).
'$agg_minw'([X-W|T], M0, W0, M, Wit) :- ( X < M0 -> '$agg_minw'(T, X, W, M, Wit) ; '$agg_minw'(T, M0, W0, M, Wit) ).
'$agg_bad'(T) :- callable(T), !, throw(error(domain_error(aggregate_template, T), _)).
'$agg_bad'(T) :- throw(error(type_error(aggregate_template, T), _)).

% One aggregate in a compound template: the value each solution contributes, a goal that computes it, and the operation.
'$agg_templ'(sum(X), X, true, sum) :- var(X), !.
'$agg_templ'(sum(X0), X, X is X0, sum) :- !.
'$agg_templ'(count, 1, true, count) :- !.
'$agg_templ'(min(X), X, true, min) :- var(X), !.
'$agg_templ'(min(X0), X, X is X0, min) :- !.
'$agg_templ'(min(X0, W), X-W, X is X0, min_witness) :- !.
'$agg_templ'(max(X0), X, X is X0, max) :- !.
'$agg_templ'(max(X0, W), X-W, X is X0, max_witness) :- !.
'$agg_templ'(set(X), X, true, set) :- !.
'$agg_templ'(bag(X), X, true, bag) :- !.
'$agg_templ'(T, _, _, _) :- '$agg_bad'(T).
'$agg_templs'([], [], true, []).
'$agg_templs'([T|Ts], [P|Ps], (G, Gs), [O|Os]) :- '$agg_templ'(T, P, G, O), '$agg_templs'(Ts, Ps, Gs, Os).
'$agg_needs_one'(Ops) :- member(O, Ops), memberchk(O, [min, max, min_witness, max_witness]), !.
'$agg_cols'(Ops, _, Rows, _) :- Rows == [], '$agg_needs_one'(Ops), !, fail.
'$agg_cols'([], _, _, []).
'$agg_cols'([O|Os], I, Rows, [R|Rs]) :- '$agg_col'(Rows, I, Col), '$agg_op'(O, Os, Col, R), I1 is I + 1, '$agg_cols'(Os, I1, Rows, Rs).
'$agg_col'([], _, []).
'$agg_col'([Row|Rows], I, [X|Xs]) :- arg(I, Row, X), '$agg_col'(Rows, I, Xs).
'$agg_op'(bag, _, L, L).
'$agg_op'(set, _, L, S) :- sort(L, S).
'$agg_op'(count, _, L, C) :- length(L, C).
'$agg_op'(sum, _, L, S) :- '$agg_sum'(L, 0, S).
'$agg_op'(max, _, [H|T], M) :- '$agg_max'(T, H, M).
'$agg_op'(min, _, [H|T], M) :- '$agg_min'(T, H, M).
'$agg_op'(max_witness, _, [X0-W0|T], max(M, W)) :- '$agg_maxw'(T, X0, W0, M, W).
'$agg_op'(min_witness, _, [X0-W0|T], min(M, W)) :- '$agg_minw'(T, X0, W0, M, W).

% yall lambdas: Params>>Body, {Free}/Params>>Body and {Free}/Goal. Each call copies the lambda, so
% variables not in Free and not yet bound are local to the call, as in SWI-Prolog.

'>>'(Ps, B) :- '$lambda'(Ps, B, [], G), call(G).
'>>'(Ps, B, A1) :- '$lambda'(Ps, B, [A1], G), call(G).
'>>'(Ps, B, A1, A2) :- '$lambda'(Ps, B, [A1,A2], G), call(G).
'>>'(Ps, B, A1, A2, A3) :- '$lambda'(Ps, B, [A1,A2,A3], G), call(G).
'>>'(Ps, B, A1, A2, A3, A4) :- '$lambda'(Ps, B, [A1,A2,A3,A4], G), call(G).
'>>'(Ps, B, A1, A2, A3, A4, A5) :- '$lambda'(Ps, B, [A1,A2,A3,A4,A5], G), call(G).
'>>'(Ps, B, A1, A2, A3, A4, A5, A6) :- '$lambda'(Ps, B, [A1,A2,A3,A4,A5,A6], G), call(G).
'>>'(Ps, B, A1, A2, A3, A4, A5, A6, A7) :- '$lambda'(Ps, B, [A1,A2,A3,A4,A5,A6,A7], G), call(G).
'$lambda'(Ps, _, _, _) :- var(Ps), !, throw(error(instantiation_error, _)).
'$lambda'(Free/Ps, B, As, G) :- !,
    '$lambda_free'(Free), '$must_be_list'(Ps), copy_term(Free/Ps>>B, Free/Ps1>>B1),
    '$lambda_bind'(Ps1, As, Extra, Free/Ps>>B), G =.. [call, B1|Extra].
'$lambda'(Ps, B, As, G) :-
    '$must_be_list'(Ps), copy_term(Ps>>B, Ps1>>B1), '$lambda_bind'(Ps1, As, Extra, Ps>>B), G =.. [call, B1|Extra].
'$lambda_bind'([], Extra, Extra, _) :- !.
'$lambda_bind'([P|Ps], [A|As], Extra, C) :- !, P = A, '$lambda_bind'(Ps, As, Extra, C).
'$lambda_bind'(_, _, _, C) :- throw(error(domain_error(lambda_parameters, C), _)).
'$lambda_free'(F) :- var(F), !, throw(error(instantiation_error, _)).
'$lambda_free'({_}) :- !.
'$lambda_free'({}) :- !.
'$lambda_free'(F) :- throw(error(type_error(lambda_free, F), _)).

'/'(F, L) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1).
'/'(F, L, A1) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1).
'/'(F, L, A1, A2) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2).
'/'(F, L, A1, A2, A3) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2, A3).
'/'(F, L, A1, A2, A3, A4) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2, A3, A4).
'/'(F, L, A1, A2, A3, A4, A5) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2, A3, A4, A5).
'/'(F, L, A1, A2, A3, A4, A5, A6) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2, A3, A4, A5, A6).
'/'(F, L, A1, A2, A3, A4, A5, A6, A7) :- '$lambda_free'(F), copy_term(F+L, F+L1), call(L1, A1, A2, A3, A4, A5, A6, A7).

% \X^Body (the older yall and Logtalk form; SWI-Prolog 9 and later dropped it): the whole lambda
% is copied, then each ^ binds one parameter.
'\\'(L) :- copy_term(L, C), call(C).
'\\'(L, A1) :- copy_term(L, C), call(C, A1).
'\\'(L, A1, A2) :- copy_term(L, C), call(C, A1, A2).
'\\'(L, A1, A2, A3) :- copy_term(L, C), call(C, A1, A2, A3).
'\\'(L, A1, A2, A3, A4) :- copy_term(L, C), call(C, A1, A2, A3, A4).
'\\'(L, A1, A2, A3, A4, A5) :- copy_term(L, C), call(C, A1, A2, A3, A4, A5).
'\\'(L, A1, A2, A3, A4, A5, A6) :- copy_term(L, C), call(C, A1, A2, A3, A4, A5, A6).
'\\'(L, A1, A2, A3, A4, A5, A6, A7) :- copy_term(L, C), call(C, A1, A2, A3, A4, A5, A6, A7).
'^'(_, G) :- call(G).
'^'(V, G, A1) :- V = A1, call(G).
'^'(V, G, A1, A2) :- V = A1, call(G, A2).
'^'(V, G, A1, A2, A3) :- V = A1, call(G, A2, A3).
'^'(V, G, A1, A2, A3, A4) :- V = A1, call(G, A2, A3, A4).
'^'(V, G, A1, A2, A3, A4, A5) :- V = A1, call(G, A2, A3, A4, A5).
'^'(V, G, A1, A2, A3, A4, A5, A6) :- V = A1, call(G, A2, A3, A4, A5, A6).
'^'(V, G, A1, A2, A3, A4, A5, A6, A7) :- V = A1, call(G, A2, A3, A4, A5, A6, A7).

% library(assoc): AVL trees with SWI-Prolog's layout. `t` is empty; t(K, V, B, L, R) has balance B:
% `-` (balanced), `<` (left deeper) or `>` (right deeper).

empty_assoc(t).
get_assoc(K, A, V) :- '$get_assoc'(A, K, V).
'$get_assoc'(t(K0,V0,_,L,R), K, V) :- compare(O, K, K0), '$get_assoc'(O, K, V0, L, R, V).
'$get_assoc'(=, _, V, _, _, V).
'$get_assoc'(<, K, _, L, _, V) :- '$get_assoc'(L, K, V).
'$get_assoc'(>, K, _, _, R, V) :- '$get_assoc'(R, K, V).
put_assoc(K, A0, V, A) :- '$put_assoc'(A0, K, V, A, _).
'$put_assoc'(t, K, V, t(K,V,-,t,t), yes).
'$put_assoc'(t(K0,V0,B,L,R), K, V, T, Grew) :- compare(O, K, K0), '$put_assoc'(O, K0, V0, B, L, R, K, V, T, Grew).
'$put_assoc'(=, K0, _, B, L, R, _, V, t(K0,V,B,L,R), no).
'$put_assoc'(<, K0, V0, B, L, R, K, V, T, Grew) :- '$put_assoc'(L, K, V, L1, G), '$avl_left_grew'(G, K0, V0, B, L1, R, T, Grew).
'$put_assoc'(>, K0, V0, B, L, R, K, V, T, Grew) :- '$put_assoc'(R, K, V, R1, G), '$avl_right_grew'(G, K0, V0, B, L, R1, T, Grew).
'$avl_left_grew'(no, K, V, B, L, R, t(K,V,B,L,R), no).
'$avl_left_grew'(yes, K, V, -, L, R, t(K,V,<,L,R), yes).
'$avl_left_grew'(yes, K, V, >, L, R, t(K,V,-,L,R), no).
'$avl_left_grew'(yes, K, V, <, L, R, T, no) :- '$avl_fix_left'(L, K, V, R, T, _).
'$avl_right_grew'(no, K, V, B, L, R, t(K,V,B,L,R), no).
'$avl_right_grew'(yes, K, V, -, L, R, t(K,V,>,L,R), yes).
'$avl_right_grew'(yes, K, V, <, L, R, t(K,V,-,L,R), no).
'$avl_right_grew'(yes, K, V, >, L, R, T, no) :- '$avl_fix_right'(L, K, V, R, T, _).
% Rotations for a left (right) subtree two deeper than the other; the flag says whether the height dropped.
'$avl_fix_left'(t(LK,LV,<,LL,LR), K, V, R, t(LK,LV,-,LL,t(K,V,-,LR,R)), yes).
'$avl_fix_left'(t(LK,LV,-,LL,LR), K, V, R, t(LK,LV,>,LL,t(K,V,<,LR,R)), no).
'$avl_fix_left'(t(LK,LV,>,LL,t(XK,XV,XB,XL,XR)), K, V, R, t(XK,XV,-,t(LK,LV,B1,LL,XL),t(K,V,B2,XR,R)), yes) :- '$avl_double'(XB, B1, B2).
'$avl_fix_right'(L, K, V, t(RK,RV,>,RL,RR), t(RK,RV,-,t(K,V,-,L,RL),RR), yes).
'$avl_fix_right'(L, K, V, t(RK,RV,-,RL,RR), t(RK,RV,<,t(K,V,>,L,RL),RR), no).
'$avl_fix_right'(L, K, V, t(RK,RV,<,t(XK,XV,XB,XL,XR),RR), t(XK,XV,-,t(K,V,B1,L,XL),t(RK,RV,B2,XR,RR)), yes) :- '$avl_double'(XB, B1, B2).
'$avl_double'(<, -, >).
'$avl_double'(>, <, -).
'$avl_double'(-, -, -).
'$avl_left_shrank'(no, K, V, B, L, R, t(K,V,B,L,R), no).
'$avl_left_shrank'(yes, K, V, <, L, R, t(K,V,-,L,R), yes).
'$avl_left_shrank'(yes, K, V, -, L, R, t(K,V,>,L,R), no).
'$avl_left_shrank'(yes, K, V, >, L, R, T, S) :- '$avl_fix_right'(L, K, V, R, T, S).
'$avl_right_shrank'(no, K, V, B, L, R, t(K,V,B,L,R), no).
'$avl_right_shrank'(yes, K, V, >, L, R, t(K,V,-,L,R), yes).
'$avl_right_shrank'(yes, K, V, -, L, R, t(K,V,<,L,R), no).
'$avl_right_shrank'(yes, K, V, <, L, R, T, S) :- '$avl_fix_left'(L, K, V, R, T, S).
del_min_assoc(A, K, V, A1) :- '$del_min_assoc'(A, K, V, A1, _).
'$del_min_assoc'(t(K,V,_,t,R), K, V, R, yes) :- !.
'$del_min_assoc'(t(K0,V0,B,L,R), K, V, T, S) :- '$del_min_assoc'(L, K, V, L1, S1), '$avl_left_shrank'(S1, K0, V0, B, L1, R, T, S).
del_max_assoc(A, K, V, A1) :- '$del_max_assoc'(A, K, V, A1, _).
'$del_max_assoc'(t(K,V,_,L,t), K, V, L, yes) :- !.
'$del_max_assoc'(t(K0,V0,B,L,R), K, V, T, S) :- '$del_max_assoc'(R, K, V, R1, S1), '$avl_right_shrank'(S1, K0, V0, B, L, R1, T, S).
del_assoc(K, A0, V, A) :- '$del_assoc'(A0, K, V, A, _).
'$del_assoc'(t(K0,V0,B,L,R), K, V, T, S) :- compare(O, K, K0), '$del_assoc'(O, K0, V0, B, L, R, K, V, T, S).
'$del_assoc'(=, _, V, _, t, R, _, V, R, yes) :- !.
'$del_assoc'(=, _, V, _, L, t, _, V, L, yes) :- !.
'$del_assoc'(=, _, V, >, L, R, _, V, T, S) :- !,  % right deeper: the successor replaces the node
    '$del_min_assoc'(R, K1, V1, R1, S1), '$avl_right_shrank'(S1, K1, V1, >, L, R1, T, S).
'$del_assoc'(=, _, V, B, L, R, _, V, T, S) :- !,  % otherwise the predecessor does
    '$del_max_assoc'(L, K1, V1, L1, S1), '$avl_left_shrank'(S1, K1, V1, B, L1, R, T, S).
'$del_assoc'(<, K0, V0, B, L, R, K, V, T, S) :- '$del_assoc'(L, K, V, L1, S1), '$avl_left_shrank'(S1, K0, V0, B, L1, R, T, S).
'$del_assoc'(>, K0, V0, B, L, R, K, V, T, S) :- '$del_assoc'(R, K, V, R1, S1), '$avl_right_shrank'(S1, K0, V0, B, L, R1, T, S).
list_to_assoc(L, A) :-
    ( L == [] -> A = t
    ; keysort(L, S), ( '$ord_pairs'(S) -> length(S, N), '$avl_build'(N, S, [], _, A) ; throw(error(domain_error(unique_key_pairs, L), _)) ) ).
ord_list_to_assoc(S, A) :-
    ( S == [] -> A = t
    ; '$ord_pairs'(S) -> length(S, N), '$avl_build'(N, S, [], _, A) ; throw(error(domain_error(key_ordered_pairs, S), _)) ).
'$ord_pairs'([K-_|T]) :- '$ord_pairs'(T, K).
'$ord_pairs'([], _).
'$ord_pairs'([K-_|T], K0) :- K0 @< K, '$ord_pairs'(T, K).
% A balanced tree of the first N pairs (left half the larger), as SWI-Prolog builds it.
'$avl_build'(1, [K-V|M], M, 1, t(K,V,-,t,t)) :- !.
'$avl_build'(2, [K1-V1,K2-V2|M], M, 2, t(K2,V2,<,t(K1,V1,-,t,t),t)) :- !.
'$avl_build'(N, L, M, D, t(K,V,B,Lt,Rt)) :-
    RN is (N - 1) // 2, LN is N - 1 - RN,
    '$avl_build'(LN, L, [K-V|U], LD, Lt), '$avl_build'(RN, U, M, RD, Rt),
    D is LD + 1, compare(O, RD, LD), '$avl_balance'(O, B).
'$avl_balance'(<, <).
'$avl_balance'(=, -).
'$avl_balance'(>, >).
assoc_to_list(A, L) :- '$assoc_to_list'(A, L, []).
'$assoc_to_list'(t, L, L).
'$assoc_to_list'(t(K,V,_,Lt,Rt), L, T) :- '$assoc_to_list'(Lt, L, [K-V|M]), '$assoc_to_list'(Rt, M, T).
assoc_to_keys(A, L) :- '$assoc_to_keys'(A, L, []).
'$assoc_to_keys'(t, L, L).
'$assoc_to_keys'(t(K,_,_,Lt,Rt), L, T) :- '$assoc_to_keys'(Lt, L, [K|M]), '$assoc_to_keys'(Rt, M, T).
assoc_to_values(A, L) :- '$assoc_to_values'(A, L, []).
'$assoc_to_values'(t, L, L).
'$assoc_to_values'(t(_,V,_,Lt,Rt), L, T) :- '$assoc_to_values'(Lt, L, [V|M]), '$assoc_to_values'(Rt, M, T).
max_assoc(t(K0,V0,_,_,R), K, V) :- '$max_assoc'(R, K0, V0, K, V).
'$max_assoc'(t, K, V, K, V).
'$max_assoc'(t(K0,V0,_,_,R), _, _, K, V) :- '$max_assoc'(R, K0, V0, K, V).
min_assoc(t(K0,V0,_,L,_), K, V) :- '$min_assoc'(L, K0, V0, K, V).
'$min_assoc'(t, K, V, K, V).
'$min_assoc'(t(K0,V0,_,L,_), _, _, K, V) :- '$min_assoc'(L, K0, V0, K, V).
map_assoc(P, A) :- '$map_assoc'(A, P).
'$map_assoc'(t, _).
'$map_assoc'(t(_,V,_,L,R), P) :- '$map_assoc'(L, P), call(P, V), '$map_assoc'(R, P).
map_assoc(P, A0, A) :- '$map_assoc'(A0, P, A).
'$map_assoc'(t, _, t).
'$map_assoc'(t(K,V,B,L0,R0), P, t(K,W,B,L1,R1)) :- '$map_assoc'(L0, P, L1), call(P, V, W), '$map_assoc'(R0, P, R1).

% Tabling (see tabling.py): `:- table p/N` makes p/N call '$tbl_call'(p(...), '$tbl p'(...)).
'$tbl_call'(G, Orig) :- '$tbl_variant'(G, Id, S), '$tbl_go'(S, Id, G, Orig).
'$tbl_go'(complete, Id, G, _) :- '$tbl_answer'(Id, G).
'$tbl_go'(active, Id, G, _) :- '$tbl_answer'(Id, G).
'$tbl_go'(eval, Id, G, Orig) :- '$tbl_push'(Id), '$tbl_fix'(Id, G, Orig), '$tbl_answer'(Id, G).
'$tbl_fix'(Id, G, Orig) :-
    '$tbl_round'(Id, N0), ( call(Orig), '$tbl_add'(Id, G), fail ; true ), '$tbl_pop'(Id, N0, Again),
    ( Again == true -> '$tbl_fix'(Id, G, Orig) ; true ).
