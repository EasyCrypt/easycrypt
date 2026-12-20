require import AllCore List.

(* Recursive occurrences must carry exactly the declared type parameters. *)
fail type 'a t = [Lf of 'a | Nd of ('a * 'a) t].
fail type 'a dr = [D0 of 'a & 'a | D1 of bool dr].
fail type ('a, 'b) sw = [E of 'a | S of ('b, 'a) sw].
fail type ('a, 'b) sw = [E of 'a | S of ('a, 'a) sw].
fail type 'a l = [N | C of 'a & ('a * 'a) l list].
fail type 'a f = [L | F of int -> ('a * 'a) f].
fail type 'a p = [P0 | P1 of int * ('a * 'a) p].

type 'b w = 'b list.
fail type 'a z = [Z | Zc of ('a * 'a) z w].

type ('a, 'b) ok = [
  | O0 of 'a & 'b
  | O1 of ('a, 'b) ok
  | O2 of ('a, 'b) ok list
  | O3 of int -> ('a, 'b) ok
  | O4 of ('a, 'b) ok w * ('a, 'b) ok
].
