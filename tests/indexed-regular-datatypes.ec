require import AllCore List IArray.

(* Recursive occurrences must carry exactly the declared index parameters. *)
fail type {n} t = [Lf of bool array<:n> | Nd of t<:n + 1>].
fail type {n} t = [Lf | Nd of t<:0>].
fail type {n m} t = [Lf of bool array<:n> | Nd of t<:m, n>].
fail type {n} t = [Lf | Nd of t<:n + 1> list].
fail type {n} 'a t = [Lf | Nd of int -> 'a t<:2 * n>].

type {n} 'a ok = [
  | O0 of 'a & bool array<:n>
  | O1 of 'a ok<:n>
  | O2 of 'a ok<:n> list
  | O3 of int -> 'a ok<:n + 0>
].
