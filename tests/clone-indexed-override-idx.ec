(* Overrides of operators, predicates and types with index parameters
   keep the indices of their use sites. *)
require import AllCore IArray.

(* Inline override. *)
theory T.
op sz {n} : int.
lemma L : sz[:3] = sz[:3] by done.
end T.

clone T as T1 with op sz {n} <- n + 1.

expect "* In [lemmas or axioms]:

(* T1.L *)
lemma L: 3 + 1 = 3 + 1." by print T1.L.

(* Override by path (theory override). *)
theory T'.
theory S.
type {n} t.
op sz {n} : int.
pred p {n} : int.
end S.
lemma L : S.sz[:3] = S.sz[:3] by done.
lemma Lp : S.p[:3] 0 => S.p[:3] 0 by done.
op x : S.t<:3>.
end T'.

theory U.
type {n} t = int array<:n>.
op sz {n} : int = n + 1.
pred p {n} (x : int) = x = n.
end U.

clone T' as T7 with theory S <- U.

expect "* In [lemmas or axioms]:

(* T7.L *)
lemma L: U.sz[:3] = U.sz[:3]." by print T7.L.

expect "* In [lemmas or axioms]:

(* T7.Lp *)
lemma Lp: U.p[:3] 0 => U.p[:3] 0." by print T7.Lp.

expect "* In [operators, predicates or exceptions]:

(* T7.x *)
op x : U.t<:3>." by print T7.x.
