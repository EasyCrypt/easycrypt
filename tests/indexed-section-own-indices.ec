(* Types, operators and predicates generalized over a declared index
   keep their own index parameters at their use sites. *)
require import AllCore IArray.

section.
declare index {n}.

type t = int array<:n>.

type {k} u = int array<:n + k>.

op e {k} : int.

op d {k} : int = n + k.

pred q {k} = n = k.

lemma tL (x : t) (y : u<:2>) : x = x /\ y = y.
proof. by done. qed.

lemma eL : e[:3] = e[:3].
proof. by done. qed.

lemma dL : d[:3] = n + 3.
proof. by done. qed.

lemma qL : q[:4] => n = 4.
proof. by done. qed.
end section.

expect "* In [type declarations]:

type {n} t = int array<:n>." by print t.

expect "* In [lemmas or axioms]:

lemma tL {n}: forall (x : t<:n>) (y : u<:n, 2>), x = x /\\ y = y." by print tL.

expect "* In [lemmas or axioms]:

lemma eL: e[:3] = e[:3]." by print eL.

expect "* In [lemmas or axioms]:

lemma dL {n}: d[:n, 3] = n + 3." by print dL.

expect "* In [lemmas or axioms]:

lemma qL {n}: q[:n, 4] => n = 4." by print qL.

lemma dL5 : d[:5, 3] = 8.
proof. by rewrite (dL[:5]). qed.
