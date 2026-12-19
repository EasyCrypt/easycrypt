(* Generalization of types, operators, predicates and lemmas over the
   indices declared in a section, as seen from outside the section. *)

require import AllCore List IArray.

(* -------------------------------------------------------------------- *)
(* A recursive operator that depends on a declared index is generalized
   over it, recursive calls included. *)
section.
declare index {n}.

op f (l : int list) : int = with l = [] => n with l = _ :: xs => f xs.

op g {k} (l : int list) : int =
  with l = [] => n + k
  with l = _ :: xs => g xs.

lemma fL : f [] = n by done.
lemma fL1 x : f [x] = n by done.
lemma gL : g[:2] [] = n + 2 by done.
end section.

expect "* In [lemmas or axioms]:

lemma fL {n}: f[:n] [] = n." by print fL.

expect "* In [lemmas or axioms]:

lemma fL1 {n}: forall (x : int), f[:n] [x] = n." by print fL1.

expect "* In [lemmas or axioms]:

lemma gL {n}: g[:n, 2] [] = n + 2." by print gL.

lemma f3 : f[:3] [1; 2] = 3 by done.
lemma fL_0_1 : f[:0] [] <> f[:1] [].
proof. by rewrite (fL[:0]) (fL[:1]). qed.
lemma gL_5 : g[:5, 2] [] = 7 by apply (gL[:5]).
