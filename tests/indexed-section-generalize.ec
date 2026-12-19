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

(* -------------------------------------------------------------------- *)
(* An abstract operator or predicate whose type depends on a declared
   index is generalized over it. *)
section.
declare index {n}.

op e : int array<:n>.
pred p : int array<:n>.
op e2 {k} : int array<:n + k>.

lemma eL : size (ofarr e) = n by apply size_ofarr.
lemma pL : p e => p e by done.
end section.

expect "* In [operators, predicates or exceptions]:

op e {n} : int array<:n>." by print e.

expect "* In [operators, predicates or exceptions]:

op p {n} : int array<:n> -> bool." by print p.

expect "* In [operators, predicates or exceptions]:

op e2 {n k} : int array<:n + k>." by print e2.

expect "* In [lemmas or axioms]:

lemma eL {n}: size (ofarr e[:n]) = n." by print eL.

expect "* In [lemmas or axioms]:

lemma pL {n}: p e[:n] => p e[:n]." by print pL.

lemma eL_0_1 : size (ofarr e[:0]) = 0 /\ size (ofarr e[:1]) = 1.
proof. by rewrite (eL[:0]) (eL[:1]). qed.

(* -------------------------------------------------------------------- *)
(* A predicate without index parameters that depends on a declared
   index through its body. *)
section.
declare index {n}.

pred p3 = n = 3.

lemma p3L : p3 => n = 3 by done.
end section.

expect "* In [operators, predicates or exceptions]:

pred p3 {n}  = n = 3." by print p3.

expect "* In [lemmas or axioms]:

lemma p3L {n}: p3[:n] => n = 3." by print p3L.

lemma p3_3 : p3[:3] by done.

(* -------------------------------------------------------------------- *)
(* Own index parameters named as a declared index are renamed. *)
section.
declare index {n}.

op c = n.
op h {n} = n + c.
type w = int array<:n>.
type {n} t = w * int array<:n>.
lemma hL {n} : h[:n] = n + c by rewrite /h.
end section.

expect "* In [operators, predicates or exceptions]:

op h {n n0} : int = n0 + c[:n]." by print h.

expect "* In [lemmas or axioms]:

lemma hL {n n0}: h[:n, n0] = n0 + c[:n]." by print hL.

expect "* In [type declarations]:

type {n n0} t = w<:n> * int array<:n0>." by print t.

lemma h_1_2 : h[:1, 2] = 3 by rewrite (hL[:1, 2]) /c.

(* -------------------------------------------------------------------- *)
(* Abbreviations are generalized over the declared indices of their types
   and indices; a local one may also use a declared index as an integer
   (a non-local one may not, see indexed-section-abbrev.ec). *)
section.
declare index {n}.

op z : int array<:n>.
op c' = n.

abbrev zz = z.
abbrev sz (a : int array<:n>) = size (ofarr a).
abbrev cc = c'.
local abbrev b = n + 2.

lemma zL : sz zz = n by apply size_ofarr.
lemma bL : b = n + 2 by done.
end section.

expect "* In [operators, predicates or exceptions]:

abbrev zz {n}  : int array<:n> = z[:n]." by print zz.

expect "* In [operators, predicates or exceptions]:

abbrev sz {n} (a : int array<:n>) : int = size (ofarr a)." by print sz.

expect "* In [operators, predicates or exceptions]:

abbrev cc {n}  : int = c'[:n]." by print cc.

expect "* In [lemmas or axioms]:

lemma zL {n}: sz zz = n." by print zL.

expect "* In [lemmas or axioms]:

lemma bL {n}: n + 2 = n + 2." by print bL.

lemma zL3 : sz zz[:3] = 3 by apply (zL[:3]).
lemma sz4 (a : int array<:4>) : sz a = 4 by apply size_ofarr.
lemma cc5 : cc[:5] = 5 by rewrite /c'.
