(* SMT translation of indexed types: each instance (word<:3>, word<:5>)
   has its own Why3 sort, lemmas generic in their indices are
   instantiated at the instances of the task, and goal idxvars are
   non-negative int constants.

   The two [fail smt] cases below were derivations of [false] when the
   indices were erased from the sorts. *)

require import AllCore List.
require import IArray.

(* Honest width-0 instances of the IArray axioms. *)
lemma hsz0 (c : bool array<:0>) : size (ofarr c) = 0.
proof. by rewrite size_ofarr. qed.

lemma hK0 (c : bool array<:0>) : mkarr (ofarr c) = c.
proof. by rewrite ofarrK. qed.

lemma hnil (s : bool list) : size s = 0 => s = [].
proof. by rewrite size_eq0. qed.

(* The width-0 lemmas must not constrain array<:1>. *)
lemma collapse (a b : bool array<:1>) : a = b.
proof.
fail smt(hsz0 hK0 hnil).
abort.

(* An unguarded [forall n : int] quantification of ge0_index would
   assert that every integer is non-negative. *)
lemma negboom (c : bool array<:1>) : false.
proof.
fail smt(ge0_index).
abort.

(* Width-0 lemmas still apply to width-0 goals. *)
lemma ok0 (c : bool array<:0>) : ofarr c = [].
proof. smt(hsz0 hnil). qed.

(* Symbolic-width goals: lemma instantiated at the symbolic width. *)
lemma oksym {n} (a : bool array<:n>) : 0 <= size (ofarr a).
proof. smt(size_ofarr ge0_index). qed.
