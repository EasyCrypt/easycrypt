(* The declared indices can be used in a proof even when the statement
   does not mention them; the lemma is not generalized over them. *)
require import AllCore.

section.
declare index {n}.

lemma triv : 0 <= 0.
proof. have h : 0 <= n by smt(ge0_index). smt(). qed.
end section.

expect "* In [lemmas or axioms]:

lemma triv: 0 <= 0." by print triv.
