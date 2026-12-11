(* pHL `rnd` with `=`, when the post-condition does not mention the
   sampled variable (#1128). *)
require import AllCore Distr DBool.

op dhalf : unit distr = (1%r/2%r) \cdot dunit tt.

lemma dhalfE E : mu dhalf E = (1%r/2%r) * mu (dunit tt) E.
proof. rewrite /dhalf dscalarE //; first by smt(). by rewrite dunit_ll; smt(). qed.

module M = { proc f() : unit = { var u : unit; u <$ dhalf; } }.

(* The probability is 1/2. *)
lemma bad : phoare[M.f : true ==> true] = 0%r.
proof.
fail (by proc; rnd; hoare; auto; smt(dhalfE dunit_ll)).
proc; rnd.
+ by hoare; auto; smt(dhalfE dunit_ll).
(* remaining goal: hoare[ : true ==> true => mu dhalf predT = 1%r] *)
fail (by auto; smt(dhalfE dunit_ll)).
abort.

(* With a lossless distribution, the new goal is provable. *)
module N = {
  proc f() : bool = { var b : bool; var u : unit; b <$ dbool; u <$ dunit tt; return b; }
}.

lemma ok : phoare[N.f : true ==> res] = (1%r/2%r).
proof.
proc; rnd.
+ by rnd; skip; smt(dbool1E dunit_ll).
by auto; smt(dunit_ll).
qed.

(* With the bound 1, there is no new goal. *)
lemma ok1 : phoare[N.f : true ==> true] = 1%r.
proof.
proc; rnd.
by rnd; skip; smt(dbool_ll dunit_ll).
qed.
