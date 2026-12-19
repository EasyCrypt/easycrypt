(* -------------------------------------------------------------------- *)
(* A memory of type [mt] can be passed to a lemma that expects a memory *)
(* of type [emt] only if every local variable of [emt] is a local       *)
(* variable of [mt], of the same type. A memory without locals only     *)
(* speaks about global variables: it can be replaced by any memory.     *)
(* -------------------------------------------------------------------- *)
require import AllCore.

lemma L (&m : {y : int * int}) : y{m}.`1 = y{m}.`1.
proof. trivial. qed.

(* [y] has another type *)
lemma L1 (&h : {y : bool * int}) : true.
proof.
fail have H := L &h.
trivial.
qed.

lemma L1' (&h : {y : int * bool}) : y{h}.`1 = y{h}.`1.
proof.
fail apply (L _).
fail apply L.
trivial.
qed.

(* [y] does not exist *)
lemma L2 (&h : {z : bool}) : true.
proof.
fail have H := L &h.
trivial.
qed.

(* the memory has no local variables *)
lemma L3 &h : true.
proof.
fail have H := L &h.
trivial.
qed.

(* the memory declares [y] and more *)
lemma L4 (&h : {z : bool, y : int * int}) : y{h}.`1 = y{h}.`1.
proof.
have H := L &h.
apply L.
qed.

(* a lemma on a memory without local variables applies to any memory *)
module G = { var g : int }.

lemma A &m : G.g{m} = G.g{m}.
proof. trivial. qed.

lemma A1 (&h : {y : int}) : G.g{h} = G.g{h}.
proof. have H := A &h. apply A. qed.

lemma A2 &h : exists &m, G.g{m} = G.g{h}.
proof. by exists &h. qed.

lemma A3 (&h : {y : int}) : exists (&m : {y : int}), y{m} = y{h}.
proof. by exists &h. qed.

lemma A4 (&h : {z : int}) : exists (&m : {y : int}), y{m} = y{m}.
proof.
fail exists &h.
abort.

(* ---------------------------------------------------------------------- *)
(* The procedure memories                                                 *)
module M = {
  var r : int

  proc f(a : int, b : bool) : int = {
    var y : int;
    y <- a;
    r <- y;
    return y;
  }

  proc g() : unit = { var y : int; y <- 0; }
  proc h() : unit = { var y : int; y <- 1; }
}.

lemma Ly (&m : {y : int}) : y{m} = y{m}.
proof. trivial. qed.

lemma La (&m : {a : int}) : a{m} = a{m}.
proof. trivial. qed.

(* the body memory of [M.f] declares [a], [b] and [y] *)
lemma Hf : hoare[M.f : true ==> true].
proof.
proc; sp; skip => &hr _.
have H := Ly &hr.
have H' := La &hr.
trivial.
qed.

(* in the memory of the precondition, the parameters are read through [arg] *)
op P, Q : int -> bool.

lemma Hf' : hoare[M.f : P a ==> true].
proof.
conseq (: Q a ==> true).
move=> &hr _.
fail have := La &hr.
abort.

lemma Pf &m : Pr[M.f(0, true) @ &m : M.r = res] = 1%r.
proof.
byphoare (: arg = (0, true) ==> M.r = res) => //.
by proc; auto.
qed.

lemma Pf1 (&h : {y : int}) : Pr[M.f(0, true) @ &h : M.r = res] = 1%r.
proof. by rewrite (Pf &h). qed.

lemma Pf2 (&h : {y : int}) : Pr[M.f(0, true) @ &h : M.r = res] = 1%r.
proof. by rewrite Pf. qed.

lemma Ef &m : Pr[M.f(0, true) @ &m : M.r = res] = Pr[M.f(0, true) @ &m : 0 = res].
proof. by byequiv => //; proc; auto. qed.

(* ---------------------------------------------------------------------- *)
(* Without the check, a proof of [false]: [U] is proved in memories where *)
(* [y] is of type [unit], and used in memories where [y] is an [int].     *)
lemma U (&m1 : {y : unit}) (&m2 : {y : unit}) : y{m1} = y{m2}.
proof. by case: (y{m1}); case: (y{m2}). qed.

lemma E : equiv[M.g ~ M.h : true ==> false].
proof.
proc; sp; skip => &1 &2 [H1 H2].
fail move: (U &1 &2); subst; rewrite /=.
abort.
