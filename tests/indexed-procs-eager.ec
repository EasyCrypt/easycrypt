(* [eager] and procedures with index parameters.

   An eager judgment names its procedures with their indices.  For an
   abstract procedure, both sides are the same abstract procedure at the
   same indices, and the oracle subgoals are stated at fresh index
   variables, shared by the two sides of each subgoal and added to its
   index variables (as for [proc] on an equivalence). *)

require import AllCore IArray.

(* -------------------------------------------------------------------- *)
(* Concrete procedures *)
module S = {
  var c : int

  proc f {n} (t : int array<:n>) : int array<:n> = {
    c <- c + n;
    return t;
  }

  proc g {n} (t : int array<:n>) : int = {
    var r;

    r <@ f(t);
    return n;
  }
}.

lemma f_eager {n} :
  eager [S.c <- 0;, S.f[:n] ~ S.f[:n], S.c <- 0; : ={t} ==> ={res}].
proof. by eager proc; inline *; auto. qed.

lemma g_eager {n} :
  eager [S.c <- 0;, S.g[:n] ~ S.g[:n], S.c <- 0; : ={t} ==> ={res}].
proof. by eager proc; inline *; auto. qed.

(* two instances at different indices *)
lemma g_eager2 {n} :
  eager [S.c <- n;, S.g[:n] ~ S.g[:n + 1], S.c <- n; : true ==> res{1} + 1 = res{2}].
proof. by eager proc; inline *; auto. qed.

(* -------------------------------------------------------------------- *)
(* eager call *)
module G = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    S.c <- 0;
    t <@ S.f(t);
    return t;
  }

  proc main' {n} (t : int array<:n>) : int array<:n> = {
    t <@ S.f(t);
    S.c <- 0;
    return t;
  }
}.

(* the lemma is used at the indices of the calls *)
lemma G_eager {n} : equiv [G.main[:n] ~ G.main'[:n] : ={t} ==> ={res}].
proof. by proc; eager call f_eager; auto. qed.

lemma G_eager' {n} : equiv [G.main[:n] ~ G.main'[:n] : ={t} ==> ={res}].
proof. by proc; eager call (f_eager[:n]); auto. qed.

lemma G_eager_spec {n} : equiv [G.main[:n] ~ G.main'[:n] : ={t} ==> ={res}].
proof.
proc.
eager call (: ={t} ==> ={res}).
+ by eager proc; inline *; auto.
by auto.
qed.

lemma G_eager_bad {n} : equiv [G.main[:n] ~ G.main'[:n] : ={t} ==> ={res}].
proof.
proc.
fail eager call (f_eager[:n + 1]).
abort.

(* -------------------------------------------------------------------- *)
(* Abstract procedures *)
module type OT = {
  proc o {n} (t : int array<:n>) : int array<:n>
  proc p () : unit
}.

module type AT (O : OT) = {
  proc a {n} (t : int array<:n>) : int array<:n>
}.

module O : OT = {
  var c : int
  var d : int

  proc o {n} (t : int array<:n>) : int array<:n> = {
    c <- c + n;
    return t;
  }

  proc p () = { c <- c + 2; }
}.

lemma o_eager {k} :
  eager [O.d <- 0;, O.o[:k] ~ O.o[:k], O.d <- 0; :
    ={t, O.c, O.d} ==> ={res, O.c, O.d}].
proof. by eager proc; inline *; auto. qed.

(* The subgoals, in order: the two consequences, the swapping statement
   preserves the invariant, then, for each oracle, the eager judgment
   and two equivalences.  The subgoals on [O.o] are stated at a fresh
   index variable [n0], which only they bind. *)
lemma A_eager {n} (A <: AT {-O}) :
  eager [O.d <- 0;, A(O).a[:n] ~ A(O).a[:n], O.d <- 0; :
    ={t, glob A, O.c, O.d} ==> ={res, O.c, O.d}].
proof.
eager proc (={O.c, O.d}).
- by auto.
- by auto.
expect fail "unbound index variable: `n0'"
exact (o_eager[:n0]).
by sim.
(* [O.o], at [n0] *)
fail exact (o_eager[:n]).
fail exact (o_eager[:n0 + 1]).
exact (o_eager[:n0]).
by sim.
by sim.
(* [O.p]: no index *)
expect fail "unbound index variable: `n0'"
exact (o_eager[:n0]).
by eager proc; inline *; auto.
by sim.
by sim.
qed.

lemma A_eager' {n} (A <: AT {-O}) :
  eager [O.d <- n;, A(O).a[:n] ~ A(O).a[:n], O.d <- n; :
    ={t, glob A, O.c, O.d} ==> ={res, O.c, O.d}].
proof.
eager proc (={O.c, O.d}) => //; try by sim.
+ by eager proc; inline *; auto.
by eager proc; inline *; auto.
qed.

(* the two sides at different indices *)
lemma A_eager_idx {n} (A <: AT {-O}) :
  eager [O.d <- 0;, A(O).a[:n] ~ A(O).a[:n + 1], O.d <- 0; :
    ={glob A, O.c, O.d} ==> ={O.c, O.d}].
proof.
expect fail "the abstract procedures A(O).a[:n] and A(O).a[:n + 1] should have the same indices"
eager proc (={O.c, O.d}).
abort.

(* the side conditions of the rule are kept: [A] may write [W.g] *)
module W = { var g : int }.

lemma A_eager_glob {n} (A <: AT {-O}) :
  eager [W.g <- 0;, A(O).a[:n] ~ A(O).a[:n], W.g <- 0; :
    ={t, glob A, O.c, W.g} ==> ={res, O.c, W.g}].
proof.
expect fail "eager: swapping statement may not modify the globals of the abstract module: W.g"
eager proc (={O.c, W.g}).
abort.

lemma A_eager_inv {n} (A <: AT {-O}) :
  eager [O.d <- 0;, A(O).a[:n] ~ A(O).a[:n], O.d <- 0; :
    ={t, glob A, O.c, O.d} ==> ={res, O.c, O.d}].
proof.
expect fail "eager: the invariant must be a conjunction of same-name variable equalities"
eager proc (O.c{1} <= O.c{2}).
abort.

(* an alias of an abstract procedure *)
module NA (A : AT) = {
  proc b = A(O).a
}.

lemma NA_eager {n} (A <: AT {-O}) :
  eager [O.d <- 0;, NA(A).b[:n] ~ A(O).a[:n], O.d <- 0; :
    ={t, glob A, O.c, O.d} ==> ={res, O.c, O.d}].
proof.
eager proc (={O.c, O.d}) => //; try by sim.
+ exact (o_eager[:n0]).
by eager proc; inline *; auto.
qed.

lemma NA_eager_idx {n} (A <: AT {-O}) :
  eager [O.d <- 0;, NA(A).b[:n + 1] ~ A(O).a[:n], O.d <- 0; :
    ={glob A, O.c, O.d} ==> ={O.c, O.d}].
proof.
expect fail "the abstract procedures NA(A).b[:n + 1] and A(O).a[:n] should have the same indices"
eager proc (={O.c, O.d}).
abort.
