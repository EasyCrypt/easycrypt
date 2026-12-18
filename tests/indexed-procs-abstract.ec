(* Abstract procedures and oracles with index parameters.

   An abstract procedure may call its oracles at any index: the
   judgment on an oracle is stated for fresh index variables, added to
   the index variables of the subgoal (they are named after the index
   parameters of the oracle).  The judgment on the abstract procedure
   is about one instance, named with its indices. *)

require import AllCore IArray Distr DBool Xreal FelTactic.

(* -------------------------------------------------------------------- *)
module type OT = {
  proc o {n} (t : int array<:n>) : int array<:n>
  proc p () : unit
}.

module type AT (O : OT) = {
  proc a {n} (t : int array<:n>) : int array<:n>
  proc b () : unit
}.

module O : OT = {
  var c : int

  proc o {n} (t : int array<:n>) : int array<:n> = {
    c <- c + 1;
    return t;
  }

  proc p () = { c <- c + 2; }
}.

module O' : OT = {
  var c : int

  proc o {n} (t : int array<:n>) : int array<:n> = {
    c <- c + 1;
    return t;
  }

  proc p () = { c <- c + 2; }
}.

module G (A : AT) = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    var r;

    O.c <- 0;
    r <@ A(O).a(t);
    r <@ A(O).a[:n](r);
    return r;
  }
}.

lemma o_inv {k} : hoare [O.o[:k] : 0 <= O.c ==> 0 <= O.c].
proof. by proc; auto => /#. qed.

(* -------------------------------------------------------------------- *)
(* Hoare logic: the subgoal on [O.o] is stated for a fresh index
   variable [n0], which can be referred to by name. *)
lemma A_inv {n} (A <: AT {-O}) : hoare [A(O).a[:n] : 0 <= O.c ==> 0 <= O.c].
proof.
proc (0 <= O.c) => //.
+ by conseq (o_inv[:n0]).
by proc; auto => /#.
qed.

(* the fresh name clashes neither with an index variable nor with a
   local of the goal *)
lemma A_inv' {n0 n} (A <: AT {-O}) (n1 : int) :
  hoare [A(O).a[:n] : 0 <= O.c ==> 0 <= O.c].
proof.
proc (0 <= O.c) => //.
+ by conseq (o_inv[:n2]).
by proc; auto => /#.
qed.

(* [call] with an invariant *)
lemma G_inv {n} (A <: AT {-O}) : hoare [G(A).main[:n] : true ==> 0 <= O.c].
proof.
proc.
call (_ : 0 <= O.c); first 2 by proc; auto => /#.
call (_ : 0 <= O.c); first 2 by proc; auto => /#.
by auto.
qed.

(* [call] with a lemma on the abstract procedure *)
lemma G_inv' {n} (A <: AT {-O}) : hoare [G(A).main[:n] : true ==> 0 <= O.c].
proof. by proc; call (A_inv A); call (A_inv[:n] A); auto. qed.

(* an abstract oracle *)
lemma A_abs {n} (O <: OT) (A <: AT {-O}) :
  hoare [A(O).a[:n] : true ==> true].
proof. by proc true. qed.

(* -------------------------------------------------------------------- *)
(* Expectation Hoare logic *)
lemma A_einv {n} (A <: AT {-O}) :
  ehoare [A(O).a[:n] : (O.c <= 0)%xr ==> (O.c <= 0)%xr].
proof.
proc (O.c <= 0)%xr => //.
+ by proc; auto => &hr; smt().
by proc; auto => &hr; smt().
qed.

(* -------------------------------------------------------------------- *)
(* Relational logic: both sides are the same abstract procedure at the
   same indices; the two oracles are called at the same indices. *)
lemma A_eq {n} (A <: AT {-O, -O'}) :
  equiv [A(O).a[:n] ~ A(O').a[:n] :
    ={t, glob A} /\ O.c{1} = O'.c{2} ==> ={res} /\ O.c{1} = O'.c{2}].
proof.
proc (O.c{1} = O'.c{2}) => //.
+ by proc; auto.
by proc; auto.
qed.

lemma G_eq {n} (A <: AT {-O}) :
  equiv [G(A).main[:n] ~ G(A).main[:n] : ={t, glob A} ==> ={res, O.c}].
proof.
proc.
call (_ : ={O.c}); first 2 by proc; auto.
call (_ : ={O.c}); first 2 by proc; auto.
by auto.
qed.

(* [call] with a lemma on the abstract procedure *)
lemma A_eqO {n} (A <: AT {-O}) :
  equiv [A(O).a[:n] ~ A(O).a[:n] : ={t, glob A, O.c} ==> ={res, glob A, O.c}].
proof. by proc (={O.c}) => //; proc; auto. qed.

lemma G_eq' {n} (A <: AT {-O}) :
  equiv [G(A).main[:n] ~ G(A).main[:n] : ={t, glob A} ==> ={res, O.c}].
proof. by proc; call (A_eqO A); call (A_eqO[:n] A); auto. qed.

(* the same abstract procedure at different indices *)
lemma A_eq_idx {n} (A <: AT {-O}) :
  equiv [A(O).a[:n] ~ A(O).a[:n + 1] : ={glob A} ==> true].
proof.
expect fail "the abstract procedures A(O).a[:n] and A(O).a[:n + 1] should have the same indices"
proc true.
abort.

lemma G_eq_idx {n} (A <: AT {-O}) :
  equiv [G(A).main[:n] ~ G(A).main[:n + 1] : ={glob A} ==> ={O.c}].
proof.
proc.
expect fail "the abstract procedures A(O).a[:n] and A(O).a[:n + 1] should have the same indices"
call (_ : ={O.c}).
abort.

(* -------------------------------------------------------------------- *)
(* Up-to-bad reasoning: the variant stating the losslessness of the
   abstract procedure itself. *)
lemma A_upto {n} (A <: AT {-O, -O'}) :
     islossless A(O).a[:n]
  => islossless A(O').a[:n]
  => equiv [A(O).a[:n] ~ A(O').a[:n] :
       ={t, glob A} /\ O.c{1} = O'.c{2} ==> 0 < O'.c{2} \/ ={res}].
proof.
move=> A_ll A'_ll.
proc @[ll] (0 < O'.c) (O.c{1} = O'.c{2}) (true) => //.
+ by move=> /#.
+ by proc; auto => /> /#.
+ by move=> &1; proc; auto => /#.
+ by proc; auto => /#.
by move=> &1; proc; auto => /#.
qed.

(* [call] with up-to-bad reasoning *)
module H (A : AT) = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    O.c <- 0;
    t <@ A(O).a(t);
    return t;
  }
}.

module H' (A : AT) = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    O'.c <- 0;
    t <@ A(O').a(t);
    return t;
  }
}.

lemma H_upto {n} (A <: AT {-O, -O'}) :
     islossless A(O).a[:n]
  => islossless A(O').a[:n]
  => equiv [H(A).main[:n] ~ H'(A).main[:n] :
       ={t, glob A} ==> 0 < O'.c{2} \/ ={res}].
proof.
move=> A_ll A'_ll; proc.
call @[ll] (_ : 0 < O'.c, O.c{1} = O'.c{2}) => //.
+ by proc; auto => />.
+ by move=> &1; proc; auto => /#.
+ by proc; auto => /#.
+ by move=> &1; proc; auto => /#.
by auto => /#.
qed.

(* -------------------------------------------------------------------- *)
(* Losslessness: the hypothesis on the abstract procedure would quantify
   over the indices of its oracles under an implication. *)
module type OT2 = { proc p () : unit }.

module type AT2 (O : OT2) = {
  proc a {n} (t : int array<:n>) : int array<:n>
}.

module O2 : OT2 = { proc p () = { } }.

(* no oracle with index parameters: supported *)
lemma A2_ll {n} (A <: AT2 {-O2}) :
     (forall (O <: OT2 {-A}), islossless O.p => islossless A(O).a[:n])
  => islossless A(O2).a[:n].
proof. by move=> A_ll; proc true => //; proc. qed.

lemma A_ll {n} (A <: AT {-O}) : islossless A(O).a[:n].
proof.
expect fail "the oracle O.o has index parameters: the losslessness of an abstract procedure calling it is not supported (it would quantify over the indices of the oracle under an implication)"
proc true.
abort.

lemma A_upto' {n} (A <: AT {-O, -O'}) :
  equiv [A(O).a[:n] ~ A(O').a[:n] :
    ={t, glob A} /\ O.c{1} = O'.c{2} ==> 0 < O'.c{2} \/ ={res}].
proof.
expect fail "the oracle O.o has index parameters: the losslessness of an abstract procedure calling it is not supported (it would quantify over the indices of the oracle under an implication)"
proc (0 < O'.c) (O.c{1} = O'.c{2}) (true).
abort.

(* Losslessness through a procedure alias: the hypothesis is about the
   aliased procedure, at the indices of the alias, and only its oracles
   matter. *)
module type AT3 (O : OT) = {
  proc a {n} (t : int array<:n>) : int array<:n> {O.p}
  proc b {m} (t : int array<:m>) : int array<:m> {O.o, O.p}
}.

module NA (A : AT3) = {
  proc b = A(O).a
  proc a = A(O).b
}.

lemma NA_b_ll {k} (A <: AT3 {-O}) :
     (forall (O <: OT {-A}), islossless O.p => islossless A(O).a[:k])
  => islossless NA(A).b[:k].
proof.
move=> A_ll; proc true; 1,2: by [].
+ exact A_ll.
by proc; auto.
qed.

lemma NA_a_ll {k} (A <: AT3 {-O}) : islossless NA(A).a[:k].
proof.
expect fail "the oracle O.o has index parameters: the losslessness of an abstract procedure calling it is not supported (it would quantify over the indices of the oracle under an implication)"
proc true.
abort.

(* -------------------------------------------------------------------- *)
(* sim: the oracles are analysed at fresh indices (see
   indexed-procs-sim.ec) *)
lemma A_sim {n} (A <: AT {-O}) :
  equiv [A(O).a[:n] ~ A(O).a[:n] : ={t, glob A, O.c} ==> ={res, O.c}].
proof. sim. qed.

lemma B_sim (A <: AT {-O}) :
  equiv [A(O).b ~ A(O).b : ={glob A, O.c} ==> ={res, O.c}].
proof. sim. qed.

(* -------------------------------------------------------------------- *)
(* eager: the oracle subgoals are stated at fresh indices (see
   indexed-procs-eager.ec) *)
module V = { var d : int }.

lemma A_eager {n} (A <: AT {-O, -V}) :
  eager [V.d <- 0;, A(O).a[:n] ~ A(O).a[:n], V.d <- 0; :
    ={t, glob A, O.c, V.d} ==> ={res, O.c, V.d}].
proof.
eager proc (={O.c, V.d}) => //; try by sim.
+ by eager proc; inline *; auto.
by eager proc; inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* fel and outline do not handle procedures with index parameters. *)

(* fel *)
module Cnt : OT = {
  var c : int
  var bad : bool

  proc o {n} (t : int array<:n>) : int array<:n> = {
    var b;

    if (c < 10) {
      b <$ {0,1};
      bad <- bad \/ b;
      c <- c + 1;
    }
    return t;
  }

  proc p () = { }
}.

module GF (A : AT) = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    Cnt.c <- 0;
    Cnt.bad <- false;
    t <@ A(Cnt).a(t);
    return t;
  }
}.

lemma GF_fel {n} (A <: AT {-Cnt}) &m :
  Pr[GF(A).main[:n](witness) @ &m : Cnt.bad] <= 10%r.
proof.
expect fail "fel: does not handle procedures with index parameters"
fel 2 Cnt.c (fun _ => 1%r) 10 Cnt.bad [] (true).
abort.

lemma GF_fel' {n} (A <: AT {-Cnt}) &m :
  Pr[GF(A).main[:n](witness) @ &m : Cnt.bad] <= 10%r.
proof.
expect fail "fel: does not handle procedures with index parameters"
fel 2 Cnt.c (fun _ => 1%r) 10 Cnt.bad [Cnt.o : true] (true).
abort.

(* outline *)
module N = {
  proc f {n} (t : int array<:n>) : int array<:n> = {
    O.c <- O.c + 1;
    return t;
  }

  proc g (t : int array<:3>) : int array<:3> = {
    O.c <- O.c + 1;
    return t;
  }
}.

lemma N_outline : equiv [N.g ~ N.g : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
expect fail "outline: does not handle procedures with index parameters"
outline {1} 1 N.f.
abort.

(* -------------------------------------------------------------------- *)
(* In a section, the fresh index variables of the oracle subgoals do
   not hide the declared indices, even those the lemma does not
   mention: here the oracle is called at [n0], and [n] is the declared
   index. *)
section.
declare index {n}.

lemma A_inv_decl {k} (A <: AT {-O}) :
  hoare [A(O).a[:k] : 0 <= O.c ==> 0 <= O.c].
proof.
proc (0 <= O.c) => //; last by proc; auto => /#.
fail by conseq (o_inv[:n]).
by conseq (o_inv[:n0]).
qed.
end section.

(* -------------------------------------------------------------------- *)
(* The rejected oracle is named as in the goal ([Cnt.o]), not as the
   parameter of the module type of the adversary ([O.o]). *)
lemma A_upto_Cnt {n} (A <: AT {-O, -Cnt}) :
  equiv [A(Cnt).a[:n] ~ A(O).a[:n] :
    ={t, glob A} /\ Cnt.c{1} = O.c{2} ==> 0 < O.c{2} \/ ={res}].
proof.
expect fail "the oracle Cnt.o has index parameters: the losslessness of an abstract procedure calling it is not supported (it would quantify over the indices of the oracle under an implication)"
proc (0 < O.c) (Cnt.c{1} = O.c{2}) (true).
abort.
