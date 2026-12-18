(* [sim] on procedures parameterised by indices.

   A procedure specification is about a pair of instances: a call
   [f[:e1] ~ g[:e2]] is analysed on the bodies instantiated at [e1] and
   at [e2], independently on each side.  The oracles of an abstract
   procedure, which may call them at any index, are analysed at fresh
   index variables shared by the two sides: the specifications they need
   are subgoals for all indices. *)

require import AllCore IArray Distr DBool.

(* -------------------------------------------------------------------- *)
module M = {
  var g : int

  proc size {n} () : int = {
    return n;
  }

  proc copy {n} (t : int array<:n>) : int array<:n> = {
    var r : int array<:n>;
    var i : int;

    r <- offun (fun _ => 0);
    i <- 0;
    while (i < n) {
      r.[i] <- t.[i];
      i <- i + 1;
    }
    return r;
  }

  proc twice {n} (t : int array<:n>) : int array<:n> = {
    var u, v;

    u <@ copy(t);         (* inferred *)
    v <@ copy[:n](u);     (* explicit *)
    return v;
  }

  proc incr {n} () : unit = {
    g <- g + 1;
  }

  proc two {n} () : int = {
    var x, y;

    x <@ size[:n]();
    y <@ size[:n + 1]();  (* expression *)
    incr[:2 * n]();
    return x + y;
  }

  proc nest {n} () : int = {
    var r;

    r <@ two[:n + 1]();
    return r + n;
  }

  (* hides a call at the index of the wrapper *)
  proc w {n} () : int = {
    var r;

    r <@ size[:n]();
    return r;
  }

  (* the callee does not depend on the index of the wrapper *)
  proc w3 {n} () : int = {
    var r;

    r <@ size[:3]();
    return r;
  }

  proc h {n} () : int = {
    var t : int array<:n>;
    var x;

    t <- offun (fun _ => 0);
    x <- (t, 1).`2;
    return x;
  }

  proc c3 () : int = {
    var r;

    r <@ size[:3]();
    return r;
  }

  proc c5 () : int = {
    var r;

    r <@ size[:5]();
    return r;
  }
}.

(* -------------------------------------------------------------------- *)
(* Top-level judgments and calls *)
lemma size_sim {n} : equiv [M.size[:n] ~ M.size[:n] : true ==> ={res}].
proof. sim. qed.

lemma twice_sim {n} : equiv [M.twice[:n] ~ M.twice[:n] : ={t} ==> ={res}].
proof. sim. qed.

lemma twice_sim' {n} : equiv [M.twice[:n] ~ M.twice[:n] : ={t} ==> ={res}].
proof. proc; sim. qed.

lemma two_sim {n} : equiv [M.two[:n] ~ M.two[:n] : ={M.g} ==> ={res, M.g}].
proof. proc; sim. qed.

(* nested calls; the post-condition mentions the index *)
lemma nest_sim {n} : equiv [M.nest[:n] ~ M.nest[:n] : ={M.g} ==> ={res, M.g}].
proof. sim. qed.

lemma nest_sim' {n} :
  equiv [M.nest[:n] ~ M.nest[:n] : ={M.g} ==> res{1} + n = res{2} + n /\ ={M.g}].
proof. proc; sim. qed.

(* equal indices, in different forms *)
lemma size_sim' {n} : equiv [M.size[:n + 1] ~ M.size[:1 + n] : true ==> ={res}].
proof. sim. qed.

(* -------------------------------------------------------------------- *)
(* Different instances on the two sides *)

(* the body does not depend on the index *)
lemma incr_sim {n m} : equiv [M.incr[:n] ~ M.incr[:m] : ={M.g} ==> ={M.g}].
proof. sim. qed.

lemma w3_sim {n m} : equiv [M.w3[:n] ~ M.w3[:m] : true ==> ={res}].
proof. sim. qed.

(* not equivalent: [res{1} = 3] and [res{2} = 5] *)
lemma size_bad : equiv [M.size[:3] ~ M.size[:5] : true ==> ={res}].
proof.
expect fail "not able to process"
sim.
proc.
fail sim; skip.
abort.

lemma size_bad' {n m} : equiv [M.size[:n] ~ M.size[:m] : true ==> ={res}].
proof.
expect fail "not able to process"
sim.
abort.

(* the mismatch is hidden behind a wrapper *)
lemma w_bad : equiv [M.w[:3] ~ M.w[:5] : true ==> ={res}].
proof.
expect fail "not able to process"
sim.
proc.
(* [r <@ M.size[:3]()] and [r <@ M.size[:5]()] remain *)
sim.
fail skip.
abort.

(* the locals [t] have different types on the two sides: no equality
   between them is generated *)
lemma h_typ : equiv [M.h[:3] ~ M.h[:5] : true ==> ={res}].
proof.
proc.
sim.
fail skip.
by auto.
qed.

(* -------------------------------------------------------------------- *)
(* Aliases and functors *)
module N = {
  proc g = M.size
}.

module type T = {
  proc size {n} () : int
}.

module F (X : T) = {
  proc f {n} () : int = {
    var r;

    r <@ X.size[:n]();
    return r;
  }
}.

lemma alias_sim {n} : equiv [N.g[:n] ~ M.size[:n] : true ==> ={res}].
proof. sim. qed.

lemma alias_bad : equiv [N.g[:3] ~ M.size[:5] : true ==> ={res}].
proof.
expect fail "not able to process"
sim.
abort.

lemma F_sim {n} : equiv [F(M).f[:n] ~ F(M).f[:n] : true ==> ={res}].
proof. sim. qed.

lemma F_bad {n} : equiv [F(M).f[:n] ~ F(M).f[:n + 1] : true ==> ={res}].
proof.
expect fail "not able to process"
sim.
abort.

(* -------------------------------------------------------------------- *)
(* User specifications *)
module P = {
  (* [M.size] with a dead sampling: [sim] does not relate them *)
  proc size {n} () : int = {
    var b;

    b <$ {0,1};
    return n;
  }

  proc c3 () : int = {
    var r;

    r <@ size[:3]();
    return r;
  }

  proc c5 () : int = {
    var r;

    r <@ size[:5]();
    return r;
  }
}.

(* an instance: [M.size[:3] ~ P.size[:3]] *)
lemma c_spec : equiv [M.c3 ~ P.c3 : true ==> ={res}].
proof.
proc.
sim (M.size[:3] ~ P.size[:3] : true).
by proc; auto.
qed.

(* it is not used for another instance *)
lemma c_spec_bad : equiv [M.c3 ~ P.c5 : true ==> ={res}].
proof.
proc.
sim (M.size[:3] ~ P.size[:3] : true).
fail skip.
abort.

(* no index: all the instances; the subgoal is the needed instance,
   here a false one *)
lemma c_spec_all : equiv [M.c3 ~ P.c5 : true ==> ={res}].
proof.
proc.
sim (M.size ~ P.size : true).
+ (* equiv [M.size[:3] ~ P.size[:5] : true ==> ={res}] *)
  proc; auto => />.
  (* 3 = 5 *)
  fail done.
abort.

lemma spec_err {n} : equiv [M.two[:n] ~ M.two[:n] : ={M.g} ==> ={res, M.g}].
proof.
proc.
expect fail "invalid index application for `M.c3': 0 index argument(s) expected, 1 given"
sim (M.c3[:n] ~ M.c3 : true).
abort.

(* a specification relates the arguments and the results: it is not used
   for two instances with different signatures, the calls are left in
   place *)
module K = {
  proc k {n} () : int array<:n> = {
    return witness;
  }

  proc d3 () : int = {
    k[:3]();
    return 0;
  }

  proc d5 () : int = {
    k[:5]();
    return 0;
  }
}.

lemma k_spec_all : equiv [K.d3 ~ K.d5 : true ==> ={res}].
proof.
proc.
sim (K.k ~ K.k : true).
(* [K.k[:3]() ~ K.k[:5]()] remains *)
fail skip.
by inline *; auto.
qed.

lemma k_spec_idx : equiv [K.d3 ~ K.d5 : true ==> ={res}].
proof.
proc.
sim (K.k[:3] ~ K.k[:5] : true).
fail skip.
by inline *; auto.
qed.

lemma k_spec_top : equiv [K.k[:3] ~ K.k[:5] : true ==> true].
proof.
expect fail "not able to process"
sim (K.k ~ K.k : true).
abort.

(* -------------------------------------------------------------------- *)
(* The variables of the hypotheses have the same value on both sides *)
lemma local_sim {n} (k : int) :
  equiv [M.two[:n] ~ M.two[:n] : ={M.g} ==> res{1} + k = res{2} + k /\ ={M.g}].
proof. proc; sim. qed.

lemma local_sim' {n} (k : int) :
  equiv [M.two[:n] ~ M.two[:n] : ={M.g} ==> res{1} + k = res{2} + k /\ ={M.g}].
proof. sim. qed.

(* -------------------------------------------------------------------- *)
(* Abstract procedures *)
module type OT = {
  proc o {n} (t : int array<:n>) : int array<:n>
  proc q {n} () : int
}.

module type AT (O : OT) = {
  proc a {n} (t : int array<:n>) : int array<:n>
  proc b () : unit
}.

module O : OT = {
  var c : int

  proc o {n} (t : int array<:n>) : int array<:n> = {
    c <- c + n;
    return t;
  }

  proc q {n} () : int = {
    return n;
  }
}.

module O' : OT = {
  var c : int

  proc o {n} (t : int array<:n>) : int array<:n> = {
    var b;

    b <$ {0,1};
    c <- c + n;
    return t;
  }

  proc q {n} () : int = {
    var b;

    b <$ {0,1};
    return n;
  }
}.

(* the oracles are analysed at a fresh index *)
lemma A_sim {n} (A <: AT {-O}) :
  equiv [A(O).a[:n] ~ A(O).a[:n] : ={t, glob A, O.c} ==> ={res, O.c}].
proof. sim. qed.

(* a procedure without index parameter, with oracles with index
   parameters *)
lemma B_sim (A <: AT {-O}) :
  equiv [A(O).b ~ A(O).b : ={glob A, O.c} ==> ={O.c}].
proof. sim. qed.

module G (A : AT) = {
  proc main {n} (t : int array<:n>) : int array<:n> = {
    var r, r';

    O.c <- 0;
    r  <@ A(O).a(t);
    r' <@ A(O).a[:n + 1](offun (fun _ => 0));
    A(O).b();
    return r;
  }
}.

lemma G_sim {n} (A <: AT {-O}) :
  equiv [G(A).main[:n] ~ G(A).main[:n] : ={t, glob A} ==> ={res, O.c}].
proof. proc; sim. qed.

(* the same abstract procedure at different indices *)
lemma A_diff {n m} (A <: AT {-O}) :
  equiv [A(O).a[:n] ~ A(O).a[:m] : ={glob A, O.c} /\ n = m ==> ={O.c}].
proof.
expect fail "not able to process"
sim.
abort.

(* ... also when hidden behind a wrapper *)
module type AT2 (O : OT) = {
  proc c {n} () : unit
}.

module W (A : AT2) = {
  proc w {n} () : unit = {
    A(O).c[:n]();
  }
}.

lemma W_sim {n} (A <: AT2 {-O}) :
  equiv [W(A).w[:n] ~ W(A).w[:n] : ={glob A, O.c} ==> ={glob A, O.c}].
proof. sim. qed.

lemma W_bad (A <: AT2 {-O}) :
  equiv [W(A).w[:3] ~ W(A).w[:5] : ={glob A, O.c} ==> ={glob A, O.c}].
proof.
expect fail "not able to process"
sim.
abort.

(* [O.o ~ O'.o] and [O.q ~ O'.q] need a specification: without index,
   it is about all the instances, and the subgoals are stated for fresh
   indices [n0] and [n1] (the name [n] is used) *)
lemma A_spec {n} (A <: AT {-O, -O'}) :
  equiv [A(O).a[:n] ~ A(O').a[:n] :
    ={t, glob A} /\ O.c{1} = O'.c{2} ==> ={res} /\ O.c{1} = O'.c{2}].
proof.
sim (O.o ~ O'.o : O.c{1} = O'.c{2}) (O.q ~ O'.q : O.c{1} = O'.c{2}).
+ (* equiv [O.q[:n1] ~ O'.q[:n1] : ...] *)
  by proc; auto.
(* equiv [O.o[:n0] ~ O'.o[:n0] : ...] *)
by proc; auto.
qed.

(* a specification of one instance cannot be used for the oracle *)
lemma A_spec_bad {n} (A <: AT {-O, -O'}) :
  equiv [A(O).a[:n] ~ A(O').a[:n] :
    ={t, glob A} /\ O.c{1} = O'.c{2} ==> ={res} /\ O.c{1} = O'.c{2}].
proof.
expect fail "not able to process"
sim (O.o[:n] ~ O'.o[:n] : O.c{1} = O'.c{2}) (O.q ~ O'.q : O.c{1} = O'.c{2}).
abort.

(* two calls to an abstract procedure: one subgoal per pair of oracles,
   at fresh indices with different names *)
module H (A : AT) (X : OT) = {
  proc main () : unit = {
    A(X).b();
    A(X).b();
  }
}.

lemma H_spec (A <: AT {-O, -O'}) :
  equiv [H(A, O).main ~ H(A, O').main :
    ={glob A} /\ O.c{1} = O'.c{2} ==> O.c{1} = O'.c{2}].
proof.
proc.
sim (_ ~ _ : O.c{1} = O'.c{2}).
+ (* equiv [O.q[:n0] ~ O'.q[:n0] : ...] *)
  by proc; auto.
(* equiv [O.o[:n] ~ O'.o[:n] : ...] *)
by proc; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Sections: the declared indices *)
section.
declare index {n}.

module S = {
  var x : int

  proc f () : int = {
    x <- x + n;
    return n;
  }

  proc g {k} () : int = {
    var r;

    r <@ f();
    return r + k;
  }
}.

lemma S_sim : equiv [S.g[:2] ~ S.g[:2] : ={S.x} ==> ={res, S.x}].
proof. sim. qed.

lemma S_sim' {k} : equiv [S.g[:k] ~ S.g[:k] : ={S.x} ==> ={res, S.x}].
proof. proc; sim. qed.
end section.

lemma S_sim3 {m} : equiv [S.g[:m, 3] ~ S.g[:m, 3] : ={S.x} ==> ={res, S.x}].
proof. sim. qed.

lemma S_bad : equiv [S.g[:1, 3] ~ S.g[:2, 3] : ={S.x} ==> ={res, S.x}].
proof.
expect fail "not able to process"
sim.
abort.
