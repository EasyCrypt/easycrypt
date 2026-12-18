(* Sections with declared indices and procedures.

   On section close, a procedure that depends on a declared index [n]
   gets [n] as a leading index parameter, before its own ones (as for
   operators); several declared indices come in declaration order.  The
   dependency is computed on the types of the arguments, result and
   local variables and on the body (the index as an integer, through a
   generalized operator, or through a call to a generalized procedure).
   Calls, judgments and probabilities naming a generalized procedure
   get the extra indices, and the lemmas that mention them are
   generalized over [n]. *)

require import AllCore IArray.

section.
declare index {n}.

op c : int = n.

module M = {
  var g : int

  proc id (t : int array<:n>) : int array<:n> = { return t; }

  proc size () : int = { return n; }

  (* through an operator generalized over [n] *)
  proc viac () : int = { return c; }

  (* through a call *)
  proc calls () : int = {
    var r;

    r <@ size();
    return r;
  }

  (* own index parameters come after the declared ones *)
  proc own {k} (t : int array<:k>) : int = { return n + k; }

  proc callown () : int = {
    var r;

    r <@ own[:3](witness);
    return r;
  }

  (* no dependency: no index parameter *)
  proc nodep (x : int) : int = {
    g <- x;
    return x + 1;
  }

  (* an alias has the index parameters of the aliased procedure *)
  proc al = size

  module I = {
    proc f () : int = { return n + 1; }
  }

  proc callI () : int = {
    var r;

    r <@ I.f();
    return r;
  }
}.

(* the procedures of module types that depend on [n] *)
module type T = {
  proc o (t : int array<:n>) : int
  proc p () : int
}.

(* calls to the procedures of a functor parameter *)
module F (A : T) = {
  proc run () : int = {
    var r;

    r <@ A.o(witness);
    return r;
  }

  proc run2 () : int = {
    var r;

    r <@ A.p();
    return r;
  }
}.

module N = {
  proc o (t : int array<:n>) : int = { return 0; }
  proc p () : int = { return 1; }
}.

module FN = F(N).

module Inc = { include M [size] }.

lemma size_n : hoare [M.size : true ==> res = n].
proof. by proc. qed.

lemma calls_n : hoare [M.calls : true ==> res = n].
proof. by proc; call size_n. qed.

lemma nodep_1 : hoare [M.nodep : x = 1 ==> res = 2].
proof. by proc; auto. qed.

lemma run2_true (A <: T) : hoare [F(A).run2 : true ==> true].
proof. by proc; call (: true). qed.

lemma run_true (A <: T) : hoare [F(A).run : true ==> true].
proof. by proc; call (: true). qed.

lemma o_true (A <: T) : hoare [A.o : true ==> true].
proof. by proc true. qed.

lemma FN_run : hoare [FN.run : true ==> res = 0].
proof. by proc; inline *; auto. qed.

lemma size_pr &m : Pr[M.size() @ &m : res = n] = 1%r.
proof. byphoare=> //; proc; auto. qed.

lemma own_4 : hoare [M.own[:4] : true ==> res = n + 4].
proof. by proc; auto. qed.

lemma calls_size : equiv [M.calls ~ M.size : true ==> ={res}].
proof. by proc; inline *; auto. qed.

lemma inc_n : hoare [Inc.size : true ==> res = n].
proof. by proc; auto. qed.
end section.

expect "* In [modules]:

module M = {
  var g : int
  
  proc id {n} (t : int array<:n>) : int array<:n> = {
    return t;
  }
  
  proc size {n} () : int = {
    return n;
  }
  
  proc viac {n} () : int = {
    return c[:n];
  }
  
  proc calls {n} () : int = {
    var r : int;
    
    r <@ M.size[:n]();
    
    return r;
  }
  
  proc own {n k} (t : int array<:k>) : int = {
    return n + k;
  }
  
  proc callown {n} () : int = {
    var r : int;
    
    r <@ M.own[:n, 3](witness<:int array<:3>>);
    
    return r;
  }
  
  proc nodep(x : int) : int = {
    M.g <- x;
    
    return x + 1;
  }
  
  proc al = M.size
  
  module I = {
    proc f {n} () : int = {
      return n + 1;
    }
  }
  
  proc callI {n} () : int = {
    var r : int;
    
    r <@ M.I.f[:n]();
    
    return r;
  }
}." by print M.

expect "* In [module types]:

module type T = {
  proc o {n} (t : int array<:n>) : int {} 
  
  proc p() : int {} 
}." by print T.

expect "* In [modules]:

module F(A : T) = {
  proc run {n} () : int = {
    var r : int;
    
    r <@ A.o[:n](witness<:int array<:n>>);
    
    return r;
  }
  
  proc run2() : int = {
    var r : int;
    
    r <@ A.p();
    
    return r;
  }
}." by print F.

expect "* In [lemmas or axioms]:

lemma size_n {n}: hoare[ M.size[:n] : true ==> res = n ]." by print size_n.

expect "* In [lemmas or axioms]:

lemma calls_n {n}: hoare[ M.calls[:n] : true ==> res = n ]." by print calls_n.

expect "* In [lemmas or axioms]:

lemma nodep_1: hoare[ M.nodep : arg = 1 ==> res = 2 ]." by print nodep_1.

expect "* In [lemmas or axioms]:

lemma run2_true: forall (A <: T), hoare[ F(A).run2 : true ==> true ]." by print run2_true.

expect "* In [lemmas or axioms]:

lemma run_true {n}: forall (A <: T), hoare[ F(A).run[:n] : true ==> true ]." by print run_true.

expect "* In [lemmas or axioms]:

lemma o_true {n}: forall (A <: T), hoare[ A.o[:n] : true ==> true ]." by print o_true.

expect "* In [lemmas or axioms]:

lemma FN_run {n}: hoare[ FN.run[:n] : true ==> res = 0 ]." by print FN_run.

expect "* In [lemmas or axioms]:

lemma size_pr {n}: forall &m, Pr[M.size[:n]() @ &m : res = n] = 1%r." by print size_pr.

expect "* In [lemmas or axioms]:

lemma own_4 {n}: hoare[ M.own[:n, 4] : true ==> res = n + 4 ]." by print own_4.

expect "* In [lemmas or axioms]:

lemma calls_size {n}:
  equiv[ M.calls[:n]  ~ M.size[:n] : true ==> res{1} = res{2}]." by print calls_size.

expect "* In [lemmas or axioms]:

lemma inc_n {n}: hoare[ Inc.size[:n] : true ==> res = n ]." by print inc_n.

(* The generalized lemmas at concrete indices. *)
lemma size_5 : hoare [M.size[:5] : true ==> res = 5].
proof. exact (size_n[:5]). qed.

lemma calls_5 : hoare [M.calls[:5] : true ==> res = 5].
proof. exact (calls_n[:5]). qed.

lemma own_5_4 : hoare [M.own[:5, 4] : true ==> res = 9].
proof. exact (own_4[:5]). qed.

lemma FN_run_2 : hoare [FN.run[:2] : true ==> res = 0].
proof. exact (FN_run[:2]). qed.

lemma size_pr_3 &m : Pr[M.size[:3]() @ &m : res = 3] = 1%r.
proof. exact (size_pr[:3] &m). qed.

lemma calls_size_7 : equiv [M.calls[:7] ~ M.size[:7] : true ==> ={res}].
proof. exact (calls_size[:7]). qed.

lemma inc_7 : hoare [Inc.size[:7] : true ==> res = 7].
proof. exact (inc_n[:7]). qed.

(* The generalized procedures at concrete indices. *)
lemma al_7 : hoare [M.al[:7] : true ==> res = 7].
proof. by proc; auto. qed.

lemma callI_7 : hoare [M.callI[:7] : true ==> res = 8].
proof. by proc; inline *; auto. qed.

lemma viac_7 : hoare [M.viac[:7] : true ==> res = 7].
proof. by proc; auto. qed.

module X = {
  proc f () = {
    var r;

    r <@ M.callown[:2]();
  }
}.

(* -------------------------------------------------------------------- *)
(* Several declared indices: in declaration order.  An own index
   parameter that has the name of a declared one is renamed. *)
section.
declare index {n}.
declare index {m}.

module type U = {
  proc o {k} (t : int array<:k>, u : int array<:n>) : int
}.

module P = {
  proc f () : int = { return m + n; }

  proc g () : int = { return m; }

  proc h {n} () : int = { return n; }

  proc h2 {n} () : int = {
    var r;

    r <@ f();
    return r + n;
  }
}.

lemma o_3 (A <: U) : hoare [A.o[:3] : true ==> true].
proof. by proc true. qed.

lemma f_g : equiv [P.f ~ P.g : true ==> res{1} = res{2} + n].
proof. by proc; auto. qed.

lemma g_h : equiv [P.g ~ P.h[:m] : true ==> res{1} = res{2}].
proof. by proc; auto. qed.
end section.

expect "* In [module types]:

module type U = {
  proc o {n k} (t : int array<:k>, u : int array<:n>) : int {} 
}." by print U.

expect "* In [modules]:

module P = {
  proc f {n m} () : int = {
    return m + n;
  }
  
  proc g {m} () : int = {
    return m;
  }
  
  proc h {n} () : int = {
    return n;
  }
  
  proc h2 {n m n0} () : int = {
    var r : int;
    
    r <@ P.f[:n, m]();
    
    return r + n0;
  }
}." by print P.

expect "* In [lemmas or axioms]:

lemma o_3 {n}: forall (A <: U), hoare[ A.o[:n, 3] : true ==> true ]." by print o_3.

expect "* In [lemmas or axioms]:

lemma f_g {n m}:
  equiv[ P.f[:n, m]  ~ P.g[:m] : true ==> res{1} = res{2} + n]." by print f_g.

lemma g_h_2 : equiv [P.g[:2] ~ P.h[:2] : true ==> res{1} = res{2}].
proof. exact (g_h[:2]). qed.

(* -------------------------------------------------------------------- *)
(* A functor may be applied to a module whose procedures depend on a
   declared index through their body, as long as the module type of
   the parameter does not name them. *)
module type T0 = {
  proc p () : int
}.

module type V (O : T0) = {
  proc run () : int
}.

module G (O : T0) = {
  proc run () : int = {
    var r;

    r <@ O.p();
    return r;
  }
}.

section.
declare index {n}.

declare module B <: V.

module K = {
  proc p () : int = { return 0; }
  proc q () : int = { return n; }
}.

lemma GK : hoare [G(K).run : true ==> res = 0].
proof. by proc; inline *; auto. qed.

lemma BK : hoare [B(K).run : true ==> true].
proof. by proc true. qed.
end section.

expect "* In [lemmas or axioms]:

lemma GK: hoare[ G(K).run : true ==> res = 0 ]." by print GK.

expect "* In [lemmas or axioms]:

lemma BK: forall (B(O : T0) <: V), hoare[ B(K).run : true ==> true ]." by print BK.

(* -------------------------------------------------------------------- *)
(* Types, operators and predicates generalized over a declared index
   keep their own index parameters at their use sites. *)
section.
declare index {n}.

type t = int array<:n>.

type {k} u = int array<:n + k>.

op e {k} : int.

op d {k} : int = n + k.

pred q {k} = n = k.

module W = {
  proc f (x : t) : t = { return x; }
}.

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

expect "* In [modules]:

module W = {
  proc f {n} (x : t<:n>) : t<:n> = {
    return x;
  }
}." by print W.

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

(* -------------------------------------------------------------------- *)
(* The declared indices can be used in a proof even when the statement
   does not mention them: here through the body of [L.f]. *)
section.
declare index {n}.

module L = {
  proc f () : int = {
    var i;

    i <- 0;
    while (i < n) { i <- i + 1; }
    return i;
  }
}.

lemma L_ll : islossless L.f.
proof. by proc; while true (n - i); auto => /#. qed.

lemma triv : 0 <= 0.
proof. have h : 0 <= n by smt(ge0_index). smt(). qed.
end section.

expect "* In [lemmas or axioms]:

lemma L_ll {n}: islossless L.f[:n]." by print L_ll.

expect "* In [lemmas or axioms]:

lemma triv: 0 <= 0." by print triv.

(* -------------------------------------------------------------------- *)
(* A procedure depends on a declared index that only occurs in the type
   of a binder of one of its expressions. *)
section.
declare index {n}.

module B = {
  proc f () : bool = {
    var b : bool;

    b <- exists (_ : int array<:n>), true;
    return b;
  }

  proc g () : bool = {
    return forall (_ : int array<:n>), true;
  }
}.

lemma B_f : hoare [B.f : true ==> res].
proof. by proc; auto. qed.
end section.

expect "* In [modules]:

module B = {
  proc f {n} () : bool = {
    var b : bool;
    
    b <- exists (_ : int array<:n>), true;
    
    return b;
  }
  
  proc g {n} () : bool = {
    return forall (_ : int array<:n>), true;
  }
}." by print B.

expect "* In [lemmas or axioms]:

lemma B_f {n}: hoare[ B.f[:n] : true ==> res ]." by print B_f.

(* -------------------------------------------------------------------- *)
(* A local module type may have a parameter whose module type depends on
   a declared index (see indexed-procs-section-modtype-param.ec): it is
   dropped on close, with the local functors and lemmas that use it. *)
section.
declare index {n}.

module type OT = {
  proc g (t : int array<:n>) : unit
}.

local module type LAdv (O : OT) = {
  proc run () : unit
}.

local module LG (A : LAdv) (O : OT) = {
  proc main () : unit = {
    A(O).run();
  }
}.

local lemma LG_true (A <: LAdv) (O <: OT) : hoare [LG(A, O).main : true ==> true].
proof. by proc; call (_: true); auto. qed.
end section.
