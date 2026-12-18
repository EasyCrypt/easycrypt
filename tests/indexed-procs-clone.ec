(* Cloning theories with procedures parameterised by indices. *)

require import AllCore IArray.

type {n} 'a vec.

theory Th.
  type {n} 'a foo.

  op k : int.

  op sz {n} : int.

  module type T = {
    proc o {n} (t : int foo<:n>) : int foo<:n>
  }.

  module M = {
    var g : int

    proc f {n} (t : int foo<:n>) : int foo<:n> = {
      var u : int foo<:n>;

      u <- t;
      g <- k + sz[:n] + n;
      return u;
    }

    proc h () : int foo<:3> = {
      var r;

      r <@ f[:3](witness);
      return r;
    }
  }.

  module F (A : T) = {
    proc run {n} (t : int foo<:n>) : int foo<:n> = {
      var r;

      r <@ A.o(t);
      return r;
    }
  }.

  lemma fP {n} : hoare [M.f[:n] : true ==> M.g = k + sz[:n] + n].
  proof. by proc; auto. qed.

  lemma hP : hoare [M.h : true ==> M.g = k + sz[:3] + 3].
  proof. by proc; call (fP[:3]); auto. qed.

  lemma runP {n} (A <: T) : hoare [F(A).run[:n] : true ==> true].
  proof. by proc; call (: true). qed.
end Th.

(* -------------------------------------------------------------------- *)
(* Inline overrides: the overridden operator is instantiated at the
   indices of its use sites. *)
clone Th as C1 with
  type {n} 'a foo <- 'a vec<:n>,
  op k <- 5,
  op sz {n} <- n + 1.

expect "* In [modules]:

module M = {
  var g : int
  
  proc f {n} (t : int vec<:n>) : int vec<:n> = {
    var u : int vec<:n>;
    
    u <- t;
    C1.M.g <- 5 + (n + 1) + n;
    
    return u;
  }
  
  proc h() : int vec<:3> = {
    var r : int vec<:3>;
    
    r <@ C1.M.f[:3](witness<:int vec<:3>>);
    
    return r;
  }
}." by print C1.M.

expect "* In [module types]:

module type T = {
  proc o {n} (t : int vec<:n>) : int vec<:n> {} 
}." by print C1.T.

expect "* In [modules]:

module F(A : C1.T) = {
  proc run {n} (t : int vec<:n>) : int vec<:n> = {
    var r : int vec<:n>;
    
    r <@ A.o[:n](t);
    
    return r;
  }
}." by print C1.F.

expect "* In [lemmas or axioms]:

(* C1.fP *)
lemma fP {n}: hoare[ C1.M.f[:n] : true ==> C1.M.g = 5 + (n + 1) + n ]." by print C1.fP.

expect "* In [lemmas or axioms]:

(* C1.hP *)
lemma hP: hoare[ C1.M.h : true ==> C1.M.g = 5 + (3 + 1) + 3 ]." by print C1.hP.

expect "* In [lemmas or axioms]:

(* C1.runP *)
lemma runP {n}: forall (A <: C1.T), hoare[ C1.F(A).run[:n] : true ==> true ]." by print C1.runP.

lemma C1_f4 : hoare [C1.M.f[:4] : true ==> C1.M.g = 5 + (4 + 1) + 4].
proof. exact (C1.fP[:4]). qed.

(* -------------------------------------------------------------------- *)
(* Alias overrides. *)
clone Th as C2 with
  type {n} 'a foo = 'a vec<:n>,
  op k = 5,
  op sz {n} = n + 1.

expect "* In [lemmas or axioms]:

(* C2.fP *)
lemma fP {n}: hoare[ C2.M.f[:n] : true ==> C2.M.g = C2.k + C2.sz[:n] + n ]." by print C2.fP.

expect "* In [lemmas or axioms]:

(* C2.hP *)
lemma hP: hoare[ C2.M.h : true ==> C2.M.g = C2.k + C2.sz[:3] + 3 ]." by print C2.hP.

lemma C2_f4 : hoare [C2.M.f[:4] : true ==> C2.M.g = 5 + (4 + 1) + 4].
proof. by conseq (C2.fP[:4]). qed.

(* -------------------------------------------------------------------- *)
(* Module type and module overrides: the index parameters of the
   procedures must agree, up to their names. *)
theory Th2.
  module type T = {
    proc o {n} (t : int array<:n>) : int
  }.

  module M = {
    proc size {n} () : int = { return n; }
    proc zero {n} () : int = { return 0; }
  }.

  lemma sizeP {n} : hoare [M.size[:n] : true ==> res = n].
  proof. by proc. qed.
end Th2.

module type T1 = { proc o {m} (t : int array<:m>) : int }.
module type T2 = { proc o (t : int array<:3>) : int }.
module type T3 = { proc o {m k} (t : int array<:m>) : int }.

clone Th2 as D1 with module type T <- T1.

expect fail "module type `T` is incompatible"
clone Th2 as D2 with module type T <- T2.

expect fail "module type `T` is incompatible"
clone Th2 as D3 with module type T <- T3.

module M1 = {
  proc size {k} () : int = { return k; }
  proc zero {k} () : int = { return 0; }
}.

module M2 = {
  proc size {k} () : int = { return k; }
  proc zero () : int = { return 0; }
}.

clone Th2 as E1 with module M <- M1.

expect "* In [lemmas or axioms]:

(* E1.sizeP *)
lemma sizeP {n}: hoare[ M1.size[:n] : true ==> res = n ]." by print E1.sizeP.

expect fail "module `M` is incompatible"
clone Th2 as E2 with module M <- M2.

(* -------------------------------------------------------------------- *)
(* A clone inside a section with a declared index: the cloned
   procedures are generalized on section close (the index parameter of
   [f], named as the declared index, is renamed). *)
section.
declare index {n}.

clone Th as C3 with
  type {m} 'a foo <- 'a vec<:m>,
  op k <- n,
  op sz {m} <- m.

lemma C3_h : hoare [C3.M.h : true ==> C3.M.g = n + 6].
proof. by conseq C3.hP. qed.
end section.

expect "* In [modules]:

module M = {
  var g : int
  
  proc f {n n0} (t : int vec<:n0>) : int vec<:n0> = {
    var u : int vec<:n0>;
    
    u <- t;
    C3.M.g <- n + n0 + n0;
    
    return u;
  }
  
  proc h {n} () : int vec<:3> = {
    var r : int vec<:3>;
    
    r <@ C3.M.f[:n, 3](witness<:int vec<:3>>);
    
    return r;
  }
}." by print C3.M.

expect "* In [lemmas or axioms]:

lemma C3_h {n}: hoare[ C3.M.h[:n] : true ==> C3.M.g = n + 6 ]." by print C3_h.
