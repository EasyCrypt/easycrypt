(* Procedures parameterised by indices: [proc f {n} (...)].

   The index parameters are bound in the types of the arguments, of the
   result and of the local variables, and are usable as integers in the
   body.  A call instantiates them, by inference from the arguments or
   explicitly with [f[:e]]. *)

require import AllCore IArray.

(* -------------------------------------------------------------------- *)
module M = {
  (* index in argument, result and local types; used as an integer *)
  proc copy {n} (t : int array<:n>) : int array<:n> = {
    var t' : int array<:n>;
    var i : int;

    i  <- 0;
    t' <- t;
    while (i < n) {
      t' <- t'.[i <- t.[i]];
      i  <- i + 1;
    }
    return t';
  }

  (* an index that occurs in no type *)
  proc size {n} () : int = {
    return n;
  }

  (* several index parameters; inferred and explicit instantiation *)
  proc pair {n m} (t : int array<:n>, u : int array<:m>)
    : int array<:n> * int array<:m> =
  {
    var t', u';

    t' <@ copy(t);
    u' <@ copy[:m](u);
    return (t', u');
  }

  (* index expressions; named instantiation; a call without lvalue *)
  proc expr {n} (t : int array<:n + 1>) : int = {
    var k, l;

    copy(t);
    k <@ size[:n + 1]();
    l <@ size[:n = 2 * n]();
    return k + l;
  }

  (* a procedure without index parameter, at a concrete index *)
  proc at8 (t : int array<:8>) : int array<:8> = {
    var r;

    r <@ copy(t);
    return r;
  }
}.

(* -------------------------------------------------------------------- *)
(* Printing shows the binders and the inferred instantiations. *)
expect "* In [modules]:

module M = {
  proc copy {n} (t : int array<:n>) : int array<:n> = {
    var t' : int array<:n>;
    var i : int;
    
    i <- 0;
    t' <- t;
    while (i < n){
      t'.[i] <- t.[i];
      i <- i + 1;
    }
    
    return t';
  }
  
  proc size {n} () : int = {
    return n;
  }
  
  proc pair {n m} (t : int array<:n>, u : int array<:m>) : int array<:n> *
    int array<:m> = {
    var t' : int array<:n>;
    var u' : int array<:m>;
    
    t' <@ M.copy[:n](t);
    u' <@ M.copy[:m](u);
    
    return (t', u');
  }
  
  proc expr {n} (t : int array<:n + 1>) : int = {
    var k : int;
    var l : int;
    
    M.copy[:n + 1](t);
    k <@ M.size[:n + 1]();
    l <@ M.size[:2 * n]();
    
    return k + l;
  }
  
  proc at8(t : int array<:8>) : int array<:8> = {
    var r : int array<:8>;
    
    r <@ M.copy[:8](t);
    
    return r;
  }
}." by print M.

(* -------------------------------------------------------------------- *)
(* Inlining instantiates the body: types and integer occurrences. *)
lemma at8_ll : islossless M.at8.
proof.
proc; inline M.copy; wp.
while true (8 - i); auto => /#.
qed.

(* -------------------------------------------------------------------- *)
(* Module types: the number of index parameters must agree; their names
   do not matter. *)
module type T = {
  proc f {n} (t : int array<:n>) : int array<:n>
}.

module MT : T = {
  proc f {k} (t : int array<:k>) : int array<:k> = {
    return t;
  }
}.

module A (O : T) = {
  proc g {n} (t : int array<:n>) : int array<:n + 1> = {
    var r, s;

    r <@ O.f(t);
    s <@ O.f[:n + 1](witness);
    return s;
  }
}.

module AMT = A(MT).

module N = {
  proc f (t : int array<:8>) : int array<:8> = { return t; }
}.

expect fail "the module Bad does not have the module type T:
  procedure `f' is not compatible: it has 0 index parameter(s) instead of 1"
module Bad : T = N.

module type T2 = {
  proc f {n m} (t : int array<:n>) : int array<:m>
}.

expect fail "the module Bad2 does not have the module type T2:
  procedure `f' is not compatible: it has 1 index parameter(s) instead of 2"
module Bad2 : T2 = MT.

module MT2 = {
  proc f {n m} (t : int array<:n>) : int array<:n> = { return t; }
}.

expect fail "the module Bad3 does not have the module type T2:
  procedure `f' is not compatible:
    its return type is int array<:n> instead of int array<:m>"
module Bad3 : T2 = MT2.

(* -------------------------------------------------------------------- *)
(* Errors at call sites. *)
expect fail "invalid index application for `M.copy': 1 index argument(s) expected, 2 given"
module E1 = {
  proc f (t : int array<:8>) = { var r; r <@ M.copy[:1, 2](t); }
}.

expect fail "incompatible index arguments: `7' vs `8'"
module E2 = {
  proc f (t : int array<:8>) = { var r; r <@ M.copy[:7](t); }
}.

expect fail "unbound index variable: `m'"
module E3 = {
  proc f (t : int array<:8>) = { var r; r <@ M.copy[:m = 8](t); }
}.

expect fail "invalid index application for `M.at8': 0 index argument(s) expected, 1 given"
module E4 = {
  proc f (t : int array<:8>) = { var r; r <@ M.at8[:8](t); }
}.

expect fail "cannot infer all index parameters in this expression; supply them explicitly (e.g. `f[:n = 3]')"
module E5 = {
  proc f () = { var r; r <@ M.size(); }
}.

(* Errors in declarations. *)
expect fail "an index variable appears at least twice: `n'"
module E6 = {
  proc f {n n} (t : int array<:n>) = { }
}.

(* An index parameter is local to its procedure. *)
expect fail "unbound index variable: `n'"
module E7 = {
  proc f {n} (t : int array<:n>) = { }
  proc g (t : int array<:n>) = { }
}.

(* No index in the type of a global variable. *)
expect fail "unbound index variable: `n'"
module E8 = {
  var x : int array<:n>
  proc f {n} (t : int array<:n>) = { }
}.

(* An index parameter is not a program variable. *)
expect fail "unknown module-level variable: n"
module E9 = {
  proc f {n} () = { n <- 3; }
}.
