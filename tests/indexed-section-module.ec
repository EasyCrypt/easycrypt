(* A section-declared index is generalized as an [{n}] binder on section
   close.  The procedures of a non-local module (type) that depend on it
   get it as a leading index parameter.  A global variable has no index
   binder: its type cannot depend on a declared index.  Local modules
   and module types are dropped on close. *)

require import AllCore IArray.

section.
declare index {n}.

(* --- argument and result types -------------------------------------- *)
module N1 = {
  proc f (t : int array<:n>) : int array<:n> = {
    return t;
  }
}.

(* --- local variable only -------------------------------------------- *)
module N2 = {
  proc f () : unit = {
    var t : int array<:n>;
    t <- witness;
  }
}.

(* --- the index used as an integer in the body ----------------------- *)
module N3 = {
  proc f () : int = {
    return n;
  }
}.

(* --- rejected: global variable -------------------------------------- *)
expect fail "module N4: the global variable t cannot depend on the declared index n"
module N4 = {
  var t : int array<:n>
}.

expect fail "module N4: the global variable I.t cannot depend on the declared index n"
module N4 = {
  module I = {
    var t : int array<:n>
  }
}.

(* --- nested module -------------------------------------------------- *)
module N5 = {
  module I = {
    proc f (t : int array<:n>) : unit = { }
  }
}.

(* --- module type ---------------------------------------------------- *)
module type T1 = {
  proc f (t : int array<:n>) : int array<:n>
}.

(* --- rejected: declared module whose module type depends on [n] ---- *)
expect fail "declared module A cannot have a module type that depends on the declared index n"
declare module A <: T1.

(* --- rejected: module type with a parameter whose module type depends
   on [n] (a module of this type, e.g. an adversary, could call its
   parameter at any index once the section is closed); hence no
   declared module may have such a module type either ---------------- *)
expect fail "the module type T2 cannot have a parameter (O) whose module type depends on the declared index n"
module type T2 (O : T1) = {
  proc g () : unit
}.

(* --- no dependency -------------------------------------------------- *)
module G = {
  proc f (t : int array<:8>) : int array<:8> = {
    return t;
  }
}.

(* --- local module and module type ----------------------------------- *)
local module type LT = {
  proc f (t : int array<:n>) : int array<:n>
}.

local module L : LT = {
  proc f (t : int array<:n>) : int array<:n> = {
    var t' : int array<:n>;
    t' <- t.[0 <- 1];
    return t';
  }
}.

local lemma L_f : hoare [L.f : true ==> 0 < n => res.[0] = 1].
proof. by proc; auto=> /> &hr lt0n; rewrite get_set. qed.

(* A global lemma may still use the index, through the local module. *)
lemma G_f : hoare [G.f : arg = witness ==> res = witness].
proof. by proc; auto. qed.

lemma N3_f : hoare [N3.f : true ==> res = n].
proof. by proc. qed.

end section.

expect "* In [modules]:

module N1 = {
  proc f {n} (t : int array<:n>) : int array<:n> = {
    return t;
  }
}." by print N1.

expect "* In [modules]:

module N2 = {
  proc f {n} () : unit = {
    var t : int array<:n>;
    
    t <- witness<:int array<:n>>;
  }
}." by print N2.

expect "* In [modules]:

module N5 = {
  module I = {
    proc f {n} (t : int array<:n>) : unit = {}
  }
}." by print N5.

expect "* In [module types]:

module type T1 = {
  proc f {n} (t : int array<:n>) : int array<:n> {} 
}." by print T1.

expect "* In [modules]:

module G = {
  proc f(t : int array<:8>) : int array<:8> = {
    return t;
  }
}." by print G.

expect "* In [lemmas or axioms]:

lemma N3_f {n}: hoare[ N3.f[:n] : true ==> res = n ]." by print N3_f.

lemma N3_f8 : hoare [N3.f[:8] : true ==> res = 8].
proof. exact (N3_f[:8]). qed.

(* -------------------------------------------------------------------- *)
(* The dependency may go through an operator that is itself generalized
   over the declared index.  The module does not mention the index
   before the section is closed. *)
section.
declare index {n}.

op c : int = n.

module N6 = {
  proc f () : int = {
    return c;
  }
}.

lemma N6_f : hoare [N6.f : true ==> res = n].
proof. by proc; auto. qed.
end section.

expect "* In [modules]:

module N6 = {
  proc f {n} () : int = {
    return c[:n];
  }
}." by print N6.

expect "* In [lemmas or axioms]:

lemma N6_f {n}: hoare[ N6.f[:n] : true ==> res = n ]." by print N6_f.
