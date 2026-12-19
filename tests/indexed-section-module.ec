(* A section-declared index is generalized as an [{n}] binder on section
   close.  Modules and module types have no index binder, so a non-local
   one must not mention a declared index: it would stay free once the
   section is closed.  Local ones are dropped on close and are accepted. *)

require import AllCore IArray.

section.
declare index {n}.

(* --- rejected: argument and result types ---------------------------- *)
expect fail "module N1 cannot depend on the declared index n"
module N1 = {
  proc f (t : int array<:n>) : int array<:n> = {
    return t;
  }
}.

(* --- rejected: local variable only ---------------------------------- *)
expect fail "module N2 cannot depend on the declared index n"
module N2 = {
  proc f () : unit = {
    var t : int array<:n>;
    t <- witness;
  }
}.

(* --- rejected: the index used as an integer in the body ------------- *)
expect fail "module N3 cannot depend on the declared index n"
module N3 = {
  proc f () : int = {
    return n;
  }
}.

(* --- rejected: global variable -------------------------------------- *)
expect fail "module N4 cannot depend on the declared index n"
module N4 = {
  var t : int array<:n>
}.

(* --- rejected: nested module ---------------------------------------- *)
expect fail "module N5 cannot depend on the declared index n"
module N5 = {
  module I = {
    proc f (t : int array<:n>) : unit = { }
  }
}.

(* --- rejected: module type ------------------------------------------ *)
expect fail "module type T1 cannot depend on the declared index n"
module type T1 = {
  proc f (t : int array<:n>) : int array<:n>
}.

(* --- accepted: no dependency ---------------------------------------- *)
module G = {
  proc f (t : int array<:8>) : int array<:8> = {
    return t;
  }
}.

(* --- accepted: local module and module type ------------------------- *)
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

end section.

(* -------------------------------------------------------------------- *)
(* The dependency may go through an operator that is itself generalized
   over the declared index.  The module does not mention the index
   before the section is closed: the error is raised on close. *)
section.
declare index {n}.

op c : int = n.

module N6 = {
  proc f () : int = {
    return c;
  }
}.

expect fail "module Top.N6 cannot depend on the declared index n"
end section.
