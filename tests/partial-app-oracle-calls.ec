(* Regression for #1175: partially applying a functor must keep the
   calls to its remaining parameters, including calls to an applied
   parameter such as `S(M).kg`. Dropping them let `B (D : T) (S : Sch)`
   be cast to (or instantiate) an adversary type forbidding those calls. *)
require import AllCore.

module type T   = { }.
module type Sch (X : T) = { proc kg() : unit }.
module type Adv (S : Sch) = { proc run() : unit }.

module M : T = { }.

module St (X : T) = {
  var c : int
  proc kg() : unit = { c <- c + 1; }
}.

(* Without a leading parameter: rejected. *)
fail module (B' : Adv) (S : Sch) = {
  proc run() : unit = { S(M).kg(); }
}.

(* With a leading parameter: must be rejected as well. *)
fail module (B (D : T) : Adv) (S : Sch) = {
  proc run() : unit = { S(M).kg(); }
}.

(* A leading parameter alone does not make the cast fail. *)
module (C (D : T) : Adv) (S : Sch) = {
  proc run() : unit = { }
}.

(* Without the cast, `B(M)` must not instantiate an `Adv`. *)
module B (D : T) (S : Sch) = {
  proc run() : unit = { S(M).kg(); }
}.

lemma frame (A <: Adv {-St}) n :
  hoare [A(St).run : St.c = n ==> St.c = n].
proof. by proc (St.c = n). qed.

lemma ok : hoare [C(M, St).run : St.c = 0 ==> St.c = 0].
proof. exact (frame (C(M)) 0). qed.

lemma bad : hoare [B(M, St).run : St.c = 0 ==> St.c = 0].
proof. fail exact (frame (B(M)) 0). abort.

(* Regression for #1234: the oracle infos of a module alias are the
   calls that the procedures of its target reach, and some of these may
   be calls to parameters of the alias, directly or through the
   arguments of the target. *)
module type U = { proc p() : bool }.
module type V (O : U) = { proc p() : bool {} }.
module type W (O : U) = { proc p() : bool {O.p} }.

module E (X : U) = {
  proc p() : bool = { var r; r <@ X.p(); return r; }
}.

module Id (X : U) = X.

module E2 (X : U) (Y : U) = {
  proc p() : bool = { var r; r <@ X.p(); return r; }
}.

module Ap (A : V) (X : U) = {
  proc p() : bool = { var r; r <@ A(X).p(); return r; }
}.

module True  = { proc p() = { return true;  } }.
module False = { proc p() = { return false; } }.

(* The alias calls its parameter: rejected. *)
fail module (C1 : V) (O : U) = O.

(* The target calls the parameter of the alias: rejected... *)
fail module (C2 : V) (O : U) = E(O).

(* ... also through nested applications, other aliases, functor
   parameters or partially applied functors. *)
fail module (C3 : V) (O : U) = E(E(O)).
fail module (C4 : V) (O : U) = E(Id(O)).
fail module (C5 (A : W) : V) (O : U) = Id(A(O)).
fail module (C6 (A : W) : V) (O : U) = A(E(O)).
fail module (C7 : V) (O : U) = Ap(E2(O), True).

(* Accepted when the type allows the call, or when there is none. *)
module (A1 : W) (O : U) = O.
module (A2 : W) (O : U) = E(O).
module (A3 : W) (O : U) = E(E(O)).
module (A4 (A : W) : W) (O : U) = Id(A(O)).
module (A5 : V) (O : U) = E(True).
module (A6 : W) = E.

(* Without the cast, the aliases must not instantiate a `V`. *)
module C0 (O : U) = O.
module C8 (O : U) = E(E(O)).
module C9 (A : W) (O : U) = Id(A(O)).

lemma L1 (F <: V) : equiv [F(True).p ~ F(False).p : ={glob F} ==> ={res}].
proof. by proc*; call (: true); auto. qed.

lemma bad0 : equiv [C0(True).p ~ C0(False).p : true ==> ={res}].
proof. fail exact (L1 C0). abort.

lemma bad8 : equiv [C8(True).p ~ C8(False).p : true ==> ={res}].
proof. fail exact (L1 C8). abort.

lemma bad9 : equiv [C9(Id, True).p ~ C9(Id, False).p : true ==> ={res}].
proof. fail exact (L1 (C9(Id))). abort.

section.
declare module A <: W.

local module C10 (O : U) = E(A(O)).

lemma bad10 : equiv [C10(True).p ~ C10(False).p : ={glob A} ==> ={res}].
proof. fail exact (L1 C10). abort.
end section.
