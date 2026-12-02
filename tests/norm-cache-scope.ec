(* Regression for #1246: what the normalisation cache learns while
   typing a module must not survive in an environment where that module
   is not bound, e.g. after a failed command or at the end of a section.
   Otherwise, a module defined later at the same path is normalised as
   the old one. *)
require import AllCore.

module N1 = { proc f() : bool = { return true; } }.

module type V0 = { proc zz() : bool }.

(* A definition that fails after its body has been typed. *)
fail module (M1 : V0) = {
  proc q = N1.f
  proc p() : bool = { var r; r <@ q(); return r; }
}.

module M1 = {
  proc q() : bool = { return false; }
}.

lemma M1_q  : hoare [M1.q  : true ==> !res] by proc.

(* A local module of a section. *)
section.
local module M2 = {
  proc q = N1.f
  proc p() : bool = { var r; r <@ q(); return r; }
}.
end section.

module M2 = {
  proc q() : bool = { return false; }
}.

lemma M2_q : hoare [M2.q : true ==> !res] by proc.

(* The same for the variables of a module. *)
section.
local module M3 = {
  proc q() : unit = { }
  proc p() : unit = { q(); }
}.
end section.

module N3 = { var x : int }.
module M3 = N3.

module W = { proc w() = { M3.x <- 1; N3.x <- 2; } }.

lemma M3_x : hoare [W.w : true ==> M3.x = 2].
proof. by proc; auto. qed.
