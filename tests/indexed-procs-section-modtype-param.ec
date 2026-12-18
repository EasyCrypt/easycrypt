(* A module type with a parameter whose module type depends on a
   declared index is rejected, on section close when the dependency goes
   through a type generalized over the index.  Otherwise, once the
   section is closed, an adversary of type [Adv] could call [O.g] at any
   index, whereas [L] was proved with an oracle invariant that only holds
   at [n]: with [A0] below, [L[:3] A0] would state [M.x = 0 \/ M.x = 3]
   after [G(A0).main], which sets [M.x] to [7]. *)

require import AllCore IArray.

section.
declare index {n}.

type t = int array<:n>.

module M = {
  var x : int

  proc g (a : t) : unit = {
    M.x <- n;
  }
}.

module type OT = {
  proc g (a : t) : unit
}.

module type Adv (O : OT) = {
  proc run () : unit
}.

module G (A : Adv) = {
  proc main () : unit = {
    M.x <- 0;
    A(M).run();
  }
}.

lemma L (A <: Adv {-M}) : hoare [G(A).main : true ==> M.x = 0 \/ M.x = n].
proof. proc; call (_: M.x = 0 \/ M.x = n); [by proc; auto | by auto]. qed.

expect fail "the module type Adv cannot have a parameter (O) whose module type depends on the declared index n"
end section.

(* module A0 (O : OT) = {
     proc run () : unit = { var a : int array<:7>; O.g[:7](a); }
   }. *)
