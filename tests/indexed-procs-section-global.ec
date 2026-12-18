(* A global variable whose type depends on a declared index through a
   type generalized over it: rejected on section close. *)

require import AllCore IArray.

section.
declare index {n}.

type t = int array<:n>.

module M = {
  var x : t
}.

expect fail "module Top.M: the global variable x cannot depend on the declared index n"
end section.
