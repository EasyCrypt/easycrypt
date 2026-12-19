(* A declared index that only occurs in the type of a binder of an
   expression of a procedure is a dependency of the module. *)
require import AllCore IArray.

section.
declare index {n}.

expect fail "module M cannot depend on the declared index n"
module M = {
  proc f () : bool = {
    var b;
    b <- exists (x : int array<:n>), true;
    return b;
  }
}.
end section.
