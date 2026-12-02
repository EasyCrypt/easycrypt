(* Regression for #1246: the environment that `pragma reset` (or an
   undo) goes back to must not have learnt anything from the commands
   that came after it. Here, closing the theory `T` used to share the
   normalisation cache with the root environment. *)
require import AllCore.

theory T.
  module N1 = { proc f() : bool = { return true; } }.
  module M  = { proc q = N1.f }.
end T.

lemma foo : hoare [T.M.q : true ==> res].
proof. by proc. qed.

pragma reset.

require import AllCore.

theory T.
  module N1 = { proc f() : bool = { return true; } }.
  module M  = { proc q() : bool = { return false; } }.
end T.

lemma M_q : hoare [T.M.q : true ==> !res].
proof. by proc. qed.
