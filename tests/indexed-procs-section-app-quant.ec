(* The same for a quantified functor: the module types of its
   parameters are not known, no procedure of the argument may depend on
   a declared index through its body only. *)

require import AllCore.

module type T = {
  proc p () : int
}.

module type U (O : T) = {
  proc run () : int
}.

section.
declare index {n}.

module K = {
  proc p () : int = { return 0; }
  proc q () : int = { return n; }
}.

lemma GK (G <: U) : hoare [G(K).run : true ==> true].
proof. by proc true. qed.

expect fail "G cannot be applied to K: the procedure K.q depends on the declared index n through its body"
end section.
