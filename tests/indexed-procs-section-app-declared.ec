(* The same for a declared functor, in a lemma. *)

require import AllCore.

module type T = {
  proc p () : int
}.

module type U (O : T) = {
  proc run () : int
}.

section.
declare index {n}.

declare module B <: U.

module K = {
  proc p () : int = { return n; }
}.

lemma BK : hoare [B(K).run : true ==> true].
proof. by proc true. qed.

expect fail "B cannot be applied to K: the procedure K.p depends on the declared index n, the procedure p of the module type T does not"
end section.
