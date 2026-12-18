(* A functor cannot be applied to a module whose procedure depends on a
   declared index through its body only: once the section is closed, the
   procedure has an index parameter that the procedure of the module
   type of the functor parameter has not.  Checked on section close. *)

require import AllCore.

module type T = {
  proc p () : int
}.

module F (O : T) = {
  proc run () : int = {
    var r;

    r <@ O.p();
    return r;
  }
}.

section.
declare index {n}.

module K = {
  proc p () : int = { return n; }
}.

module FK = F(K).

expect fail "F cannot be applied to K: the procedure K.p depends on the declared index n, the procedure p of the module type T does not"
end section.
