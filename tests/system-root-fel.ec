(* -------------------------------------------------------------------- *)
(* [fel] refers to the system theories [FelTactic] and [StdBigop]: user
   theories with these names are not taken for them. *)
require import Int Real List.

theory FelTactic.
end FelTactic.

theory StdBigop.
  theory Bigreal.
    theory BRA.
      op big ['a] (P : 'a -> bool) (F : 'a -> real) (r : 'a list) = 0%r.
    end BRA.
  end Bigreal.
end StdBigop.

module type OT = { proc incr() : unit }.

module type Adv (O : OT) = { proc a() : unit }.

module Exp (A : Adv) = {
  var c : int

  module O = {
    proc incr() = { c <- c + 1; }
  }

  proc main() : unit = {
    c <- 0;
    A(O).a();
  }
}.

module (Once : Adv) (O : OT) = {
  proc a() = { O.incr(); }
}.

lemma L &m : Pr[Exp(Once).main() @ &m : Exp.c = 1] <= 0%r.
proof.
fail fel 1 (Exp.c) (fun _, 1%r) 1 (Exp.c = 1) [].
abort.
