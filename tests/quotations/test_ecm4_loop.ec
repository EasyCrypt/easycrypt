(* See handlers/ecm4.py and ecm4.m4

   This example uses a whole quotation using the m4 macro processor to
   include the m4 file ecm4.m4 and then evaluate the macro call
   Test(split; apply loop, trivial), which generates a sequence of
   EasyCrypt tactics, which, after processing, loops. *)

require import AllCore.

op f : int -> int -> bool.

axiom loop (x y : int) : f y x => f x y.

hint simplify loop.

lemma foo : f 3 4 /\ f 4 3.
proof.
(* try stepping forward, interrupting and undoing *)
{%!* ecm4 ecm4.m4
Test(split, apply loop, trivial)
!%}.
