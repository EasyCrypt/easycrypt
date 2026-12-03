(* See handlers/ecm4.py and ecm4.m4

   This example uses a whole quotation using the m4 macro processor to
   include the m4 file ecm4.m4 and then evaluate the macro call
   Test(split; last right, seq, right), which results in an error. *)

require import AllCore.

lemma foo : ((false \/ true) \/ false) /\ (false \/ true).
proof.
(* try steping forward getting an error and then undoing *)
{%! ecm4 ecm4.m4
Test(split; last right, seq, right)
!%}.
