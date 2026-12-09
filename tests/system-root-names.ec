(* -------------------------------------------------------------------- *)
(* The theories of the system library are named by their name, by
   [Top.X], as the other required theories, and by [System.X]. *)
require import AllCore List.

lemma L (s : int list) :
  List.size s = Top.List.size s /\ List.size s = System.List.size s.
proof. by done. qed.

(* A user theory cannot take the name of a loaded system theory. *)
fail theory List.

(* A system theory cannot be renamed. *)
fail require [Ring as StdBigop].

(* -------------------------------------------------------------------- *)
(* [System] is reserved: [System.X] always names the system theory [X]. *)
expect fail "the name System is reserved" theory System.
expect fail "the name System is reserved" module System = { }.

module type T = { }.

expect fail "the name System is reserved" module F (System : T) = { }.

theory T1.
  expect fail "the name System is reserved" theory System.
end T1.

expect fail "the name System is reserved" clone T1 as System.
