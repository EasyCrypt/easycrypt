(* [sim] relates two [match] instructions only when their scrutinees
   have the same type.  The type of the right scrutinee used to be
   taken from the left one, and the two lists of branches were then
   traversed together: with datatypes with different numbers of
   constructors, [sim] failed with an anomaly (List.fold_left2). *)
require import AllCore.

type t2 = [A | B].
type t3 = [E | F | G].

module M2 = {
  proc f(x : t2) : int = {
    var r : int;
    match x with
    | A => { r <- 0; }
    | B => { r <- 1; }
    end;
    return r;
  }
}.

module M3 = {
  proc f(x : t3) : int = {
    var r : int;
    match x with
    | E => { r <- 0; }
    | F => { r <- 1; }
    | G => { r <- 2; }
    end;
    return r;
  }
}.

lemma L : equiv [M2.f ~ M3.f : x{1} = A /\ x{2} = E ==> ={res}].
proof.
proc.
(* [sim] stops at the [match] instructions, which it cannot relate. *)
sim.
match A {1} 1; first by auto.
match E {2} 1; first by auto.
by auto.
qed.
