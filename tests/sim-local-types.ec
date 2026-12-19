(* Two local variables with the same name may have different types in
   two procedures: the conversion of expressions must not identify them,
   and [sim] must not relate them. *)
require import AllCore.

(* -------------------------------------------------------------------- *)
(* The two last assignments are only found equal by conversion. [x] is
   read by both sides, at type [int] on the left and [bool] on the
   right, but no occurrence of [x] remains after reduction: the values
   assigned to [r] do not depend on it. [sim] used to require the
   ill-typed equality [x{1} = x{2}], leaving the goal [0 = true]; it
   now drops [x] and closes the goal. *)
module M1 = {
  proc f() : int = {
    var x : int;
    var r : int;
    x <- 0;
    r <- (x, 1).`2;
    return r;
  }
}.

module M2 = {
  proc f() : int = {
    var x : bool;
    var r : int;
    x <- true;
    r <- let z = (x, 1) in z.`2;
    return r;
  }
}.

lemma L : equiv [M1.f ~ M2.f : true ==> ={res}].
proof. by proc; sim. qed.

(* -------------------------------------------------------------------- *)
(* Here the values do depend on [y], of type [int * int] on the left and
   [bool * int] on the right: the conversion must not identify the two
   variables [y], so [sim] cannot relate the assignments to [r] (both
   equivalences are false). Dropping [y] from the required equalities
   without comparing the types of the variables in the conversion would
   make [sim] prove [L1]. *)
module N1 = {
  proc f() : int = {
    var y : int * int;
    var r : int;
    y <- (0, 1);
    r <- let z = y in z.`2;
    return r;
  }

  proc g() : int = {
    var y : int * int;
    var r : int;
    y <- (0, 1);
    r <- y.`2;
    return r;
  }
}.

module N2 = {
  proc f() : int = {
    var y : bool * int;
    var r : int;
    y <- (true, 2);
    r <- y.`2;
    return r;
  }
}.

lemma L1 : equiv [N1.f ~ N2.f : true ==> ={res}].
proof.
proc.
fail by sim.
abort.

lemma L2 : equiv [N1.g ~ N2.f : true ==> ={res}].
proof.
proc.
fail by sim.
abort.

(* -------------------------------------------------------------------- *)
(* With a post-condition, [sim] infers the equalities to preserve from
   it: [G.a{1}.`2 = G.b{2}.`2] must not give [G.a{1} = G.b{2}], which is
   ill-typed ([int * int] against [bool * int]). [sim] now fails to infer
   the equalities, and the goal is proved by hand. *)
module G = { var a : int * int var b : bool * int }.

module P1 = {
  proc p () : unit = { G.a <- (G.a.`1, G.a.`2 + 1); }
}.

module P2 = {
  proc p () : unit = { G.b <- (G.b.`1, G.b.`2 + 1); }
}.

lemma L3 :
  equiv [P1.p ~ P2.p : G.a{1}.`2 = G.b{2}.`2 ==> G.a{1}.`2 = G.b{2}.`2].
proof.
proc.
fail sim.
by auto => /> &1 &2 ->.
qed.
