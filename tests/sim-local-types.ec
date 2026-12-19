(* Locals with the same name and different types in the two procedures. *)
require import AllCore.

(* -------------------------------------------------------------------- *)
(* The values assigned to [r] do not depend on [x]. *)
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
(* The values assigned to [r] depend on [y]: both equivalences are false. *)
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
(* [sim] must not infer the ill-typed equality [G.a{1} = G.b{2}]. *)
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
