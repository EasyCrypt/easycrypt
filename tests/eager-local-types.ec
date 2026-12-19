(* -------------------------------------------------------------------- *)
(* The eager rules move a statement across the code of two procedures,  *)
(* or exchange code and predicates between their memories. A local      *)
(* variable may have the same name and different types in the two      *)
(* procedures: the premises must stay well typed.                      *)
(* -------------------------------------------------------------------- *)
require import AllCore.

module G = { var a, b, k, n : int }.

(* -------------------------------------------------------------------- *)
(* [eager if]: the moved statement [r <- y.`2] uses [y], an            *)
(* [int * int] on the left and a [bool * int] on the right.             *)
module I1 = {
  proc p () : int = {
    var y : int * int; var r, s;
    y <- (0, 7); s <- 0; r <- y.`2; if (true) { s <- 1; } return r + s;
  }
}.

module I2 = {
  proc p () : int = {
    var y : bool * int; var r, s;
    y <- (true, 7); s <- 0; if (true) { s <- 1; } r <- y.`2; return r + s;
  }
}.

lemma eager_if_types : equiv [I1.p ~ I2.p : true ==> ={res}].
proof.
proc.
seq 2 2 : (y{1} = (0, 7) /\ y{2} = (true, 7)); first by auto.
fail eager if.
abort.

(* -------------------------------------------------------------------- *)
(* [eager seq]: the moved statement uses [y] with different types.      *)
lemma eager_seq_stmt_types : equiv [I1.p ~ I2.p : true ==> ={res}].
proof.
proc.
seq 2 2 : (y{1} = (0, 7) /\ y{2} = (true, 7)); first by auto.
fail eager seq 0 0 : r <- y.`2; : (true).
abort.

(* [eager seq]: [R1] is used with a right memory on the left, and       *)
(* mentions [t{1}], an [int] on the left and a [bool] on the right.     *)
module S1 = {
  proc p () : unit = { var t : int; G.a <- 0; t <- 0; G.b <- t; }
}.

module S2 = {
  proc p () : unit = { var t : bool; t <- true; G.b <- 1; G.a <- 0; }
}.

lemma eager_seq_rel_types : equiv [S1.p ~ S2.p : true ==> ={G.b}].
proof.
proc.
fail eager seq 1 1 : G.a <- 0; : (t{1} = 1).
abort.

(* -------------------------------------------------------------------- *)
(* [eager while] exchanges the loop bodies between the two memories:    *)
(* [t] is an [int] on the left and a [bool] on the right.               *)
module W1 = {
  proc p () : int = {
    var t : int;
    G.k <- G.k + 1; while (G.n < 3) { t <- G.n; G.n <- t + 1; } return G.k;
  }
}.

module W2 = {
  proc p () : int = {
    var t : bool;
    while (G.n < 3) { t <- true; G.n <- G.n + 1; } G.k <- G.k + 1; return G.k;
  }
}.

lemma eager_while_types : equiv [W1.p ~ W2.p : ={G.n, G.k} ==> ={res}].
proof.
proc.
fail eager while (={G.n, G.k}).
abort.

(* [eager while]: the invariant mentions a local of the left program    *)
(* only, the equalities [={I.1}] cannot be stated on the right.        *)
module W3 = {
  proc p () : int = {
    var u : int;
    u <- 0; G.k <- G.k + 1; while (G.n < 3) { G.n <- G.n + 1; } return G.k;
  }
}.

module W4 = {
  proc p () : int = {
    while (G.n < 3) { G.n <- G.n + 1; } G.k <- G.k + 1; return G.k;
  }
}.

lemma eager_while_missing : equiv [W3.p ~ W4.p : ={G.n, G.k} ==> ={res}].
proof.
proc.
seq 1 0 : (={G.n, G.k} /\ u{1} = 0); first by auto.
fail eager while (={G.n, G.k} /\ u{1} = 0).
abort.

(* -------------------------------------------------------------------- *)
(* Positive controls: the same locals with the same types.              *)
module P1 = {
  proc p () : int = { var x : int; x <- 0; G.a <- G.a + 1; G.b <- x; return G.b; }
}.

module P2 = {
  proc p () : int = { var x : int; G.a <- G.a + 1; G.b <- 0; x <- 0; return G.b; }
}.

lemma eager_seq_ok : equiv [P1.p ~ P2.p : ={G.a} ==> ={res}].
proof.
proc.
eager seq 1 1 : x <- 0; : (={G.a, x}).
- by auto.
- by auto.
- by auto.
- by auto.
qed.

module P5 = {
  proc p () : int = {
    var y : int * int; var r, s;
    y <- (0, 7); s <- 0; r <- y.`2; if (true) { s <- 1; } return r + s;
  }
}.

module P6 = {
  proc p () : int = {
    var y : int * int; var r, s;
    y <- (1, 7); s <- 0; if (true) { s <- 1; } r <- y.`2; return r + s;
  }
}.

lemma eager_if_ok : equiv [P5.p ~ P6.p : true ==> ={res}].
proof.
proc.
seq 2 2 : (y{1} = (0, 7) /\ y{2} = (1, 7)); first by auto.
eager if.
- trivial.
- by move=> &2 b; wp; skip.
- by wp; skip => &1 &2 [[-> ->] _].
- by wp; skip => &1 &2 [_ /=].
qed.

module P3 = {
  proc p () : int = {
    var t : int;
    G.k <- G.k + 1; while (G.n < 3) { t <- G.n; G.n <- t + 1; } return G.k;
  }
}.

module P4 = {
  proc p () : int = {
    var t : int;
    while (G.n < 3) { t <- G.n; G.n <- t + 1; } G.k <- G.k + 1; return G.k;
  }
}.

lemma eager_while_ok : equiv [P3.p ~ P4.p : ={G.n, G.k} ==> ={res}].
proof.
proc.
eager while (={G.n, G.k}).
- by move=> &1 &2 [-> ->].
- by auto.
- by move=> &2 b; auto.
- by auto.
- by auto.
- by auto.
qed.
