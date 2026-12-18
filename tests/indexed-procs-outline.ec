(* [outline] to a procedure with index parameters.

   The procedure is named with its indices, [M.f[:e]]: its body is
   instantiated at these indices before being matched against the code,
   and the outlined call names the same instance.  The indices are not
   inferred from the code. *)

require import AllCore IArray.

module O = { var c : int }.

module N = {
  proc f {n} (t : int array<:n>) : int array<:n> = {
    var r;

    r <- t;
    O.c <- O.c + n;
    return r;
  }

  proc h {n} (x : int) : int = {
    O.c <- O.c + x;
    return x + n;
  }

  (* [f] at [3], inlined *)
  proc g (t : int array<:3>) : int array<:3> = {
    var r;

    r <- t;
    O.c <- O.c + 3;
    t <- r;
    return t;
  }

  (* [f] at [k], inlined *)
  proc g2 {k} (t : int array<:k>) : int array<:k> = {
    var r;

    r <- t;
    O.c <- O.c + k;
    t <- r;
    return t;
  }

  (* [h] at [k + 1], inlined *)
  proc g3 {k} (x : int) : int = {
    var y;

    O.c <- O.c + (x + 1);
    y <- (x + 1) + (k + 1);
    return y;
  }

  (* a call to [f] at [k] *)
  proc g4 {k} (t : int array<:k>) : int array<:k> = {
    t <@ f(t);
    O.c <- O.c + 1;
    return t;
  }
}.

(* -------------------------------------------------------------------- *)
lemma g_f : equiv [N.g ~ N.g : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
(* the indices are mandatory *)
expect fail "invalid index application for `N.f': 1 index argument(s) expected, 0 given"
outline {1} [1 .. 3] N.f.
(* the body at [4] differs from the code by the index only *)
fail outline {1} [1 .. 3] N.f[:4].
outline {1} [1 .. 3] N.f[:3].
outline {2} [1 .. 3] N.f[:3].
by sim.
qed.

lemma g2_f {k} : equiv [N.g2[:k] ~ N.g2[:k] : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
fail outline {1} [1 .. 3] N.f[:k + 1].
outline {1} [1 .. 3] N.f[:k].
(* the outlined call names the instance [N.f[:k]] *)
inline {1} N.f; auto.
qed.

lemma g2_f' {k} : equiv [N.g2[:k] ~ N.g2[:k] : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
outline {1} [1 .. 3] N.f[:k].
outline {2} [1 .. 3] N.f[:k].
by call (: ={O.c}); [1: by sim].
qed.

(* an index in an expression of the body *)
lemma g3_h {k} : equiv [N.g3[:k] ~ N.g3[:k] : ={x, O.c} ==> ={res, O.c}].
proof.
proc.
expect fail "Outline: expressions not in sync\nk ~ k + 1."
outline {1} [1 .. 2] N.h[:k].
outline {1} [1 .. 2] N.h[:k + 1].
outline {2} [1 .. 2] N.h[:k + 1].
by sim.
qed.

(* the alias variant *)
lemma g_f_alias : equiv [N.g ~ N.g : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
fail outline {1} [1 .. 2] ~ N.f[:2].
outline {1} [1 .. 2] ~ N.f[:3].
by inline *; auto.
qed.

(* the variant with a statement, with calls to an indexed procedure *)
lemma g4_stmt {k} : equiv [N.g4[:k] ~ N.g4[:k] : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
outline {1} [1 .. 2] by { t <@ N.f[:k](t); O.c <- O.c + 1; }.
outline {2} [1 .. 2] by { O.c <- O.c + k; O.c <- O.c + 1; }.
by inline *; auto.
qed.

lemma g4_stmt_bad {k} : equiv [N.g4[:k] ~ N.g4[:k] : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
fail outline {1} [1 .. 2] by { O.c <- O.c + (k + 1); O.c <- O.c + 1; }.
abort.

(* -------------------------------------------------------------------- *)
(* a procedure of a functor application *)
module type T = { proc p () : unit }.

module F (X : T) = {
  proc f {n} (x : int) : int = {
    X.p();
    O.c <- O.c + n;
    return x;
  }
}.

module P = { proc p () = { O.c <- O.c + 1; } }.

module M = {
  proc g {k} (x : int) : int = {
    P.p();
    O.c <- O.c + (k + 1);
    x <- x;
    return x;
  }
}.

lemma g_F {k} : equiv [M.g[:k] ~ M.g[:k] : ={x, O.c} ==> ={res, O.c}].
proof.
proc.
fail outline {1} [1 .. 3] F(P).f[:k].
outline {1} [1 .. 3] F(P).f[:k + 1].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* calls in the body: equal indices written differently *)
module N2 = {
  proc w {n} (t : int array<:n + 1>) : int array<:n + 1> = {
    t <@ N.f(t);
    return t;
  }

  proc g {k} (t : int array<:1 + k>) : int array<:1 + k> = {
    t <@ N.f[:1 + k](t);
    return t;
  }
}.

lemma N2_g {k} : equiv [N2.g[:k] ~ N2.g[:k] : ={t, O.c} ==> ={res, O.c}].
proof.
proc.
fail outline {1} 1 ~ N2.w[:k + 1].
outline {1} 1 ~ N2.w[:k].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* all the indices must be given *)
module N3 = {
  proc p {n m} (x : int) : int = {
    O.c <- O.c + n;
    return x + m;
  }

  proc g (x : int) : int = {
    var y;

    O.c <- O.c + 2;
    y <- x + 3;
    return y;
  }
}.

lemma N3_g : equiv [N3.g ~ N3.g : ={x, O.c} ==> ={res, O.c}].
proof.
proc.
expect fail "outline: cannot infer all the indices of the procedure"
outline {1} [1 .. 2] N3.p[:n = 2].
outline {1} [1 .. 2] N3.p[:m = 3, n = 2].
outline {2} [1 .. 2] N3.p[:2, 3].
by sim.
qed.
