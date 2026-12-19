(* -------------------------------------------------------------------- *)
(* `rewrite equiv` without `(args :@ lv)` reuses the arguments and the  *)
(* left-value of the rewritten call: the two procedures must agree on   *)
(* their signatures.                                                    *)
require import AllCore.

(* -------------------------------------------------------------------- *)
module M = {
  proc f(x : int) : int = { return 0; }
  proc h() : int = { return 0; }
  proc p(z : int * int) : int = { return 0; }
}.

module N = {
  proc f(x : int) : int = { return 0; }
  proc g(x : bool) : int = { return 0; }
  proc k(x : int) : int = { return 0; }
  proc l(x : int, y : int) : int = { return 0; }
  proc r(x : int) : bool = { return true; }
}.

equiv ff : M.f ~ N.f : true ==> ={res} by proc; auto.
equiv fg : M.f ~ N.g : true ==> ={res} by proc; auto.
equiv gf : N.g ~ M.f : true ==> ={res} by proc; auto.
equiv hk : M.h ~ N.k : true ==> ={res} by proc; auto.
equiv fl : M.f ~ N.l : true ==> ={res} by proc; auto.
equiv fr : M.f ~ N.r : true ==> true   by proc; auto.
equiv pl : M.p ~ N.l : true ==> ={res} by proc; auto.

module A = {
  proc f() : int = { var r; r <@ M.f(3); return r; }
  proc h() : int = { var r; r <@ M.h(); return r; }
  proc p() : int = { var r; r <@ M.p((1, 2)); return r; }
  proc n() : int = { M.f(3); return 0; }
}.

(* -------------------------------------------------------------------- *)
(* Equal signatures                                                     *)
equiv test_eq : A.f ~ A.f : true ==> ={res}.
proof.
proc; rewrite equiv[{1} 1 ff].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Argument type: int vs bool                                           *)
equiv test_argty : A.f ~ A.f : true ==> ={res}.
proof.
proc.
fail rewrite equiv[{1} 1 fg].
rewrite equiv[{1} 1 fg (true :@ r)].
by inline *; auto.
qed.

(* Same, side {2}, right-to-left *)
equiv test_argty_right : A.f ~ A.f : true ==> ={res}.
proof.
proc.
fail rewrite equiv[{2} 1 -gf].
rewrite equiv[{2} 1 -gf (false :@ r)].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Arity: 0 vs 1                                                        *)
equiv test_arity01 : A.h ~ A.h : true ==> ={res}.
proof.
proc.
fail rewrite equiv[{1} 1 hk].
rewrite equiv[{1} 1 hk (3 :@ r)].
by inline *; auto.
qed.

(* Arity: 1 vs 2                                                        *)
equiv test_arity12 : A.f ~ A.f : true ==> ={res}.
proof.
proc.
fail rewrite equiv[{1} 1 fl].
rewrite equiv[{1} 1 fl (3, 4 :@ r)].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Return type: int vs bool                                             *)
equiv test_retty : A.f ~ A.f : true ==> true.
proof.
proc.
fail rewrite equiv[{1} 1 fr].
rewrite equiv[{1} 1 fr (3)].
by inline *; auto.
qed.

(* No left-value: the return type of the new procedure does not matter *)
equiv test_retty_nolv : A.n ~ A.n : true ==> ={res}.
proof.
proc.
rewrite equiv[{1} 1 fr].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* One tuple argument vs two arguments of the same types: accepted      *)
equiv test_tuple : A.p ~ A.p : true ==> ={res}.
proof.
proc; rewrite equiv[{1} 1 pl].
by inline *; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Abstract procedures                                                  *)
module type T = { proc f(x : int) : int }.
module type U = { proc g(x : bool) : int }.

module B (O : T) = {
  proc main() : int = { var r; r <@ O.f(3); return r; }
}.

section.
declare module O <: T.
declare module P <: U {-O}.

equiv OO : O.f ~ O.f : ={arg, glob O} ==> ={res, glob O}.
proof. by proc true. qed.

declare axiom OP : equiv[O.f ~ P.g : true ==> ={res}].

equiv test_abs : B(O).main ~ B(O).main : ={glob O} ==> ={res, glob O}.
proof.
proc; rewrite equiv[{1} 1 OO].
by sim.
qed.

equiv test_abs_sig : B(O).main ~ B(O).main : ={glob O} ==> true.
proof.
proc.
fail rewrite equiv[{1} 1 OP].
abort.
end section.
