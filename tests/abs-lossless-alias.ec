(* -------------------------------------------------------------------- *)
(* The rules for abstract procedures that ask for the losslessness of   *)
(* the adversary ([proc] on a phoare/islossless goal, [proc bad P Q]    *)
(* for up-to-bad equivalences) must state it on the procedure that is   *)
(* executed: here [N(A).b] is an alias of [A(O).a], not of [A(O).b].    *)
(* -------------------------------------------------------------------- *)
require import AllCore.

module type OT = { proc o () : unit }.

module type AT (O : OT) = { proc a () : unit  proc b () : unit }.

module O : OT = { proc o () = {} }.

module N (A : AT) = { proc b = A(O).a }.

section.
declare module A <: AT {-O}.

declare axiom A_a_ll : forall (O <: OT {-A}), islossless O.o => islossless A(O).a.
declare axiom A_b_ll : forall (O <: OT {-A}), islossless O.o => islossless A(O).b.

(* The losslessness of [A(O).b] says nothing about [N(A).b]. *)
lemma bad : islossless N(A).b.
proof.
proc true => //.
fail exact A_b_ll.
abort.

lemma good : islossless N(A).b.
proof.
proc true => //.
+ exact A_a_ll.
by proc.
qed.

(* Same for the up-to-bad rule. *)
lemma bad_upto : equiv[N(A).b ~ N(A).b : ={glob A} ==> ={glob A}].
proof.
proc false true true; 1,2: by [].
fail exact A_b_ll.
abort.

lemma good_upto : equiv[N(A).b ~ N(A).b : ={glob A} ==> ={glob A}].
proof.
proc false true true; 1,2: by [].
+ exact A_a_ll.
abort.
end section.
