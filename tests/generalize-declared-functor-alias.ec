(* A global alias of a DECLARED module, or of an application of one, is
   expanded when its section is closed: references to it become
   references to the generalized (abstract) module.  [end section]
   used to fail with an assertion in [EcSubst.add_moddef]. *)
require import AllCore.

module type T = { proc p () : unit }.
module type FT (O : T) = { proc q () : unit }.

module K0 : T = { proc p () = {} }.

section.
declare module B <: FT.

module BK  = B(K0).
module BK2 = BK.
module BB  = B.

(* The alias is as declared as its target: a global module, or a global
   operator, cannot depend on it (it would refer to an unbound module
   once the section is closed). *)
expect fail "module D cannot depend on declared module BK"
module D = { proc r () = { BK.q(); } }.

expect fail "operator o cannot depend on declared module B"
op o : glob BK -> int.

local module LD = { proc r () = { BK2.q(); } }.

lemma L : equiv [BK.q ~ B(K0).q : ={glob B} ==> ={res, glob B}].
proof. by sim. qed.

lemma L' : equiv [BK2.q ~ BK.q : ={glob BK} ==> ={glob B}].
proof. by conseq L. qed.

lemma LB : equiv [BB(K0).q ~ BK.q : ={glob B} ==> ={glob B}].
proof. by sim. qed.

local lemma LL : equiv [LD.r ~ BK.q : ={glob B} ==> ={glob B}].
proof. by proc *; inline {1} 1; call L. qed.

end section.

expect "
lemma L:
  forall (B(O : T) <: FT),
    equiv[ B(K0).q  ~ B(K0).q :
            (glob B){1} = (glob B){2} ==>
            res{1} = res{2} /\\ (glob B){1} = (glob B){2}].
" by print axiom L.

module C (O : T) = {
  var x : int

  proc q () = { O.p(); x <- x + 1; }
}.

lemma L2 : equiv [C(K0).q ~ C(K0).q : ={glob C} ==> ={res, glob C}].
proof. exact (L C). qed.

lemma L2' : equiv [C(K0).q ~ C(K0).q : ={glob C} ==> ={glob C}].
proof. exact (L' C). qed.
