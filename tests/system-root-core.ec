(* -------------------------------------------------------------------- *)
(* The theories of the system library are bound under their own root:
   a user theory with the name of a system theory that is not loaded
   is not taken for it, by the reduction, the SMT translation or the
   tactics that refer to system operators. *)

(* -------------------------------------------------------------------- *)
theory CoreInt.
  op lt (x y : int) : bool = true.
end CoreInt.

lemma L1 : CoreInt.lt 1 0.
proof. by delta. qed.

lemma L2 : !CoreInt.lt 1 0.
proof.
fail by simplify.
abort.

(* -------------------------------------------------------------------- *)
module M = { proc main() = {} }.

theory CoreReal.
  op le (r1 r2 : real) = false.
end CoreReal.

abbrev (<=) = CoreReal.le.

lemma L3 &m : Pr[M.main() @ &m : true] <= Pr[M.main() @ &m : true].
proof.
fail rewrite Pr[mu_sub].
abort.
