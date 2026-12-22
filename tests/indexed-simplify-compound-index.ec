(* An index of a simplification rule outside the affine fragment is
   checked once its variables are bound elsewhere in the pattern. *)
require import AllCore IArray.

op initw {k n} (f : int -> bool) : bool array<:k * n> = offun f.

lemma get_initw {k n} (f : int -> bool) i :
  0 <= i < k * n => (initw[:k, n] f).[i] = f i.
proof. by move=> hi; rewrite /initw offunE. qed.

hint simplify get_initw.

lemma t1 (f : int -> bool) : (initw[:8, 4] f).[3] = f 3.
proof. by simplify. qed.

op d {k n m} : int.

axiom dE {k n} : d[:k, n, k * n + 1] = 0.

hint simplify dE.

lemma t3 : d[:3, 4, 13] = 0.
proof. by simplify. qed.

lemma t4 {n} : d[:2, n, n + n + 1] = 0.
proof. by simplify. qed.

fail lemma t5 : d[:3, 4, 12] = 0 by simplify.
