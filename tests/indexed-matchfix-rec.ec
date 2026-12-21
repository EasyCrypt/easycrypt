(* The recursive occurrence of an indexed matchfix operator carries the
   indices of the operator: unfolding it twice at an instance must
   instantiate the inner call at the same instance. *)

require import AllCore.

type {n} 'a ivec = [ INil | ICons of 'a & 'a ivec<:n> ].

op len {n} ['a] (v : 'a ivec<:n>) : int =
  with v = INil      => 0
  with v = ICons _ w => 1 + len w.

op lenn {n} ['a] (v : 'a ivec<:n>) : int =
  with v = INil      => n
  with v = ICons _ w => lenn w.

lemma len2 : len[:3] (ICons 1 (ICons 2 INil)) = 2.
proof. by []. qed.

lemma len2_cbv : len[:3] (ICons 1 (ICons 2 INil)) = 2.
proof. by cbv. qed.

lemma lenn1 : lenn[:3] (ICons 1 INil) = 3.
proof. by []. qed.

lemma lenn2 {k} (x y : int) : lenn[:k] (ICons x (ICons y INil)) = k.
proof. by []. qed.

lemma len_cons {k} (x : int) (w : int ivec<:k>) : len (ICons x w) = 1 + len w.
proof. by []. qed.
