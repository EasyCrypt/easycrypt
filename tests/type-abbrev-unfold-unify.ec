(* Two instances of a type abbreviation with distinct arguments are
   unified by unfolding when the arguments do not unify. *)
require import AllCore IArray.

type {k n} warray = bool array<:k * n>.

op w1 : warray<:32, 8>.
op w2 : warray<:64, 4>.

lemma eq_w : w1 = w2 => w2 = w1.
proof. by move=> ->. qed.

op cast {n} (w : warray<:64, n>) : warray<:32, 2 * n> = w.

op size {k n} (w : warray<:k, n>) = k.

lemma size_w2 : size w2 = 64.
proof. by []. qed.

type 'a phantom = int.

op p1 : bool phantom.
op p2 : int phantom.

lemma eq_p : p1 = p2 => p2 = p1.
proof. by move=> ->. qed.
