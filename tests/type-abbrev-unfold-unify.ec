(* Two instances of a type abbreviation with distinct arguments are
   unified by unfolding when the arguments do not unify. *)
require import AllCore List.

type 'a phantom = int.

op p1 : bool phantom.
op p2 : int phantom.

lemma eq_p : p1 = p2 => p2 = p1.
proof. by move=> ->. qed.

op cast (x : bool phantom) : int phantom = x.

type ('a, 'b) fst = 'a.

op q1 : (int, bool) fst.
op q2 : (int, int) fst.

lemma eq_q : q1 = q2 => q2 = q1.
proof. by move=> ->. qed.

fail op q3 (x : (int, bool) fst) : (bool, bool) fst = x.

type 'a cst = bool list.

op c (x : int cst) : bool cst = x.

(* Unifiable arguments are still unified. *)
op inst ['a] (x : 'a phantom) : 'a phantom = x.
op ip : bool phantom = inst p1.

(* A failed argument-wise attempt does not instantiate 'u. *)
type ('a, 'b) g = int.

op h ['u] : ('u, int) g * 'u.
op hi : (bool, bool) g * int = h.

(* Distinct instances of an abstract type or of a datatype. *)
type 'a abs.

op a1 : bool abs.
op a2 : int abs.

fail lemma eq_a : a1 = a2.

type 'a dt = [D of int].

op d1 : bool dt.
op d2 : int dt.

fail lemma eq_d : d1 = d2.

fail op cast_d (x : bool dt) : int dt = x.

(* An abbreviation unfolding to distinct instances of an abstract type. *)
type 'a w = 'a abs.

op w1 : bool w.
op w2 : int w.

fail lemma eq_w : w1 = w2.
