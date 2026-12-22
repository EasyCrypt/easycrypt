(* Rewriting with a lemma whose indices are still unification variables
   while an indexed simplification rule is active. *)
require import AllCore IArray.

op sub {n k} ['a] (a : 'a array<:n>) (i : int) : 'a array<:k> =
  offun (fun j => a.[i + j]).

op cst {n} ['a] (x : 'a) : 'a array<:n> = offun (fun _ => x).

lemma get_subE {n k} ['a] (a : 'a array<:n>) i j :
  0 <= j < k => (sub[:n, k] a i).[j] = a.[i + j].
proof. by move=> hj; rewrite /sub offunE. qed.

lemma get_cstE {n} ['a] (x : 'a) j :
  0 <= j < n => (cst[:n] x).[j] = x.
proof. by move=> hj; rewrite /cst offunE. qed.

hint simplify get_subE, get_cstE.

lemma L {n k} ['a] (x : 'a) i j :
  0 <= j < k => 0 <= i + j < n => (sub[:n, k] (cst[:n] x) i).[j] = x.
proof. by move=> hj hij; rewrite !get_subE // get_cstE. qed.
