(* Clones MPoly over an abstract integral domain in two variables, uses
   the ring structure MPolyRing, and applies the Schwartz-Zippel lemma to
   the polynomial x * y + 1 on a finite set S of coefficients. *)
require import AllCore Distr DList List Ring StdOrder.
require MPoly.

type t.

clone Ring.ComRing as D with type t <= t.
clone Ring.IDomainMixin as DM with type t <= t, theory R <= D.

clone MPoly.MPoly as P with
  type coeff <- t,
  type var_t <- bool,
  theory IDCoeff <- D,
  theory CoeffDom <- DM,
  op vars <- [true; false]
proof VarEnum.enum_spec by case.

import P P.BigCf.

(* The polynomial x * y + 1 and its size: its total degree is 2, so
   deg xy1 <= 3, as Poly.deg counts sizes. *)
op xy1 = polyD (polyM (polyX true) (polyX false)) (polyC D.oner).

lemma xy1_deg : deg xy1 <= 3.
proof.
apply (IntOrder.ler_trans _ _ _ (degD _ _)); rewrite degC D.oner_neq0 /=.
have := degM_le (polyX true) (polyX false) (polyX_wf true) (polyX_wf false).
by rewrite !polyX_neq0 /= !degX /#.
qed.

lemma xy1_neq0 : xy1 <> poly0.
proof.
apply/negP=> h; have := congr1 (fun e => coeff e monom1) _ _ h.
rewrite /= poly0E /xy1 polyDE /polyC coeff_single /= polyME.
rewrite (fsum_on _ [monomX true]) //.
+ by move=> m; rewrite /polyX coeff_single; case: (monomX true = m).
rewrite BCA.big_seq1 /= (fsum_on _ [monomX false]) //.
+ by move=> m; rewrite /polyX coeff_single; case: (monomX false = m).
rewrite BCA.big_seq1 /= /kron.
have -> : monomM (monomX true) (monomX false) <> monom1.
+ apply/negP=> /(congr1 exponent); rewrite exponentM !exponentX exponent1.
  by move/(congr1 (fun (f : bool -> int) => f true)).
by rewrite /= D.mulr0 D.mulr0 D.add0r D.oner_neq0.
qed.

(* The ring structure: MPolyRing is a commutative ring, so its lemmas
   apply to well-formed polynomials. *)
lemma mpoly_square (a b : mpoly) :
  mpolyM (mpolyD a b) (mpolyD a b) =
  mpolyD (mpolyM a (mpolyD a b)) (mpolyM b (mpolyD a b)).
proof. by rewrite MPolyRing.mulrDl. qed.

(* Schwartz-Zippel: on a uniform point of S^2, x * y + 1 vanishes with
   probability at most 2 / |S|. *)
lemma xy1_sz (S : t list) : S <> [] =>
  mu (dlist (duniform S) 2) (fun xs => peval_on [true; false] xy1 (assign [true; false] xs) = D.zeror)
  <= 2%r / (size (undup S))%r.
proof.
move=> nz_S.
have h := schwartz_zippel_on S [true; false] xy1 nz_S _ _ _ xy1_neq0 => //.
+ by move=> m u _; case: u.
+ exact polyD_wf.
apply (RealOrder.ler_trans _ _ _ h); apply RealOrder.ler_wpmul2r.
+ by apply RealOrder.invr_ge0; rewrite Real.le_fromint size_ge0.
by rewrite Real.le_fromint; have := xy1_deg; smt().
qed.
