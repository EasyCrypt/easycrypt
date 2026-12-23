(* Multivariate polynomials over a commutative ring, in finitely many
   variables, as finite maps from monomials to nonzero coefficients.
   MPolyComRing defines the polynomials, their ring operations, size
   and evaluation, and the commutative ring MPolyRing of well-formed
   polynomials. MPoly, over an integral domain, proves the
   Schwartz-Zippel lemma [schwartz_zippel_on]: a nonzero polynomial e in
   the variables vs vanishes at a point drawn uniformly from S^|vs|, for
   a finite nonempty set S of coefficients, with probability at most
   [(deg e - 1)%r / (size (undup S))%r].
   As in [Poly], [deg e] is one more than the total degree [tdeg e] of a
   nonzero polynomial, and 0 for the zero polynomial, and [peval e rho]
   takes the polynomial first.
   The univariate case is [Poly.mu_root_le]. *)
require import AllCore Distr DList DProd FMap FSet List StdBigop StdOrder Ring Bigalg.
require FinType Subtype Poly.

abstract theory MPolyComRing.
  type coeff.
  type var_t.

  clone import Ring.ComRing as Coeff with type t <= coeff.
  clone import BigComRing as BigCf with theory CR <- Coeff
    rename [theory] "BAdd" as "BCA" [theory] "BMul" as "BCM".

  (* The variables, enumerated by the duplicate-free list vars. *)
  op vars : var_t list.
  clone FinType.FinType as VarEnum with
    type t <- var_t,
    op enum <- vars.

  lemma vars_uniq : uniq vars.
  proof. exact VarEnum.enum_uniq. qed.

  lemma vars_complete (v : var_t) : v \in vars.
  proof. exact VarEnum.enumP. qed.

  (* An exponent vector is canonical under function equality. The subtype
     excludes negative exponents before a vector can be used as a map key. *)
  subtype monom = { a : var_t -> int | forall v, 0 <= a v }
    rename "to_monom", "exponent".
  realize inhabited by exists (fun _ => 0).

  op wf_monom (m : monom) = forall v, 0 <= exponent m v.
  lemma monom_wf m : wf_monom m.
  proof. exact (exponentP m). qed.

  op monom1 = to_monomd (fun _ => 0).
  op monomX (v : var_t) = to_monomd (fun u => b2i (u = v)).
  op monomM (m n : monom) = to_monomd (fun v => exponent m v + exponent n v).
  op monom_clear (v : var_t) (m : monom) =
    to_monomd (fun u => if u = v then 0 else exponent m u).

  lemma exponent1 : exponent monom1 = fun _ => 0.
  proof. by rewrite /monom1 to_monomdK. qed.

  lemma exponentX v : exponent (monomX v) = fun u => b2i (u = v).
  proof. by rewrite /monomX to_monomdK; smt(). qed.

  lemma exponentM m n : exponent (monomM m n) = fun v => exponent m v + exponent n v.
  proof. by rewrite /monomM to_monomdK; smt(exponentP). qed.

  lemma exponent_clear v m : exponent (monom_clear v m) = fun u => if u = v then 0 else exponent m u.
  proof. by rewrite /monom_clear to_monomdK; smt(exponentP). qed.

  lemma monomMC m n : monomM m n = monomM n m.
  proof. by rewrite /monomM; congr; apply fun_ext=> v; rewrite addzC. qed.

  (* Polynomials, as finite maps from monomials to nonzero coefficients. *)

  type poly = (monom, coeff) fmap.
  type term = monom * coeff.

  op coeff (e : poly) (m : monom) = odflt zeror e.[m].
  op wf_poly (e : poly) = forall m, m \in e => wf_monom m /\ coeff e m <> zeror.
  op normalize_poly (e : poly) = FMap.filter (fun _ c => c <> zeror) e.
  op poly0 : poly = empty.

  lemma poly0E m : coeff poly0 m = zeror.
  proof. by rewrite /coeff /poly0 emptyE. qed.

  lemma coeff_out e m : m \notin e => coeff e m = zeror.
  proof. by move/get_none=> hm; rewrite /coeff hm. qed.

  lemma normalize_coeff e m : coeff (normalize_poly e) m = coeff e m.
  proof. by rewrite /coeff /normalize_poly filterE; case e.[m]=> //= c; case (c = zeror). qed.

  lemma normalize_mem e m : m \in normalize_poly e <=> coeff e m <> zeror.
  proof.
    rewrite /normalize_poly /coeff mem_filter domE; case: e.[m]=> //= c.
  qed.

  lemma normalize_wf e : wf_poly (normalize_poly e).
  proof. by move=> m /normalize_mem hm; rewrite normalize_coeff monom_wf. qed.

  lemma wf_coeff_mem e m : wf_poly e => (m \in e <=> coeff e m <> zeror).
  proof. by move=> hw; split; [by move/hw=> [] | smt(coeff_out)]. qed.

  (* Statement: two well-formed polynomials with the same coefficient
     function are equal.
     Proof: extensionality on finite maps, using well-formedness to turn
     equal coefficients into equal domains. *)
  lemma poly_eq e f : wf_poly e => wf_poly f =>
    (forall m, coeff e m = coeff f m) => e = f.
  proof.
    move=> he hf h; apply fmap_eqP=> m.
    have := wf_coeff_mem e m he; have := wf_coeff_mem f m hf.
    by move: (h m); rewrite /coeff !domE; case e.[m]; case f.[m]=> /=; smt().
  qed.

  lemma normalize_id e : wf_poly e => normalize_poly e = e.
  proof. by move=> he; apply poly_eq; [exact normalize_wf | exact he | exact normalize_coeff]. qed.

  lemma zero_wf : wf_poly poly0.
  proof. by rewrite /wf_poly /poly0=> m; rewrite mem_empty. qed.

  (* Term lists: pairing each nonzero coefficient with its monomial, and
     collecting a term list back into a polynomial by summing
     coefficients that share a monomial. *)

  op keys (e : poly) = elems (fdom (normalize_poly e)).
  op terms (e : poly) : term list = map (fun m => (m, coeff e m)) (keys e).
  op keys_of (ts : term list) = oflist (map (fun (t : term) => t.`1) ts).
  op sum_coeff (ts : term list) (m : monom) =
    BCA.big (fun (t : term) => t.`1 = m) (fun (t : term) => t.`2) ts.
  op collect (ts : term list) : poly =
    normalize_poly (offsetmap (sum_coeff ts) (keys_of ts)).

  lemma keys_mem e m : m \in keys e <=> coeff e m <> zeror.
  proof. by rewrite /keys -memE mem_fdom normalize_mem. qed.

  lemma keys_uniq e : uniq (keys e).
  proof. exact uniq_elems. qed.

  lemma sum_coeff_out ts m : m \notin keys_of ts => sum_coeff ts m = zeror.
  proof.
    move=> hm; apply BCA.big1_seq=> t /= [he ht].
    have hin : m \in keys_of ts.
    + by rewrite /keys_of mem_oflist; apply/mapP; exists t; rewrite -he ht.
    by move: hm; rewrite hin.
  qed.

  lemma collect_coeff ts m : coeff (collect ts) m = sum_coeff ts m.
  proof.
    rewrite /collect normalize_coeff /coeff; case (m \in keys_of ts)=> hm.
    + by rewrite offsetmapT.
    by rewrite offsetmapN // sum_coeff_out.
  qed.

  lemma collect_wf ts : wf_poly (collect ts).
  proof. exact normalize_wf. qed.

  lemma collect_support ts m : m \in collect ts => m \in keys_of ts.
  proof. by move=> hm; have := wf_coeff_mem (collect ts) m (collect_wf ts);
    rewrite collect_coeff; smt(sum_coeff_out). qed.

  (* Ring operations on polynomials, defined through collect, and their
     well-formedness. *)

  op polyC (c : coeff) = collect [(monom1, c)].
  op polyX (v : var_t) = collect [(monomX v, oner)].
  op polyD (e f : poly) = collect (terms e ++ terms f).
  op polyZ (a : coeff) (e : poly) =
    collect (map (fun (t : term) => (t.`1, a * t.`2)) (terms e)).
  op polyN (e : poly) = polyZ ([-] oner) e.
  op polyM (e f : poly) =
    collect (allpairs (fun (t u : term) => (monomM t.`1 u.`1, t.`2 * u.`2)) (terms e) (terms f)).

  lemma polyC_wf c : wf_poly (polyC c).
  proof. exact collect_wf. qed.
  lemma polyX_wf v : wf_poly (polyX v).
  proof. exact collect_wf. qed.
  lemma polyD_wf e f : wf_poly (polyD e f).
  proof. exact collect_wf. qed.
  lemma polyZ_wf a e : wf_poly (polyZ a e).
  proof. exact collect_wf. qed.
  lemma polyN_wf e : wf_poly (polyN e).
  proof. exact polyZ_wf. qed.
  lemma polyM_wf e f : wf_poly (polyM e f).
  proof. exact collect_wf. qed.

  (* The total degree tdeg e of a polynomial, as the largest degree
     mdeg m among its monomials m, and its monotonicity under the ring
     operations. *)

  op mdeg (m : monom) = Bigint.BIA.big predT (exponent m) vars.
  op support_max (w : monom -> int) (e : poly) =
    foldr (fun m z => max (w m) z) 0 (keys e).
  op tdeg (e : poly) = support_max mdeg e.

  op meval (vs : var_t list) (rho : var_t -> coeff) (m : monom) =
    BCM.big predT (fun v => exp (rho v) (exponent m v)) vs.
  op peval_on (vs : var_t list) (e : poly) (rho : var_t -> coeff) =
    BCA.big predT (fun (t : term) => t.`2 * meval vs rho t.`1) (terms e).
  op peval (e : poly) (rho : var_t -> coeff) = peval_on vars e rho.


  lemma keys_normalize e : keys (normalize_poly e) = keys e.
  proof. by rewrite /keys normalize_id ?normalize_wf. qed.

  lemma terms_normalize e : terms (normalize_poly e) = terms e.
  proof.
    rewrite /terms keys_normalize; apply eq_in_map=> m _.
    by rewrite /= normalize_coeff.
  qed.

  lemma sum_coeff_terms e m : sum_coeff (terms e) m = coeff e m.
  proof.
    rewrite /sum_coeff /terms BCA.big_map /=.
    case (m \in keys e)=> hm.
    + rewrite (BCA.bigD1_cond _ _ _ m) ?keys_uniq //=.
      have hz : BCA.big (predI (fun t => t = m) (predC1 m)) (coeff e) (keys e)
           = zeror by apply BCA.big1; rewrite /predI /predC1; smt().
      by rewrite hz Coeff.addr0.
    have -> : coeff e m = zeror by smt(keys_mem).
    by apply BCA.big1_seq; smt().
  qed.

  lemma polyDE e f m : coeff (polyD e f) m = coeff e m + coeff f m.
  proof. by rewrite /polyD collect_coeff /sum_coeff BCA.big_cat -!/(sum_coeff _ _) !sum_coeff_terms. qed.

  lemma polyZE a e m : coeff (polyZ a e) m = a * coeff e m.
  proof.
    rewrite /polyZ collect_coeff -sum_coeff_terms /sum_coeff.
    by rewrite BCA.big_map /= BCA.mulr_sumr.
  qed.

  lemma polyNE e m : coeff (polyN e) m = [-] (coeff e m).
  proof. by rewrite /polyN polyZE Coeff.mulN1r. qed.

  lemma addpN e : polyD e (polyN e) = poly0.
  proof.
    apply poly_eq; [exact polyD_wf | exact zero_wf |].
    by move=> m; rewrite polyDE polyNE poly0E Coeff.addrN.
  qed.

  lemma support_max_le w e b : 0 <= b =>
    (forall m, m \in keys e => w m <= b) => support_max w e <= b.
  proof.
    rewrite /support_max; elim: (keys e)=> [|m s ih] hb hs //=.
    by have := hs m _; [by rewrite in_cons | have := ih hb _; smt(in_cons)].
  qed.

  lemma support_max_ge0 w e : 0 <= support_max w e.
  proof. by rewrite /support_max; elim: (keys e)=> // m s ih /=; smt(). qed.

  lemma support_max_ge w e m : m \in keys e => w m <= support_max w e.
  proof.
    rewrite /support_max; elim: (keys e)=> [|a s ih] //=.
    by smt().
  qed.

  (* Statement: for a nonempty key list and a nonnegative weight, some key
     attains the maximum weight support_max w e.
     Proof: induction on keys e, comparing the head's weight against the
     maximum already found for the tail. *)
  lemma support_max_at w e : keys e <> [] =>
    (forall m, 0 <= w m) => exists m, m \in keys e /\ w m = support_max w e.
  proof.
    rewrite /support_max; elim: (keys e)=> [|a s ih] // _ hw /=.
    case: (s = [])=> [->|hs].
    + by exists a; rewrite /=; smt().
    have [m [hm he]] := ih hs hw.
    by case (w a < w m)=> h; [exists m | exists a]; rewrite ?in_cons; smt().
  qed.

  lemma mdeg_ge0 m : 0 <= mdeg m.
  proof.
    rewrite /mdeg; elim: vars=> [|v vs ih].
    + by rewrite Bigint.BIA.big_nil.
    rewrite Bigint.BIA.big_consT; have := exponentP m v; smt().
  qed.

  lemma mdeg1 : mdeg monom1 = 0.
  proof. by rewrite /mdeg exponent1; apply Bigint.BIA.big1. qed.

  lemma mdegX v : mdeg (monomX v) = 1.
  proof.
    rewrite /mdeg exponentX (Bigint.BIA.bigD1 _ _ v) ?vars_uniq ?vars_complete //.
    have -> : Bigint.BIA.big (predC1 v) (fun u => b2i (u = v)) vars = 0
      by apply Bigint.BIA.big1; smt().
    by done.
  qed.

  lemma mdegM m n : mdeg (monomM m n) = mdeg m + mdeg n.
  proof. by rewrite /mdeg exponentM Bigint.BIA.big_split. qed.

  lemma mdeg_clear v m : mdeg (monom_clear v m) + exponent m v = mdeg m.
  proof.
    rewrite /mdeg exponent_clear !(Bigint.BIA.bigD1 _ _ v) ?vars_complete ?vars_uniq //=.
    rewrite addzC; congr.
    by apply Bigint.BIA.eq_bigr=> u; rewrite /predC1; smt().
  qed.

  lemma tdeg_ge0 e : 0 <= tdeg e.
  proof. exact support_max_ge0. qed.

  lemma tdeg_le e d : 0 <= d => (forall m, coeff e m <> zeror => mdeg m <= d) => tdeg e <= d.
  proof. by move=> hd hm; apply support_max_le=> // m /keys_mem; apply hm. qed.

  lemma tdeg_ge e m : coeff e m <> zeror => mdeg m <= tdeg e.
  proof. by move=> hm; apply support_max_ge; rewrite keys_mem. qed.

  lemma tdeg_normalize e : tdeg (normalize_poly e) = tdeg e.
  proof. by rewrite /tdeg /support_max keys_normalize. qed.

  lemma tdeg0 : tdeg poly0 = 0.
  proof.
    rewrite /tdeg /support_max.
    have -> : keys poly0 = [] by rewrite /keys /poly0 /normalize_poly filter_empty fdom0 elems_fset0.
    by done.
  qed.

  lemma coeff_single m c n : coeff (collect [(m, c)]) n = if m = n then c else zeror.
  proof. by rewrite collect_coeff /sum_coeff BCA.big_cons BCA.big_nil /=; case (m = n); rewrite ?Coeff.addr0. qed.

  lemma tdegC c : tdeg (polyC c) = 0.
  proof.
    have h := tdeg_ge0 (polyC c).
    have : tdeg (polyC c) <= 0.
    + apply tdeg_le=> // m; rewrite /polyC coeff_single.
      by case (monom1 = m)=> [<- _ | //]; rewrite mdeg1.
    by smt().
  qed.

  lemma tdegX v : tdeg (polyX v) = 1.
  proof.
    have h := tdeg_ge (polyX v) (monomX v) _.
    + by rewrite /polyX coeff_single /=; exact Coeff.oner_neq0.
    have : tdeg (polyX v) <= 1.
    + apply tdeg_le=> // m; rewrite /polyX coeff_single.
      by case (monomX v = m)=> [<- _ | //]; rewrite mdegX.
    by rewrite mdegX in h; smt().
  qed.

  lemma tdegD e f : tdeg (polyD e f) <= max (tdeg e) (tdeg f).
  proof.
    apply tdeg_le; first by smt(tdeg_ge0).
    by move=> m; rewrite polyDE; smt(tdeg_ge Coeff.add0r).
  qed.

  lemma tdegZ_le a e : tdeg (polyZ a e) <= tdeg e.
  proof.
    apply tdeg_le; first exact tdeg_ge0.
    by move=> m; rewrite polyZE; smt(tdeg_ge Coeff.mulr0).
  qed.

  (* Statement: negation does not change the total degree.
     Proof: tdegZ_le already gives one inequality; for the other, the
     keys of e and of polyN e coincide (polyNE), so every monomial
     of e appears in polyN e too. *)
  lemma tdegN e : tdeg (polyN e) = tdeg e.
  proof.
    have hp : perm_eq (keys (polyN e)) (keys e).
    + apply uniq_perm_eq; [exact keys_uniq | exact keys_uniq |].
      by move=> m; rewrite !keys_mem polyNE Coeff.oppr_eq0.
    have ha : tdeg (polyN e) <= tdeg e by apply tdegZ_le.
    have hb : tdeg e <= tdeg (polyN e).
    + apply support_max_le; first exact tdeg_ge0.
      by move=> m hm; apply support_max_ge; rewrite (perm_eq_mem _ _ hp).
    by apply IntOrder.ler_anti; rewrite ha hb.
  qed.

  (* Statement: tdeg (polyM e f) <= tdeg e + tdeg f.
     Proof: every monomial of polyM e f is a product monomM a b of a
     monomial a of e and a monomial b of f (collect_support, unfolding
     allpairs), and mdegM gives its degree as the sum of
     mdeg a and mdeg b, each bounded by tdeg e and tdeg f. *)
  lemma tdegM_le e f : tdeg (polyM e f) <= tdeg e + tdeg f.
  proof.
    apply tdeg_le; first by smt(tdeg_ge0).
    move=> m hm.
    have h : m \in polyM e f by rewrite wf_coeff_mem ?polyM_wf.
    move/collect_support: h; rewrite /keys_of mem_oflist.
    move/mapP=> [t [ht htm]].
    move/allpairsP: ht=> [[u v] [hu [hv ht]]]; subst t.
    move: hu hv; rewrite /terms /= => /mapP [a [ha he]] /mapP [b [hb hf]].
    rewrite htm /= he hf /= mdegM.
    by smt(support_max_ge).
  qed.

  (* The size of a polynomial, counted as Poly.deg counts univariate
     polynomials: 0 for a polynomial without monomials, and tdeg e + 1
     otherwise. A nonzero constant has size 1 and polyX v has size 2. *)
  op deg (e : poly) = if keys e = [] then 0 else tdeg e + 1.

  lemma keys_nil e : keys e = [] <=> forall m, coeff e m = zeror.
  proof.
    split=> [he m|hz]; first by have := keys_mem e m; rewrite he.
    by apply mem_eq0=> m; rewrite keys_mem hz.
  qed.

  lemma wf_keys_nil e : wf_poly e => (keys e = [] <=> e = poly0).
  proof.
    move=> hw; rewrite keys_nil; split=> [hz|-> m]; last exact poly0E.
    by apply poly_eq=> //; [exact zero_wf | move=> m; rewrite poly0E hz].
  qed.

  lemma tdeg_nil e : keys e = [] => tdeg e = 0.
  proof. by rewrite /tdeg /support_max => ->. qed.

  lemma deg_tdeg e : keys e <> [] => deg e = tdeg e + 1.
  proof. by rewrite /deg => ->. qed.

  (* Statement: the total degree is the size minus one, and 0 for a
     polynomial without monomials. *)
  lemma tdegE e : tdeg e = max 0 (deg e - 1).
  proof.
    case: (keys e = [])=> he; first by rewrite tdeg_nil // /deg he.
    by rewrite deg_tdeg //; have := tdeg_ge0 e; smt().
  qed.

  lemma deg_ge0 e : 0 <= deg e.
  proof. by rewrite /deg; case: (keys e = [])=> _ //; have := tdeg_ge0 e; smt(). qed.

  lemma deg_gt0 e : (0 < deg e) <=> keys e <> [].
  proof.
    case: (keys e = [])=> he; first by rewrite /deg he.
    by rewrite deg_tdeg //; have := tdeg_ge0 e; smt().
  qed.

  lemma deg0 : deg poly0 = 0.
  proof. by rewrite /deg (wf_keys_nil poly0 zero_wf). qed.

  lemma deg_eq0 e : wf_poly e => (deg e = 0 <=> e = poly0).
  proof.
    move=> hw; rewrite -(wf_keys_nil e hw); have := deg_gt0 e; have := deg_ge0 e.
    by smt().
  qed.

  lemma degC c : deg (polyC c) = if c = zeror then 0 else 1.
  proof.
    case: (c = zeror)=> [->|nz_c].
    + rewrite /deg; have -> // : keys (polyC zeror) = [].
      by apply/keys_nil=> m; rewrite /polyC coeff_single; case: (monom1 = m).
    have hk : keys (polyC c) <> [].
    + by apply/negP=> /keys_nil /(_ monom1); rewrite /polyC coeff_single.
    by rewrite deg_tdeg // tdegC.
  qed.

  lemma degX v : deg (polyX v) = 2.
  proof.
    have hk : keys (polyX v) <> [].
    + apply/negP=> /keys_nil /(_ (monomX v)); rewrite /polyX coeff_single /=.
      exact Coeff.oner_neq0.
    by rewrite deg_tdeg // tdegX.
  qed.

  lemma deg_normalize e : deg (normalize_poly e) = deg e.
  proof. by rewrite /deg keys_normalize tdeg_normalize. qed.

  lemma deg_gt e m : coeff e m <> zeror => mdeg m < deg e.
  proof.
    move=> hm; have hk : keys e <> [] by apply/negP=> /keys_nil /(_ m).
    by rewrite deg_tdeg //; have := tdeg_ge e m hm; smt().
  qed.

  lemma polyX_neq0 v : polyX v <> poly0.
  proof. by apply/negP=> h; have := degX v; rewrite h deg0. qed.

  (* Statement: deg (polyD e f) <= max (deg e) (deg f).
     Proof: a monomial of polyD e f is a monomial of e or of f (polyDE),
     so if polyD e f has a monomial then so does e or f, and tdegD bounds
     the total degree. *)
  lemma degD e f : deg (polyD e f) <= max (deg e) (deg f).
  proof.
    case: (keys (polyD e f) = [])=> hd; first by rewrite /deg hd; smt(deg_ge0).
    have [m hm] : exists m, coeff (polyD e f) m <> zeror.
    + by move: hd; rewrite keys_nil negb_forall.
    have hef : coeff e m <> zeror \/ coeff f m <> zeror.
    + case: (coeff e m = zeror)=> [he0|//]; right.
      by move: hm; rewrite polyDE he0 Coeff.add0r.
    have := tdegD e f; rewrite deg_tdeg // !tdegE.
    have := deg_gt0 e; have := deg_gt0 f; rewrite !keys_nil.
    by smt(deg_ge0).
  qed.

  lemma degZ_le a e : deg (polyZ a e) <= deg e.
  proof.
    case: (keys (polyZ a e) = [])=> hz; first by rewrite /deg hz deg_ge0.
    have [m hm] : exists m, coeff (polyZ a e) m <> zeror.
    + by move: hz; rewrite keys_nil negb_forall.
    have he : keys e <> [].
    + apply/negP=> he0; have h0 := iffLR _ _ (keys_nil e) he0 m.
      by move: hm; rewrite polyZE h0 Coeff.mulr0.
    by rewrite (deg_tdeg (polyZ a e)) // (deg_tdeg e) //; have := tdegZ_le a e; smt().
  qed.

  lemma degN e : deg (polyN e) = deg e.
  proof.
    have hk : keys (polyN e) = [] <=> keys e = [].
    + by rewrite !keys_nil; split=> h m; have := h m; rewrite polyNE Coeff.oppr_eq0.
    by rewrite /deg hk tdegN.
  qed.

  (* Statement: for nonzero well-formed e and f,
     deg (polyM e f) <= deg e + deg f - 1, as Poly.degM_le states for
     univariate polynomials.
     Proof: tdegM_le, after deg_tdeg on e and f. *)
  lemma degM_le e f : wf_poly e => wf_poly f => e <> poly0 => f <> poly0 =>
    deg (polyM e f) <= deg e + deg f - 1.
  proof.
    move=> hwe hwf nz_e nz_f.
    have he : keys e <> [] by rewrite wf_keys_nil.
    have hf : keys f <> [] by rewrite wf_keys_nil.
    rewrite (deg_tdeg e) // (deg_tdeg f) //.
    have := tdegM_le e f; have := tdeg_ge0 e; have := tdeg_ge0 f.
    by rewrite /deg; case: (keys (polyM e f) = [])=> _ /#.
  qed.

  (* Evaluation of polynomials and monomials at an assignment of the
     vars, and its compatibility with the ring operations. *)

  lemma peval_normalize e rho : peval (normalize_poly e) rho = peval e rho.
  proof. by rewrite /peval /peval_on terms_normalize. qed.

  lemma peval0 rho : peval poly0 rho = zeror.
  proof.
    rewrite /peval /peval_on /terms.
    have -> : keys poly0 = [] by rewrite /keys /poly0 /normalize_poly filter_empty fdom0 elems_fset0.
    by rewrite /= BCA.big_nil.
  qed.

  (* Statement: evaluating collect ts agrees with summing each term of ts
     directly, without first merging terms that share a monomial.
     Proof: rewrite both sides as sums over the distinct keys of ts
     (partition_big), using that collect sums exactly the terms with a
     given key and that terms outside keys_of ts contribute zero. *)
  lemma peval_collect vs rho ts :
    peval_on vs (collect ts) rho =
    BCA.big predT (fun (t : term) => t.`2 * meval vs rho t.`1) ts.
  proof.
    pose F m := coeff (collect ts) m * meval vs rho m.
    rewrite /peval_on /terms BCA.big_mapT /(\o) /= -/F.
    have hp : perm_eq (keys (collect ts))
      (filter (fun m => coeff (collect ts) m <> zeror) (elems (keys_of ts))).
    + apply uniq_perm_eq; first exact keys_uniq.
      - by rewrite filter_uniq uniq_elems.
      move=> m; rewrite keys_mem mem_filter -memE.
      by smt(collect_support collect_wf wf_coeff_mem).
    rewrite (BCA.eq_big_perm predT F _ _ hp) BCA.big_filter.
    rewrite -(BCA.big_eq_idm_filter _ F).
    + move=> m /= hm.
      have hz : coeff (collect ts) m = zeror by smt().
      by rewrite /F hz Coeff.mul0r.
    rewrite (BCA.partition_big (fun t : term => t.`1) predT predT _
      ts (elems (keys_of ts))) ?uniq_elems.
    + by move=> t ht _; rewrite -memE /keys_of mem_oflist;
      split=> //; apply/mapP; exists t.
    apply BCA.eq_bigr=> m _.
    rewrite /F collect_coeff /sum_coeff BCA.mulr_suml /=.
    by apply BCA.eq_bigr=> t /= ->.
  qed.

  lemma meval1 vs rho : meval vs rho monom1 = oner.
  proof.
    rewrite /meval exponent1; apply BCM.big1=> v _.
    by rewrite /= Coeff.expr0.
  qed.

  lemma pevalC c rho : peval (polyC c) rho = c.
  proof. by rewrite /peval /polyC peval_collect BCA.big_consT BCA.big_nil /= meval1 Coeff.mulr1 Coeff.addr0. qed.

  (* Statement: the polynomial polyX v evaluates to rho v.
     Proof: unfold to a single term v^1, and show the product over the
     other vars of rho u ^ 0 is 1. *)
  lemma pevalX v rho : peval (polyX v) rho = rho v.
  proof.
    rewrite /peval /polyX peval_collect BCA.big_consT BCA.big_nil /= Coeff.mul1r Coeff.addr0.
    rewrite /meval exponentX (BCM.bigD1 _ _ v) ?vars_uniq ?vars_complete //= Coeff.expr1.
    have -> : BCM.big (predC1 v) (fun u => exp (rho u) (b2i (u = v))) vars = oner.
    + by apply BCM.big1=> u; rewrite /predC1; move=> hu; rewrite /= hu /= Coeff.expr0.
    by rewrite Coeff.mulr1.
  qed.

  lemma pevalD e f rho : peval (polyD e f) rho = peval e rho + peval f rho.
  proof. by rewrite /peval /polyD peval_collect BCA.big_cat /peval_on. qed.

  lemma pevalZ a e rho : peval (polyZ a e) rho = a * peval e rho.
  proof.
    rewrite /peval /polyZ peval_collect BCA.big_map /= /peval_on BCA.mulr_sumr.
    by apply BCA.eq_bigr=> t _; rewrite /= Coeff.mulrA.
  qed.

  lemma pevalN e rho : peval (polyN e) rho = [-] (peval e rho).
  proof. by rewrite /polyN pevalZ Coeff.mulN1r. qed.

  lemma mevalM vs rho m n :
    meval vs rho (monomM m n) = meval vs rho m * meval vs rho n.
  proof.
    rewrite /meval exponentM -BCM.big_split.
    by apply BCM.eq_bigr=> v _; rewrite /= Coeff.exprD_nneg ?exponentP.
  qed.

  (* Statement: evaluation is multiplicative, peval (polyM e f) rho =
     peval e rho * peval f rho.
     Proof: unfold polyM to a sum over all pairs (a, b) of terms of e
     and f, factor it as a double sum via mevalM, and recognize
     each factor as peval e rho and peval f rho. *)
  lemma pevalM e f rho : peval (polyM e f) rho = peval e rho * peval f rho.
  proof.
    rewrite /peval /polyM peval_collect BCA.big_allpairs /peval_on BCA.mulr_suml.
    apply BCA.eq_bigr=> a _; rewrite /= BCA.mulr_sumr.
    by apply BCA.eq_bigr=> b _; rewrite /= mevalM; ring.
  qed.

  (* Statement: multiplication is commutative, polyM e f = polyM f e.
     Proof: poly_eq, comparing coefficients by exchanging the double sum
     over terms of e and f and using monomMC. *)
  lemma mulpC e f : polyM e f = polyM f e.
  proof.
    apply poly_eq; [exact polyM_wf | exact polyM_wf |].
    move=> m; rewrite /polyM !collect_coeff /sum_coeff !(BCA.big_mkcond (fun (t : term) => t.`1 = m)) !BCA.big_allpairs.
    rewrite BCA.exchange_big.
    apply BCA.eq_bigr=> b _; apply BCA.eq_bigr=> a _.
    by rewrite /= monomMC Coeff.mulrC.
  qed.

  lemma subp_neq0 e f : wf_poly e => wf_poly f => e <> f =>
    polyD e (polyN f) <> poly0.
  proof.
    move=> he hf hne; apply/negP=> hz; apply hne; apply poly_eq=> // m.
    have h : coeff (polyD e (polyN f)) m = coeff poly0 m by rewrite hz.
    by move: h; rewrite poly0E polyDE polyNE Coeff.subr_eq0.
  qed.


  (* The ring laws. They go through the sum fsum e F of coeff e a * F a
     over the monomials a of e: coefficients are such sums (fsum_delta),
     fsum is additive in e (fsumD), and fsum (polyM e f) F unfolds into
     nested sums over the monomials of e and f (fsum_mul). *)

  op kron (a b : monom) = if a = b then oner else zeror.
  op fsum (e : poly) (F : monom -> coeff) =
    BCA.big predT (fun a => coeff e a * F a) (keys e).

  lemma monomMA a b c : monomM a (monomM b c) = monomM (monomM a b) c.
  proof. by apply exponent_inj; rewrite !exponentM; apply fun_ext=> v /=; rewrite addzA. qed.

  lemma monom1M m : monomM monom1 m = m.
  proof. by apply exponent_inj; rewrite exponentM exponent1. qed.

  (* Statement: in a duplicate-free list s containing a, the sum of
     F c * kron c a over c in s is F a.
     Proof: split a off the sum (bigD1); every other term has kron 0. *)
  lemma sum_delta (s : monom list) (a : monom) (F : monom -> coeff) :
    uniq s => a \in s => BCA.big predT (fun c => F c * kron c a) s = F a.
  proof.
    move=> us ha; rewrite (BCA.bigD1 _ _ a) //= /kron /=.
    rewrite BCA.big1 /= => [c @/predC1 hc|]; first by rewrite hc /= mulr0.
    by rewrite mulr1 addr0.
  qed.

  (* Statement: fsum e F may sum over any duplicate-free list s that
     contains every monomial with a nonzero coefficient in e.
     Proof: keys e is a permutation of the elements of s with a nonzero
     coefficient (uniq_perm_eq), and the other elements of s contribute
     zero (big_eq_idm_filter). *)
  lemma fsum_on (e : poly) (s : monom list) (F : monom -> coeff) :
    uniq s => (forall m, coeff e m <> zeror => m \in s) =>
    fsum e F = BCA.big predT (fun a => coeff e a * F a) s.
  proof.
    move=> us hs.
    have hp : perm_eq (keys e) (filter (fun m => coeff e m <> zeror) s).
    + apply uniq_perm_eq; [exact keys_uniq | by rewrite filter_uniq |].
      by move=> m; rewrite keys_mem mem_filter /=; split=> [h|[] //]; split=> //; apply hs.
    rewrite /fsum (BCA.eq_big_perm _ _ _ _ hp) BCA.big_filter.
    rewrite -(BCA.big_eq_idm_filter (fun m => coeff e m <> zeror)) //.
    by move=> m /= ->; rewrite mul0r.
  qed.

  lemma eq_fsum e (F G : monom -> coeff) : (forall a, F a = G a) => fsum e F = fsum e G.
  proof. by move=> h; congr; apply fun_ext. qed.

  (* Statement: fsum e (fun a => kron a m) is the coefficient of m.
     Proof: fsum_on over undup (m :: keys e), then sum_delta. *)
  lemma fsum_delta e m : fsum e (fun a => kron a m) = coeff e m.
  proof.
    rewrite (fsum_on e (undup (m :: keys e))) ?undup_uniq.
    + by move=> a ha; rewrite mem_undup in_cons keys_mem ha.
    by rewrite sum_delta ?undup_uniq // mem_undup.
  qed.

  (* Statement: fsum is additive in the polynomial.
     Proof: fsum_on over undup (keys e ++ keys f) for all three sums,
     then polyDE and big_split. *)
  lemma fsumD e f F : fsum (polyD e f) F = fsum e F + fsum f F.
  proof.
    pose s := undup (keys e ++ keys f).
    have us : uniq s by apply undup_uniq.
    have he : forall m, coeff e m <> zeror => m \in s.
    + by move=> m hm; rewrite mem_undup mem_cat keys_mem hm.
    have hf : forall m, coeff f m <> zeror => m \in s.
    + by move=> m hm; rewrite mem_undup mem_cat !keys_mem hm.
    have hd : forall m, coeff (polyD e f) m <> zeror => m \in s.
    + move=> m; rewrite polyDE => hm; case: (coeff e m = zeror) => h.
      - by apply hf; move: hm; rewrite h add0r.
      by apply he.
    rewrite (fsum_on _ s) // (fsum_on e s) // (fsum_on f s) //.
    by rewrite -BCA.big_split; apply BCA.eq_bigr=> a _ /=; rewrite polyDE mulrDl.
  qed.

  (* Statement: fsum (polyC c) F = c * F monom1.
     Proof: fsum_on over [monom1], by coeff_single. *)
  lemma fsumC c F : fsum (polyC c) F = c * F monom1.
  proof.
    rewrite (fsum_on _ [monom1]) //.
    + by move=> m; rewrite /polyC coeff_single; case: (monom1 = m).
    by rewrite BCA.big_seq1 /= /polyC coeff_single.
  qed.

  (* Statement: the coefficient of m in polyM e f is the sum, over keys a
     of e and b of f, of coeff e a * coeff f b * kron (monomM a b) m.
     Proof: unfold polyM through collect_coeff into a sum over all pairs
     of terms (big_allpairs), and pull coeff e a out of the inner sum. *)
  lemma polyME e f m :
    coeff (polyM e f) m = fsum e (fun a => fsum f (fun b => kron (monomM a b) m)).
  proof.
    rewrite /polyM collect_coeff /sum_coeff BCA.big_mkcond BCA.big_allpairs.
    rewrite /terms /fsum BCA.big_mapT; apply BCA.eq_bigr=> a _ @/(\o) /=.
    rewrite BCA.big_mapT BCA.mulr_sumr; apply BCA.eq_bigr=> b _ @/(\o) @/kron /=.
    by case: (monomM a b = m)=> _; rewrite ?mulr1 ?mulr0 // mulrA.
  qed.

  (* The monomials of a product lie among the pairwise products of the
     monomials of its factors. *)
  op prods (e f : poly) = undup (allpairs monomM (keys e) (keys f)).

  lemma prods_cover e f c : coeff (polyM e f) c <> zeror => c \in prods e f.
  proof.
    move=> hc; rewrite /prods mem_undup.
    have hm : c \in polyM e f by rewrite wf_coeff_mem ?polyM_wf.
    move/collect_support: hm; rewrite /keys_of mem_oflist => /mapP [t [ht ->]].
    move/allpairsP: ht => [[u v] [hu [hv ->]]] /=.
    move: hu hv; rewrite /terms => /mapP [a [ha ->]] /mapP [b [hb ->]] /=.
    by apply/allpairsP; exists (a, b).
  qed.

  (* Statement: fsum (polyM e f) F is the nested sum over the monomials a
     of e and b of f of coeff e a * coeff f b * F (monomM a b).
     Proof: fsum_on over prods e f, expand each coefficient with polyME,
     move the sum over the product monomial c innermost (exchange_big),
     and collapse it with sum_delta, since monomM a b is in prods e f. *)
  lemma fsum_mul e f F :
    fsum (polyM e f) F = fsum e (fun a => fsum f (fun b => F (monomM a b))).
  proof.
    rewrite (fsum_on _ (prods e f)) ?undup_uniq; first exact prods_cover.
    have -> : (fun c => coeff (polyM e f) c * F c) =
      (fun c => BCA.big predT (fun a => coeff e a * BCA.big predT
         (fun b => coeff f b * (F c * kron (monomM a b) c)) (keys f)) (keys e)).
    + apply fun_ext=> c; rewrite polyME /fsum BCA.mulr_suml.
      apply BCA.eq_bigr=> a _ /=; rewrite -mulrA BCA.mulr_suml.
      by congr; apply BCA.eq_bigr=> b _ /=; rewrite -mulrA (mulrC (kron _ _)).
    rewrite BCA.exchange_big /fsum; apply BCA.eq_big_seq=> a ha /=.
    rewrite -BCA.mulr_sumr BCA.exchange_big; congr; apply BCA.eq_big_seq=> b hb /=.
    rewrite -BCA.mulr_sumr; congr.
    rewrite (BCA.eq_bigr _ _ (fun i => F i * kron i (monomM a b))) => [i _ /=|].
    + by rewrite /kron (eq_sym (monomM a b)).
    rewrite (sum_delta _ _ F) ?undup_uniq //.
    by rewrite /prods mem_undup; apply/allpairsP; exists (a, b).
  qed.

  (* Statement: multiplication is associative.
     Proof: poly_eq. Both coefficients of m become, through fsum_delta and
     fsum_mul, the triple sum of coeff e a * coeff f b * coeff g c *
     kron (abc) m, and monomMA matches the two products abc. *)
  lemma mulpA e f g : polyM e (polyM f g) = polyM (polyM e f) g.
  proof.
    apply poly_eq; [exact polyM_wf | exact polyM_wf |] => m.
    rewrite -!(fsum_delta _ m) !fsum_mul; apply eq_fsum=> a /=.
    rewrite fsum_mul; apply eq_fsum=> b /=.
    by apply eq_fsum=> c /=; rewrite monomMA.
  qed.

  (* Statement: multiplication distributes over addition on the left.
     Proof: poly_eq, expanding each coefficient with polyME and fsumD. *)
  lemma mulpDl e f g : polyM (polyD e f) g = polyD (polyM e g) (polyM f g).
  proof.
    apply poly_eq; [exact polyM_wf | exact polyD_wf |] => m.
    by rewrite polyDE !polyME fsumD.
  qed.

  lemma mul1p e : wf_poly e => polyM (polyC oner) e = e.
  proof.
    move=> he; apply poly_eq; [exact polyM_wf | exact he |] => m.
    rewrite polyME fsumC mul1r -(fsum_delta e m).
    by apply eq_fsum=> b /=; rewrite monom1M.
  qed.

  lemma add0p e : wf_poly e => polyD poly0 e = e.
  proof.
    move=> he; apply poly_eq; [exact polyD_wf | exact he |] => m.
    by rewrite polyDE poly0E add0r.
  qed.

  lemma addpA e f g : polyD e (polyD f g) = polyD (polyD e f) g.
  proof.
    apply poly_eq; [exact polyD_wf | exact polyD_wf |] => m.
    by rewrite !polyDE addrA.
  qed.

  lemma addpC e f : polyD e f = polyD f e.
  proof.
    apply poly_eq; [exact polyD_wf | exact polyD_wf |] => m.
    by rewrite !polyDE addrC.
  qed.

  lemma onep_neq0 : polyC oner <> poly0.
  proof.
    apply/negP=> h; have := coeff_single monom1 oner monom1.
    by rewrite -/(polyC oner) h poly0E /=; apply/negP; rewrite eq_sym oner_neq0.
  qed.

  (* Well-formed polynomials form a commutative ring, MPolyRing. Units
     and inverses are those of any commutative ring: a polynomial is a
     unit when some polynomial times it is one, and its inverse is chosen
     among those. *)
  subtype mpoly as MPolySub = { e : poly | wf_poly e }
    rename "to_mpoly", "of_mpoly".
  realize inhabited by exists poly0; exact zero_wf.

  op mpoly0 = MPolySub.to_mpolyd poly0.
  op mpoly1 = MPolySub.to_mpolyd (polyC oner).
  op mpolyD (p q : mpoly) = MPolySub.to_mpolyd (polyD (MPolySub.of_mpoly p) (MPolySub.of_mpoly q)).
  op mpolyN (p : mpoly) = MPolySub.to_mpolyd (polyN (MPolySub.of_mpoly p)).
  op mpolyM (p q : mpoly) = MPolySub.to_mpolyd (polyM (MPolySub.of_mpoly p) (MPolySub.of_mpoly q)).
  op mpoly_unit (p : mpoly) = exists q, mpolyM q p = mpoly1.
  op mpolyV (p : mpoly) = choiceb (fun q => mpolyM q p = mpoly1) p.

  lemma mpoly0K : MPolySub.of_mpoly mpoly0 = poly0.
  proof. by rewrite /mpoly0 MPolySub.to_mpolydK ?zero_wf. qed.
  lemma mpoly1K : MPolySub.of_mpoly mpoly1 = polyC oner.
  proof. by rewrite /mpoly1 MPolySub.to_mpolydK ?polyC_wf. qed.
  lemma mpolyDK p q : MPolySub.of_mpoly (mpolyD p q) = polyD (MPolySub.of_mpoly p) (MPolySub.of_mpoly q).
  proof. by rewrite /mpolyD MPolySub.to_mpolydK ?polyD_wf. qed.
  lemma mpolyNK p : MPolySub.of_mpoly (mpolyN p) = polyN (MPolySub.of_mpoly p).
  proof. by rewrite /mpolyN MPolySub.to_mpolydK ?polyN_wf. qed.
  lemma mpolyMK p q : MPolySub.of_mpoly (mpolyM p q) = polyM (MPolySub.of_mpoly p) (MPolySub.of_mpoly q).
  proof. by rewrite /mpolyM MPolySub.to_mpolydK ?polyM_wf. qed.

  clone Ring.ComRing as MPolyRing with
    type t <= mpoly,
    op zeror <= mpoly0,
    op oner <= mpoly1,
    op ( + ) <= mpolyD,
    op [ - ] <= mpolyN,
    op ( * ) <= mpolyM,
    op invr <= mpolyV,
    pred unit <= mpoly_unit
  proof *.
  realize addrA.
  proof. by move=> p q r; apply MPolySub.of_mpoly_inj; rewrite !mpolyDK addpA. qed.
  realize addrC.
  proof. by move=> p q; apply MPolySub.of_mpoly_inj; rewrite !mpolyDK addpC. qed.
  realize add0r.
  proof. by move=> p; apply MPolySub.of_mpoly_inj; rewrite mpolyDK mpoly0K add0p ?MPolySub.of_mpolyP. qed.
  realize addNr.
  proof.
    by move=> p; apply MPolySub.of_mpoly_inj; rewrite mpolyDK mpolyNK mpoly0K addpC addpN.
  qed.
  realize oner_neq0.
  proof. by apply/negP=> h; have := congr1 MPolySub.of_mpoly _ _ h; rewrite mpoly1K mpoly0K onep_neq0. qed.
  realize mulrA.
  proof. by move=> p q r; apply MPolySub.of_mpoly_inj; rewrite !mpolyMK mulpA. qed.
  realize mulrC.
  proof. by move=> p q; apply MPolySub.of_mpoly_inj; rewrite !mpolyMK mulpC. qed.
  realize mul1r.
  proof. by move=> p; apply MPolySub.of_mpoly_inj; rewrite mpolyMK mpoly1K mul1p ?MPolySub.of_mpolyP. qed.
  realize mulrDl.
  proof. by move=> p q r; apply MPolySub.of_mpoly_inj; rewrite !(mpolyMK, mpolyDK) mulpDl. qed.
  realize mulVr.
  proof. by move=> p [q hq]; apply (choicebP (fun q => mpolyM q p = mpoly1) p); exists q. qed.
  realize unitP.
  proof. by move=> p q h; exists q. qed.
  realize unitout.
  proof.
    move=> p hp; apply choiceb_dfl=> q /=; apply/negP=> h.
    by apply hp; exists q.
  qed.

end MPolyComRing.

abstract theory MPoly.
  type coeff.
  type var_t.

  clone import Ring.ComRing as IDCoeff with type t <= coeff.
  clone import Ring.IDomainMixin as CoeffDom with
    type t <= coeff, theory R <= IDCoeff.
  clone include MPolyComRing with
    type coeff <- coeff,
    type var_t <- var_t,
    theory Coeff <- IDCoeff.
  import BigCf.

  (* Univariate polynomials over the coefficients, from Poly, and the
     Schwartz-Zippel bound for a single variable. *)
  clone Poly.Poly as UniPoly with
    type coeff <- coeff,
    theory CR <- IDCoeff,
    theory CoeffDom <- CoeffDom.

  (* Statement: a nonzero univariate polynomial q vanishes on an element
     drawn uniformly from a finite set S of coefficients (the list S may
     repeat values) with probability at most
     (UniPoly.deg q - 1)%r / (size (undup S))%r. UniPoly.deg counts
     coefficients, so the numerator is the degree of q.
     Proof: UniPoly.mu_root_le, since every point mass of duniform S is
     0 or 1 / size (undup S). *)
  lemma uni_root_mass (S : coeff list) (q : UniPoly.poly) : q <> UniPoly.poly0 =>
    mu (duniform S) (fun x => UniPoly.root q x)
    <= (UniPoly.deg q - 1)%r / (size (undup S))%r.
  proof.
    move=> nz_q; apply (UniPoly.mu_root_le (duniform S) q _ nz_q) => x.
    rewrite duniform1E; case: (x \in S) => _ //=.
    by apply RealOrder.invr_ge0; rewrite Real.le_fromint size_ge0.
  qed.
  (* Viewing e as a univariate polynomial in v with coefficients that are
     polynomials in the other vars: slice v i e extracts the
     coefficient of v^i, and horner_coeffs lists all of them so that
     peval_horner reduces evaluation of e to Horner evaluation of a
     univariate polynomial.
     slice v i e: the coefficient of v^i, with v cleared from each
     monomial. *)
  op slice (v : var_t) (i : int) (e : poly) =
    collect (map (fun (t : term) => (monom_clear v t.`1, t.`2))
      (filter (fun (t : term) => exponent t.`1 v = i) (terms e))).

  op supported (vs : var_t list) (e : poly) =
    forall m u, m \in keys e => !(u \in vs) => exponent m u = 0.

  lemma keys_nonzero e : wf_poly e => e <> poly0 => keys e <> [].
  proof.
    move=> hw hn; apply/negP=> hz; apply hn; apply poly_eq=> //; first exact zero_wf.
    by move=> m; rewrite poly0E; have := keys_mem e m; rewrite hz /=; smt().
  qed.

  lemma clear_injective v m n :
    exponent m v = exponent n v =>
    monom_clear v m = monom_clear v n => m = n.
  proof.
    move=> hv hc; apply exponent_inj; apply fun_ext=> u.
    case (u = v)=> [-> // | hu].
    have h : exponent (monom_clear v m) u = exponent (monom_clear v n) u by rewrite hc.
    by move: h; rewrite !exponent_clear /= hu.
  qed.

  (* Statement: every monomial n of slice v i e comes from clearing v in
     some monomial m of e with exponent i on v.
     Proof: unfold slice to a term list filtered on exponent i, and match
     n against the image of monom_clear v on that list. *)
  lemma slice_source v i e n : n \in keys (slice v i e) =>
    exists m, m \in keys e /\ exponent m v = i /\ n = monom_clear v m.
  proof.
    rewrite keys_mem=> hn.
    have : n \in slice v i e by rewrite wf_coeff_mem ?collect_wf.
    move/collect_support; rewrite /keys_of mem_oflist.
    move/mapP=> [t [ht htn]]; move/mapP: ht=> [s [hs hts]]; subst t.
    move: hs; rewrite mem_filter /terms=> [[hi /mapP [m [hm hsm]]]]; subst s.
    by exists m; smt().
  qed.

  (* Statement: the coefficient of monom_clear v m in slice v i e is the
     coefficient of m in e, for m with exponent i on v.
     Proof: unfold slice to a sum over keys e of coefficients with the
     same monom_clear v image, and show clear_injective collapses that
     sum to the single term m. *)
  lemma slice_coeff v i e m : m \in keys e => exponent m v = i =>
    coeff (slice v i e) (monom_clear v m) = coeff e m.
  proof.
    move=> hm hi.
    rewrite /slice collect_coeff /sum_coeff BCA.big_map BCA.big_filter_cond.
    rewrite /terms BCA.big_map /(\o) /predI /=.
    rewrite (BCA.bigD1_cond _ _ _ m) ?keys_uniq //= ?hi.
    have -> : BCA.big
      (fun x => (exponent x v = i /\ monom_clear v x = monom_clear v m) /\ predC1 m x)
      (coeff e) (keys e) = zeror.
    + by apply BCA.big1=> n /=; smt(clear_injective).
    by rewrite IDCoeff.addr0.
  qed.

  lemma slice_supported v vs i e :
    supported (v :: vs) e => supported vs (slice v i e).
  proof.
    move=> hs n u /slice_source [m [hm [_ ->]]] hu.
    rewrite exponent_clear /=; case (u = v)=> // huv.
    by apply (hs m u hm); rewrite ?in_cons; smt().
  qed.

  (* Statement: tdeg (slice v i e) <= tdeg e - i.
     Proof: tdeg_le, bounding mdeg (monom_clear v m) via
     mdeg_clear for each m contributing to slice v i e. *)
  lemma slice_degree v i e : 0 <= i <= tdeg e =>
    tdeg (slice v i e) <= tdeg e - i.
  proof.
    move=> hi; apply support_max_le; first by smt().
    move=> n /slice_source [m [hm [he ->]]].
    have := support_max_ge mdeg e m hm.
    by have := mdeg_clear v m; smt().
  qed.

  lemma meval_clear v vs rho m : !(v \in vs) =>
    meval vs rho (monom_clear v m) = meval vs rho m.
  proof.
    move=> hv; rewrite /meval; apply BCM.eq_big_seq=> u hu.
    by rewrite exponent_clear /=; have -> : u <> v by smt().
  qed.

  lemma peval_slice v vs i e rho : !(v \in vs) =>
    peval_on vs (slice v i e) rho =
    BCA.big (fun (t : term) => exponent t.`1 v = i)
      (fun (t : term) => t.`2 * meval vs rho t.`1) (terms e).
  proof.
    move=> hv; rewrite /slice peval_collect BCA.big_map BCA.big_filter /=.
    by apply BCA.eq_bigr=> t _; rewrite /(\o) /= meval_clear.
  qed.

  (* The point of coeff^|vs| given by the list xs, as an assignment of
     the variables vs (0 for the others and past the end of xs). *)
  op assign (vs : var_t list) (xs : coeff list) (v : var_t) =
    nth zeror xs (index v vs).

  lemma assign_head v vs x xs : assign (v :: vs) (x :: xs) v = x.
  proof. by rewrite /assign index_cons. qed.

  lemma assign_tail v vs x xs u : u <> v =>
    assign (v :: vs) (x :: xs) u = assign vs xs u.
  proof.
    move=> hv; rewrite /assign index_cons hv /=.
    change (nth zeror ([x] ++ xs) (index u vs + 1) = nth zeror xs (index u vs)).
    by rewrite nth_cat /=; have := index_ge0 u vs; smt().
  qed.

  (* Statement: a univariate polynomial given by its coefficient list q
     evaluates at x to the sum of its terms.
     Proof: UniPoly.pevalwE at the bound size q (UniPoly.degL_le), then
     UniPoly.polyLE termwise. *)
  lemma peval_polyL_sum x q :
    UniPoly.peval (UniPoly.polyL q) x =
    BCA.bigi predT (fun i => nth zeror q i * exp x i) 0 (size q).
  proof.
    rewrite (UniPoly.pevalwE (size q)) ?UniPoly.degL_le.
    by apply BCA.eq_big_int=> i _ /=; rewrite UniPoly.polyLE.
  qed.

  op exponent_bound (v : var_t) (e : poly) = support_max (fun m => exponent m v) e.

  op horner_coeffs (v : var_t) (vs : var_t list) (rho : var_t -> coeff) (e : poly) =
    map (fun i => peval_on vs (slice v i e) rho) (range 0 (exponent_bound v e + 1)).

  lemma horner_size v vs rho e :
    size (horner_coeffs v vs rho e) = exponent_bound v e + 1.
  proof. by rewrite /horner_coeffs size_map size_range; smt(support_max_ge0). qed.

  lemma horner_last v vs rho e :
    last zeror (horner_coeffs v vs rho e) =
    peval_on vs (slice v (exponent_bound v e) e) rho.
  proof.
    rewrite -nth_last horner_size /horner_coeffs (nth_map 0) ?size_range.
    + by have := support_max_ge0 (fun m => exponent m v) e; smt().
    rewrite nth_range; by have := support_max_ge0 (fun m => exponent m v) e; smt().
  qed.

  (* Statement: evaluating e at (v :: vs) assigned (x :: xs) equals the
     Horner evaluation at x of its coefficients horner_coeffs v vs rho e,
     where rho assigns vs to xs.
     Proof: group the terms of e by their exponent on v (partition_big),
     matching each group's contribution, x^i times peval_on vs rho
     (slice v i e), against the i-th summand of the univariate evaluation
     (peval_polyL_sum), after simplifying rho's value at v and vs. *)
  lemma peval_horner v vs e x xs : !(v \in vs) =>
    peval_on (v :: vs) e (assign (v :: vs) (x :: xs)) =
    UniPoly.peval (UniPoly.polyL (horner_coeffs v vs (assign vs xs) e)) x.
  proof.
    move=> hv; pose rho := assign vs xs.
    pose k := exponent_bound v e.
    rewrite peval_polyL_sum horner_size.
    rewrite (BCA.eq_big_int _ _
      (fun i => nth zeror (horner_coeffs v vs rho e) i * exp x i)
      (fun i => peval_on vs (slice v i e) rho * exp x i)).
    + by move=> i hi; rewrite /= /horner_coeffs (nth_map 0) ?size_range ?nth_range; smt().
    rewrite {1}/peval_on (BCA.partition_big (fun t : term => exponent t.`1 v)
      predT predT _ _ (range 0 (k + 1))) ?range_uniq.
    + move=> t /mapP [m [hm ->]] _; rewrite mem_range /=.
      have := support_max_ge (fun m => exponent m v) e m hm.
      by rewrite /k /exponent_bound; smt(exponentP).
    apply BCA.eq_bigr=> i _ /=.
    rewrite peval_slice // BCA.mulr_suml.
    apply BCA.eq_bigr=> t /= ht.
    rewrite /meval BCM.big_consT /= assign_head.
    have -> : BCM.big predT
        (fun u => exp (assign (v :: vs) (x :: xs) u) (exponent t.`1 u)) vs
      = BCM.big predT (fun u => exp (rho u) (exponent t.`1 u)) vs.
    + by apply BCM.eq_big_seq=> u hu /=; rewrite assign_tail 1:/#.
    by rewrite ht; ring.
  qed.

  (* Statement: a nonzero polynomial supported on no vars evaluates
     (at any assignment) to its own constant coefficient, hence nonzero.
     Proof: supported [] e forces every monomial of e to be monom1, so
     e has the single key monom1, and the evaluation sum collapses to
     its coefficient times meval [] rho monom1 = 1. *)
  lemma peval_nil_vars rho e : supported [] e => wf_poly e => e <> poly0 =>
    peval_on [] e rho <> zeror.
  proof.
    move=> hs hw hn.
    have hk := keys_nonzero e hw hn.
    have hm : forall m, m \in keys e => m = monom1.
    + move=> m hm; apply exponent_inj; apply fun_ext=> u.
      by rewrite exponent1 (hs m u hm).
    have hmem : monom1 \in keys e.
    + by case: (keys e) hk hm=> [//|m ms] _ h; have <- := h m _; rewrite in_cons.
    rewrite /peval_on /terms BCA.big_mapT /(\o) /=.
    rewrite (BCA.bigD1 _ _ monom1) ?keys_uniq //= meval1 IDCoeff.mulr1.
    have -> : BCA.big (predC1 monom1)
        (fun m => coeff e m * meval [] rho m) (keys e) = zeror.
    + apply BCA.big1_seq=> m [hne hin].
      by move: hne; rewrite (hm m hin) /predC1.
    by rewrite IDCoeff.addr0 -keys_mem.
  qed.

  (* The multivariate Schwartz-Zippel bound, by induction on the number of
     vars: at each step a fresh uniform coordinate is prepended and
     bounded using the univariate case (uni_root_mass), after excluding a
     bad event B on the tail of smaller probability mass. *)

  (* Statement: for xs drawn as x :: tail with x uniform and tail from d,
     if event P (x :: tail) has probability at most c for every tail
     outside bad event B, then P has probability at most mu d B + c.
     Proof: unfold the sampling of x :: tail as a product distribution,
     split its probability series into the B-tail part and the rest, and
     bound the rest termwise by c times the mass of each tail. *)
  lemma dlist_cons_bound (du : coeff distr) (d : coeff list distr) (P : coeff list -> bool)
      (B : coeff list -> bool) (c : real) :
    is_lossless d => 0%r <= c =>
    (forall xs, ! B xs => mu du (fun x => P (x :: xs)) <= c) =>
    mu (dmap (du `*` d) (fun (xy : coeff * coeff list) => xy.`1 :: xy.`2)) P
      <= mu d B + c.
  proof.
    move=> hd hc hb.
    rewrite dmap_dprodE dlet_swap dletE.
    pose s := fun xs => mu1 d xs.
    pose t := fun xs => if B xs then s xs else 0%r.
    pose u := fun xs => c * s xs.
    have hs : RealSeries.summable s by exact summable_mu1.
    have ht : RealSeries.summable t by apply RealSeries.summable_cond.
    have hu : RealSeries.summable u by apply RealSeries.summableZ.
    have he : RealSeries.sum (fun xs => t xs + u xs) = mu d B + c.
    + by rewrite RealSeries.sumD // /t /u /s -muE RealSeries.sumZ -weightE hd Real.RField.mulr1.
    rewrite -he; apply RealSeries.ler_sum_pos.
    + move=> xs /=; rewrite dmapE /(\o) /t /u /s /=.
      have hmass := mu_bounded du (fun x => P (x :: xs)).
      have [hf _] := mu_bounded d (pred1 xs).
      split; first by apply RealOrder.mulr_ge0; smt().
      move=> _; case (B xs)=> hxs /=.
      - apply (RealOrder.ler_trans (mu1 d xs)).
        * rewrite -{2}(Real.RField.mulr1 (mu1 d xs)).
          by apply RealOrder.ler_wpmul2l; smt().
        by have := RealOrder.mulr_ge0 c (mu1 d xs) hc hf; smt().
      rewrite Real.RField.mulrC.
      by apply RealOrder.ler_wpmul2r; [exact hf | exact (hb xs hxs)].
    by apply RealSeries.summableD.
  qed.

  (* Statement: a nonzero polynomial supported on vs vanishes on an
     assignment of vs drawn uniformly from a finite nonempty set S of
     coefficients with probability at most (tdeg e)%r / (size (undup S))%r.
     Proof: induction on vs. The empty case follows from peval_nil_vars.
     For v :: vs, write e's leading coefficient on v as the slice ck at
     its top exponent k on v (support_max_at). The bad event B for the
     induction step is that the tail of the assignment makes ck vanish,
     bounded by (tdeg ck)%r / n%r via the induction hypothesis; outside B,
     uni_root_mass on the Horner coefficients (peval_horner) bounds the
     fresh coordinate's contribution by k%r / n%r. dlist_cons_bound
     combines the two, and tdeg ck + k <= tdeg e (slice_degree) closes the
     bound. *)
  lemma schwartz_zippel_tdeg (S : coeff list) vs e : S <> [] =>
    uniq vs => supported vs e => wf_poly e => e <> poly0 =>
    mu (dlist (duniform S) (size vs))
      (fun xs => peval_on vs e (assign vs xs) = zeror)
    <= (tdeg e)%r / (size (undup S))%r.
  proof.
    move=> nz_S; have [s0 hs0] : exists x, x \in S.
    + by move: nz_S; case: S => // x s _; exists x.
    pose n := size (undup S).
    have gt0_n : 0 < n.
    + by rewrite /n; move: hs0; rewrite -mem_undup; case: (undup S) => //= *; smt(size_ge0).
    have ge0_inv : 0%r <= inv n%r by apply RealOrder.invr_ge0; rewrite Real.le_fromint /#.
    elim: vs e=> [|v vs ih] e /=.
    + move=> hs hw hn.
      rewrite dlist0E //.
      have := peval_nil_vars (assign [] []) e hs hw hn.
      move=> hz; rewrite /= hz /=.
      by apply RealOrder.divr_ge0; rewrite ?Real.le_fromint ?tdeg_ge0.
    move=> [hv hu] hs hw hn.
    pose k := exponent_bound v e.
    pose ck := slice v k e.
    have [m [hm he]] := support_max_at (fun m => exponent m v) e
      (keys_nonzero e hw hn) _; first by move=> m; apply exponentP.
    have hk : 0 <= k <= tdeg e.
    + have hle : exponent m v <= mdeg m.
      - have := mdeg_clear v m; have := mdeg_ge0 (monom_clear v m); smt().
      have := support_max_ge mdeg e m hm.
      by rewrite /k /exponent_bound -he; smt(exponentP).
    have hc : ck <> poly0.
    + apply/negP=> h; have := slice_coeff v k e m hm he.
      by rewrite -/ck h poly0E; smt(keys_mem).
    have hi := ih ck hu (slice_supported v vs k e hs) (collect_wf _) hc.
    rewrite addzC dlistS ?size_ge0 // dapply_dmap.
    apply (RealOrder.ler_trans
      (mu (dlist (duniform S) (size vs))
        (fun xs => peval_on vs ck (assign vs xs) = zeror) + k%r / n%r)).
    + apply (dlist_cons_bound (duniform S)).
      - by apply dlist_ll; by apply duniform_ll.
      - by apply RealOrder.divr_ge0; rewrite Real.le_fromint /#.
      move=> xs hxs.
      pose q := UniPoly.polyL (horner_coeffs v vs (assign vs xs) e).
      have deg_q : UniPoly.deg q = k + 1.
      - by rewrite /q UniPoly.degL ?horner_last ?horner_size.
      rewrite (mu_eq _ _ (fun x => UniPoly.root q x)).
      - by move=> x; rewrite /= peval_horner.
      have h := uni_root_mass S q _.
      - by rewrite -UniPoly.deg_eq0 deg_q; smt().
      by move: h; rewrite deg_q.
    have hd := slice_degree v k e hk.
    have hdeg : (tdeg ck + k)%r <= (tdeg e)%r by rewrite Real.le_fromint; smt().
    apply (RealOrder.ler_trans ((tdeg ck)%r / n%r + k%r / n%r)).
    + by rewrite RealOrder.ler_add2r.
    by rewrite -Real.RField.mulrDl -Real.fromintD; apply RealOrder.ler_wpmul2r.
  qed.

  (* Statement: schwartz_zippel_tdeg with the bound written with deg, as
     Poly.mu_root_le writes it for one variable: the probability is at
     most (deg e - 1)%r / (size (undup S))%r. *)
  lemma schwartz_zippel_on (S : coeff list) vs e : S <> [] =>
    uniq vs => supported vs e => wf_poly e => e <> poly0 =>
    mu (dlist (duniform S) (size vs))
      (fun xs => peval_on vs e (assign vs xs) = zeror)
    <= (deg e - 1)%r / (size (undup S))%r.
  proof.
    move=> nz_S uq_vs hs hw hn.
    by rewrite deg_tdeg ?keys_nonzero //= schwartz_zippel_tdeg.
  qed.

end MPoly.
