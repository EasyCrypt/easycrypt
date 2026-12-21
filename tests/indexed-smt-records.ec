(* Indexed records and datatypes reach smt: each instance [t<:e>] is its
   own Why3 record or datatype, with its own constructors and
   projections, the indices substituted in the types of its fields. *)

require import AllCore IArray.

type {n} st = { buf : bool array<:n>; cnt : int }.

type {n} sh = { sbuf : bool array<:n + 1>; slen : int }.

type {n} 'a ivec = [ INil | ICons of 'a & 'a ivec<:n> ].

type {n} r = { rfld : int ivec<:n> }.

type {n} box = [ Box of bool array<:n> ].

type {n} opt = [ ONone | OSome of bool array<:n> ].

op len {n} ['a] (v : 'a ivec<:n>) : int =
  with v = INil      => 0
  with v = ICons _ w => 1 + len w.

op lenn {n} ['a] (v : 'a ivec<:n>) : int =
  with v = INil      => n
  with v = ICons _ w => lenn w.

lemma len_ge0 {n} ['a] (v : 'a ivec<:n>) : 0 <= len v.
proof. by elim: v => //= x w; smt(). qed.

lemma one_elt (x y : bool array<:0>) : x = y.
proof. by apply/eq_from_get => i [] /lezNgt. qed.

lemma two_elts : exists (x y : bool array<:1>), x <> y.
proof.
exists (offun (fun _ => true)) (offun (fun _ => false)).
apply/negP => /(congr1 (fun (a : bool array<:1>) => a.[0])).
by rewrite /= !offunE.
qed.

(* -------------------------------------------------------------------- *)
(* Soundness: none of these is provable in EC. With one datatype shared
   by all the widths, the first four were proved by smt. *)

lemma box0 (x y : box<:0>) : x = y.
proof. by case: x y => [a] [b]; rewrite (one_elt a b). qed.

lemma box_false : false.
proof. fail smt timeout=1 wantedlemmas=(box0 two_elts). abort.

lemma opt0 (x y : opt<:0>) : x <> ONone => y <> ONone => x = y.
proof. by case: x y => [|a] [|b] //=; rewrite (one_elt a b). qed.

lemma opt_false : false.
proof. fail smt timeout=1 wantedlemmas=(opt0 two_elts). abort.

lemma st0 (s t : st<:0>) : s.`cnt = t.`cnt => s = t.
proof. by case: s t => [a i] [b j] /= ->; rewrite (one_elt a b). qed.

lemma st_false : false.
proof. fail smt timeout=1 wantedlemmas=(st0 two_elts). abort.

axiom st0_gen {n} (s t : st<:n>) : n = 0 => s.`cnt = t.`cnt => s = t.

lemma st_gen_1 (s t : st<:1>) : s.`cnt = t.`cnt => s = t.
proof. fail smt timeout=1 wantedlemmas=(st0_gen st0 two_elts). abort.

op isnone {n} (x : opt<:n>) : bool.

lemma isnone_widths :
  isnone[:0] ONone => !isnone[:5] ONone => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma witness_widths :
  witness<:opt<:0> > = ONone => witness<:opt<:5> > <> ONone => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma nil_widths :
  witness<:int ivec<:0> > = INil => witness<:int ivec<:5> > <> INil => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma st_widths (s : st<:0>) (t : st<:5>) :
  s = witness => t = witness => s.`cnt <> t.`cnt => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma lenn_widths : lenn[:0] INil<:int> = lenn[:5] INil<:int>.
proof. fail smt timeout=1 wantedlemmas=(). abort.

(* -------------------------------------------------------------------- *)
(* Records. *)

lemma st_buf (s : st<:8>) (b : bool) : s.`buf.[1 <- b].[1] = b.
proof. smt(get_set). qed.

lemma st_mk (a : bool array<:4>) : {| buf = a; cnt = 3 |}.`buf = a.
proof. smt(). qed.

lemma st_ext (s t : st<:4>) : s.`buf = t.`buf => s.`cnt = t.`cnt => s = t.
proof. smt(). qed.

lemma st_upd (s : st<:8>) :
  {| s with buf = s.`buf.[0 <- true] |}.`buf.[0] = true.
proof. smt(get_set). qed.

lemma st_upd_cnt {n} (s : st<:n+1>) :
  {| s with cnt = 3 |}.`cnt = 3 /\ {| s with cnt = 3 |}.`buf = s.`buf.
proof. smt(). qed.

lemma st_let (s : st<:8>) :
  let {| buf = a |} = s in a.[2 <- false].[2] = false.
proof. smt(get_set). qed.

lemma sh_buf {n} (s : sh<:n>) (b : bool) : s.`sbuf.[0 <- b].[0] = b.
proof. smt(get_set). qed.

op mkr {n} : r<:n> = {| rfld = INil |}.

lemma mkr_len : len mkr[:5].`rfld = 0.
proof. smt(). qed.

lemma r_len {n} (x : r<:n>) : 0 <= len x.`rfld.
proof. smt(len_ge0). qed.

op stcnt {n} (s : st<:n>) : int = s.`cnt + n.

lemma stcnt4 (a : bool array<:4>) : stcnt {| buf = a; cnt = 1 |} = 5.
proof. smt(). qed.

(* a lemma generic in [n] used at an instance of the goal *)
lemma cnt_upd {n} (s : st<:n>) (c : int) : {| s with cnt = c |}.`buf = s.`buf.
proof. by []. qed.

op [smt_opaque] setc {n} (s : st<:n>) (c : int) : st<:n> = {| s with cnt = c |}.

lemma setc_buf {n} (s : st<:n>) c : (setc s c).`buf = s.`buf.
proof. by rewrite /setc. qed.

lemma setc4 (s : st<:4>) : (setc (setc s 1) 2).`buf = s.`buf.
proof. smt(setc_buf). qed.

lemma setcn {n} (s : st<:n>) : (setc (setc s 1) 2).`buf = s.`buf.
proof. smt(setc_buf). qed.

lemma setc4_hint (s : st<:4>) : (setc (setc s 1) 2).`buf = s.`buf.
proof. smt noidxinst wantedlemmas=(setc_buf[:4]). qed.

(* -------------------------------------------------------------------- *)
(* Datatypes. *)

lemma len2 : len[:3] (ICons 1 (ICons 2 INil)) = 2.
proof. smt(). qed.

lemma lenn2 : lenn[:3] (ICons 1 (ICons 2 INil)) = 3.
proof. smt(). qed.

lemma lenn_k {k} (x : int) : lenn[:k] (ICons x INil) = k.
proof. smt(). qed.

lemma len_cons {n} (v : bool array<:n> ivec<:n>) (a : bool array<:n>) :
  0 < len (ICons a v).
proof. smt(len_ge0). qed.

lemma len_cons4 (v : bool array<:4> ivec<:2>) : 0 < len (ICons witness v).
proof. smt(len_ge0). qed.

lemma cons_inj (x y : bool array<:4>) (v w : bool array<:4> ivec<:2>) :
  ICons x v = ICons y w => x = y /\ v = w.
proof. smt(). qed.

lemma nil_cons (x : int) (v : int ivec<:2>) : ICons x v <> INil.
proof. smt(). qed.

lemma match_goal (v : bool array<:4> ivec<:2>) :
  match ICons witness v with INil => false | ICons _ _ => true end.
proof. smt(). qed.

op hd {n} (d : bool array<:n>) (v : bool array<:n> ivec<:n>) : bool array<:n> =
  with v = INil      => d
  with v = ICons x _ => x.

lemma hd_set (d : bool array<:8>) (v : bool array<:8> ivec<:8>) :
  (hd d v).[0 <- true].[0] = true.
proof. smt(get_set). qed.

lemma hd_cons (d x : bool array<:8>) (v : bool array<:8> ivec<:8>) :
  hd d (ICons x v) = x.
proof. smt(). qed.

lemma match_bound (v : bool array<:8> ivec<:2>) :
  match v with INil => true | ICons x _ => x.[1 <- true].[1] end.
proof. smt(get_set). qed.

lemma box_eq (a b : bool array<:4>) : Box a = Box b => a = b.
proof. smt(). qed.

lemma opt_cases (x : opt<:3>) : x = ONone \/ exists a, x = OSome a.
proof. smt(). qed.
