(* Lemmas generic in indices occurring in index positions are sent to
   smt at the instances given in the hints (`lemma[:...]`), and at the
   instances of the goal and its hypotheses (automatic round, disabled
   by the `noidxinst` option). *)

require import AllCore List IntDiv IArray.

(* [smt_opaque]: the instances of the body of [cat] are not those of the
   goal. *)
op [smt_opaque] cat {n m} (a : int array<:n>) (b : int array<:m>) : int array<:n + m> =
  mkarr (ofarr a ++ ofarr b).

lemma get_cat {n m} (a : int array<:n>) (b : int array<:m>) i :
  (cat a b).[i] = if i < n then a.[i] else b.[i - n].
proof.
rewrite getE /cat mkarrK; 1: by rewrite size_cat !size_ofarr.
by rewrite nth_cat size_ofarr -!getE.
qed.

op [smt_opaque] take {n m} (c : int array<:n + m>) : int array<:n> =
  mkarr (List.take n (ofarr c)).

op [smt_opaque] drop {n m} (c : int array<:n + m>) : int array<:m> =
  mkarr (List.drop n (ofarr c)).

axiom cat_take_drop {n m} (c : int array<:n + m>) :
  cat (take[:n, m] c) (drop[:n, m] c) = c.

(* -------------------------------------------------------------------- *)
(* Automatic round: the instances of the goal. *)

lemma conc_get_set (a : bool array<:4>) (b : bool) : a.[2 <- b].[2] = b.
proof. smt(get_set). qed.

lemma conc_cat (a : int array<:3>) (b : int array<:5>) i :
  3 <= i < 8 => (cat a b).[i] = b.[i - 3].
proof. smt(get_cat). qed.

lemma sym_cat {n m} (a : int array<:n>) (b : int array<:m>) i :
  0 <= i < n => (cat a b).[i] = a.[i].
proof. smt(get_cat). qed.

lemma hyp_get_set (a c : bool array<:4>) (P : bool -> bool) :
  c = a.[1 <- true] => P c.[1] => P true.
proof. smt(get_set). qed.

(* The lemmas of a theory, and those of the relevance selection, get the
   same round. *)
lemma conc_get_set_th (a : bool array<:4>) (b : bool) : a.[2 <- b].[2] = b.
proof. smt(@IArray). qed.

lemma conc_get_set_auto (a : bool array<:4>) (b : bool) : a.[2 <- b].[2] = b.
proof. smt. qed.

lemma sym_get_set_auto {n} (a : bool array<:n + 1>) (b : bool) :
  0 < n => a.[n <- b].[n] = b.
proof. smt. qed.

(* The values of [n] and [m] are found separately, on the arrays of the
   goal, and combined only if [array<:n + m>] is one of them. *)
lemma sym_split {n m} (c : int array<:n + m>) j :
  0 <= j < n + m =>
  c.[j] = if j < n then (take[:n, m] c).[j] else (drop[:n, m] c).[j - n].
proof. smt(cat_take_drop get_cat). qed.

(* -------------------------------------------------------------------- *)
(* Explicit instances: get_cat is needed at the instance of cat
   introduced by cat_take_drop, which does not occur in the goal. *)

lemma conc_drop (c : int array<:8>) : c.[4] = (drop[:3, 5] c).[1].
proof.
fail smt(cat_take_drop get_cat).
smt(cat_take_drop get_cat[:3, 5]).
qed.

lemma sym_drop {n m} (c : int array<:n + m>) j :
  0 <= j => c.[n + j] = (drop[:n, m] c).[j].
proof.
fail smt(cat_take_drop get_cat).
smt(cat_take_drop get_cat[:n, m]).
qed.

(* Named, partial instance: [n] is solved by the automatic round. *)
lemma sym_cat_named {n m} (a : int array<:n>) (b : int array<:m>) i :
  0 <= i < n => (cat a b).[i] = a.[i].
proof. smt(get_cat[:m = m]). qed.

(* An instance that does not fit the goal is useless. *)
lemma sym_cat_wrong {n m} (a : int array<:n>) (b : int array<:m>) i :
  0 <= i < n => (cat a b).[i] = a.[i].
proof. fail smt(get_cat[:m = m + 1]). abort.

(* -------------------------------------------------------------------- *)
(* Without the automatic round, only the explicit instances are sent. *)

lemma sym_cat_noauto {n m} (a : int array<:n>) (b : int array<:m>) i :
  0 <= i < n => (cat a b).[i] = a.[i].
proof.
fail smt noidxinst wantedlemmas=get_cat.
fail smt noidxinst wantedlemmas=(get_cat[:m = m]).
smt noidxinst wantedlemmas=(get_cat[:n, m]).
qed.

prover noidxinst.

lemma conc_get_set_noauto (a : bool array<:4>) (b : bool) : a.[2 <- b].[2] = b.
proof.
fail smt(get_set).
smt(get_set[:4]).
qed.

lemma conc_drop_noauto (c : int array<:8>) : c.[4] = (drop[:3, 5] c).[1].
proof.
fail smt(cat_take_drop get_cat[:3, 5]).
smt(cat_take_drop[:3, 5] get_cat[:3, 5]).
qed.

prover idxinst.

lemma conc_get_set_auto_again (a : bool array<:4>) (b : bool) : a.[2 <- b].[2] = b.
proof. smt(get_set). qed.
