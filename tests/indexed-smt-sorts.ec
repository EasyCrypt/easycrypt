(* Each instance of an indexed type has its own Why3 sort: values of
   different widths are never conflated by smt. *)

require import AllCore List IntDiv IArray.

(* -------------------------------------------------------------------- *)
(* Soundness: each of the goals below was proved by smt when the indices
   were erased from the sorts, or with the function values of the
   indexed types erased. *)

lemma w_hyps (x : bool array<:4>) (y : bool array<:8>) :
  x = witness => y = witness => false.
proof. move=> hx hy. fail smt timeout=1 wantedlemmas=(). abort.

lemma w_quant :
  forall (x : bool array<:4>) (y : bool array<:8>), x = witness => y = witness => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma w_same_width :
  forall (x : bool array<:4>) (y : bool array<:4>), x = witness => y = witness => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

op w {n} : bool array<:n> = witness.

lemma w_op (P : bool array<:4> -> bool) : P w[:4] => false.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma L0 : injective (fun (_ : bool array<:0>) => 0).
proof. by move=> x y _; apply/eq_from_get => i [] /lezNgt. qed.

op alleq ['a] = forall (x y : 'a), x = y.

lemma L0' : alleq<:bool array<:0> >.
proof. by move=> x y; apply/eq_from_get => i [] /lezNgt. qed.

lemma L1 : exists (x y : bool array<:1>), x <> y.
proof.
exists (offun (fun _ => true)) (offun (fun _ => false)).
apply/negP => /(congr1 (fun (a : bool array<:1>) => a.[0])).
by rewrite /= !offunE.
qed.

lemma inj_false : false.
proof. fail smt timeout=1 wantedlemmas=(L0 L1). abort.

lemma alleq_false : false.
proof. fail smt timeout=1 wantedlemmas=(L0' L1). abort.

lemma one_elt (x y : bool array<:0>) : x = y.
proof. by apply/eq_from_get => i [] /lezNgt. qed.

lemma eq0 : (=) (witness<:bool array<:0> >) = predT.
proof. by apply/fun_ext => x; rewrite /predT /= eqT; apply/one_elt. qed.

lemma eq_false : false.
proof. fail smt timeout=1 wantedlemmas=(eq0 L1). abort.

op f {n} (x : bool array<:n>) : bool array<:n> = x.
op h {n} (x : bool array<:n>) : bool array<:n> = witness.

lemma fh0 : f[:0] = h[:0].
proof. by apply/fun_ext => x; apply/one_elt. qed.

lemma fh_false : false.
proof. fail smt timeout=1 wantedlemmas=(fh0 L1). abort.

lemma lam0 : (fun (x : bool array<:0>) => x) = (fun _ => witness).
proof. by apply/fun_ext => x; apply/one_elt. qed.

lemma lam_false : false.
proof. fail smt timeout=1 wantedlemmas=(lam0 L1). abort.

op c ['a] : int.

lemma phantom : c<:bool array<:4> > = c<:bool array<:8> >.
proof. fail smt timeout=1 wantedlemmas=(). abort.

op g ['a] : 'a -> int.

lemma absop : g witness<:bool array<:4> > = g witness<:bool array<:8> >.
proof. fail smt timeout=1 wantedlemmas=(). abort.

lemma sym_shift {n} (x : bool array<:n>) (y : bool array<:n+1>) :
  x = witness => y = witness => false.
proof. move=> hx hy. fail smt timeout=1 wantedlemmas=(). abort.

(* -------------------------------------------------------------------- *)
(* Completeness: lemmas generic in their indices are instantiated at the
   instances of the goal, nested ones included. *)

op extract {n k l} (a : bool array<:n> array<:k>) (off : int) : bool array<:l> =
  offun (fun i => a.[(off + i) %/ n].[(off + i) %% n]).

lemma extractE {n k l} (a : bool array<:n> array<:k>) (off i : int) :
  0 <= i < l => (extract[:n, k, l] a off).[i] = a.[(off + i) %/ n].[(off + i) %% n].
proof. by move=> hi; rewrite /extract offunE. qed.

lemma t_extract (a : bool array<:64> array<:4>) :
  (extract[:64, 4, 16] a 100).[3] = a.[1].[39].
proof. smt(extractE). qed.

lemma t_nested (t : bool array<:8> array<:4>) (b : bool) :
  t.[1].[2 <- b].[2] = b.
proof. smt(get_set). qed.

lemma t_nested_sym {n} (t : bool array<:n+3> array<:4>) (b : bool) :
  t.[1].[2 <- b].[2] = b.
proof. smt(get_set). qed.

module M = {
  var g : bool array<:8>

  proc f(t : bool array<:8>) : bool = { t.[2] <- true; return t.[2]; }
  proc h() : bool = { g.[2] <- true; return g.[2]; }
}.

lemma t_pvar : hoare [M.f : true ==> res].
proof. proc; wp; skip => &hr _; smt(get_set). qed.

lemma t_glob : hoare [M.h : true ==> res].
proof. proc; wp; skip => &hr _; smt(get_set). qed.

lemma t_foldl (a : bool array<:8>) (l : int list) :
  (foldl (fun (x : bool array<:8>) (i : int) => x.[i <- true]) a l).[2 <- false].[2] = false.
proof. smt(get_set). qed.

lemma t_oor (a : bool array<:8> array<:2>) : a.[5] = witness.
proof. smt(get_default). qed.

lemma t_oor_size (a : bool array<:8> array<:2>) : size (ofarr a.[5]) = 8.
proof. smt(size_ofarr). qed.
