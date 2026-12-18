(* -------------------------------------------------------------------- *)
(* Procedures parameterised by integer indices: a tutorial.

   [int array<:n>] (theory [IArray]) is the type of the arrays of
   integers of length [n].  A procedure can be parameterised by such
   indices, written between braces after its name:

     proc copy {n} (t : int array<:n>) : int array<:n>

   Each instance [M.copy[:e]] of the procedure is a procedure of its
   own; the index is inferred at call sites from the types of the
   arguments.  A judgment is about one instance, and a lemma states it
   for all indices by binding them in prenex position:

     lemma copyP {n} ... : hoare [M.copy[:n] : ... ==> ...].

   This file shows the common patterns: loops up to [n], total
   correctness, procedures with several indices, equivalences and
   probabilities, abstract adversaries with indexed oracles, and
   sections generalising over a declared index. *)

require import AllCore IArray.

(* -------------------------------------------------------------------- *)
(* Two implementations of the copy of an array: a forward and a backward
   loop.  [r.[i] <- e] is an assignment to the [i]-th cell of [r]. *)
module M = {
  proc copy {n} (t : int array<:n>) : int array<:n> = {
    var r : int array<:n>;
    var i : int;

    r <- offun (fun _ => 0);
    i <- 0;
    while (i < n) {
      r.[i] <- t.[i];
      i <- i + 1;
    }
    return r;
  }

  proc copy_back {n} (t : int array<:n>) : int array<:n> = {
    var r : int array<:n>;
    var i : int;

    r <- offun (fun _ => 0);
    i <- n - 1;
    while (0 <= i) {
      r.[i] <- t.[i];
      i <- i - 1;
    }
    return r;
  }

  (* Two indices.  The index of the result is an expression; the calls
     to [copy] are at the indices [n] and [m], inferred from the types
     of [t] and [u] (one could write [copy[:n](t)]). *)
  proc concat {n m} (t : int array<:n>, u : int array<:m>) : int array<:n + m> = {
    var t', u';

    t' <@ copy(t);
    u' <@ copy(u);
    return offun (fun i => if i < n then t'.[i] else u'.[i - n]);
  }
}.

(* -------------------------------------------------------------------- *)
(* Functional correctness, for all [n].  The index [n] is an integer in
   the proof: it can be used in the invariant, and [ge0_index] says that
   it is non-negative.

   Note: [smt] skips the goals that mention arrays of symbolic size
   ("constructs not yet exported (indexed types)"): the facts on arrays
   are proved with the lemmas of [IArray] ([get_set], [eq_from_get],
   [offunE], ...), and [smt] (here [/#]) is used on integer goals. *)
lemma copyP {n} (t0 : int array<:n>) :
  hoare [M.copy[:n] : t = t0 ==> res = t0].
proof.
proc.
while (t = t0 /\ 0 <= i <= n /\ forall j, 0 <= j < i => r.[j] = t.[j]).
+ auto => &hr [#] -> ge0i lein h ltin /=.
  split; first smt().
  move=> j rng; rewrite get_set 1:/#.
  case: (j = i{hr}) => // ne; apply h; smt().
auto => &hr -> /=; split; first smt(ge0_index).
move=> i r ? [#] ? ? h; apply eq_from_get => j rng; apply h; smt().
qed.

lemma copy_ll {n} : islossless M.copy[:n].
proof. by proc; while true (n - i); auto => /#. qed.

(* Total correctness: [conseq] combines the two lemmas, at the same
   instance [M.copy[:n]]. *)
lemma copy_tot {n} (t0 : int array<:n>) :
  phoare [M.copy[:n] : t = t0 ==> res = t0] = 1%r.
proof. by conseq copy_ll (copyP t0). qed.

lemma copy_backP {n} (t0 : int array<:n>) :
  hoare [M.copy_back[:n] : t = t0 ==> res = t0].
proof.
proc.
while (t = t0 /\ -1 <= i < n /\ forall j, i < j < n => r.[j] = t.[j]).
+ auto => &hr [#] -> ge0i lein h lti /=.
  split; first smt().
  move=> j rng; rewrite get_set 1:/#.
  case: (j = i{hr}) => // ne; apply h; smt().
auto => &hr -> /=; split; first smt(ge0_index).
move=> i r ? [#] ? ? h; apply eq_from_get => j rng; apply h; smt().
qed.

lemma copy_back_ll {n} : islossless M.copy_back[:n].
proof. by proc; while true (i + 1); auto => /#. qed.

lemma copy_back_tot {n} (t0 : int array<:n>) :
  phoare [M.copy_back[:n] : t = t0 ==> res = t0] = 1%r.
proof. by conseq copy_back_ll (copy_backP t0). qed.

(* -------------------------------------------------------------------- *)
(* Two indices: [call] instantiates [copyP] at the index of each call
   ([n] for [t], [m] for [u]). *)
op app {n m} (t : int array<:n>) (u : int array<:m>) : int array<:n + m> =
  offun (fun i => if i < n then t.[i] else u.[i - n]).

lemma concatP {n m} (t0 : int array<:n>) (u0 : int array<:m>) :
  hoare [M.concat[:n, m] : t = t0 /\ u = u0 ==> res = app t0 u0].
proof.
proc.
call (copyP u0); call (copyP t0).
by auto.
qed.

(* -------------------------------------------------------------------- *)
(* An equivalence between the two loops, for all [n] (both sides are at
   the same index here, but they need not be).  [proc*] turns it into an
   equivalence between two calls, discharged with the total correctness
   lemmas on each side. *)
lemma copy_eq {n} : equiv [M.copy[:n] ~ M.copy_back[:n] : ={t} ==> ={res}].
proof.
proc*.
exists* t{1}; elim* => t0.
call{1} (copy_tot t0); call{2} (copy_back_tot t0).
by auto.
qed.

(* Probabilities: [byphoare] and [byequiv] use the lemmas at the
   instance named in [Pr[...]]. *)
lemma copy_pr {n} (t0 : int array<:n>) &m :
  Pr[M.copy[:n](t0) @ &m : res = t0] = 1%r.
proof. by byphoare (copy_tot t0). qed.

lemma copy_copy_back_pr {n} (t0 : int array<:n>) (P : int array<:n> -> bool) &m :
  Pr[M.copy[:n](t0) @ &m : P res] = Pr[M.copy_back[:n](t0) @ &m : P res].
proof. by byequiv copy_eq. qed.

(* -------------------------------------------------------------------- *)
(* Abstract adversaries.  The oracle of the adversary has an index
   parameter: the adversary may call it at any size.  A module matches
   a module type only if its procedures have the same number of index
   parameters, position by position.  [Fwd] and [Bwd] use procedure
   aliases, which have the index parameters of the aliased procedure. *)
module type Copier = {
  proc copy {n} (t : int array<:n>) : int array<:n>
}.

module Fwd : Copier = { proc copy = M.copy }.
module Bwd : Copier = { proc copy = M.copy_back }.

module type Adv (O : Copier) = {
  proc run {k} (t : int array<:k>) : bool
}.

module Game (O : Copier) (A : Adv) = {
  proc main {k} (t : int array<:k>) : bool = {
    var b;

    b <@ A(O).run(t);
    return b;
  }
}.

(* The rule for abstract procedures states the judgment on the oracle
   for a fresh index variable (here [n], it would be renamed if [n] was
   already used): it must hold at every size.  In an equivalence, the
   two oracles are called at the same indices. *)
lemma adv_eq {k} (A <: Adv) :
  equiv [A(Fwd).run[:k] ~ A(Bwd).run[:k] : ={t, glob A} ==> ={res, glob A}].
proof.
proc (true) => //.
by conseq (copy_eq[:n]).
qed.

lemma game_pr {k} (A <: Adv) (t0 : int array<:k>) &m :
    Pr[Game(Fwd, A).main[:k](t0) @ &m : res]
  = Pr[Game(Bwd, A).main[:k](t0) @ &m : res].
proof. by byequiv => //; proc; call (adv_eq A). qed.

(* [sim] also analyses the oracles at a fresh index.  It cannot relate
   [Fwd.copy] and [Bwd.copy] by itself: they are given a specification,
   which, without index, is about all their instances.  It becomes a
   subgoal for a fresh index [n]. *)
lemma game_eq {k} (A <: Adv) :
  equiv [Game(Fwd, A).main[:k] ~ Game(Bwd, A).main[:k] :
    ={t, glob A} ==> ={res, glob A}].
proof.
proc.
sim (Fwd.copy ~ Bwd.copy : true).
by conseq (copy_eq[:n]).
qed.

(* [call] with an invariant: the oracle subgoal is again stated for a
   fresh index. *)
module Count (O : Copier) = {
  var c : int

  proc copy {n} (t : int array<:n>) : int array<:n> = {
    var r;

    c <- c + 1;
    r <@ O.copy(t);
    return r;
  }
}.

module CGame (A : Adv) = {
  proc main {k} (t : int array<:k>) : bool = {
    var b;

    Count.c <- 0;
    b <@ A(Count(Fwd)).run(t);
    return b;
  }
}.

lemma cgame_c {k} (A <: Adv {-Count}) :
  hoare [CGame(A).main[:k] : true ==> 0 <= Count.c].
proof.
proc.
call (_ : 0 <= Count.c).
+ by proc; ecall (copyP t); auto => /#.
by auto.
qed.

(* Limitation: the losslessness of [A(O).run] (rule [proc] on a
   [phoare]/[islossless] goal, or the up-to-bad rules) cannot be derived
   from that of the oracle when the oracle has index parameters: the
   hypothesis on the adversary would quantify over the indices of the
   oracle under an implication.  Such goals are rejected.  The tactics
   [eager], [fel] and [outline] do not handle procedures with index
   parameters either. *)

(* -------------------------------------------------------------------- *)
(* Sections.  Inside a section, [declare index {n}] declares an index
   that the operators, types, procedures and lemmas of the section can
   use without binding it.  At [end section], everything that depends
   on [n] is generalised over it: [op rev {n}], [proc Rev.rev {n}], and
   the lemmas, which get an index binder [{n}] (declared indices come
   first, in declaration order, before the own index parameters). *)
section Reverse.
declare index {n}.

op rev (t : int array<:n>) : int array<:n> = offun (fun i => t.[n - 1 - i]).

module Rev = {
  proc rev (t : int array<:n>) : int array<:n> = {
    var r : int array<:n>;
    var i : int;

    r <- offun (fun _ => 0);
    i <- 0;
    while (i < n) {
      r.[n - 1 - i] <- t.[i];
      i <- i + 1;
    }
    return r;
  }
}.

(* Inside the section, [Rev.rev] has no index parameter. *)
lemma revP (t0 : int array<:n>) : hoare [Rev.rev : t = t0 ==> res = rev t0].
proof.
proc.
while (t = t0 /\ 0 <= i <= n /\ forall j, 0 <= j < i => r.[n - 1 - j] = t.[j]).
+ auto => &hr [#] -> ge0i lein h lti /=.
  split; first smt().
  move=> j rng; rewrite get_set 1:/#.
  case: (j = i{hr}) => [-> // | ne].
  rewrite (_ : n - 1 - j <> n - 1 - i{hr}) 1:/# /=.
  by apply h; smt().
auto => &hr -> /=; split; first smt(ge0_index).
move=> i r ? [#] ? ? h; apply eq_from_get => j rng.
by rewrite /rev offunE //= -h 1:/#; congr => /#.
qed.

(* The statement does not mention [n], but [Rev.rev] depends on it: the
   lemma is generalised too. *)
lemma rev_ll : islossless Rev.rev.
proof. by proc; while true (n - i); auto => /#. qed.

(* Procedures from outside the section are used at the declared index. *)
lemma rev_copy : equiv [Rev.rev ~ M.copy[:n] : ={t} ==> res{1} = rev res{2}].
proof.
proc*; exists* t{1}; elim* => t0.
call{1} (_ : t = t0 ==> res = rev t0).
+ by conseq rev_ll (revP t0).
call{2} (copy_tot t0).
by auto.
qed.
end section Reverse.

(* After the section:

     op rev {n} (t : int array<:n>) : int array<:n>
     module Rev = { proc rev {n} (t : int array<:n>) : int array<:n> ... }
     lemma revP {n} : forall t0, hoare [Rev.rev[:n] : ... ==> ...]
     lemma rev_ll {n} : islossless Rev.rev[:n]
     lemma rev_copy {n} : equiv [Rev.rev[:n] ~ M.copy[:n] : ...] *)

(* Use at a concrete size: the index of [revP] is inferred from [t0]. *)
lemma rev16 (t0 : int array<:16>) :
  hoare [Rev.rev[:16] : t = t0 ==> res = rev t0].
proof. exact (revP t0). qed.

lemma rev_copy16 :
  equiv [Rev.rev[:16] ~ M.copy[:16] : ={t} ==> res{1} = rev res{2}].
proof. exact (rev_copy[:16]). qed.

(* Use at a symbolic size, through calls. *)
lemma revK {k} (t : int array<:k>) : rev (rev t) = t.
proof.
apply eq_from_get => i rng.
by rewrite /rev offunE //= offunE 1:/# /=; congr => /#.
qed.

module UseRev = {
  proc twice {k} (t : int array<:k>) : int array<:k> = {
    t <@ Rev.rev(t);
    t <@ Rev.rev(t);
    return t;
  }
}.

lemma twiceP {k} (t0 : int array<:k>) :
  hoare [UseRev.twice[:k] : t = t0 ==> res = t0].
proof.
proc.
call (revP (rev t0)); call (revP t0).
by auto => />; rewrite revK.
qed.
