(* Judgments about procedures parameterised by indices.

   A judgment is about one instance of the procedure, which it names
   with its indices: [hoare [M.f[:n] : ...]].  A statement about every
   instance is a lemma generalised over the index, [lemma L {n} : ...]. *)

require import AllCore IArray Distr DBool Xreal.

(* -------------------------------------------------------------------- *)
module M = {
  proc set0 {n} (t : int array<:n>) : int array<:n> = {
    t <- t.[0 <- 1];
    return t;
  }

  proc size {n} () : int = {
    return n;
  }

  proc plain () : int = {
    return 3;
  }

  proc twice {n} (t : int array<:n>) : int array<:n> = {
    t <@ set0(t);
    t <@ set0(t);
    return t;
  }

  proc two {n} () : int = {
    var x, y;

    x <@ size[:n]();
    y <@ size[:n + 1]();
    return x + y;
  }

  proc at8 (t : int array<:8>) : int array<:8> = {
    t <@ set0(t);
    return t;
  }

  proc samp {n} () : bool * int = {
    var b;

    b <$ {0,1};
    return (b, n);
  }
}.

(* -------------------------------------------------------------------- *)
(* Hoare logic: [proc], and the index as an integer of the logic. *)
lemma set0P {n} : hoare [M.set0[:n] : 0 < n ==> res.[0] = 1].
proof. by proc; auto => /> &hr lt0n; rewrite get_set. qed.

lemma sizeP {n} : hoare [M.size[:n] : true ==> res = n].
proof. by proc; auto. qed.

(* an index expression *)
lemma sizeSP {n} : hoare [M.size[:n + 1] : true ==> res = n + 1].
proof. by proc; auto. qed.

expect "* In [lemmas or axioms]:

lemma sizeSP {n}: hoare[ M.size[:n + 1] : true ==> res = n + 1 ]." by print sizeSP.

(* -------------------------------------------------------------------- *)
(* [call]: the indices of the contract are those of the call. *)
lemma twiceP {n} : hoare [M.twice[:n] : 0 < n ==> res.[0] = 1].
proof. by proc; call (set0P[:n]); call set0P; auto. qed.

lemma at8P : hoare [M.at8 : true ==> res.[0] = 1].
proof. by proc; call set0P; auto. qed.

lemma twoP {n} : hoare [M.two[:n] : true ==> res = 2 * n + 1].
proof.
proc.
call (_ : true ==> res = n + 1); first by proc; auto.
call (_ : true ==> res = n); first by proc; auto.
by auto => /#.
qed.

(* a contract stated at [n + 1], a contract stated at [n] *)
lemma twoP' {n} : hoare [M.two[:n] : true ==> res = 2 * n + 1].
proof. by proc; call sizeSP; call sizeP; auto => /#. qed.

(* [ecall] *)
lemma set0P_x {n} (x : int) :
  hoare [M.set0[:n] : 0 < n /\ x = 3 ==> res.[0] = 1].
proof. by proc; auto => /> &hr lt0n; rewrite get_set. qed.

lemma twiceP' {n} : hoare [M.twice[:n] : 0 < n ==> res.[0] = 1].
proof. by proc; ecall (set0P_x[:n] 3); ecall (set0P_x 3); auto. qed.

(* -------------------------------------------------------------------- *)
(* [conseq], and the application of a lemma at an instance. *)
lemma size_conseq {n} : hoare [M.size[:n] : true ==> res = n /\ true].
proof. by conseq sizeP. qed.

lemma size8 : hoare [M.size[:8] : true ==> res = 8].
proof. exact sizeP. qed.

lemma size8' : hoare [M.size[:8] : true ==> res = 8].
proof. exact (sizeP[:8]). qed.

(* -------------------------------------------------------------------- *)
(* Probabilistic and expectation Hoare logic, losslessness. *)
lemma size_ph {n} : phoare [M.size[:n] : true ==> res = n] = 1%r.
proof. by proc; auto. qed.

lemma two_ph {n} : phoare [M.two[:n] : true ==> res = 2 * n + 1] = 1%r.
proof.
proc.
call (_ : true ==> res = n + 1); first by proc; auto.
call size_ph.
by auto => /#.
qed.

lemma size_eh {n} : ehoare [M.size[:n] : n%r%xr ==> res%r%xr].
proof. by proc; auto. qed.

lemma set0_ll {n} : islossless M.set0[:n].
proof. by proc; auto. qed.

lemma twice_ll {n} : islossless M.twice[:n].
proof. by proc; do 2! call set0_ll. qed.

(* -------------------------------------------------------------------- *)
(* Relational logic: the two sides have their own indices. *)
lemma set0_eq {n} : equiv [M.set0[:n] ~ M.set0[:n] : ={t} ==> ={res}].
proof. by proc; auto. qed.

lemma twice_eq {n} : equiv [M.twice[:n] ~ M.twice[:n] : ={t} ==> ={res}].
proof. by proc; do 2! call set0_eq. qed.

lemma twice_eq' {n} : equiv [M.twice[:n] ~ M.twice[:n] : ={t} ==> ={res}].
proof. by proc; inline *; auto. qed.

lemma samp_eq {n m} :
  equiv [M.samp[:n] ~ M.samp[:m] : true ==> res{1}.`1 = res{2}.`1].
proof. by proc; auto. qed.

lemma size_trans {n} : equiv [M.size[:n] ~ M.size[:n] : true ==> ={res}].
proof.
transitivity M.size[:n] (true ==> ={res}) (true ==> ={res}) => //.
+ by proc; auto.
by proc; auto.
qed.

(* -------------------------------------------------------------------- *)
(* Probabilities. *)
lemma size_pr {n} &m :
  Pr[M.size[:n]() @ &m : res = 3] = if n = 3 then 1%r else 0%r.
proof.
case: (n = 3) => h.
+ by byphoare => //; proc; auto => /#.
by byphoare => //; hoare; proc; auto => /#.
qed.

lemma size_pr' {n} &m : Pr[M.size[:n]() @ &m : res = n] = 1%r.
proof. by byphoare size_ph. qed.

lemma samp_pr_eq {n m} &m :
  Pr[M.samp[:n]() @ &m : res.`1] = Pr[M.samp[:m]() @ &m : res.`1].
proof. by byequiv samp_eq => // &1 &2 ->. qed.

(* rewriting with a lemma on a probability *)
lemma size_pr35 &m :
  Pr[M.size[:3]() @ &m : res = 3] <> Pr[M.size[:5]() @ &m : res = 3].
proof. by rewrite (size_pr[:3] &m) (size_pr[:5] &m). qed.

(* smt: two instances of a procedure are two different procedures *)
lemma size_pr35' &m :
  Pr[M.size[:3]() @ &m : res = 3] <> Pr[M.size[:5]() @ &m : res = 3].
proof. smt(size_pr). qed.

lemma L &m :
  Pr[M.size[:3]() @ &m : res = 3] = Pr[M.size[:5]() @ &m : res = 3].
proof.
fail smt().
abort.

(* -------------------------------------------------------------------- *)
(* The indices are mandatory in a judgment: nothing determines them. *)
expect fail "invalid index application for `M.size': 1 index argument(s) expected, 0 given"
lemma E1 : hoare [M.size : true ==> true].

expect fail "invalid index application for `M.plain': 0 index argument(s) expected, 1 given"
lemma E2 : hoare [M.plain[:3] : true ==> true].

expect fail "invalid index application for `M.size': 1 index argument(s) expected, 2 given"
lemma E3 {n} : hoare [M.size[:n, n] : true ==> true].

expect fail "invalid index application for `M.size': 1 index argument(s) expected, 0 given"
lemma E4 &m : Pr[M.size() @ &m : true] = 1%r.

(* An index is bound by the lemma, not by a quantifier. *)
expect fail "unbound index variable: `n'"
lemma E5 : forall (n : int), hoare [M.size[:n] : true ==> res = n].

(* [sim] does not handle procedures with index parameters. *)
lemma twice_sim {n} : equiv [M.twice[:n] ~ M.twice[:n] : ={t} ==> ={res}].
proof.
fail sim.
abort.
