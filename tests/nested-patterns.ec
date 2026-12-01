(* Nested patterns in `match` (expressions, formulas and statements),
   including tuple, record and as-patterns. *)

require import AllCore List FMap.

type msg, st, key.

type status = [
  | IWait    of msg & st
  | Accepted of msg & key
  | Rejected
].

type session = { peer : int; status : status; revealed : bool; }.

(* -------------------------------------------------------------------- *)
(* Nested constructors                                                  *)
op f1 (o : status option) : msg option =
  match o with
  | Some (IWait m _)    => Some m
  | Some (Accepted m _) => Some m
  | _                   => None
  end.

lemma f1_1 m s : f1 (Some (IWait m s)) = Some m by done.
lemma f1_2 : f1 (Some Rejected) = None by done.
lemma f1_3 : f1 None = None by done.

(* -------------------------------------------------------------------- *)
(* A name in argument position is a constructor when it resolves to a
   constructor of the expected type...                                  *)
op f2 (o : status option) : bool =
  match o with
  | Some Rejected => true
  | _             => false
  end.

lemma f2_1 : f2 (Some Rejected) by done.
lemma f2_2 m k : !f2 (Some (Accepted m k)) by done.

(* ... and a binder otherwise, even if it is a constructor of some
   other type.                                                          *)
op f3 (o : int option) : int =
  match o with
  | Some Rejected => Rejected + 1
  | None          => 0
  end.

lemma f3_1 : f3 (Some 1) = 2 by done.

(* -------------------------------------------------------------------- *)
(* Tuples                                                               *)
op f4 (o : (msg * key) option) : msg option =
  match o with
  | Some (m, _) => Some m
  | None        => None
  end.

expect "op f4 (o : (msg * key) option) : msg option =
  match o with | None => None<:msg> | Some x => Some x.`1 end."
by print op f4.

op f5 (a b : int option) : int =
  match (a, b) with
  | (Some x, Some y) => x + y
  | (Some x, None  ) => x
  | (None  , Some y) => y
  | (None  , None  ) => 0
  end.

lemma f5_1 : f5 (Some 1) (Some 2) = 3 by done.
lemma f5_2 : f5 None (Some 2) = 2 by done.
lemma f5_3 : f5 (Some 1) None = 1 by done.
lemma f5_4 : f5 None None = 0 by done.

(* The order of the branches matters *)
op f6 (a b : status option) : int =
  match (a, b) with
  | (Some Rejected, _) => 0
  | (_, Some Rejected) => 1
  | _                  => 2
  end.

lemma f6_1 : f6 (Some Rejected) (Some Rejected) = 0 by done.
lemma f6_2 m k : f6 (Some (Accepted m k)) (Some Rejected) = 1 by done.
lemma f6_3 : f6 None None = 2 by done.

(* -------------------------------------------------------------------- *)
(* Records and as-patterns                                              *)
op f7 (o : session option) : (session * msg) option =
  match o with
  | Some ({| status = IWait m _ |} as s) => Some (s, m)
  | _ => None
  end.

lemma f7_1 p m s b :
  let x = {| peer = p; status = IWait m s; revealed = b; |} in
  f7 (Some x) = Some (x, m).
proof. done. qed.

lemma f7_2 p b :
  f7 (Some {| peer = p; status = Rejected; revealed = b; |}) = None.
proof. done. qed.

op f8 (s : session) : int =
  match s with
  | {| peer = p; status = Rejected |} => p
  | _ => 0
  end.

lemma f8_1 p b : f8 {| peer = p; status = Rejected; revealed = b; |} = p by done.
lemma f8_2 p m k b :
  f8 {| peer = p; status = Accepted m k; revealed = b; |} = 0 by done.

(* The expected type selects the record when a field name is shared *)
theory SharedField.
  theory R2.
    type session2 = { status : int; other : bool; }.
  end R2.

  import R2.

  op f (o : session option) (o2 : session2 option) : int =
    match (o, o2) with
    | (Some {| status = Rejected |}, Some {| status = n |}) => n
    | _ => 0
    end.

  lemma f_1 p b c :
    f (Some {| peer = p; Top.status = Rejected; revealed = b; |})
      (Some {| R2.status = 3; other = c; |}) = 3.
  proof. done. qed.
end SharedField.

(* -------------------------------------------------------------------- *)
(* Lists                                                                *)

(* Infix constructors follow the precedence and the associativity of
   the corresponding operators: `::` is right-associative *)
op f9 (s : int list) : int =
  match s with
  | x :: y :: _ => x + y
  | x :: []     => x
  | []          => 0
  end.

lemma f9_1 : f9 [1; 2; 3] = 3 by done.
lemma f9_2 : f9 [4] = 4 by done.
lemma f9_3 : f9 [] = 0 by done.

(* List literals *)
op f10 (s : int list) : int =
  match s with
  | []               => 0
  | [x]              => x
  | [x; y]           => x + y
  | x :: _ :: _ :: _ => -x
  end.

lemma f10_1 : f10 [1; 2] = 3 by done.
lemma f10_2 : f10 [5] = 5 by done.
lemma f10_3 : f10 [1; 2; 3] = -1 by done.
lemma f10_4 : f10 [] = 0 by done.

(* The application of a constructor binds tighter *)
op f11 (s : int option list) : int =
  match s with
  | Some x :: Some y :: _ => x + y
  | [Some x; None]        => x
  | None :: _             => 1
  | _                     => 0
  end.

lemma f11_1 : f11 [Some 2; Some 3; None] = 5 by done.
lemma f11_2 : f11 [Some 2; None] = 2 by done.
lemma f11_3 : f11 [None; Some 1] = 1 by done.
lemma f11_4 : f11 [Some 2] = 0 by done.

op f12 (o : (int list * int) option) : int =
  match o with
  | Some (x :: y :: _, n) => x + y + n
  | Some ([x], n)         => x + n
  | Some (([] as s), n)   => size s + n
  | None                  => 0
  end.

lemma f12_1 : f12 (Some ([1; 2; 3], 10)) = 13 by done.
lemma f12_2 : f12 (Some ([1], 10)) = 11 by done.
lemma f12_3 : f12 (Some ([], 10)) = 10 by done.

(* Operators defined by cases still accept flat infix patterns *)
op f13 (s : int list) : int =
  with s = []      => 0
  with s = x :: xs => x + f13 xs.

lemma f13_1 : f13 [1; 2; 3] = 6 by done.

(* -------------------------------------------------------------------- *)
(* Formulas                                                             *)
lemma L1 (o : (int * int) option) :
  match o with Some (x, y) => x + y = y + x | None => true end.
proof. by case: o => //= -[x y]; ring. qed.

(* -------------------------------------------------------------------- *)
(* Statements                                                           *)
module M = {
  var db : (int, session) fmap

  proc send(i : int, k : key) : msg option = {
    var r <- None;

    match db.[i] with
    | Some ({| status = IWait m _ |} as s) => {
        db.[i] <- {| s with status = Accepted m k |};
        r <- Some m;
      }
    | _ => { }
    end;
    return r;
  }

  proc key(i : int) : key option = {
    var r <- None;

    if (db.[i] is Some {| status = Accepted _ k |}) {
      r <- Some k;
    }
    return r;
  }

  proc fst(o : (msg * key) option) : msg option = {
    var r <- None;

    if (o is Some (m, _)) {
      r <- Some m;
    }
    return r;
  }

  proc lst(s : int list) : int = {
    var r <- 0;

    match s with
    | x :: y :: _ => { r <- x + y; }
    | [x]         => { r <- x; }
    | []          => { }
    end;
    if (s is [_; _; z]) { r <- z; }
    return r;
  }

  (* The variables bound by the patterns are not affected by the
     assignments of the branch *)
  proc both(a : int option, b : int option) : int = {
    var r <- 0;

    match (a, b) with
    | (Some x, Some y) => { a <- None; b <- None; r <- x + y; }
    | _ => { }
    end;
    return r;
  }
}.

lemma lst_1 : hoare[M.lst : s = [1; 2; 3] ==> res = 3] by proc; auto.
lemma lst_2 : hoare[M.lst : s = [1; 2] ==> res = 3] by proc; auto.

lemma both_spec : hoare[M.both : a = Some 1 /\ b = Some 2 ==> res = 3].
proof. by proc; auto. qed.

lemma fst_spec m0 k0 : hoare[M.fst : o = Some (m0, k0) ==> res = Some m0].
proof. by proc; auto. qed.

lemma send_spec p m0 s0 k0 :
  hoare[M.send :
       k = k0
    /\ M.db.[i] = Some {| peer = p; status = IWait m0 s0; revealed = false; |}
    ==> res = Some m0].
proof. by proc; auto => /> &hr ->. qed.

(* -------------------------------------------------------------------- *)
(* Errors                                                               *)

(* Non-exhaustive *)
fail op e1 (o : status option) : bool =
  match o with | Some (IWait _ _) => true | None => false end.

fail op e2 (a b : bool option) : bool =
  match (a, b) with | (Some _, _) => true | (_, Some x) => x end.

fail op e3 (s : session) : bool =
  match s with | {| status = Rejected |} => true end.

fail op e3b (s : int list) : int =
  match s with | x :: y :: _ => 0 | [] => 1 end.

(* Unreachable branch *)
fail op e4 (o : status option) : bool =
  match o with | Some _ => true | Some Rejected => false | None => false end.

fail op e4b (s : int list) : int =
  match s with | [x; y] => 0 | _ :: _ => 1 | [] => 1 | [z] => 2 end.

(* Non-linear pattern *)
fail op e5 (o : (msg * msg) option) : msg option =
  match o with | Some (m, m) => Some m | None => None end.

(* Arity *)
fail op e6 (o : status option) : bool =
  match o with | Some (IWait m) => true | _ => false end.

(* A name at the root of a pattern must be a constructor *)
fail op e7 (o : status option) : bool =
  match o with | x => true end.

(* Booleans are not a datatype *)
fail op e7b (o : bool option) : bool =
  match o with | Some true => true | _ => false end.

(* Type mismatch in a sub-pattern *)
fail op e8 (o : status option) : bool =
  match o with | Some (Some _) => true | _ => false end.

(* In a statement, a pattern variable must occur below a constructor *)
fail module E9 = {
  proc f(a : int, b : int option) : int = {
    var r <- 0;
    match (a, b) with | (x, Some y) => { r <- x + y; } | _ => { } end;
    return r;
  }
}.

(* Operators defined by cases only accept flat patterns *)
fail op e10 (o : status option) : bool =
  with o = Some (IWait _ _) => true
  with o = Some _ => false
  with o = None => false.
