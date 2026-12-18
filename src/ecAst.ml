(* -------------------------------------------------------------------- *)
open EcUtils
open EcSymbols
open EcIdent
open EcPath
open EcUid

module BI = EcBigInt

type memory = EcIdent.t

type 'a equality = 'a -> 'a -> bool
type 'a hash = 'a -> int
type 'a fv   = 'a -> int EcIdent.Mid.t

(* -------------------------------------------------------------------- *)
type pvar_kind =
  | PVKglob
  | PVKloc

type prog_var =
  | PVglob of EcPath.xpath
  | PVloc of EcSymbols.symbol

type equantif  = [ `ELambda | `EForall | `EExists ]

type quantif =
  | Lforall
  | Lexists
  | Llambda

(* -------------------------------------------------------------------- *)
type hoarecmp = FHle | FHeq | FHge

(* -------------------------------------------------------------------- *)

type 'a use_restr = {
  ur_pos : 'a option;   (* If not None, can use only element in this set. *)
  ur_neg : 'a;          (* Cannot use element in this set. *)
}

type mr_xpaths = EcPath.Sx.t use_restr
type mr_mpaths = EcPath.Sm.t use_restr

(* -------------------------------------------------------------------- *)
type ty = {
  ty_node : ty_node;
  ty_fv   : int Mid.t; (* only ident appearing in path *)
  ty_tag  : int;
}

and ty_node =
  | Tglob   of EcIdent.t (* The tuple of global variable of the module *)
  | Tunivar of EcUid.uid
  | Tvar    of EcIdent.t
  | Ttuple  of ty list
  | Tconstr of EcPath.path * targs
  | Tfun    of ty * ty

and tindex =
  | TIVar    of EcIdent.t
  | TIUnivar of EcUid.uid
  | TIConst  of EcBigInt.zint
  | TIAdd    of tindex * tindex
  | TIMul    of tindex * tindex

and targs = {
  indices : tindex list;
  types   : ty list;
}

(* A procedure, together with the instantiation of its index
   parameters.  The [xpath] alone names the procedure: it is the one
   used for program variables, read/write/call sets and restrictions. *)
and xfun = {
  xf_path : EcPath.xpath;
  xf_idx  : tindex list;
}

(* -------------------------------------------------------------------- *)
and ovariable = {
  ov_name : EcSymbols.symbol option;
  ov_type : ty;
}

and variable = {
  v_name : EcSymbols.symbol;   (* can be "_" *)
  v_type : ty;
}

and lpattern =
  | LSymbol of (EcIdent.t * ty)
  | LTuple  of (EcIdent.t * ty) list
  | LRecord of EcPath.path * (EcIdent.t option * ty) list

and expr = {
  e_node : expr_node;
  e_ty   : ty;
  e_fv   : int Mid.t;
  e_tag  : int;
}

and expr_node =
  | Eint   of BI.zint                      (* int. literal          *)
  | Elocal of EcIdent.t                    (* let-variables         *)
  | Evar   of prog_var                     (* module variable       *)
  | Eop    of EcPath.path * targs          (* op apply to type args *)
  | Eapp   of expr * expr list             (* op. application       *)
  | Equant of equantif * ebindings * expr  (* fun/forall/exists     *)
  | Elet   of lpattern * expr * expr       (* let binding           *)
  | Etuple of expr list                    (* tuple constructor     *)
  | Eif    of expr * expr * expr           (* _ ? _ : _             *)
  | Ematch of expr * expr list * ty        (* match _ with _        *)
  | Eproj  of expr * int                   (* projection of a tuple *)

and ebinding  = EcIdent.t * ty
and ebindings = ebinding list

(* -------------------------------------------------------------------- *)
and lvalue =
  | LvVar   of (prog_var * ty)
  | LvTuple of (prog_var * ty) list

(* -------------------------------------------------------------------- *)
and instr = {
  i_node : instr_node;
  i_fv : int Mid.t;
  i_tag  : int;
}

and instr_node =
  | Sasgn     of lvalue * expr
  | Srnd      of lvalue * expr
  | Scall     of lvalue option * xfun * expr list
  | Sif       of expr * stmt * stmt
  | Swhile    of expr * stmt
  | Smatch    of expr * ((EcIdent.t * ty) list * stmt) list
  | Sraise    of expr
  | Sabstract of EcIdent.t

and stmt = {
  s_node : instr list;
  s_fv   : int Mid.t;
  s_tag  : int;
}

(* -------------------------------------------------------------------- *)
and oracle_info = {
  oi_calls : xpath list;
}

and oracle_infos = oracle_info Msym.t

and mod_restr = (EcPath.Sx.t * EcPath.Sm.t) use_restr

and module_type = {
  mt_params : (EcIdent.t * module_type) list;
  mt_name   : EcPath.path;
  mt_args   : EcPath.mpath list;
}

(* -------------------------------------------------------------------- *)
and proj_arg =
  { arg_ty  : ty; (* type of the procedure argument "arg" *)
    arg_pos : int;       (* projection *)
  }

and local_memtype = {
  lmt_name : symbol option;     (* provides access to the full local memory *)
  lmt_decl : ovariable list;
  lmt_proj : (int * ty) Msym.t;  (* where to find the symbol in mt_decl and its type *)
  lmt_ty   : ty;                 (* ttuple (List.map v_type mt_decl) *)
  lmt_n    : int;                (* List.length mt_decl *)
}

and memtype =
  | Lmt_concrete of local_memtype option

and memenv = memory * memtype

(* -------------------------------------------------------------------- *)
and gty =
  | GTty    of ty
  | GTmodty of mty_mr
  | GTmem   of memtype

and mty_mr = module_type * mod_restr

and binding  = (EcIdent.t * gty)
and bindings = binding list

and form = {
  f_node : f_node;
  f_ty   : ty;
  f_fv   : int Mid.t; (* local, memory, module ident *)
  f_tag  : int;
}

and f_node =
  | Fquant  of quantif * bindings * form
  | Fif     of form * form * form
  | Fmatch  of form * form list * ty
  | Flet    of lpattern * form * form
  | Fint    of BI.zint
  | Flocal  of EcIdent.t
  | Fpvar   of prog_var * memory
  | Fglob   of EcIdent.t * memory
  | Fop     of EcPath.path * targs
  | Fapp    of form * form list
  | Ftuple  of form list
  | Fproj   of form * int

  | FhoareF of sHoareF (* $hr / $hr *)
  | FhoareS of sHoareS

  | FbdHoareF of bdHoareF (* $hr / $hr *)
  | FbdHoareS of bdHoareS

  | FeHoareF of eHoareF (* $hr / $hr *)
  | FeHoareS of eHoareS

  | FequivF of equivF (* $left,$right / $left,$right *)
  | FequivS of equivS

  | FeagerF of eagerF

  | Fpr of pr (* hr *)

and eagerF = {
  eg_ml : memory;
  eg_mr : memory;
  eg_pr : form;
  eg_sl : stmt;  (* No local program variables *)
  eg_fl : xfun;
  eg_fr : xfun;
  eg_sr : stmt;  (* No local program variables *)
  eg_po : form
}

and equivF = {
  ef_ml : memory;
  ef_mr : memory;
  ef_pr : form;
  ef_fl : xfun;
  ef_fr : xfun;
  ef_po : form;
}

and equivS = {
  es_ml  : memenv;
  es_mr  : memenv;
  es_pr  : form;
  es_sl  : stmt;
  es_sr  : stmt;
  es_po  : form; }

and sHoareF = {
  hf_m  : memory;
  hf_pr : form;
  hf_f  : xfun;
  hf_po : exnpost;
}

and sHoareS = {
  hs_m  : memenv;
  hs_pr : form;
  hs_s  : stmt;
  hs_po : exnpost;
}

and eHoareF = {
  ehf_m   : memory;
  ehf_pr  : form;
  ehf_f   : xfun;
  ehf_po  : form;
}

and eHoareS = {
  ehs_m   : memenv;
  ehs_pr  : form;
  ehs_s   : stmt;
  ehs_po  : form;
}

and bdHoareF = {
  bhf_m   : memory;
  bhf_pr  : form;
  bhf_f   : xfun;
  bhf_po  : form;
  bhf_cmp : hoarecmp;
  bhf_bd  : form;
}

and bdHoareS = {
  bhs_m   : memenv;
  bhs_pr  : form;
  bhs_s   : stmt;
  bhs_po  : form;
  bhs_cmp : hoarecmp;
  bhs_bd  : form;
}

and ss_inv = {
  m   : memory;
  inv : form;
}

and pr = {
  pr_mem   : memory;
  pr_fun   : xfun;
  pr_args  : form;
  pr_event : ss_inv;
}

and exnpost = {
  main   : form;
  exnmap : form Mop.t;
}

let map_ss_inv ?m (fn: form list -> form) (invs: ss_inv list): ss_inv =
  let m' = match m with
  | Some m -> m
  | None -> (List.hd invs).m in
  let inv = fn (List.map (fun {inv;m} -> assert (m = m'); inv) invs) in
  { m = m'; inv = inv }

let map_ss_inv1 (fn: form -> form) (inv: ss_inv): ss_inv =
  let inv' = fn inv.inv in
  { m = inv.m; inv = inv' }

let map_ss_inv2 (fn: form -> form -> form) (inv1: ss_inv) (inv2: ss_inv): ss_inv =
  assert (inv1.m = inv2.m);
  let inv' = fn inv1.inv inv2.inv in
  { m = inv1.m; inv = inv' }

let map_ss_inv3 (fn: form -> form -> form -> form)
    (inv1: ss_inv) (inv2: ss_inv) (inv3: ss_inv): ss_inv =
  assert (inv1.m = inv2.m && inv2.m = inv3.m);
  let inv' = fn inv1.inv inv2.inv inv3.inv in
  { m = inv1.m; inv = inv' }

let map_ss_inv_destr2 (fn: form -> form * form) (inv: ss_inv): ss_inv * ss_inv =
  let inv1, inv2 = fn inv.inv in
  let m = inv.m in
  {m;inv=inv1}, {m;inv=inv2}

let map_ss_inv_destr3 (fn: form -> form * form * form) (inv: ss_inv): ss_inv * ss_inv * ss_inv =
  let inv1, inv2, inv3 = fn inv.inv in
  let m = inv.m in
  {m;inv=inv1}, {m;inv=inv2}, {m;inv=inv3}

type ts_inv = {
  ml  : memory;
  mr  : memory;
  inv : form;
}

let map_ts_inv ?ml ?mr (fn: form list -> form) (invs: ts_inv list): ts_inv =
  let ml' = match ml with
   | Some m -> m
   | None -> (List.hd invs).ml in
  let mr' = match mr with
   | Some m -> m
   | None -> (List.hd invs).mr in
  let inv = fn (List.map (fun {inv;ml;mr} -> assert (ml = ml' && mr = mr'); inv) invs) in
  { ml = ml'; mr = mr'; inv = inv }

let map_ts_inv1 (fn: form -> form) (inv: ts_inv): ts_inv =
  let inv' = fn inv.inv in
  { ml = inv.ml; mr = inv.mr; inv = inv' }

let map_ts_inv2 (fn: form -> form -> form) (inv1: ts_inv) (inv2: ts_inv): ts_inv =
  assert (inv1.ml = inv2.ml && inv1.mr = inv2.mr);
  let inv' = fn inv1.inv inv2.inv in
  { ml = inv1.ml; mr = inv1.mr; inv = inv' }

let map_ts_inv3 (fn: form -> form -> form -> form)
    (inv1: ts_inv) (inv2: ts_inv) (inv3: ts_inv): ts_inv =
  assert (inv1.ml = inv2.ml && inv2.ml = inv3.ml &&
          inv1.mr = inv2.mr && inv2.mr = inv3.mr);
  let inv' = fn inv1.inv inv2.inv inv3.inv in
  { ml = inv1.ml; mr = inv1.mr; inv = inv' }

let map_ts_inv_left (fn: ss_inv list -> ss_inv) (invs: ts_inv list): ts_inv =
  assert (List.length invs > 0);
  let mr' = (List.hd invs).mr in
  let inv = fn (List.map (fun {inv;ml;mr} -> assert (mr = mr'); {m=ml;inv}) invs) in
  { ml=inv.m; mr = mr'; inv = inv.inv }

let map_ts_inv_left1 (fn: ss_inv -> ss_inv) (inv: ts_inv): ts_inv =
  let inv' = fn {m=inv.ml; inv=inv.inv} in
  { ml = inv.ml; mr = inv.mr; inv = inv'.inv }

let map_ts_inv_left2 (fn: ss_inv -> ss_inv -> ss_inv) (inv1: ts_inv) (inv2: ts_inv): ts_inv =
  assert (inv1.mr = inv2.mr);
  let inv' = fn {m=inv1.ml; inv=inv1.inv} {m=inv2.ml; inv=inv2.inv} in
  { ml = inv1.ml; mr = inv1.mr; inv = inv'.inv }

let map_ts_inv_left3 (fn: ss_inv -> ss_inv -> ss_inv -> ss_inv)
    (inv1: ts_inv) (inv2: ts_inv) (inv3: ts_inv): ts_inv =
  assert (inv1.mr = inv2.mr && inv2.mr = inv3.mr);
  let inv' = fn {m=inv1.ml; inv=inv1.inv} {m=inv2.ml; inv=inv2.inv} {m=inv3.ml; inv=inv3.inv} in
  { ml = inv1.ml; mr = inv1.mr; inv = inv'.inv }

let map_ts_inv_right (fn: ss_inv list -> ss_inv) (invs: ts_inv list): ts_inv =
  assert (List.length invs > 0);
  let ml' = (List.hd invs).ml in
  let inv = fn (List.map (fun {inv;ml;mr} -> assert (ml = ml'); {m=mr;inv}) invs) in
  { ml = ml'; mr = inv.m; inv = inv.inv }

let map_ts_inv_right1 (fn: ss_inv -> ss_inv) (inv: ts_inv): ts_inv =
  let inv' = fn {m=inv.mr; inv=inv.inv} in
  { ml = inv.ml; mr = inv.mr; inv = inv'.inv }

let map_ts_inv_right2 (fn: ss_inv -> ss_inv -> ss_inv) (inv1: ts_inv) (inv2: ts_inv): ts_inv =
  assert (inv1.ml = inv2.ml);
  let inv' = fn {m=inv1.mr; inv=inv1.inv} {m=inv2.mr; inv=inv2.inv} in
  { ml = inv1.ml; mr = inv1.mr; inv = inv'.inv }

let map_ts_inv_right3 (fn: ss_inv -> ss_inv -> ss_inv -> ss_inv)
    (inv1: ts_inv) (inv2: ts_inv) (inv3: ts_inv): ts_inv =
  assert (inv1.ml = inv2.ml && inv2.ml = inv3.ml);
  let inv' = fn {m=inv1.mr; inv=inv1.inv} {m=inv2.mr; inv=inv2.inv} {m=inv3.mr; inv=inv3.inv} in
  { ml = inv1.ml; mr = inv1.mr; inv = inv'.inv }

let map_ts_inv_destr2 (fn: form -> form * form) (inv: ts_inv): ts_inv * ts_inv =
  let inv1, inv2 = fn inv.inv in
  let ml = inv.ml in
  let mr = inv.mr in
  {ml;mr;inv=inv1}, {ml;mr;inv=inv2}

let map_ts_inv_destr3 (fn: form -> form * form * form) (inv: ts_inv) =
  let inv1, inv2, inv3 = fn inv.inv in
  let ml = inv.ml in
  let mr = inv.mr in
  {ml;mr;inv=inv1}, {ml;mr;inv=inv2}, {ml;mr;inv=inv3}

let ts_inv_lower_left (fn: ss_inv list -> form) (invs: ts_inv list): ss_inv =
  assert (List.length invs > 0);
  let mr' = (List.hd invs).mr in
  let inv = fn (List.map (fun {inv;ml;mr} -> assert (mr = mr'); {m=ml; inv}) invs) in
  { m = mr'; inv = inv }

let ts_inv_lower_left1 (fn: ss_inv -> form) (inv: ts_inv): ss_inv =
  let inv' = fn {m=inv.ml; inv=inv.inv} in
  { m = inv.mr; inv = inv' }

let ts_inv_lower_left2 (fn: ss_inv -> ss_inv -> form) (inv1: ts_inv) inv2 =
  assert (inv1.mr = inv2.mr);
  let inv' = fn {m=inv1.ml; inv=inv1.inv} {m=inv2.ml; inv=inv2.inv} in
  { m = inv1.mr; inv = inv' }

let ts_inv_lower_left3 (fn: ss_inv -> ss_inv -> ss_inv -> form)
    (inv1: ts_inv) (inv2: ts_inv) (inv3: ts_inv): ss_inv =
  assert (inv1.mr = inv2.mr && inv2.mr = inv3.mr);
  let inv' = fn {m=inv1.ml; inv=inv1.inv} {m=inv2.ml; inv=inv2.inv} {m=inv3.ml; inv=inv3.inv} in
  { m = inv1.mr; inv = inv' }

let ts_inv_lower_right (fn: ss_inv list -> form) (invs: ts_inv list): ss_inv =
  assert (List.length invs > 0);
  let ml' = (List.hd invs).ml in
  let inv = fn (List.map (fun {inv;ml;mr} -> assert (ml = ml'); {m=mr; inv}) invs) in
  { m = ml'; inv = inv }

let ts_inv_lower_right1 (fn: ss_inv -> form) (inv: ts_inv): ss_inv =
  let inv' = fn {m=inv.mr; inv=inv.inv} in
  { m = inv.ml; inv = inv' }

let ts_inv_lower_right2 (fn: ss_inv -> ss_inv -> form) (inv1: ts_inv) inv2 =
  assert (inv1.ml = inv2.ml);
  let inv' = fn {m=inv1.mr; inv=inv1.inv} {m=inv2.mr; inv=inv2.inv} in
  { m = inv1.ml; inv = inv' }

let ts_inv_lower_right3 (fn: ss_inv -> ss_inv -> ss_inv -> form)
    (inv1: ts_inv) (inv2: ts_inv) (inv3: ts_inv): ss_inv =
  assert (inv1.ml = inv2.ml && inv2.ml = inv3.ml);
  let inv' = fn {m=inv1.mr; inv=inv1.inv} {m=inv2.mr; inv=inv2.inv} {m=inv3.mr; inv=inv3.inv} in
  { m = inv1.ml; inv = inv' }

(* ----------------------------------------------------------------- *)
type hs_inv = {
  hsi_m   : memory;
  hsi_inv : exnpost;
}

type inv =
  | Inv_ss of ss_inv
  | Inv_ts of ts_inv
  | Inv_hs of hs_inv

let inv_of_inv (inv: inv) : form =
  match inv with
  | Inv_ss ss -> ss.inv
  | Inv_ts ts -> ts.inv
  | _ -> failwith "expected single or two sided invariant"

let memories_of_inv (inv : inv) : memory list =
  match inv with
  | Inv_ss ss -> [ss.m]
  | Inv_ts ts -> [ts.ml; ts.mr]
  | Inv_hs hs -> [hs.hsi_m]

let lift_ss_inv (f: ss_inv -> 'a) : inv -> 'a =
  let f inv = match inv with
  | Inv_ss ss -> f ss
  | _ -> failwith "expected single sided invariant"
  in
  f

let lift_ss_inv2 (f: ss_inv -> ss_inv -> 'a) : inv -> inv -> 'a =
  let f inv1 inv2 = match inv1, inv2 with
  | Inv_ss ss1, Inv_ss ss2 -> f ss1 ss2
  | _ -> failwith "expected only single sided invariants" in
  f

let lift_hs_ss_inv (f: ss_inv -> hs_inv -> 'a) : inv -> inv -> 'a =
  let f inv1 inv2 = match inv1, inv2 with
  | Inv_ss ss_inv, Inv_hs hs_inv -> f ss_inv hs_inv
  | _ -> failwith "expected single sided invariants and hoare invariant" in
  f

let lift_ss_inv3 (f: ss_inv -> ss_inv -> ss_inv -> 'a) : inv -> inv -> inv -> 'a =
  let f inv1 inv2 inv3 = match inv1, inv2, inv3 with
  | Inv_ss ss1, Inv_ss ss2, Inv_ss ss3 -> f ss1 ss2 ss3
  | _ -> failwith "expected only single sided invariants" in
  f

let lift_ts_inv (f: ts_inv -> 'a) : inv -> 'a =
  let f inv = match inv with
  | Inv_ts ss -> f ss
  | _ -> failwith "expected two sided invariant" in
  f

let lift_ts_inv2 (f: ts_inv -> ts_inv -> 'a) : inv -> inv -> 'a =
  let f inv1 inv2 = match inv1, inv2 with
  | Inv_ts ss1, Inv_ts ss2 -> f ss1 ss2
  | _ -> failwith "expected only two sided invariants" in
  f

let ss_inv_generalize_left (inv: ss_inv) (m: memory) : ts_inv =
  { ml = m; mr = inv.m; inv = inv.inv }

let ss_inv_generalize_right (inv: ss_inv) (m: memory) : ts_inv =
  { ml = inv.m; mr = m; inv = inv.inv }

(* ----------------------------------------------------------------- *)
let map_inv (fn: form list -> form) (inv: inv list): inv =
  assert (List.length inv > 0);
  match List.hd inv with
  | Inv_ss ss' ->
      Inv_ss (map_ss_inv fn (List.map (function
        Inv_ss ss -> assert (ss.m = ss'.m); ss
        | _ -> failwith "expected all invariants to have same kind") inv))
  | Inv_ts ts' ->
      Inv_ts (map_ts_inv fn (List.map (function
        Inv_ts ts -> assert (ts.ml = ts'.ml && ts.mr = ts'.mr); ts
        | _ -> failwith "expected all invariants to have same kind") inv))
  | Inv_hs _ ->  failwith  "Exceptions are not supported"

let map_inv1 (fn: form -> form) (inv: inv): inv =
  match inv with
  | Inv_ss ss ->
      Inv_ss (map_ss_inv1 fn ss)
  | Inv_ts ts ->
      Inv_ts (map_ts_inv1 fn ts)
  | Inv_hs _ -> failwith  "Exceptions are not supported"

let map_inv2 (fn: form -> form -> form) (inv1: inv) (inv2: inv): inv =
  match inv1, inv2 with
  | Inv_ss ss1, Inv_ss ss2 ->
      Inv_ss (map_ss_inv2 fn ss1 ss2)
  | Inv_ts ts1, Inv_ts ts2 ->
      Inv_ts (map_ts_inv2 fn ts1 ts2)
  | _ ->
      failwith "incompatible invariants for map_inv2"

let map_inv3 (fn: form -> form -> form -> form)
    (inv1: inv) (inv2: inv) (inv3: inv): inv =
  match inv1, inv2, inv3 with
  | Inv_ss ss1, Inv_ss ss2, Inv_ss ss3 ->
      Inv_ss (map_ss_inv3 fn ss1 ss2 ss3)
  | Inv_ts ts1, Inv_ts ts2, Inv_ts ts3 ->
      Inv_ts (map_ts_inv3 fn ts1 ts2 ts3)
  | _ ->
      failwith "incompatible invariants for map_inv3"

(* ----------------------------------------------------------------- *)
type 'a prepoe = 'a * ('a Mop.t)

module POE = struct
  let mk (main : form) (exnmap : form Mop.t) =
    { main; exnmap; }

  let destruct (poe : exnpost) =
    (poe.main, poe.exnmap)

  let empty (f : form) : exnpost =
    { main = f; exnmap = Mop.empty; }

  let is_empty ({ exnmap } : exnpost) =
    Mop.is_empty exnmap

  let lift (f : ss_inv) =
    { hsi_m = f.m; hsi_inv = empty f.inv; }

  let lower (f : hs_inv) =
    { m = f.hsi_m; inv = f.hsi_inv.main; }

  let map (f : form -> form) ({ main; exnmap } : exnpost) : exnpost =
    { main = f main; exnmap = Mop.map f exnmap}

  let map2_pre (f : 'a -> 'b -> 'c) (poe1 : 'a prepoe) (poe2 : 'b prepoe) : 'c prepoe =
    let (main1, map1) = poe1 in
    let (main2, map2) = poe2 in

    let merge (a : 'a option) (b : 'b option) =
      match a, b with
      | None, None -> None
      | Some a, Some b ->  Some (f a b)
      | _ -> assert false
    in

    let main = f main1 main2 in
    let map  = Mop.merge (fun _ -> merge) map1 map2 in

    (main, map)

  let map2 (f : form -> form -> form) (poe1 : exnpost) (poe2 : exnpost) =
    let main, exnmap =
      map2_pre f (destruct poe1) (destruct poe2) in

    mk main exnmap

  let exists (f : form -> bool) (poe : exnpost) =
      f poe.main
    || Mop.exists (fun _ -> f) poe.exnmap

  let forall (f : form -> bool) (poe : exnpost) =
      f poe.main
    && Mop.for_all (fun _ -> f) poe.exnmap

  let forall2 (f : form -> form -> bool) (poe1 : exnpost) (poe2 : exnpost) =
      f poe1.main poe2.main
    && Mop.equal f poe1.exnmap poe2.exnmap

  let to_list_pre ((main, map) : 'a prepoe) =
    Mop.fold
      (fun _ p1 a -> p1 :: a)
      map
      [main]

  let to_list (poe : exnpost) =
    to_list_pre (destruct poe)

  let fold (tx : 'a -> form -> 'a) (state : 'a) (poe : exnpost)  =
    let state = tx state poe.main in
    let state = Mop.fold (fun _ f state -> tx state f) poe.exnmap state in
    state

  let iter (tx : form -> unit) (poe : exnpost)  =
    fold (fun () f -> tx f) () poe

  let iter2 (f : form -> form -> unit) (poe1 : exnpost) (poe2 : exnpost) =
    let merge (a : form option) (b : form option) =
      match a, b with
      | None, None -> None
      | Some a, Some b -> Some (a, b)
      | _, _ -> assert false in

    f poe1.main poe2.main;
    Mop.iter
      (fun _ (a, b) -> f a b)
      (Mop.merge (fun _ -> merge) poe1.exnmap poe2.exnmap)
end

(* ----------------------------------------------------------------- *)
let empty_hs (f : ss_inv) =
  { hsi_m = f.m; hsi_inv = POE.empty f.inv; }

let update_hs_ss (f : ss_inv) (p : hs_inv) : hs_inv =
  assert (f.m ==(*phy*) p.hsi_m);
  { p with hsi_inv = { main = f.inv; exnmap = p.hsi_inv.exnmap; } }

let map_hs_inv1 (f : form ->form) (inv1 : hs_inv) = 
  { inv1 with hsi_inv = POE.map f inv1.hsi_inv; }

let map_hs_inv2
    (fn   : form -> form -> form)
    (inv1 : hs_inv)
    (inv2 : hs_inv)
  : hs_inv
  =
  assert (inv1.hsi_m = inv2.hsi_m);
  let inv = POE.map2 fn inv1.hsi_inv inv2.hsi_inv in
  { hsi_m = inv1.hsi_m; hsi_inv = inv }

(* ----------------------------------------------------------------- *)
(* Accessors for program logic                                       *)
(* ----------------------------------------------------------------- *)

let eg_pr eg = {ml=eg.eg_ml; mr=eg.eg_mr; inv=eg.eg_pr}
let eg_po eg = {ml=eg.eg_ml; mr=eg.eg_mr; inv=eg.eg_po}

let ef_pr ef = {ml=ef.ef_ml; mr=ef.ef_mr; inv=ef.ef_pr}
let ef_po ef = {ml=ef.ef_ml; mr=ef.ef_mr; inv=ef.ef_po}

let es_pr es = {ml=fst es.es_ml; mr=fst es.es_mr; inv=es.es_pr}
let es_po es = {ml=fst es.es_ml; mr=fst es.es_mr; inv=es.es_po}

let hf_pr hf = {m=hf.hf_m; inv=hf.hf_pr}
let hf_po hf = {hsi_m=hf.hf_m; hsi_inv=hf.hf_po}

let hs_pr hs = {m=fst hs.hs_m; inv=hs.hs_pr}
let hs_po hs = {hsi_m=fst hs.hs_m; hsi_inv=hs.hs_po}

let ehf_pr ehf = {m=ehf.ehf_m; inv=ehf.ehf_pr}
let ehf_po ehf = {m=ehf.ehf_m; inv=ehf.ehf_po}

let ehs_pr ehs = {m=fst ehs.ehs_m; inv=ehs.ehs_pr}
let ehs_po ehs = {m=fst ehs.ehs_m; inv=ehs.ehs_po}

let bhf_pr bhf = {m=bhf.bhf_m; inv=bhf.bhf_pr}
let bhf_po bhf = {m=bhf.bhf_m; inv=bhf.bhf_po}
let bhf_bd bhf = {m=bhf.bhf_m; inv=bhf.bhf_bd}

let bhs_pr bhs = {m=fst bhs.bhs_m; inv=bhs.bhs_pr}
let bhs_po bhs = {m=fst bhs.bhs_m; inv=bhs.bhs_po}
let bhs_bd bhs = {m=fst bhs.bhs_m; inv=bhs.bhs_bd}

(* ----------------------------------------------------------------- *)
(* Equality, hash, and fv                                            *)
(* ----------------------------------------------------------------- *)
let ty_equal : ty -> ty -> bool = (==)
let ty_hash ty = ty.ty_tag
let ty_fv ty = ty.ty_fv

(* -------------------------------------------------------------------- *)
let v_equal vd1 vd2 =
  vd1.v_name = vd2.v_name &&
  ty_equal vd1.v_type vd2.v_type

let v_hash v =
  Why3.Hashcons.combine
    (Hashtbl.hash v.v_name)
    (ty_hash v.v_type)

(* -------------------------------------------------------------------- *)
let pv_equal v1 v2 = match v1, v2 with
  | PVglob x1, PVglob x2 ->
    EcPath.x_equal x1 x2
  | PVloc i1, PVloc i2 -> EcSymbols.sym_equal i1 i2
  | PVloc _, PVglob _ | PVglob _, PVloc _ -> false

let pv_kind = function
  | PVglob _ -> PVKglob
  | PVloc _ -> PVKloc

let pv_hash v =
  let h = match v with
    | PVglob x -> EcPath.x_hash x
    | PVloc i -> Hashtbl.hash i in
  Why3.Hashcons.combine
    h (if pv_kind v = PVKglob then 1 else 0)

let pv_fv = function
  | PVglob x -> EcPath.x_fv Mid.empty x
  | PVloc _ -> Mid.empty

(* -------------------------------------------------------------------- *)
let idty_equal (x1,t1) (x2,t2) =
  EcIdent.id_equal x1 x2 && ty_equal t1 t2

let lp_equal p1 p2 =
  match p1, p2 with
  | LSymbol xt1, LSymbol xt2 -> idty_equal xt1 xt2
  | LTuple lx1, LTuple lx2 -> List.all2 idty_equal lx1 lx2
  | _ -> false

let idty_hash (x,t) = Why3.Hashcons.combine (EcIdent.id_hash x) (ty_hash t)

let lp_hash = function
  | LSymbol  x -> idty_hash x
  | LTuple  lx -> Why3.Hashcons.combine_list idty_hash 0 lx

  | LRecord (p, lx) ->
      let for1 (x, ty) =
        Why3.Hashcons.combine (ty_hash ty)
          (Why3.Hashcons.combine_option EcIdent.id_hash x)
      in
        Why3.Hashcons.combine_list for1 (p_hash p) lx

let lp_fv = function
  | LSymbol (id, _) ->
      Sid.singleton id

  | LTuple ids ->
      List.fold_left (fun s (id, _) -> Sid.add id s) Sid.empty ids

  | LRecord (_, ids) ->
      List.fold_left
        (fun s (id, _) -> ofold Sid.add s id)
        Sid.empty ids

(* -------------------------------------------------------------------- *)
let e_equal   = ((==) : expr -> expr -> bool)
let e_hash    = fun e -> e.e_tag
let e_fv e    = e.e_fv

(* -------------------------------------------------------------------- *)
let eqt_equal : equantif -> equantif -> bool = (==)
let eqt_hash  : equantif -> int = Hashtbl.hash

(* -------------------------------------------------------------------- *)

let lv_equal lv1 lv2 =
  match lv1, lv2 with
  | LvVar (pv1, ty1), LvVar (pv2, ty2) ->
         (pv_equal pv1 pv2)
      && (ty_equal ty1 ty2)

  | LvTuple tu1, LvTuple tu2 ->
      List.all2
        (fun (pv1, ty1) (pv2, ty2) ->
             (pv_equal pv1 pv2)
          && (ty_equal ty1 ty2))
        tu1 tu2

  | _, _ -> false

let lv_fv = function
  | LvVar (pv, _) ->
      pv_fv pv

  | LvTuple pvs ->
      let add s (pv, _) = EcIdent.fv_union s (pv_fv pv) in
      List.fold_left add Mid.empty pvs


let lv_hash = function
  | LvVar (pv, ty) ->
      Why3.Hashcons.combine (pv_hash pv) (ty_hash ty)

  | LvTuple pvs ->
      Why3.Hashcons.combine_list
        (fun (pv, ty) ->
          Why3.Hashcons.combine (pv_hash pv) (ty_hash ty)) 0 pvs


(* -------------------------------------------------------------------- *)
let i_equal   = ((==) : instr -> instr -> bool)
let i_hash    = fun i -> i.i_tag
let i_fv i    = i.i_fv

let s_equal   = ((==) : stmt -> stmt -> bool)
let s_hash    = fun s -> s.s_tag
let s_fv      = fun s -> s.s_fv


(*-------------------------------------------------------------------- *)
let qt_equal : quantif -> quantif -> bool = (==)
let qt_hash  : quantif -> int = Hashtbl.hash

(*-------------------------------------------------------------------- *)
let f_equal : form -> form -> bool = (==)
let f_hash f = f.f_tag
let f_fv f = f.f_fv

(* -------------------------------------------------------------------- *)
let oi_equal oi1 oi2 =
  List.all2 EcPath.x_equal oi1.oi_calls oi2.oi_calls

let oi_hash oi =
  Why3.Hashcons.combine_list EcPath.x_hash 0
    (List.sort EcPath.x_compare oi.oi_calls)

(* -------------------------------------------------------------------- *)
let hcmp_hash : hoarecmp -> int = Hashtbl.hash

(* -------------------------------------------------------------------- *)
let ov_hash v =
  Why3.Hashcons.combine
    (Hashtbl.hash v.ov_name)
    (ty_hash v.ov_type)

let ov_equal vd1 vd2 =
  EcUtils.opt_equal (=) vd1.ov_name vd2.ov_name &&
  ty_equal vd1.ov_type vd2.ov_type

(* -------------------------------------------------------------------- *)
let mr_xpaths (mr : mod_restr) : mr_xpaths =
  { ur_pos = omap fst mr.ur_pos;
    ur_neg = fst mr.ur_neg; }

let mr_mpaths (mr : mod_restr) : mr_mpaths =
  { ur_pos = omap snd  mr.ur_pos;
    ur_neg = snd mr.ur_neg; }

let ur_equal (equal : 'a -> 'a -> bool) ur1 ur2 =
  equal ur1.ur_neg ur2.ur_neg
  && (opt_equal equal) ur1.ur_pos ur2.ur_pos

let ur_hash elems el_hash ur =
  Why3.Hashcons.combine
    (Why3.Hashcons.combine_option
       (fun l -> Why3.Hashcons.combine_list el_hash 0 (elems l))
       ur.ur_pos)
    (Why3.Hashcons.combine_list el_hash 0
       (elems ur.ur_neg))

let mr_equal mr1 mr2 =
  let eq (x1,m1) (x2,m2) = Sx.equal x1 x2 && Sm.equal m1 m2 in
  ur_equal eq mr1 mr2

let mr_xpaths_fv (m : mr_xpaths) : int Mid.t =
  EcPath.Sx.fold
    (fun xp fv -> EcPath.x_fv fv xp)
    (Sx.union
       m.ur_neg
       (EcUtils.odfl Sx.empty m.ur_pos))
    EcIdent.Mid.empty

let mr_mpaths_fv (m : mr_mpaths) : int Mid.t =
  EcPath.Sm.fold
    (fun mp fv -> EcPath.m_fv fv mp)
    (Sm.union
       m.ur_neg
       (EcUtils.odfl Sm.empty m.ur_pos))
    EcIdent.Mid.empty

let mr_fv (mr : mod_restr) : int Mid.t =
  fv_union
    (mr_xpaths_fv (mr_xpaths mr))
    (mr_mpaths_fv (mr_mpaths mr))

let mr_hash (mr : mod_restr) =
  Why3.Hashcons.combine
    (ur_hash EcPath.Sx.ntr_elements EcPath.x_hash (mr_xpaths mr))
    (ur_hash EcPath.Sm.ntr_elements EcPath.m_hash (mr_mpaths mr))

let mty_hash (mty : module_type) =
  Why3.Hashcons.combine2
    (EcPath.p_hash mty.mt_name)
    (Why3.Hashcons.combine_list
       (fun (x, _) -> EcIdent.id_hash x)
       0 mty.mt_params)
    (Why3.Hashcons.combine_list EcPath.m_hash 0 mty.mt_args)

let rec mty_equal (mty1 : module_type) (mty2 : module_type) =
     (EcPath.p_equal mty1.mt_name mty2.mt_name)
  && (List.all2 EcPath.m_equal mty1.mt_args mty2.mt_args)
  && (List.all2 (pair_equal EcIdent.id_equal mty_equal)
        mty1.mt_params mty2.mt_params)

let mty_fv (mty : module_type) =
  let fv =
    List.fold_left
      (fun fv mp -> m_fv fv mp)
      Mid.empty mty.mt_args in

  List.fold_left (fun fv (x, _) -> Mid.remove x fv) fv mty.mt_params

(* -------------------------------------------------------------------- *)
let mty_mr_equal ((mty1, mr1) : mty_mr) ((mty2, mr2) : mty_mr) =
  mty_equal mty1 mty2 && mr_equal mr1 mr2

let mty_mr_hash ((mty, mr) : mty_mr) =
  Why3.Hashcons.combine (mty_hash mty) (mr_hash mr)

let mty_mr_fv ((mty, mr) : mty_mr) =
  fv_union (mty_fv mty) (mr_fv mr)

(* -------------------------------------------------------------------- *)
let lmt_hash lmem =
  let el_hash (s,(i,ty)) =
    Why3.Hashcons.combine2
      (Hashtbl.hash s)
      i (ty_hash ty) in
  let lmt_proj_hash =
    Why3.Hashcons.combine_list el_hash 0 (Msym.bindings lmem.lmt_proj) in
  let lmt_name_hash = Why3.Hashcons.combine_option Hashtbl.hash lmem.lmt_name in
  let lmt_decl_hash = Why3.Hashcons.combine_list ov_hash 0 lmem.lmt_decl in
  Why3.Hashcons.combine_list
    (fun i -> i)
    (ty_hash lmem.lmt_ty)
    [ lmem.lmt_n;
      lmt_name_hash;
      lmt_decl_hash;
      lmt_proj_hash; ]

let mt_fv = function
  | Lmt_concrete None       -> EcIdent.Mid.empty
  | Lmt_concrete (Some lmt) ->
    List.fold_left (fun fv v ->
        EcIdent.fv_union fv v.ov_type.ty_fv
      ) EcIdent.Mid.empty lmt.lmt_decl

let lmt_equal ty_equal (mt1:local_memtype) (mt2:local_memtype) =
  mt1.lmt_name = mt2.lmt_name
  &&
    if mt1.lmt_name = None
    then
      Msym.equal (fun (_,ty1) (_,ty2) ->
          ty_equal ty1 ty2
        ) mt1.lmt_proj mt2.lmt_proj
    else
      List.all2 ov_equal mt1.lmt_decl mt2.lmt_decl

let mt_equal_gen ty_equal (Lmt_concrete mt1) (Lmt_concrete mt2) =
  oeq (lmt_equal ty_equal) mt1 mt2

let mt_equal = mt_equal_gen ty_equal

let me_hash (mem, Lmt_concrete mt) =
  Why3.Hashcons.combine
    (EcIdent.id_hash mem)
    (Why3.Hashcons.combine_option lmt_hash mt)

let mem_hash: memory -> _ = EcIdent.id_hash

let mem_equal = EcIdent.id_equal

let me_equal_gen ty_equal (m1,mt1) (m2,mt2) =
  mem_equal m1 m2 && mt_equal_gen ty_equal mt1 mt2

let me_equal = me_equal_gen ty_equal

(*-------------------------------------------------------------------- *)
let gty_equal ty1 ty2 =
  match ty1, ty2 with
  | GTty ty1, GTty ty2 ->
      ty_equal ty1 ty2

  | GTmodty mtymr1, GTmodty mtymr2  ->
    mty_mr_equal mtymr1 mtymr2

  | GTmem mt1, GTmem mt2 ->
      mt_equal mt1 mt2

  | _ , _ -> false

let gty_hash = function
  | GTty ty -> ty_hash ty
  | GTmodty mtymr  ->  mty_mr_hash mtymr
  | GTmem _ -> 1

(* -------------------------------------------------------------------- *)
let gty_fv = function
  | GTty ty -> ty.ty_fv
  | GTmodty mtymr -> mty_mr_fv mtymr
  | GTmem mt -> mt_fv mt

(*-------------------------------------------------------------------- *)

let b_equal (b1 : bindings) (b2 : bindings) =
  let b1_equal (x1, ty1) (x2, ty2) =
    EcIdent.id_equal x1 x2 && gty_equal ty1 ty2
  in
    List.all2 b1_equal b1 b2

let b_hash (bs : bindings) =
  let b1_hash (x, ty) =
    Why3.Hashcons.combine (EcIdent.tag x) (gty_hash ty)
  in
    Why3.Hashcons.combine_list b1_hash 0 bs

(*-------------------------------------------------------------------- *)
(* ----------------------------------------------------------------- *)
(* tindex polynomial normal form                                     *)
(*                                                                   *)
(* A `tindex` is a polynomial expression over the natural numbers,   *)
(* with grammar `TIVar | TIConst | TIAdd | TIMul`. We decide         *)
(* equality up to commutativity / associativity / distributivity by  *)
(* normalising to a canonical sum-of-monomials.                      *)
(* ----------------------------------------------------------------- *)

(* A polynomial "variable" is either a user-bound index identifier or
   a unification univar; both are opaque atoms inside the polynomial.
   A monomial is a sorted association list (variable, exponent) with
   each exponent >= 1. The empty list represents the constant 1. *)
type tindex_var =
  | TVVar of EcIdent.t
  | TVUni of EcUid.uid

let tindex_var_compare (a : tindex_var) (b : tindex_var) : int =
  match a, b with
  | TVVar x, TVVar y -> EcIdent.id_compare x y
  | TVUni u, TVUni v -> EcUid.uid_compare u v
  | TVVar _, TVUni _ -> -1
  | TVUni _, TVVar _ ->  1

let tindex_var_hash (a : tindex_var) : int =
  match a with
  | TVVar x -> EcIdent.id_hash x
  | TVUni u -> Why3.Hashcons.combine 1 u

type tindex_mono = (tindex_var * int) list

(* A polynomial in canonical form over the non-negative integers.
   Invariants:
   - cn_konst >= 0
   - cn_mons sorted strictly ascending by mono_compare
   - every coefficient >= 1
   - the empty monomial [] does not appear in cn_mons (folded into cn_konst) *)
type tindex_canonical = {
  cn_konst : EcBigInt.zint;
  cn_mons  : (tindex_mono * EcBigInt.zint) list;
}

let mono_compare : tindex_mono -> tindex_mono -> int =
  let rec cmp m1 m2 =
    match m1, m2 with
    | [], [] -> 0
    | [], _  -> -1
    | _ , [] -> 1
    | (x1, e1) :: t1, (x2, e2) :: t2 ->
        let c = tindex_var_compare x1 x2 in
        if c <> 0 then c else
        let c = Stdlib.compare (e1 : int) e2 in
        if c <> 0 then c else cmp t1 t2
  in cmp

(* Multiply two monomials: merge by variable, sum exponents. *)
let rec mono_mul (m1 : tindex_mono) (m2 : tindex_mono) : tindex_mono =
  match m1, m2 with
  | [], _ -> m2
  | _, [] -> m1
  | (x1, e1) :: t1, (x2, e2) :: t2 ->
      let c = tindex_var_compare x1 x2 in
      if c < 0 then (x1, e1) :: mono_mul t1 m2
      else if c > 0 then (x2, e2) :: mono_mul m1 t2
      else (x1, e1 + e2) :: mono_mul t1 t2

(* Normalise a list of (mono, coef) pairs: drop zero coefficients,
   sort by monomial, merge duplicates by summing coefficients. *)
let mons_normalize (pairs : (tindex_mono * EcBigInt.zint) list) =
  let pairs =
    List.filter
      (fun (_, c) -> not (EcBigInt.equal c EcBigInt.zero))
      pairs in
  let pairs =
    List.sort (fun (m1, _) (m2, _) -> mono_compare m1 m2) pairs in
  let rec merge = function
    | [] -> []
    | [x] -> [x]
    | (m1, c1) :: ((m2, c2) :: t as rest) ->
        if mono_compare m1 m2 = 0 then
          merge ((m1, EcBigInt.add c1 c2) :: t)
        else
          (m1, c1) :: merge rest
  in merge pairs

let canonical_const (n : EcBigInt.zint) =
  if EcBigInt.sign n < 0 then
    invalid_arg "tindex: negative integer constant";
  { cn_konst = n; cn_mons = [] }

let canonical_var (id : EcIdent.t) =
  { cn_konst = EcBigInt.zero;
    cn_mons  = [([(TVVar id, 1)], EcBigInt.one)] }

let canonical_univar (u : EcUid.uid) =
  { cn_konst = EcBigInt.zero;
    cn_mons  = [([(TVUni u, 1)], EcBigInt.one)] }

let canonical_add (p : tindex_canonical) (q : tindex_canonical) =
  { cn_konst = EcBigInt.add p.cn_konst q.cn_konst;
    cn_mons  = mons_normalize (p.cn_mons @ q.cn_mons); }

let canonical_mul (p : tindex_canonical) (q : tindex_canonical) =
  let pk = p.cn_konst and qk = q.cn_konst in
  let kp_qm =
    if EcBigInt.equal pk EcBigInt.zero then []
    else List.map (fun (m, c) -> (m, EcBigInt.mul pk c)) q.cn_mons in
  let kq_pm =
    if EcBigInt.equal qk EcBigInt.zero then []
    else List.map (fun (m, c) -> (m, EcBigInt.mul qk c)) p.cn_mons in
  let pm_qm =
    List.concat_map
      (fun (m1, c1) ->
        List.map
          (fun (m2, c2) -> (mono_mul m1 m2, EcBigInt.mul c1 c2))
          q.cn_mons)
      p.cn_mons in
  { cn_konst = EcBigInt.mul pk qk;
    cn_mons  = mons_normalize (kp_qm @ kq_pm @ pm_qm); }

let rec tindex_canonicalize (ti : tindex) : tindex_canonical =
  match ti with
  | TIVar id     -> canonical_var id
  | TIUnivar u   -> canonical_univar u
  | TIConst n    -> canonical_const n
  | TIAdd (l, r) -> canonical_add (tindex_canonicalize l) (tindex_canonicalize r)
  | TIMul (l, r) -> canonical_mul (tindex_canonicalize l) (tindex_canonicalize r)

let canonical_equal (p : tindex_canonical) (q : tindex_canonical) =
  EcBigInt.equal p.cn_konst q.cn_konst &&
  let rec eq m1 m2 =
    match m1, m2 with
    | [], [] -> true
    | [], _ | _, [] -> false
    | (k1, c1) :: t1, (k2, c2) :: t2 ->
        mono_compare k1 k2 = 0
        && EcBigInt.equal c1 c2
        && eq t1 t2
  in eq p.cn_mons q.cn_mons

(* Whether the canonical polynomial is a single naked TIUnivar.
   Returns [Some u] when so; otherwise [None]. Used by the unifier
   to detect index-equations that reduce to a univar assignment. *)
let tindex_naked_univar (ti : tindex) : EcUid.uid option =
  let c = tindex_canonicalize ti in
  if not (EcBigInt.equal c.cn_konst EcBigInt.zero) then None else
  match c.cn_mons with
  | [(mono, coef)] when EcBigInt.equal coef EcBigInt.one -> begin
      match mono with
      | [(TVUni u, 1)] -> Some u
      | _ -> None
    end
  | _ -> None

(* Occurs check: does univar [u] appear anywhere in [ti]? *)
let tindex_occurs_univar (u : EcUid.uid) (t : tindex) : bool =
  let rec walk = function
    | TIUnivar v -> EcUid.uid_equal u v
    | TIVar _ | TIConst _ -> false
    | TIAdd (l, r) | TIMul (l, r) -> walk l || walk r
  in walk t

(* If [ti] reduces to a closed non-negative integer (no [TIVar] or
   [TIUnivar] anywhere), return that integer. Otherwise [None]. Used
   by the SMT translation to decide whether an indexed type can be
   monomorphised to a fresh Why3 sort. *)
let tindex_to_int (ti : tindex) : EcBigInt.zint option =
  let c = tindex_canonicalize ti in
  match c.cn_mons with
  | [] -> Some c.cn_konst
  | _  -> None

(* Reconstruct a [tindex] AST from a canonical polynomial. The
   canonical form's invariants (non-negative coefficients and constant)
   are required; behaviour is undefined for signed inputs. The
   resulting tree canonicalises back to [c] up to monomial ordering. *)
let tindex_of_canonical (c : tindex_canonical) : tindex =
  let var_to_tindex = function
    | TVVar id -> TIVar id
    | TVUni u  -> TIUnivar u
  in
  let pow v e =
    let base = var_to_tindex v in
    let rec go k = if k <= 1 then base else TIMul (base, go (k - 1)) in
    go e
  in
  let mono_to_tindex (m : tindex_mono) (coef : EcBigInt.zint) : tindex =
    let factors = List.map (fun (v, e) -> pow v e) m in
    let body =
      match factors with
      | []     -> TIConst EcBigInt.one
      | f :: r -> List.fold_left (fun acc f -> TIMul (acc, f)) f r
    in
    if EcBigInt.equal coef EcBigInt.one then body
    else TIMul (TIConst coef, body)
  in
  let mons = List.map (fun (m, c) -> mono_to_tindex m c) c.cn_mons in
  match mons with
  | [] -> TIConst c.cn_konst
  | first :: rest ->
      let sum = List.fold_left (fun acc m -> TIAdd (acc, m)) first rest in
      if EcBigInt.equal c.cn_konst EcBigInt.zero then sum
      else TIAdd (TIConst c.cn_konst, sum)

(* Canonical (normal) form of an index: e.g. [4 + 1] becomes [5],
   [n + n] becomes [2 * n]. Two indices are [tindex_equal] iff their
   normal forms coincide. *)
let tindex_normalize (ti : tindex) : tindex =
  tindex_of_canonical (tindex_canonicalize ti)

(* Try to solve [lhs = rhs] for a single TIUnivar. Succeeds when, in
   the difference [lhs - rhs] computed as a signed polynomial, exactly
   one TIUnivar [?u] has non-zero net coefficient, that coefficient
   is +1 or -1, every monomial whose factors mix univars and other
   variables (or contain a univar with degree > 1) has zero net
   coefficient, and the resulting value of [?u] (= -(rest)/coef) has
   non-negative coefficient on every remaining monomial and on the
   constant term. Returns [Some (u, value)] in that case.

   The MVP scope deliberately excludes:
   - multi-univar Diophantine equations (e.g. [?u + ?v = 5]); and
   - cases where [?u]'s value would carry a negative coefficient
     (e.g. [?u + 1 = n] when [n] is a free index variable, since we
     have no symbolic guarantee that [n >= 1]). *)
let tindex_solve_for_univar (lhs : tindex) (rhs : tindex)
    : (EcUid.uid * tindex) option
=
  let cl = tindex_canonicalize lhs in
  let cr = tindex_canonicalize rhs in

  (* Walk the two sorted (mono, coef) lists in lock-step, yielding
     triples (mono, lhs_coef, rhs_coef) for each monomial appearing
     in either side. *)
  let rec merge l r =
    match l, r with
    | [], _ -> List.map (fun (m, c) -> (m, EcBigInt.zero, c)) r
    | _, [] -> List.map (fun (m, c) -> (m, c, EcBigInt.zero)) l
    | (m1, c1) :: t1, (m2, c2) :: t2 ->
        let cmp = mono_compare m1 m2 in
        if cmp < 0 then (m1, c1, EcBigInt.zero) :: merge t1 r
        else if cmp > 0 then (m2, EcBigInt.zero, c2) :: merge l t2
        else (m1, c1, c2) :: merge t1 t2
  in
  let merged = merge cl.cn_mons cr.cn_mons in

  let exception Bail in
  try
    let univar = ref None in
    let rev_purevar = ref [] in
    List.iter (fun (m, lc, rc) ->
      let net = EcBigInt.sub lc rc in
      let net_zero = EcBigInt.equal net EcBigInt.zero in
      let is_naked_uni =
        match m with [(TVUni _, 1)] -> true | _ -> false in
      let has_uni =
        List.exists (fun (v, _) ->
          match v with TVUni _ -> true | _ -> false) m
      in
      if is_naked_uni then begin
        if not net_zero then begin
          let u = match m with [(TVUni u, _)] -> u | _ -> assert false in
          match !univar with
          | None -> univar := Some (u, net)
          | Some _ -> raise Bail
        end
      end else if has_uni then begin
        if not net_zero then raise Bail
      end else begin
        if not net_zero then rev_purevar := (m, net) :: !rev_purevar
      end
    ) merged;
    match !univar with
    | None -> None
    | Some (u, c) ->
        if not (EcBigInt.equal (EcBigInt.abs c) EcBigInt.one) then None
        else
          let positive = EcBigInt.sign c > 0 in
          let flip x = if positive then EcBigInt.neg x else x in
          let net_konst = EcBigInt.sub cl.cn_konst cr.cn_konst in
          let target_konst = flip net_konst in
          if EcBigInt.sign target_konst < 0 then None
          else
            let target_mons =
              List.rev_map (fun (m, net) ->
                let target = flip net in
                if EcBigInt.sign target < 0 then raise Bail;
                (m, target)
              ) !rev_purevar
            in
            let target_mons =
              List.filter (fun (_, c) ->
                not (EcBigInt.equal c EcBigInt.zero)) target_mons
            in
            let value = {
              cn_konst = target_konst;
              cn_mons  = target_mons;
            } in
            Some (u, tindex_of_canonical value)
  with Bail -> None

let canonical_hash (p : tindex_canonical) =
  let mono_hash (m : tindex_mono) =
    Why3.Hashcons.combine_list
      (fun (v, e) -> Why3.Hashcons.combine (tindex_var_hash v) e)
      0 m in
  let pair_hash (m, c) =
    Why3.Hashcons.combine (mono_hash m) (EcBigInt.hash c) in
  Why3.Hashcons.combine_list pair_hash (EcBigInt.hash p.cn_konst) p.cn_mons

(* ----------------------------------------------------------------- *)
(* Hashconsing                                                       *)
(* ----------------------------------------------------------------- *)
let tindex_equal (ti1 : tindex) (ti2 : tindex) : bool =
  ti1 == ti2
  || canonical_equal (tindex_canonicalize ti1) (tindex_canonicalize ti2)

let targs_equal (ta1 : targs) (ta2 : targs) : bool =
  List.compare_lengths ta1.indices ta2.indices = 0
  && List.compare_lengths ta1.types ta2.types = 0
  && List.all2 tindex_equal ta1.indices ta2.indices
  && List.all2 ty_equal ta1.types ta2.types

(* Free variables of a tindex: every TIVar contributes its identifier
   (with multiplicity 1, like other fv counters in this module). *)
let rec tindex_fv_acc (acc : int Mid.t) (ti : tindex) : int Mid.t =
  match ti with
  | TIVar id     -> fv_add id acc
  | TIUnivar _   -> acc
  | TIConst _    -> acc
  | TIAdd (l, r)
  | TIMul (l, r) -> tindex_fv_acc (tindex_fv_acc acc l) r

let tindex_fv (ti : tindex) : int Mid.t =
  tindex_fv_acc Mid.empty ti

let targs_fv (ta : targs) =
  let acc =
    List.fold_left
      (fun ids ty -> fv_union ids (ty_fv ty))
      Mid.empty ta.types in
  List.fold_left tindex_fv_acc acc ta.indices

let tindex_hash (ti : tindex) =
  canonical_hash (tindex_canonicalize ti)

let targ_hash (init : int) (ta : targs) =
  let aout = init in
  let aout = Why3.Hashcons.combine_list ty_hash aout ta.types in
  let aout = Why3.Hashcons.combine_list tindex_hash aout ta.indices in
  aout

(* -------------------------------------------------------------------- *)
let xfun ?(idx : tindex list = []) (xp : EcPath.xpath) : xfun =
  { xf_path = xp; xf_idx = idx; }

(* Same index instantiation, whatever the procedures. *)
let xf_idx_equal (xf1 : xfun) (xf2 : xfun) : bool =
     List.compare_lengths xf1.xf_idx xf2.xf_idx = 0
  && List.all2 tindex_equal xf1.xf_idx xf2.xf_idx

let xf_equal (xf1 : xfun) (xf2 : xfun) : bool =
  EcPath.x_equal xf1.xf_path xf2.xf_path && xf_idx_equal xf1 xf2

let xf_hash (xf : xfun) : int =
  Why3.Hashcons.combine_list tindex_hash
    (EcPath.x_hash xf.xf_path) xf.xf_idx

let xf_fv (fv : int Mid.t) (xf : xfun) : int Mid.t =
  List.fold_left tindex_fv_acc (EcPath.x_fv fv xf.xf_path) xf.xf_idx

(* -------------------------------------------------------------------- *)
(* Equality and hashing of the program-logic judgments.  They come after
   the index helpers: the procedure of a judgment carries indices. *)
let posts_equal (poe1 : exnpost) (poe2 : exnpost) =
     f_equal poe1.main poe2.main
  && Mop.equal f_equal poe1.exnmap poe2.exnmap

(*-------------------------------------------------------------------- *)
let hf_equal hf1 hf2 =
     f_equal hf1.hf_pr hf2.hf_pr
  && posts_equal hf1.hf_po hf2.hf_po
  && xf_equal hf1.hf_f hf2.hf_f
  && mem_equal hf1.hf_m hf2.hf_m

let hs_equal hs1 hs2 =
     f_equal hs1.hs_pr hs2.hs_pr
  && posts_equal hs1.hs_po hs2.hs_po
  && s_equal hs1.hs_s hs2.hs_s
  && me_equal hs1.hs_m hs2.hs_m

let ehf_equal hf1 hf2 =
     f_equal hf1.ehf_pr  hf2.ehf_pr
  && f_equal hf1.ehf_po  hf2.ehf_po
  && xf_equal hf1.ehf_f hf2.ehf_f
  && mem_equal hf1.ehf_m hf2.ehf_m

let ehs_equal hs1 hs2 =
     f_equal hs1.ehs_pr  hs2.ehs_pr
  && f_equal hs1.ehs_po  hs2.ehs_po
  && s_equal hs1.ehs_s hs2.ehs_s
  && me_equal hs1.ehs_m hs2.ehs_m

let bhf_equal bhf1 bhf2 =
     f_equal bhf1.bhf_pr bhf2.bhf_pr
  && f_equal bhf1.bhf_po bhf2.bhf_po
  && xf_equal bhf1.bhf_f bhf2.bhf_f
  && bhf1.bhf_cmp = bhf2.bhf_cmp
  && f_equal bhf1.bhf_bd bhf2.bhf_bd
  && mem_equal bhf1.bhf_m bhf2.bhf_m

let bhs_equal bhs1 bhs2 =
     f_equal bhs1.bhs_pr bhs2.bhs_pr
  && f_equal bhs1.bhs_po bhs2.bhs_po
  && s_equal bhs1.bhs_s bhs2.bhs_s
  && me_equal bhs1.bhs_m bhs2.bhs_m
  && bhs1.bhs_cmp = bhs2.bhs_cmp
  && f_equal bhs1.bhs_bd bhs2.bhs_bd

let eqf_equal ef1 ef2 =
     f_equal ef1.ef_pr ef2.ef_pr
  && f_equal ef1.ef_po ef2.ef_po
  && xf_equal ef1.ef_fl ef2.ef_fl
  && xf_equal ef1.ef_fr ef2.ef_fr
  && mem_equal ef1.ef_ml ef2.ef_ml
  && mem_equal ef1.ef_mr ef2.ef_mr

let eqs_equal es1 es2 =
     f_equal es1.es_pr es2.es_pr
  && f_equal es1.es_po es2.es_po
  && s_equal es1.es_sl es2.es_sl
  && s_equal es1.es_sr es2.es_sr
  && me_equal es1.es_ml es2.es_ml
  && me_equal es1.es_mr es2.es_mr

let egf_equal eg1 eg2 =
     f_equal eg1.eg_pr eg2.eg_pr
  && f_equal eg1.eg_po eg2.eg_po
  && s_equal eg1.eg_sl eg2.eg_sl
  && xf_equal eg1.eg_fl eg2.eg_fl
  && xf_equal eg1.eg_fr eg2.eg_fr
  && s_equal eg1.eg_sr eg2.eg_sr
  && mem_equal eg1.eg_ml eg2.eg_ml
  && mem_equal eg1.eg_mr eg2.eg_mr

let pr_equal pr1 pr2 =
     EcIdent.id_equal pr1.pr_mem pr2.pr_mem
  && xf_equal pr1.pr_fun pr2.pr_fun
  && f_equal          pr1.pr_event.inv pr2.pr_event.inv
  && f_equal          pr1.pr_args pr2.pr_args
  && mem_equal        pr1.pr_event.m pr2.pr_event.m

(*-------------------------------------------------------------------- *)
let posts_hash (poe : exnpost) =
  let post_hash (p : path option) (f : form) =
    Why3.Hashcons.combine
      (Why3.Hashcons.combine_option EcPath.p_hash p)
      (f_hash f) in

  Mop.fold
    (fun e f a -> Why3.Hashcons.combine a (post_hash e f))
    poe.exnmap (f_hash poe.main)

(* -------------------------------------------------------------------- *)
let hf_hash hf =
  Why3.Hashcons.combine3
  (f_hash hf.hf_pr)
  (posts_hash hf.hf_po)
  (xf_hash hf.hf_f)
  (mem_hash hf.hf_m)

let hs_hash hs =
  Why3.Hashcons.combine3
    (f_hash hs.hs_pr)
    (posts_hash hs.hs_po)
    (s_hash hs.hs_s)
    (me_hash hs.hs_m)

let ehf_hash hf =
  Why3.Hashcons.combine3
    (f_hash hf.ehf_pr) (f_hash hf.ehf_po)
    (xf_hash hf.ehf_f) (mem_hash hf.ehf_m)

let ehs_hash hs =
  Why3.Hashcons.combine3
    (f_hash hs.ehs_pr) (f_hash hs.ehs_po)
    (s_hash hs.ehs_s)
    (me_hash hs.ehs_m)

let bhf_hash bhf =
  Why3.Hashcons.combine_list f_hash
    (Why3.Hashcons.combine2 (hcmp_hash bhf.bhf_cmp) (xf_hash bhf.bhf_f) (mem_hash bhf.bhf_m))
    [bhf.bhf_pr;bhf.bhf_po;bhf.bhf_bd]

let bhs_hash bhs =
  Why3.Hashcons.combine_list f_hash
    (Why3.Hashcons.combine2
       (hcmp_hash bhs.bhs_cmp)
       (s_hash bhs.bhs_s)
       (me_hash bhs.bhs_m))
    [bhs.bhs_pr;bhs.bhs_po;bhs.bhs_bd]

let ef_hash ef =
  Why3.Hashcons.combine_list f_hash
    (Why3.Hashcons.combine3 (xf_hash ef.ef_fl) (xf_hash ef.ef_fr)
      (mem_hash ef.ef_ml) (mem_hash ef.ef_mr))
    [ef.ef_pr;ef.ef_po]

let es_hash es =
  Why3.Hashcons.combine3
    (f_hash es.es_pr) (f_hash es.es_po)
    (s_hash es.es_sl)
    (Why3.Hashcons.combine2
       (me_hash es.es_mr)
       (me_hash es.es_ml)
       (s_hash es.es_sr))

let eg_hash eg =
  Why3.Hashcons.combine_list f_hash
    (Why3.Hashcons.combine3
      (mem_hash eg.eg_ml) (mem_hash eg.eg_mr)
       (Why3.Hashcons.combine (s_hash eg.eg_sl) (xf_hash eg.eg_fl))
       (Why3.Hashcons.combine (s_hash eg.eg_sr) (xf_hash eg.eg_fr)))
    [eg.eg_pr; eg.eg_po]

let pr_hash pr =
  Why3.Hashcons.combine3
    (EcIdent.id_hash pr.pr_mem)
    (xf_hash pr.pr_fun)
    (f_hash          pr.pr_args)
    (Why3.Hashcons.combine (f_hash pr.pr_event.inv) (mem_hash pr.pr_event.m))

module Hsty = Why3.Hashcons.Make (struct
  type t = ty

  let equal ty1 ty2 =
    match ty1.ty_node, ty2.ty_node with
    | Tglob m1, Tglob m2 ->
        EcIdent.id_equal m1 m2

    | Tunivar u1, Tunivar u2 ->
        uid_equal u1 u2

    | Tvar v1, Tvar v2 ->
        id_equal v1 v2

    | Ttuple lt1, Ttuple lt2 ->
        List.all2 ty_equal lt1 lt2

    | Tconstr (p1, ta1), Tconstr (p2, ta2) ->
        EcPath.p_equal p1 p2 && targs_equal ta1 ta2

    | Tfun (d1, c1), Tfun (d2, c2)->
        ty_equal d1 d2 && ty_equal c1 c2

    | _, _ -> false

  let hash ty =
    match ty.ty_node with
    | Tglob m          -> EcIdent.id_hash m
    | Tunivar u        -> u
    | Tvar    id       -> EcIdent.tag id
    | Ttuple  tl       -> Why3.Hashcons.combine_list ty_hash 0 tl
    | Tconstr (p, ta)  -> targ_hash p.p_tag ta
    | Tfun    (t1, t2) -> Why3.Hashcons.combine (ty_hash t1) (ty_hash t2)

  let fv ty =
    let union ex =
      List.fold_left (fun s a -> fv_union s (ex a)) Mid.empty in

    match ty with
    | Tglob m          -> EcIdent.fv_add m Mid.empty
    | Tunivar _        -> Mid.empty
    | Tvar    _        -> Mid.empty (* FIXME: section *)
    | Ttuple  tys      -> union (fun a -> a.ty_fv) tys
    | Tconstr (_, tas) -> targs_fv tas
    | Tfun    (t1, t2) -> union (fun a -> a.ty_fv) [t1; t2]

  let tag n ty = { ty with ty_tag = n; ty_fv = fv ty.ty_node; }
end)

let mk_ty node =
  Hsty.hashcons { ty_node = node; ty_tag = -1; ty_fv = Mid.empty }

(* ----------------------------------------------------------------- *)

module Hexpr = Why3.Hashcons.Make (struct
  type t = expr

  let b_equal b1 b2 =
    let b1_equal (x1, ty1) (x2, ty2) =
      EcIdent.id_equal x1 x2 && ty_equal ty1 ty2 in
    List.all2 b1_equal b1 b2

  let equal_node e1 e2 =
    match e1, e2 with
    | Eint   i1, Eint   i2 -> BI.equal i1 i2
    | Elocal x1, Elocal x2 -> EcIdent.id_equal x1 x2
    | Evar   x1, Evar   x2 -> pv_equal x1 x2

    | Eop (p1, ta1), Eop (p2, ta2) ->
        (EcPath.p_equal p1 p2) && targs_equal ta1 ta2

    | Eapp (e1, es1), Eapp (e2, es2) ->
           (e_equal e1 e2)
        && (List.all2 e_equal es1 es2)

    | Elet (lp1, e1, f1), Elet (lp2, e2, f2) ->
        (lp_equal lp1 lp2) && (e_equal e1 e2) && (e_equal f1 f2)

    | Etuple es1, Etuple es2 ->
        List.all2 e_equal es1 es2

    | Eif (c1, e1, f1), Eif (c2, e2, f2) ->
        (e_equal c1 c2) && (e_equal e1 e2) && (e_equal f1 f2)

    | Ematch (e1, es1, ty1), Ematch (e2, es2, ty2) ->
           List.all2 e_equal (e1 :: es1) (e2 :: es2)
        && ty_equal ty1 ty2

    | Equant (q1, b1, e1), Equant (q2, b2, e2) ->
        eqt_equal q1 q2 && e_equal e1 e2 && b_equal b1 b2

    | Eproj(e1, i1), Eproj(e2, i2) ->
        i1 = i2 && e_equal e1 e2

    | _, _ -> false

  let equal e1 e2 =
    equal_node e1.e_node e2.e_node &&
    ty_equal e1.e_ty e2.e_ty

  let b_hash bs =
    let b1_hash (x, ty) =
      Why3.Hashcons.combine (EcIdent.tag x) (ty_hash ty)
    in
    Why3.Hashcons.combine_list b1_hash 0 bs

  let hash_node (e : expr_node) =
    match e with
    | Eint   i -> BI.hash i
    | Elocal x -> Hashtbl.hash x
    | Evar   x -> pv_hash x

    | Eop (p, ta) ->
        targ_hash (EcPath.p_hash p) ta

    | Eapp (e, es) ->
        Why3.Hashcons.combine_list e_hash (e_hash e) es

    | Elet (p, e1, e2) ->
        Why3.Hashcons.combine2
          (lp_hash p) (e_hash e1) (e_hash e2)

    | Etuple es ->
        Why3.Hashcons.combine_list e_hash 0 es

    | Eif (c, e1, e2) ->
        Why3.Hashcons.combine2
          (e_hash c) (e_hash e1) (e_hash e2)

    | Ematch (e, es, ty) ->
        Why3.Hashcons.combine_list e_hash
          (Why3.Hashcons.combine (e_hash e) (ty_hash ty))
          es

    | Equant (q, b, e) ->
        Why3.Hashcons.combine2 (eqt_hash q) (e_hash e) (b_hash b)

    | Eproj (e, i) ->
        Why3.Hashcons.combine (e_hash e) i

  let hash (e : expr) =
    Why3.Hashcons.combine (ty_hash e.e_ty) (hash_node e.e_node)

  let fv_node e =
    let union ex =
      List.fold_left (fun s e -> fv_union s (ex e)) Mid.empty
    in

    match e with
    | Eint _            -> Mid.empty
    | Eop (_, ta)       -> targs_fv ta
    | Evar v            -> pv_fv v
    | Elocal id         -> fv_singleton id
    | Eapp (e, es)      -> union e_fv (e :: es)
    | Elet (lp, e1, e2) -> fv_union (e_fv e1) (fv_diff (e_fv e2) (lp_fv lp))
    | Etuple es         -> union e_fv es
    | Eif (e1, e2, e3)  -> union e_fv [e1; e2; e3]
    | Ematch (e, es, _) -> union e_fv (e :: es)
    | Equant (_, b, e)  -> List.fold_left (fun s (id, _) -> Mid.remove id s) (e_fv e) b
    | Eproj (e, _)      -> e_fv e

  let tag n e =
    let fv = fv_union (fv_node e.e_node) e.e_ty.ty_fv in
      { e with e_tag = n; e_fv = fv; }
end)

(* -------------------------------------------------------------------- *)
let mk_expr e ty =
  Hexpr.hashcons { e_node = e; e_tag = -1; e_fv = Mid.empty; e_ty = ty }

(* -------------------------------------------------------------------- *)
module Hsform = Why3.Hashcons.Make (struct
  type t = form

  let equal_node f1 f2 =
    match f1, f2 with
    | Fquant(q1,b1,f1), Fquant(q2,b2,f2) ->
        qt_equal q1 q2 && b_equal b1 b2 && f_equal f1 f2

    | Fif(b1,t1,f1), Fif(b2,t2,f2) ->
        f_equal b1 b2 && f_equal t1 t2 && f_equal f1 f2

    | Fmatch(b1,es1,ty1), Fmatch(b2,es2,ty2) ->
           List.all2 f_equal (b1::es1) (b2::es2)
        && ty_equal ty1 ty2

    | Flet(lp1,e1,f1), Flet(lp2,e2,f2) ->
        lp_equal lp1 lp2 && f_equal e1 e2 && f_equal f1 f2

    | Fint i1, Fint i2 ->
        BI.equal i1 i2

    | Flocal id1, Flocal id2 ->
        EcIdent.id_equal id1 id2

    | Fpvar(pv1,s1), Fpvar(pv2,s2) ->
        EcIdent.id_equal s1 s2 && pv_equal pv1 pv2

    | Fglob(mp1,m1), Fglob(mp2,m2) ->
      EcIdent.id_equal mp1 mp2 && EcIdent.id_equal m1 m2

    | Fop(p1,ta1), Fop(p2,ta2) ->
        EcPath.p_equal p1 p2 && targs_equal ta1 ta2

    | Fapp(f1,args1), Fapp(f2,args2) ->
        f_equal f1 f2 && List.all2 f_equal args1 args2

    | Ftuple args1, Ftuple args2 ->
        List.all2 f_equal args1 args2

    | Fproj(f1,i1), Fproj(f2,i2) ->
      i1 = i2 && f_equal f1 f2

    | FhoareF  hf1 , FhoareF  hf2  -> hf_equal hf1 hf2
    | FhoareS  hs1 , FhoareS  hs2  -> hs_equal hs1 hs2
    | FeHoareF  hf1 , FeHoareF  hf2  -> ehf_equal hf1 hf2
    | FeHoareS  hs1 , FeHoareS  hs2  -> ehs_equal hs1 hs2
    | FbdHoareF   bhf1, FbdHoareF   bhf2 -> bhf_equal bhf1 bhf2
    | FbdHoareS   bhs1, FbdHoareS   bhs2 -> bhs_equal bhs1 bhs2
    | FequivF     eqf1, FequivF     eqf2 -> eqf_equal eqf1 eqf2
    | FequivS     eqs1, FequivS     eqs2 -> eqs_equal eqs1 eqs2
    | FeagerF     eg1 , FeagerF     eg2  -> egf_equal eg1 eg2
    | Fpr         pr1 , Fpr         pr2  -> pr_equal pr1 pr2

    | _, _ -> false

  let equal f1 f2 =
       ty_equal f1.f_ty f2.f_ty
    && equal_node f1.f_node f2.f_node

  let hash_node (f : f_node) =
    match f with
    | Fquant(q, b, f) ->
        Why3.Hashcons.combine2 (f_hash f) (b_hash b) (qt_hash q)

    | Fif(b, t, f) ->
        Why3.Hashcons.combine2 (f_hash b) (f_hash t) (f_hash f)

    | Fmatch (f, fs, ty) ->
        Why3.Hashcons.combine_list f_hash
          (Why3.Hashcons.combine (f_hash f) (ty_hash ty))
          fs

    | Flet(lp, e, f) ->
        Why3.Hashcons.combine2 (lp_hash lp) (f_hash e) (f_hash f)

    | Fint i -> Hashtbl.hash i

    | Flocal id -> EcIdent.tag id

    | Fpvar(pv, m) ->
        Why3.Hashcons.combine (pv_hash pv) (EcIdent.id_hash m)

    | Fglob(mp, m) ->
        Why3.Hashcons.combine (EcIdent.id_hash mp) (EcIdent.id_hash m)

    | Fop(p, ta) ->
      targ_hash (EcPath.p_hash p) ta

    | Fapp(f, args) ->
        Why3.Hashcons.combine_list f_hash (f_hash f) args

    | Ftuple args ->
        Why3.Hashcons.combine_list f_hash 0 args
    | Fproj(f,i) ->
        Why3.Hashcons.combine (f_hash f) i

    | FhoareF  hf   -> hf_hash hf
    | FhoareS  hs   -> hs_hash hs
    | FeHoareF  hf  -> ehf_hash hf
    | FeHoareS  hs  -> ehs_hash hs
    | FbdHoareF   bhf  -> bhf_hash bhf
    | FbdHoareS   bhs  -> bhs_hash bhs
    | FequivF     ef   -> ef_hash ef
    | FequivS     es   -> es_hash es
    | FeagerF     eg   -> eg_hash eg
    | Fpr         pr   -> pr_hash pr

  let hash (f : form) =
    Why3.Hashcons.combine (ty_hash f.f_ty) (hash_node f.f_node)

  let fv_mlr ml mr = Sid.add ml (Sid.singleton mr)

  let posts_fv (poe : exnpost) =
    let fv = f_fv poe.main in
    Mop.fold
      (fun _ f acc -> fv_union (f_fv f) acc)
      poe.exnmap fv

  let fv_node f =
    let union ex nodes =
      List.fold_left (fun s a -> fv_union s (ex a)) Mid.empty nodes
    in

    match f with
    | Fint _              -> Mid.empty
    | Fop (_, ta)         -> targs_fv ta
    | Fpvar (PVglob pv,m) -> EcPath.x_fv (fv_add m Mid.empty) pv
    | Fpvar (PVloc _,m)   -> fv_add m Mid.empty
    | Fglob (mp,m)        -> fv_add mp (fv_add m Mid.empty)
    | Flocal id           -> fv_singleton id
    | Fapp (f, args)      -> union f_fv (f :: args)
    | Ftuple args         -> union f_fv args
    | Fproj(e, _)         -> f_fv e
    | Fif (f1, f2, f3)    -> union f_fv [f1; f2; f3]
    | Fmatch (b, fs, ty)  -> fv_union ty.ty_fv (union f_fv (b :: fs))

    | Fquant(_, b, f) ->
      let do1 (id, ty) fv = fv_union (gty_fv ty) (Mid.remove id fv) in
      List.fold_right do1 b (f_fv f)

    | Flet(lp, f1, f2) ->
      let fv2 = fv_diff (f_fv f2) (lp_fv lp) in
      fv_union (f_fv f1) fv2

    | FhoareF hf ->
      let fv = fv_union (f_fv hf.hf_pr) (posts_fv hf.hf_po) in
      xf_fv (Mid.remove hf.hf_m fv) hf.hf_f

    | FhoareS hs ->
      let fv = fv_union (f_fv hs.hs_pr) (posts_fv hs.hs_po) in
      fv_union (s_fv hs.hs_s) (Mid.remove (fst hs.hs_m) fv)

    | FeHoareF hf ->
      let fv = fv_union (f_fv hf.ehf_pr) (f_fv hf.ehf_po) in
      xf_fv (Mid.remove hf.ehf_m fv) hf.ehf_f

    | FeHoareS hs ->
      let fv = fv_union (f_fv hs.ehs_pr) (f_fv hs.ehs_po) in
      fv_union (s_fv hs.ehs_s) (Mid.remove (fst hs.ehs_m) fv)

    | FbdHoareF bhf ->
      let fv =
        fv_union (f_fv bhf.bhf_pr)
          (fv_union (f_fv bhf.bhf_po) (f_fv bhf.bhf_bd)) in
      xf_fv (Mid.remove bhf.bhf_m fv) bhf.bhf_f

    | FbdHoareS bhs ->
      let fv =
        fv_union (f_fv bhs.bhs_pr)
          (fv_union (f_fv bhs.bhs_po) (f_fv bhs.bhs_bd)) in
      fv_union (s_fv bhs.bhs_s) (Mid.remove (fst bhs.bhs_m) fv)

    | FequivF ef ->
        let fv = fv_union (f_fv ef.ef_pr) (f_fv ef.ef_po) in
        let fv = fv_diff fv (fv_mlr ef.ef_ml ef.ef_mr) in
        xf_fv (xf_fv fv ef.ef_fl) ef.ef_fr

    | FequivS es ->
        let fv = fv_union (f_fv es.es_pr) (f_fv es.es_po) in
        let ml, mr = fst es.es_ml, fst es.es_mr in
        let fv = fv_diff fv (Sid.add ml (Sid.singleton mr)) in
        fv_union fv
          (fv_union (s_fv es.es_sl) (s_fv es.es_sr))

    | FeagerF eg ->
        let fv = fv_union (f_fv eg.eg_pr) (f_fv eg.eg_po) in
        let fv = fv_diff fv (fv_mlr eg.eg_ml eg.eg_mr) in
        let fv = xf_fv (xf_fv fv eg.eg_fl) eg.eg_fr in
        fv_union fv
          (fv_union (s_fv eg.eg_sl) (s_fv eg.eg_sr))

    | Fpr pr ->
        let fve = Mid.remove pr.pr_event.m (f_fv pr.pr_event.inv) in
        let fv  = xf_fv fve pr.pr_fun in
        fv_union (f_fv pr.pr_args) (fv_add pr.pr_mem fv)

  let tag n f =
    let fv = fv_union (fv_node f.f_node) f.f_ty.ty_fv in
      { f with f_tag = n; f_fv = fv; }
end)

let mk_form node ty =
  let aout =
    Hsform.hashcons
      { f_node = node;
        f_ty   = ty;
        f_fv   = Mid.empty;
        f_tag  = -1; }
  in assert (ty_equal ty aout.f_ty); aout

(* -------------------------------------------------------------------- *)
module Hinstr = Why3.Hashcons.Make (struct
  type t = instr

  let equal_node i1 i2 =
    match i1, i2 with
    | Sasgn (lv1, e1), Sasgn (lv2, e2) ->
        (lv_equal lv1 lv2) && (e_equal e1 e2)

    | Srnd (lv1, e1), Srnd (lv2, e2) ->
        (lv_equal lv1 lv2) && (e_equal e1 e2)

    | Scall (lv1, f1, es1), Scall (lv2, f2, es2) ->
           (EcUtils.opt_equal lv_equal lv1 lv2)
        && (xf_equal f1 f2)
        && (List.all2 e_equal es1 es2)

    | Sif (c1, s1, r1), Sif (c2, s2, r2) ->
           (e_equal c1 c2)
        && (s_equal s1 s2)
        && (s_equal r1 r2)

    | Swhile (c1, s1), Swhile (c2, s2) ->
           (e_equal c1 c2)
        && (s_equal s1 s2)

    | Smatch (e1, b1), Smatch (e2, b2) when List.length b1 = List.length b2 ->
        let forb (bs1, s1) (bs2, s2) =
          let forbs (x1, ty1) (x2, ty2) =
               EcIdent.id_equal x1  x2
            && ty_equal ty1 ty2
          in List.all2 forbs bs1 bs2 && s_equal s1 s2
        in e_equal e1 e2 && List.all2 forb b1 b2

    | Sraise e1, Sraise e2 -> e_equal e1 e2

    | Sabstract id1, Sabstract id2 -> EcIdent.id_equal id1 id2

    | _, _ -> false

  let equal i1 i2 = equal_node i1.i_node i2.i_node

  let hash p =
    match p.i_node with
    | Sasgn (lv, e) ->
        Why3.Hashcons.combine
          (lv_hash lv) (e_hash e)

    | Srnd (lv, e) ->
        Why3.Hashcons.combine
          (lv_hash lv) (e_hash e)

    | Scall (lv, f, tys) ->
        Why3.Hashcons.combine_list e_hash
          (Why3.Hashcons.combine
             (omap_dfl lv_hash 0 lv) (xf_hash f))
          tys

    | Sif (c, s1, s2) ->
        Why3.Hashcons.combine2
          (e_hash c) (s_hash s1) (s_hash s2)

    | Swhile (c, s) ->
        Why3.Hashcons.combine (e_hash c) (s_hash s)

    | Smatch (e, b) ->
        let forb (bds, s) =
          let forbs (x, ty) =
            Why3.Hashcons.combine (EcIdent.id_hash x) (ty_hash ty)
          in Why3.Hashcons.combine_list forbs (s_hash s) bds
        in Why3.Hashcons.combine_list forb (e_hash e) b

    | Sraise e -> e_hash e

    | Sabstract id -> EcIdent.id_hash id

  let i_fv   = function
    | Sasgn (lv, e) ->
        EcIdent.fv_union (lv_fv lv) (e_fv e)

    | Srnd (lv, e) ->
        EcIdent.fv_union (lv_fv lv) (e_fv e)

    | Scall (olv, f, args) ->
        let ffv = xf_fv Mid.empty f in
        let ofv = olv |> omap lv_fv |> odfl Mid.empty in
        List.fold_left
          (fun s a -> EcIdent.fv_union s (e_fv a))
          (EcIdent.fv_union ffv ofv) args

    | Sif (e, s1, s2) ->
        List.fold_left EcIdent.fv_union Mid.empty
          [e_fv e; s_fv s1; s_fv s2]

    | Swhile (e, s)  ->
        EcIdent.fv_union (e_fv e) (s_fv s)

    | Smatch (e, b) ->
        let forb (bs, s) =
          let bs = Sid.of_list (List.map fst bs) in
          EcIdent.fv_diff (s_fv s) bs

        in List.fold_left
             (fun s b -> EcIdent.fv_union s (forb b))
             (e_fv e) b

    | Sraise e -> e_fv e

    | Sabstract id ->
        EcIdent.fv_singleton id

  let tag n p = { p with i_tag = n; i_fv = i_fv p.i_node }
end)

let mk_instr i = Hinstr.hashcons
  { i_node = i; i_tag = -1; i_fv = Mid.empty }

(* -------------------------------------------------------------------- *)
module Hstmt = Why3.Hashcons.Make (struct
  type t = stmt

  let equal_node s1 s2 =
    List.all2 i_equal s1 s2

  let equal s1 s2 = equal_node s1.s_node s2.s_node

  let hash p =
    Why3.Hashcons.combine_list i_hash 0 p.s_node

  let tag n p =
    let fv =
      List.fold_left
        (fun s i -> EcIdent.fv_union s (i_fv i))
        Mid.empty p.s_node
    in { p with s_tag = n; s_fv = fv; }
end)

let stmt s = Hstmt.hashcons
  { s_node = s; s_tag = -1; s_fv = Mid.empty}
