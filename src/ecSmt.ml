(* -------------------------------------------------------------------- *)
open EcUtils
open EcMaps
open EcIdent
open EcPath
open EcAst
open EcTypes
open EcDecl
open EcFol
open EcEnv
open EcCoreLib
open EcBaseLogic
open EcWhy3Conv

module P  = EcProvers
module ER = EcReduction
module BI = EcBigInt
module EI = EcInductive

(* -------------------------------------------------------------------- *)
module WIdent  = Why3.Ident
module WTerm   = Why3.Term
module WTy     = Why3.Ty
module WTheory = Why3.Theory
module WDecl   = Why3.Decl
module WTask   = Why3.Task

(* -------------------------------------------------------------------- *)
let w_t_let vs w1 w2 =
   WTerm.t_let_simp w1 (WTerm.t_close_bound vs w2)

let w_t_lets vs ws w2 =
  List.fold_right2 w_t_let vs ws w2

(* -------------------------------------------------------------------- *)
type w3_known_op = WTerm.lsymbol * WTheory.theory
type w3_known_ty = WTy.tysymbol * WTheory.theory

type w3ty = WTy.tysymbol

type w3op_ho =
  [ `HO_DONE of WTerm.lsymbol
  | `HO_TODO of string * WTy.ty list * WTy.ty option
  | `HO_FIX  of WTerm.lsymbol * WDecl.decl * WDecl.decl * bool ref ]

type w3op = {
  (*---*) w3op_fo : w3op_fo;
  (*---*) w3op_ta : WTy.ty list ->
                    WTy.ty list * WTy.ty option list * WTy.ty option;
           (* The first list correspond to the type variables
              that do not occur in the type of the operator.
              The translation will automatically add arguments
            *)
  mutable w3op_ho : w3op_ho;
}

and w3op_fo = [
  | `Internal of WTerm.term list -> WTy.ty option -> WTerm.term
  | `LDecl    of WTerm.lsymbol
]

type w3absmod = {
  w3am_ty : WTy.ty;
}

(* -------------------------------------------------------------------- *)
type kpattern =
  | KHole
  | KApp  of EcPath.path * kpattern list
  | KProj of kpattern * int

(* -------------------------------------------------------------------- *)
(* Local program variables are translated as uninterpreted functions of
   the memory, one per (name, type), like global variables are. *)
module Hlv = Hashtbl.Make(struct
  type t = string * WTy.ty
  let equal (x1, t1) (x2, t2) = String.equal x1 x2 && WTy.ty_equal t1 t2
  let hash (x, t) = Hashtbl.hash (x, WTy.ty_hash t)
end)

(* -------------------------------------------------------------------- *)
type tenv = {
  (*---*) te_env        : EcEnv.env;
  mutable te_task       : WTask.task;
  (*---*) ty_known_w3   : w3_known_ty Hp.t;
  (*---*) te_known_w3   : w3_known_op Hp.t;
  (*---*) tk_known_w3   : (kpattern * w3_known_op) list;
  (*---*) te_ty         : w3ty Hp.t;
  (* Per-index-position "width observer" symbols of an indexed family:
     [size_k : ('a, ...) t -> int]. They make the erased index
     recoverable at the term level for VALUES (operations already
     thread theirs as leading int arguments), so quantifiers over
     [t<:i>] can be relativized -- without the guards, an axiom stated
     at one width would constrain the whole erased sort. *)
  (*---*) te_size       : WTerm.lsymbol list Hp.t;
  (*---*) te_op         : w3op Hp.t;
  (*---*) te_lc         : w3op Hid.t;
  mutable te_lam        : WTerm.term Mta.t;
  (*---*) te_gen        : WTerm.term Hf.t;
  (*---*) te_xpath      : WTerm.lsymbol Hx.t;  (* proc and global var *)
  (*---*) te_lvar       : WTerm.lsymbol Hlv.t; (* local var           *)
  (*---*) te_absmod     : w3absmod Hid.t;      (* abstract module     *)
}

let empty_tenv env task (kwty, kw, kwk) =
  { te_env        = env;
    te_task       = task;
    te_known_w3   = kw;
    ty_known_w3   = kwty;
    tk_known_w3   = kwk;
    te_ty         = Hp.create 0;
    te_size       = Hp.create 0;
    te_op         = Hp.create 0;
    te_lc         = Hid.create 0;
    te_lam        = Mta.empty;
    te_gen        = Hf.create 0;
    te_xpath      = Hx.create 0;
    te_lvar       = Hlv.create 0;
    te_absmod     = Hid.create 0;
  }

(* -------------------------------------------------------------------- *)
type lenv = {
  le_lv : WTerm.vsymbol Mid.t;
  le_tv : WTy.ty Mid.t;
  le_mt : EcMemory.memtype Mid.t;
}

let empty_lenv : lenv =
  { le_tv = Mid.empty; le_lv = Mid.empty; le_mt = Mid.empty }

let get_memtype lenv m =
  try Mid.find m lenv.le_mt with Not_found -> assert false

(* -------------------------------------------------------------------- *)
let str_p p =
  WIdent.id_fresh (String.map (function '.' -> '_' | c -> c) p)

let preid    id = WIdent.id_fresh (EcIdent.name id)
let preid_p  p  = str_p (EcPath.tostring p)
let preid_mp mp = str_p (EcPath.m_tostring mp)
let preid_xp xp = str_p (EcPath.x_tostring xp)


(* -------------------------------------------------------------------- *)
let dump_tasks (tasks : WTask.task) (filename : string) =
  let stream = open_out filename in
    EcUtils.try_finally
      (fun () -> Format.fprintf
        (Format.formatter_of_out_channel stream)
        "%a@." Why3.Pretty.print_task tasks)
      (fun () -> close_out stream)

(* -------------------------------------------------------------------- *)
module Cast = struct
  let prop_of_bool t =
    assert (WTy.oty_equal t.WTerm.t_ty (Some WTy.ty_bool));
    match t.WTerm.t_node with
    | WTerm.Tif (t1, t2, t3) when
           WTerm.t_equal t2 WTerm.t_bool_true
        && WTerm.t_equal t3 WTerm.t_bool_false -> t1

    | _ when WTerm.t_equal t WTerm.t_bool_true  -> WTerm.t_true
    | _ when WTerm.t_equal t WTerm.t_bool_false -> WTerm.t_false

    | _ -> WTerm.t_equ t WTerm.t_bool_true

  let bool_of_prop t =
    assert (EcUtils.is_none t.WTerm.t_ty);
    match t.WTerm.t_node with
    | WTerm.Ttrue  -> WTerm.t_bool_true
    | WTerm.Tfalse -> WTerm.t_bool_false

    | WTerm.Tapp(ls, [t; tt]) when
           WTerm.t_equal tt WTerm.t_bool_true
        && WTerm.ls_equal ls WTerm.ps_equ -> t

    | _ ->
        WTerm.t_if t WTerm.t_bool_true WTerm.t_bool_false

  let force_prop t =
    if is_none t.WTerm.t_ty then t else prop_of_bool t

  let force_bool t =
    if is_none t.WTerm.t_ty then bool_of_prop t else t

  let merge_if w1 w2 =
    if w1.WTerm.t_ty = None then w1, force_prop w2
    else if w2.WTerm.t_ty = None then prop_of_bool w1, w2
    else w1, w2

  let merge_branches lw =
    if List.exists (fun (_,w) -> is_none w.WTerm.t_ty) lw then
      List.map (fun (p,w) -> p, force_prop w) lw
    else lw

  let arg a ty =
    match a.WTerm.t_ty, ty with
    | None  , None   -> a
    | None  , Some _ -> force_bool a
    | Some _, None   -> force_prop a
    | Some _, Some _ -> a

  let app mk args targs tres = mk (List.map2 arg args targs) tres

end

(* -------------------------------------------------------------------- *)
let load_wtheory (genv : tenv) (th : WTheory.theory) : unit =
  genv.te_task <- WTask.use_export genv.te_task th

(* [0 <= t] at the Why3 level. Guards must not depend on the EC int
   theory being in scope (a file need not require CoreInt for its
   indexed goals to translate). *)
let w3_ge0 (genv : tenv) (t : WTerm.term) : WTerm.term =
  let ls, th = Hp.find genv.te_known_w3 CI_Int.p_int_le in
  load_wtheory genv th;
  WTerm.ps_app ls [WTerm.t_int_const (BI.to_why3 BI.zero); t]

(* -------------------------------------------------------------------- *)
(* Create why3 tuple theory with projector                              *)

module Tuples = struct
  let ts = Hint.memo 17 (fun n ->
    let vl = ref [] in
    for _ = 1 to n do
      vl := WTy.create_tvsymbol (WIdent.id_fresh "a") :: !vl done;
    WTy.create_tysymbol (WIdent.id_fresh (Format.sprintf "tuple%d" n)) !vl WTy.NoDef)

  let proj = Hdint.memo 17 (fun (n, k) ->
    assert (0 <= k && k < n);
    let ts = ts n in
    let tl = List.map WTy.ty_var ts.WTy.ts_args in
    let ta = WTy.ty_app ts tl in
    let tr = List.nth tl k in
    let id = WIdent.id_fresh (Format.sprintf "proj%d_%d" n k) in
    WTerm.create_fsymbol ~proj:true id [ta] tr)

  let fs = Hint.memo 17 (fun n ->
    let ts = ts n in
    let tl = List.map WTy.ty_var ts.WTy.ts_args in
    let ty = WTy.ty_app ts tl in
    let id = WIdent.id_fresh (Format.sprintf "Tuple%d" n) in
    WTerm.create_fsymbol ~constr:1 id tl ty)

  let theory = Hint.memo 17 (fun n ->
    let ts = ts n and fs = fs n in
    let pl = List.mapi (fun i _ -> Some (proj (n, i))) ts.WTy.ts_args in
    let uc =
      let name = Format.sprintf "Tuple%d" n in
      WTheory.create_theory ~path:["Easycrypt"] (WIdent.id_fresh name)  in
    let uc = WTheory.add_data_decl uc [ts, [fs, pl]] in
    WTheory.close_theory uc)

end

let load_tuple genv n =
  load_wtheory genv (Tuples.theory n)

let wty_tuple genv targs =
  let len = List.length targs in
  load_tuple genv len;
  WTy.ty_app (Tuples.ts len) targs

let wfs_tuple genv nargs =
  load_tuple genv nargs;
  Tuples.fs nargs

let wt_tuple genv args =
  let len = List.length args in
  load_tuple genv len;
  let ty = WTy.ty_app (Tuples.ts len) (List.map WTerm.t_type args) in
  WTerm.fs_app (Tuples.fs len) args ty

let wproj_tuple genv arg i =
  let wty  = oget (arg.WTerm.t_ty) in
  let n =
    match wty.WTy.ty_node with
    | WTy.Tyapp (s, targs) ->
      let n = List.length targs in
      assert (Why3.Ty.ts_equal s (Tuples.ts n));
      n
    | _ -> assert false in
  load_tuple genv n;
  let fs = Tuples.proj (n,i) in
  WTerm.t_app_infer fs [arg]

(* -------------------------------------------------------------------- *)
let trans_tv lenv id = oget (Mid.find_opt id lenv.le_tv)

(* -------------------------------------------------------------------- *)
let lenv_of_tparams (ts : ty_params) =
  let trans_tv env (id : EcIdent.t) = (* FIXME: TC HOOK *)
    let tv = WTy.create_tvsymbol (preid id) in
    { env with le_tv = Mid.add id (WTy.ty_var tv) env.le_tv }, tv
  in
    List.map_fold trans_tv empty_lenv ts.tyvars

let lenv_of_tparams_for_hyp genv (ts : ty_params) =
  let trans_tv env (id : EcIdent.t) = (* FIXME: TC HOOK *)
    let ts = WTy.create_tysymbol (preid id) [] WTy.NoDef in
    genv.te_task <- WTask.add_ty_decl genv.te_task ts;
    { env with le_tv = Mid.add id (WTy.ty_app ts []) env.le_tv }, ts
  in
  let env, tysyms = List.map_fold trans_tv empty_lenv ts.tyvars in
  (* Idxvars are int-typed formula locals (Phase 2): declare each as
     a Why3 param of type [int] so [trans_app]'s [Flocal] case can
     resolve them. Without this, an idxvar referenced as an int term
     in the goal causes [oget None] inside [trans_app]. *)
  (* Register each idxvar as an int-typed top-level constant via the
     local-context [te_lc] map (the same path [LD_var] bindings take).
     [trans_app]'s [Flocal] case checks [te_lc] before [le_lv]. *)
  List.iter (fun (id : EcIdent.t) ->
    let ls = WTerm.create_lsymbol (preid id) [] (Some WTy.ty_int) in
    let w3op = {
      w3op_fo = `LDecl ls;
      w3op_ta = (fun _ -> ([], [], Some WTy.ty_int));
      w3op_ho = `HO_TODO (EcIdent.name id, [], Some WTy.ty_int);
    } in
    genv.te_task <- WTask.add_decl genv.te_task (WDecl.create_param_decl ls);
    Hid.add genv.te_lc id w3op;
    (* goal idxvars range over the naturals *)
    let wfact = w3_ge0 genv (WTerm.t_app_infer ls []) in
    let pr =
      WDecl.create_prsymbol
        (WIdent.id_fresh (EcIdent.name id ^ "_ge0")) in
    genv.te_task <-
      WTask.add_decl genv.te_task
        (WDecl.create_prop_decl WDecl.Paxiom pr wfact))
    ts.idxvars;
  (env, tysyms)

(* -------------------------------------------------------------------- *)
let instantiate tparams ~textra targs tres tys =
  let mtv =
    List.fold_left2
      (fun mtv tv ty -> WTy.Mtv.add tv ty mtv)
      WTy.Mtv.empty tparams tys in
  let textra = List.map (WTy.ty_inst mtv) textra in
  let targs = List.map (some -| WTy.ty_inst mtv) targs in
  let tres  = tres |> omap (WTy.ty_inst mtv) in
  (textra, targs, tres)

(* -------------------------------------------------------------------- *)
let plain_w3op ?(name = "x") tparams ls = {
  w3op_fo = `LDecl ls;
  w3op_ta = instantiate tparams ~textra:[] ls.WTerm.ls_args ls.WTerm.ls_value;
  w3op_ho = `HO_TODO (name, ls.WTerm.ls_args, ls.WTerm.ls_value);
}

let prop_w3op ?(name = "x") arity mkfo =
  let dom  = List.make arity None in
  let hdom = List.make arity WTy.ty_bool in

  { w3op_fo = `Internal mkfo;
    w3op_ta = (fun _ -> [], dom, None);
    w3op_ho = `HO_TODO (name, hdom, None); }

let w3op_as_ldecl = function
  | `LDecl ls -> ls | _ -> assert false

let w3op_as_internal = function
  | `Internal mk -> mk | _ -> assert false

let w3op_fo w3op =
  match w3op.w3op_fo with
  | `Internal mk -> mk
  | `LDecl    ls -> WTerm.t_app ls

(* -------------------------------------------------------------------- *)
let ts_mem = WTy.create_tysymbol (WIdent.id_fresh "memory") [] WTy.NoDef
let ty_mem = WTy.ty_app ts_mem []

let ts_distr, fs_mu, distr_theory =
  let th  = WTheory.create_theory (WIdent.id_fresh "Distr") in
  let th  = WTheory.use_export th WTheory.bool_theory in
  let th  = WTheory.use_export th WTheory.highord_theory in
  let vta = WTy.create_tvsymbol (WIdent.id_fresh "ta") in
  let ta  = WTy.ty_var vta in
  let tdistr = WTy.create_tysymbol (WIdent.id_fresh "distr") [vta] WTy.NoDef in
  let th  = WTheory.add_ty_decl th tdistr in
  let mu  =
    WTerm.create_fsymbol (WIdent.id_fresh "mu")
      [WTy.ty_app tdistr [ta]; WTy.ty_func ta WTy.ty_bool]
      WTy.ty_real in
  let th = WTheory.add_param_decl th mu in
  tdistr, mu, WTheory.close_theory th

let ty_distr t = WTy.ty_app ts_distr [t]

(* -------------------------------------------------------------------- *)
let fs_witness, witness_theory =
  let th = WTheory.create_theory (WIdent.id_fresh "Witness") in
  let vta = WTy.create_tvsymbol (WIdent.id_fresh "ta") in
  let ta  = WTy.ty_var vta in
  let witness  =
    WTerm.create_fsymbol (WIdent.id_fresh "witness") [] ta in
  let th = WTheory.add_param_decl th witness in
  witness, WTheory.close_theory th

let w_witness ty =
  WTerm.fs_app fs_witness [] ty

(* -------------------------------------------------------------------- *)
let mk_tglob genv m =
  match Hid.find_opt genv.te_absmod m with
  | Some { w3am_ty } -> w3am_ty
  | None ->
    (* create the type symbol *)
    let pid = preid m in
    let ts = WTy.create_tysymbol pid [] WTy.NoDef in
    genv.te_task <- WTask.add_ty_decl genv.te_task ts;
    let ty = WTy.ty_app ts [] in
    Hid.add genv.te_absmod m { w3am_ty = ty };
    ty

(* -------------------------------------------------------------------- *)
(* Raised when a fragment of an EasyCrypt formula or type cannot be
   represented in the Why3 task. Caught by the SMT-call orchestration
   to skip the goal cleanly rather than crash. *)
exception CanNotTranslate

(* -------------------------------------------------------------------- *)
let rec trans_ty ((genv, lenv) as env) ty =
  match ty.ty_node with
  | Tglob   mp ->
    mk_tglob genv mp
  | Tunivar _ -> assert false
  | Tvar    x -> trans_tv lenv x

  | Ttuple  ts-> wty_tuple genv (trans_tys env ts)

  | Tconstr (p, tys) ->
      (* Indices are carried at the term level (as explicit int arguments
         on the indexed operators), not at the sort level: [word<:n>] and
         [word<:m>] share the single sort [word]. Sound because a
         cross-width equation is ill-typed in EC and never reaches Why3,
         while every width-dependent operator threads its index. *)
      WTy.ty_app (trans_pty genv p) (trans_tys env tys.types)

  | Tfun (t1, t2) ->
      WTy.ty_func (trans_ty env t1) (trans_ty env t2)

and trans_tys env tys = List.map (trans_ty env) tys

and trans_pty genv p =
  match Hp.find_opt genv.te_ty p with
  | Some tv -> tv
  | None    ->
    match Hp.find_opt genv.ty_known_w3 p with
    | Some (ts, th) ->
      load_wtheory genv th;
      Hp.add genv.te_ty p ts;
      ts
    | None -> trans_tydecl genv (p, EcEnv.Ty.by_path p genv.te_env)

and trans_tydecl genv (p, tydecl) =
  let pid = preid_p p in
  let lenv, tparams = lenv_of_tparams tydecl.tyd_params in

  (* Indexed datatypes/records have no sound erased encoding yet: a
     width-erased constructor would conflate values across widths
     (e.g. a nullary constructor at two widths), and the size axioms
     would then be inconsistent. A sound encoding needs the indices
     as constructor arguments; until then, degrade to the sound
     CanNotTranslate paths instead of emitting ill-sorted Why3. *)
  (match tydecl.tyd_type with
   | Datatype _ | Record _
       when not (List.is_empty tydecl.tyd_params.idxvars) ->
       raise CanNotTranslate
   | _ -> ());

  let ts, opts, decl =
    match tydecl.tyd_type with
    | Abstract ->
        let ts = WTy.create_tysymbol pid tparams WTy.NoDef in
        (ts, [], WDecl.create_ty_decl ts)

    | Concrete ty ->
        let ty = trans_ty (genv, lenv) ty in
        let ts = WTy.create_tysymbol pid tparams (WTy.Alias ty) in
        (ts, [], WDecl.create_ty_decl ts)

    | Datatype dt ->
        let ncs  = List.length dt.tydt_ctors in
        let ts   = WTy.create_tysymbol pid tparams WTy.NoDef in

        Hp.add genv.te_ty p ts;

        let wdom = tconstr ~tyargs:(List.map tvar tydecl.tyd_params.tyvars) p in
        let wdom = trans_ty (genv, lenv) wdom in

        let for_ctor (c, ctys) =
          let wcid  = pqoname (prefix p) c in
          let wctys = List.map (trans_ty (genv, lenv)) ctys in
          let wcls  = WTerm.create_lsymbol ~constr:ncs (preid_p wcid) wctys (Some wdom) in
          let w3op  = plain_w3op ~name:c tparams wcls in
          ((wcid, w3op), (wcls, List.make (List.length ctys) None)) in

        let opts, wdtype = List.split (List.map for_ctor dt.tydt_ctors) in

        (ts, opts, WDecl.create_data_decl [ts, wdtype])

    | Record (_, rc) ->
        let ts = WTy.create_tysymbol pid tparams WTy.NoDef in

        Hp.add genv.te_ty p ts;

        let wdom  = tconstr ~tyargs:(List.map tvar tydecl.tyd_params.tyvars) p in
        let wdom  = trans_ty (genv, lenv) wdom in

        let for_field (fname, fty) =
          let wfid  = pqoname (prefix p) fname in
          let wfty  = trans_ty (genv, lenv) fty in
          let wcls  = WTerm.create_lsymbol ~proj:true (preid_p wfid) [wdom] (Some wfty) in
          let w3op  = plain_w3op ~name:fname tparams wcls in
          ((wfid, w3op), wcls)
        in

        let wcid  = EI.record_ctor_path p in
        let wctys = List.map (trans_ty (genv, lenv)) (List.map snd rc) in
        let wcls  = WTerm.create_lsymbol ~constr:1 (preid_p wcid) wctys (Some wdom) in
        let w3op  = plain_w3op ~name:(basename wcid) tparams wcls in

        let opts, wproj = List.split (List.map for_field rc) in
        let wproj = List.map some wproj in

        (ts, (wcid, w3op) :: opts, WDecl.create_data_decl [ts, [wcls, wproj]])

  in

  genv.te_task <- WTask.add_decl genv.te_task decl;
  Hp.add genv.te_ty p ts;
  List.iter (fun (p, wop) -> Hp.add genv.te_op p wop) opts;
  ts

(* -------------------------------------------------------------------- *)
(* The width observers of an indexed family, one per index position,
   declared on first use. Polymorphic in the family's type parameters,
   like the erased sort itself. *)
let size_syms (genv : tenv) (p : EcPath.path) : WTerm.lsymbol list =
  match Hp.find_opt genv.te_size p with
  | Some ls -> ls
  | None ->
      let tyd  = EcEnv.Ty.by_path p genv.te_env in
      let syms =
        match tyd.tyd_params.idxvars with
        | [] -> []
        | idxvars ->
            let ts   = trans_pty genv p in
            let self = WTy.ty_app ts (List.map WTy.ty_var ts.WTy.ts_args) in
            List.mapi (fun k _ ->
              let name = Format.sprintf "size%d_%s" k (EcPath.basename p) in
              let ls   =
                WTerm.create_lsymbol
                  (WIdent.id_fresh name) [self] (Some WTy.ty_int) in
              genv.te_task <-
                WTask.add_decl genv.te_task (WDecl.create_param_decl ls);
              ls)
              idxvars
      in
      Hp.add genv.te_size p syms; syms

(* -------------------------------------------------------------------- *)
(* Does [ty] mention an indexed constructor anywhere? *)
let rec ty_mentions_indexed (env : EcEnv.env) (ty : ty) : bool =
  let ty = EcEnv.ty_hnorm ty env in
  match ty.ty_node with
  | Tconstr (_, ta) ->
      not (List.is_empty ta.indices)
      || List.exists (ty_mentions_indexed env) ta.types
  | _ -> EcTypes.ty_sub_exists (ty_mentions_indexed env) ty

(* [`Guard (p, ta)]: [ty] is an indexed constructor at its head with
   index-free type arguments -- relativizable through the width
   observers. [`None]: no indexed constructor anywhere. [`Punt]: an
   indexed constructor occurs where the observers cannot see it (under
   another constructor, a tuple, an arrow, or as a type argument of an
   indexed head); the erased translation of a binder at such a type is
   not meaning-preserving and the caller must fall back. *)
let binder_index_status (env : EcEnv.env) (ty : ty) =
  let ty = EcEnv.ty_hnorm ty env in
  match ty.ty_node with
  | Tconstr (p, ta) when not (List.is_empty ta.indices) ->
      if List.exists (ty_mentions_indexed env) ta.types
      then `Punt
      else `Guard (p, ta)
  | _ -> if ty_mentions_indexed env ty then `Punt else `None

let tindex_closed (ti : tindex) : bool =
  let rec go = function
    | TIUnivar _          -> false
    | TIVar _ | TIConst _ -> true
    | TIAdd (a, b) | TIMul (a, b) -> go a && go b
  in go ti

(* -------------------------------------------------------------------- *)
let trans_binding genv lenv (x, xty) =
  let lenv, wty =
    match xty with
    | GTty ty ->
      lenv, trans_ty (genv, lenv) ty
    | GTmem mt ->
      { lenv with le_mt = Mid.add x mt lenv.le_mt }, ty_mem

    | _ -> raise CanNotTranslate
  in
  let wvs = WTerm.create_vsymbol (preid x) wty in
  ({ lenv with le_lv = Mid.add x wvs lenv.le_lv }, wvs)

(* -------------------------------------------------------------------- *)
let trans_bindings genv lenv bds =
  List.map_fold (trans_binding genv) lenv bds

(* -------------------------------------------------------------------- *)
let trans_lvars genv lenv bds =
  trans_bindings genv lenv (List.map (snd_map gtty) bds)

(* -------------------------------------------------------------------- *)
(* build the higher-order symbol and add the corresponding axiom.       *)
let mk_highorder_symb ids dom codom =
  let pid = WIdent.id_fresh (ids ^ "_ho") in
  let ty = List.fold_right WTy.ty_func dom (odfl WTy.ty_bool codom) in
  WTerm.create_fsymbol pid [] ty, ty

let mk_highorder_func ids dom codom mk =
  let ls', ty = mk_highorder_symb ids dom codom in
  let decl' = WDecl.create_param_decl ls' in
  let pid_spec = WIdent.id_fresh (ids ^ "_ho_spec") in
  let pr = WDecl.create_prsymbol pid_spec in
  let preid = WIdent.id_fresh "x" in
  let params = List.map (WTerm.create_vsymbol preid) dom in
  let args = List.map WTerm.t_var params in
  let f_app' =
    List.fold_left WTerm.t_func_app (WTerm.fs_app ls' [] ty) args in
  let f_app = mk args codom in
  let spec =
    match codom with
    | None -> WTerm.t_iff (Cast.force_prop f_app') f_app
    | Some _ -> WTerm.t_equ f_app' f_app in
  let spec = WTerm.t_forall_close params [] spec in
  let decl_s = WDecl.create_prop_decl WDecl.Paxiom pr spec in
  (ls',decl',decl_s)

(* -------------------------------------------------------------------- *)
let w3op_ho_lsymbol genv wop =
  match wop.w3op_ho with
  | `HO_DONE ls -> ls

  | `HO_TODO (id, dom, codom) ->
      let ls, decl, decl_s = mk_highorder_func id dom codom (w3op_fo wop) in
      genv.te_task <- WTask.add_decl genv.te_task decl;
      genv.te_task <- WTask.add_decl genv.te_task decl_s;
      wop.w3op_ho <- `HO_DONE ls; ls

  | `HO_FIX (ls, _, _, r) ->
      r := true; ls

(* -------------------------------------------------------------------- *)
let rec highorder_type targs tres =
  match targs with
  | [] -> odfl WTy.ty_bool tres
  | a::targs -> WTy.ty_func (odfl WTy.ty_bool a) (highorder_type targs tres)

let apply_highorder f args =
  List.fold_left (fun f a -> WTerm.t_func_app f (Cast.force_bool a)) f args

let apply_wop genv ?(idx = []) wop tys args =
  let (textra, targs, tres) = wop.w3op_ta tys in
  (* Index arguments (concrete int terms) are prepended ahead of the
     phantom type-dictionary witnesses and the value arguments, matching
     the [widx @ textra @ wdom] order of the operator's Why3 symbol. *)
  let idx_targs = List.map (fun t -> t.WTerm.t_ty) idx in
  let eargs =
    idx @ List.map w_witness textra in
  let arity = List.length targs in
  let nargs = List.length args in

  let targs = idx_targs @ List.map some textra @ targs in
  if nargs = arity then Cast.app (w3op_fo wop) (eargs @ args) targs tres
  else if nargs < arity then
    let fty = highorder_type targs tres in
    let ls' = w3op_ho_lsymbol genv wop in
    apply_highorder (WTerm.fs_app ls' [] fty) (eargs @ args)
  else (* arity < nargs : too many arguments *)
    let args1,args2 = List.takedrop arity args in
    apply_highorder (Cast.app (w3op_fo wop) (eargs @ args1) targs tres) args2


(* -------------------------------------------------------------------- *)
let trans_lambda genv wvs wbody =
  try Mta.find (wvs,wbody) genv.te_lam
    with Not_found ->
    (* We compute the free variable of the lambda *)
      let fv     =
        List.fold_left (fun s x -> WTerm.Mvs.remove x s)
          (WTerm.t_vars wbody) wvs in
      let fv_ids = WTerm.Mvs.keys fv in
      let tfv = List.map (fun v -> v.WTerm.vs_ty) fv_ids in
      let tvs = List.map (fun v -> v.WTerm.vs_ty) wvs in
      let codom =
        if wbody.WTerm.t_ty = None then WTy.ty_bool
        else oget wbody.WTerm.t_ty in
      (* We create the symbol corresponding to the lambda *)
      let lam_sym = WIdent.id_fresh "unamed_lambda" in
      let flam_sym =
        WTerm.create_fsymbol lam_sym tfv
          (List.fold_right WTy.ty_func tvs codom) in
      let decl_sym = WDecl.create_param_decl flam_sym in
      (* We create the spec *)
      let fvargs   = List.map WTerm.t_var fv_ids in
      let vsargs   = List.map WTerm.t_var wvs in
      let flam_app =
        WTerm.t_app_infer flam_sym fvargs in
      let flam_fullapp =
        List.fold_left WTerm.t_func_app flam_app vsargs in
      let concl =
        if wbody.WTerm.t_ty = None then
          WTerm.t_iff (Cast.force_prop flam_fullapp) wbody
        else WTerm.t_equ flam_fullapp wbody in
      let spec = WTerm.t_forall_close (fv_ids@wvs) [] concl in
      let spec_sym =
        WDecl.create_prsymbol (WIdent.id_fresh "unamed_lambda_spec") in
      let decl_spec = WDecl.create_prop_decl WDecl.Paxiom spec_sym spec in
      genv.te_task <- WTask.add_decl genv.te_task decl_sym;
      genv.te_task <- WTask.add_decl genv.te_task decl_spec;
      genv.te_lam  <- Mta.add (wvs,wbody) flam_app genv.te_lam;
      flam_app

(* -------------------------------------------------------------------- *)
let kmatch =
  let module E = struct exception MFailure end in

  let rec doit (acc : form list) (k : kpattern) (f : form) =
    match k, fst_map f_node (destr_app f) with
    | KHole, _ ->
        f :: acc

    | KProj (sk, i), (Fproj (sf, j), []) when i = j ->
        doit acc sk sf

    | KApp (sp, ks), (Fop (p, _), fs)
        when EcPath.p_equal sp p && List.length ks = List.length fs
      -> List.fold_left2 doit acc ks fs

    | _, _ -> raise E.MFailure
  in

  fun k f -> try Some (List.rev (doit [] k f)) with E.MFailure -> None

(* -------------------------------------------------------------------- *)
let rec trans_kpattern env (k, (ls, wth)) f =
  match kmatch k f with None -> raise CanNotTranslate | Some args ->

  load_wtheory (fst env) wth;

  let dom, codom = List.map f_ty args, f.f_ty in

  let wdom   = trans_tys env dom in
  let wcodom =
    if   ER.EqTest.is_bool (fst env).te_env codom
    then None
    else Some (trans_ty env codom) in

  let w3op =
    let name = ls.WTerm.ls_name.WIdent.id_string in
    { w3op_fo = `LDecl ls;
      w3op_ta = instantiate [] ~textra:[] wdom wcodom;
      w3op_ho = `HO_TODO (name, wdom, wcodom); }
  in

  let wargs = List.map (trans_form env) args in

  apply_wop (fst env) w3op [] wargs

(* -------------------------------------------------------------------- *)
and trans_kpatterns env (ks : (kpattern * w3_known_op) list) (f : form) =
  EcUtils.oget ~exn:CanNotTranslate
    (List.Exceptionless.find_map
       (fun k -> try Some (trans_kpattern env k f) with CanNotTranslate -> None)
       ks)

(* -------------------------------------------------------------------- *)
(* Operators tagged `[smt_inline]` are δ/β-reduced at their use sites instead
   of being emitted as a symbol plus a defining axiom. This keeps lambdas
   occurring in their bodies monomorphic at the call's instantiation, which
   avoids the polymorphic higher-order encoding (uni/t2tb bridges) that
   weaker SMT solvers fail to navigate. *)
and try_inline ((genv, _) : tenv * lenv) (fp : form) =
  let hd, args =
    match fp.f_node with
    | Fapp (hd, args) -> (hd, args)
    | _               -> (fp, []) in
  match hd.f_node with
  | Fop (p, tys) -> begin
      match Op.by_path_opt p genv.te_env with
      | Some op when op.op_opaque.inline -> begin
          match op.op_kind with
          | OB_oper (Some (OP_Plain _)) | OB_pred (Some (PR_Plain _)) ->
              Some (f_app_simpl (Op.reduce ~mode:`Force genv.te_env p tys) args fp.f_ty)
          | _ -> None
        end
      | _ -> None
    end
  | _ -> None

and trans_form ((genv, lenv) as env : tenv * lenv) (fp : form) =
  try trans_kpatterns env genv.tk_known_w3 fp with CanNotTranslate ->

  match try_inline env fp with
  | Some fp -> trans_form env fp
  | None ->

  match fp.f_node with
  | Fquant (qt, bds, body) ->
    begin
      try
        let lenv, wbds = trans_bindings genv lenv bds in
        (* Relativize binders at indexed types: [forall (x : t<:i>), P]
           means "for x of width i", which the erased sort cannot say by
           itself. Guards are exact (an equivalence, not an
           approximation); inexpressible cases raise CanNotTranslate and
           take the [trans_gen] fallback below. Lambdas assert nothing,
           so they need no guard. *)
        let guards =
          match qt with
          | Llambda -> []
          | Lforall | Lexists ->
              List.flatten
                (List.map2 (binder_guards (genv, lenv)) bds wbds)
        in
        let wbody = trans_form (genv,lenv) body in
        let close mk join =
          let wbody = Cast.force_prop wbody in
          let wbody =
            match guards with
            | [] -> wbody
            | g :: gs -> join (List.fold_left WTerm.t_and g gs) wbody
          in
          mk wbds [] wbody
        in
        (match qt with
        | Lforall -> close WTerm.t_forall_close WTerm.t_implies
        | Lexists -> close WTerm.t_exists_close WTerm.t_and
        | Llambda -> trans_lambda genv wbds wbody)
      with CanNotTranslate -> trans_gen env fp
    end
  | Fint n ->
      WTerm.t_int_const (BI.to_why3 n)

  | Fif    _ -> trans_app env fp []
  | Fmatch _ -> trans_app env fp []
  | Flet   _ -> trans_app env fp []
  | Flocal _ -> trans_app env fp []
  | Fop    _ -> trans_app env fp []

    (* Special case for `%r`. An integer literal is never negative
       ([f_int] builds the opposite of a non-negative literal), and
       why3 real constants carry their sign apart from the mantissa. *)
  | Fapp({ f_node = Fop (p, { indices = []; types = [] })},  [{f_node = Fint n}])
      when p_equal p CI_Real.p_real_of_int ->
    assert (0 <= BI.sign n);
    WTerm.t_real_const ~is_neg:false (BI.to_why3 n)

  | Fapp (f,args) -> trans_app env f (List.map (trans_form env) args)

  | Ftuple args   -> wt_tuple genv (List.map (trans_form_b env) args)

  | Fproj (tfp,i) -> wproj_tuple genv (trans_form env tfp) i

  | Fpvar(pv,mem) -> trans_pvar env pv fp.f_ty mem

  | Fglob (m,mem) -> trans_glob env m mem

  | Fpr pr        -> trans_pr env pr

  | FeagerF _
  | FhoareF  _  | FhoareS   _
  | FeHoareF   _ | FeHoareS   _
  | FbdHoareF _ | FbdHoareS _
  | FequivF   _ | FequivS   _
    -> trans_gen env fp

and trans_form_b env f = Cast.force_bool (trans_form env f)

(* The relativization guards of one quantifier binder: for a binder at
   a head-indexed type, the equations [size_k x = i_k]. Raises
   [CanNotTranslate] when an indexed constructor occurs where the width
   observers cannot reach it, or when an index is not closed. *)
and binder_guards ((genv, _) as env : tenv * lenv)
  ((_, xty) : EcIdent.t * gty) (wv : WTerm.vsymbol) : WTerm.term list
=
  match xty with
  | GTty ty -> begin
      match binder_index_status genv.te_env ty with
      | `None -> []
      | `Punt -> raise CanNotTranslate
      | `Guard (p, ta) ->
          if not (List.for_all tindex_closed ta.indices) then
            raise CanNotTranslate;
          List.map2
            (fun ls ti ->
              let widx = trans_form env (EcCoreFol.f_of_tindex ti) in
              WTerm.t_equ
                (WTerm.t_app_infer ls [WTerm.t_var wv])
                widx)
            (size_syms genv p) ta.indices
    end
  | _ -> []

(* -------------------------------------------------------------------- *)
and trans_app  ((genv, lenv) as env : tenv * lenv) (f : form) args =
  match f.f_node with
  | Fquant (Llambda, bds, body) ->
      trans_fun env bds body args

  | Fop (p, ts) ->
      let wop = trans_op genv p in
      (* Each index becomes an explicit leading [int] argument. Reuse the
         form translator on the index-as-int form so that idxvars resolve
         through the same [te_lc]/[le_lv] machinery as any int local. *)
      (* Forms reaching the translation are CLOSED (goal contexts and
         environment axioms are univar-free by construction since the
         closing-API consolidation); a residual index univar here is
         an internal invariant violation and [f_of_tindex] asserts. *)
      let widx =
        List.map (fun ti -> trans_form env (EcCoreFol.f_of_tindex ti)) ts.indices in
      let tys = List.map (trans_ty (genv,lenv)) ts.types in
      apply_wop genv ~idx:widx wop tys args

  | Flocal x when Hid.mem genv.te_lc x ->
      apply_wop genv (Hid.find genv.te_lc x) [] args

  | Flocal x ->
      let t =  WTerm.t_var (oget (Mid.find_opt x lenv.le_lv)) in
      apply_highorder t args

  | Flet (lp, f1, f2) ->
      trans_letbinding env (lp, f1, f2) args

  | Fif (fb, ft, ff) ->
      let wb = trans_form env fb in
      let wt = trans_app env ft args in
      let wf = trans_app env ff args in
      let wt, wf = Cast.merge_if wt wf in
      WTerm.t_if_simp (Cast.force_prop wb) wt wf

  | Fmatch (fb, bs, _ty) ->
      let p, dty, tvs = oget (EcEnv.Ty.get_top_decl fb.f_ty genv.te_env) in
      let dty = oget (EcDecl.tydecl_as_datatype dty) in
      let bs = List.combine bs dty.tydt_ctors in

      let wfb = trans_form env fb in
      let wbs = List.map (trans_branch env (p, dty, tvs)) bs in
      let wbs = Cast.merge_branches wbs in
      WTerm.t_case_close_simp wfb wbs

  | Fapp (f, args') ->
      let args' = List.map (trans_form env) args' in
      trans_app env f (args'@args)

  | _ ->
      apply_highorder (trans_form env f) args

(* -------------------------------------------------------------------- *)
and trans_branch (genv, lenv) (p, _dty, tvs) (f, (cname, argsty)) =
  let nargs = List.length argsty in
  let xs, f =
    let xs, f = decompose_lambda f in
    let xs1, xs2 = List.split_at nargs xs in
    let xs1 = List.map (snd_map gty_as_ty) xs1 in
    (xs1, f_lambda xs2 f) in
  let csymb = EcPath.pqoname (EcPath.prefix p) cname in
  let csymb =
    match (trans_op genv csymb).w3op_fo with
    | `LDecl csymb -> csymb | _ -> assert false
  in

  let lenv, ws = trans_lvars genv lenv xs in
  let wcty = trans_ty (genv, lenv) (tconstr ~tyargs:tvs p) in
  let ws = List.map WTerm.pat_var ws in
  let ws = WTerm.pat_app csymb ws wcty in
  let wf = trans_app (genv, lenv) f [] in

  (ws, wf)

(* -------------------------------------------------------------------- *)
and trans_fun (genv, lenv) bds body args =
  let lbds  = List.length bds in
  let largs = List.length args in

  if lbds <= largs then
    let lenv, wbds = trans_bindings genv lenv bds in
    if lbds = largs then
      w_t_lets wbds args (trans_form (genv, lenv) body)
    else (* lbds < largs *)
      let args1, args2 = List.takedrop lbds args in
      w_t_lets wbds args1 (trans_app (genv,lenv) body args2)
  else (* largs < lbds *)
    let bds1, bds2 = List.takedrop largs bds in
    let lenv, wbds1 = trans_bindings genv lenv bds1 in
    w_t_lets wbds1 args (trans_form (genv,lenv) (f_lambda bds2 body))

(* -------------------------------------------------------------------- *)
and trans_letbinding (genv, lenv) (lp, f1, f2) args =
  let w1 = trans_form_b (genv, lenv) f1 in
  match lp with
  | LSymbol (id, ty) ->
      let lenv, vs = trans_binding genv lenv (id,gtty ty) in
      let w2 = trans_app (genv,lenv) f2 args in
      w_t_let vs w1 w2

  | LTuple ids ->
    let nids = List.length ids in
    let lenv, vs = trans_lvars genv lenv ids in
    let pat =
      WTerm.pat_app (wfs_tuple genv nids)
        (List.map WTerm.pat_var vs) (WTerm.t_type w1) in
    let w2 = trans_app (genv, lenv) f2 args in
    let br = WTerm.t_close_branch pat w2 in
    WTerm.t_case w1 [br]

  | LRecord (p,ids) ->
  (*  ignore (trans_ty (genv,lenv) f1.f_ty); *)
    let p = EI.record_ctor_path p in
    let ids = List.map (fst_map (ofdfl (fun _ -> EcIdent.create "_"))) ids in
    let lenv, vs = trans_lvars genv lenv ids in
    let ls = w3op_as_ldecl (trans_op genv p).w3op_fo in
    let pat = WTerm.pat_app ls (List.map WTerm.pat_var vs) (WTerm.t_type w1) in
    let w2 = trans_app (genv,lenv) f2 args in
    let br = WTerm.t_close_branch pat w2 in
    WTerm.t_case w1 [br]

(* -------------------------------------------------------------------- *)
and trans_op (genv:tenv) p =
  try Hp.find genv.te_op p with Not_found -> create_op ~body:true genv p

(* -------------------------------------------------------------------- *)
and trans_lvar ((genv, _) as env) (x : string) (ty : ty) (m : WTerm.term) =
  let wty = trans_ty env ty in
  let ls =
    match Hlv.find_opt genv.te_lvar (x, wty) with
    | Some ls -> ls
    | None ->
      let ls = WTerm.create_lsymbol (WIdent.id_fresh x) [ty_mem] (Some wty) in
      genv.te_task <- WTask.add_param_decl genv.te_task ls;
      Hlv.add genv.te_lvar (x, wty) ls; ls
  in
  WTerm.t_app_infer ls [m]

and trans_pvar ((genv, lenv) as env) pv ty mem =
  let pv = NormMp.norm_pvar genv.te_env pv in
  let mt = get_memtype lenv mem in
  match pv with
  | PVloc x ->
    let m = trans_mem env mem in
    begin match EcMemory.lookup x mt with
    | Some (v, _, _) when not (EcMemory.is_arg x mt) ->
      trans_lvar env x v.v_type m
    | Some _ ->
      (* the whole argument: the tuple of the declared variables *)
      let tr i (ov : ovariable) =
        let name = odfl (Printf.sprintf "_arg%d" i) ov.ov_name in
        trans_lvar env name ov.ov_type m in
      begin match EcMemory.decls mt with
      | [ov] -> tr 0 ov
      | decls -> wt_tuple genv (List.mapi tr decls)
      end
    | None -> assert false
    end
  | PVglob xp ->
    let m =  trans_mem env mem in
    let ls =
      match Hx.find_opt genv.te_xpath xp with
      | Some ls -> ls
      | None ->
        let ty = Some (trans_ty env ty) in
        let pid = preid_xp xp in
        let ls = WTerm.create_lsymbol pid [ty_mem] ty in
        genv.te_task <- WTask.add_param_decl genv.te_task ls;
        Hx.add genv.te_xpath xp ls; ls
    in
    WTerm.t_app_infer ls [m]

(* -------------------------------------------------------------------- *)
and trans_glob ((genv, _) as env) m mem =
  let wmem = trans_mem env mem in
  let w3op =
    match Hid.find_opt genv.te_lc m with
    | Some w3op -> w3op
    | None ->
       let ty  = Some (mk_tglob genv m) in
       let pid = preid m in
       let ls  = WTerm.create_lsymbol pid [ty_mem] ty in
       let w3op =
         { w3op_fo = `LDecl ls;
           w3op_ta = (fun _tys -> [], [Some ty_mem], ty);
           w3op_ho = `HO_TODO (EcIdent.name m, [ty_mem], ty); } in
       genv.te_task <- WTask.add_param_decl genv.te_task ls;
       Hid.add genv.te_lc m w3op;
       w3op
  in apply_wop genv w3op [] [wmem]

(* -------------------------------------------------------------------- *)
and trans_mem (genv,lenv) mem =
  match Hid.find_opt genv.te_lc mem with
  | Some w3op -> apply_wop genv w3op [] []
  | None -> WTerm.t_var (oget (Mid.find_opt mem lenv.le_lv))

(* -------------------------------------------------------------------- *)
and trans_pr ((genv,lenv) as env) {pr_mem; pr_fun; pr_args; pr_event} =
  let wmem = trans_mem env pr_mem in
  let warg = trans_form_b env pr_args in

  (* Translate the procedure.  Its symbol is keyed by its name: the
     indices it is instantiated at are leading integer arguments, so
     that two instances stay distinct. *)
  let xp = NormMp.norm_xfun genv.te_env pr_fun.xf_path in
  let widx =
    List.map
      (fun ti -> trans_form_b env (EcCoreFol.f_of_tindex ti))
      pr_fun.xf_idx in
  let tyidx = List.map (fun _ -> WTy.ty_int) widx in
  let _, mt = EcEnv.Fun.prF_memenv (EcIdent.create "&dummy") pr_fun genv.te_env in
  let tyr = ty_distr ty_mem in
  let ls =
    let trans () =
      let tya = oget warg.WTerm.t_ty in
      let tyr = Some tyr in
      let pid = preid_xp xp in
      let ls  = WTerm.create_lsymbol pid (tyidx @ [tya; ty_mem]) tyr in
      genv.te_task <- WTask.add_param_decl genv.te_task ls;
      Hx.add genv.te_xpath xp ls;
      ls
    in Hx.find_opt genv.te_xpath xp |> ofdfl trans
  in

  let d = WTerm.t_app ls (widx @ [warg; wmem]) (Some tyr) in

  let wev =
    let lenv, wbd = trans_binding genv lenv (pr_event.m, GTmem mt) in
    let wbody = trans_form_b (genv,lenv) pr_event.inv in
    trans_lambda genv [wbd] wbody

  in WTerm.t_app_infer fs_mu [d; wev]

(* -------------------------------------------------------------------- *)
and trans_gen ((genv, lenv) as env :  tenv * lenv) (fp : form) =
  match Hf.find_opt genv.te_gen fp with
  | None ->
    let name = WIdent.id_fresh "x" in
    let argsty, args =
      let fv = Mid.keys fp.f_fv in
      let fv = List.pmap (fun x -> Mid.find_opt x lenv.le_lv) fv in
      (
        List.map (fun v -> v.WTerm.vs_ty) fv,
        List.map WTerm.t_var fv
      ) in

    let wty  =
      if   EcReduction.EqTest.is_bool genv.te_env fp.f_ty
      then None
      else Some (trans_ty env fp.f_ty) in

    let lsym = WTerm.create_lsymbol name argsty wty in
    let term = WTerm.t_app_infer lsym args in

    genv.te_task <- WTask.add_param_decl genv.te_task lsym;
    Hf.add genv.te_gen fp term;
    term

  | Some term -> term

(* -------------------------------------------------------------------- *)
and trans_body (genv, lenv) wdom wcodom topbody =
  let bds, body = decompose_lambda topbody in
  let lbds  = List.length bds  in
  let lwdom = List.length wdom in

  let params, body =
    if lbds = lwdom then
      let lenv, params = trans_bindings genv lenv bds in
      params, trans_form (genv, lenv) body
    else
      let preid  = WIdent.id_fresh "x" in
      let params = List.map (WTerm.create_vsymbol preid) wdom in
      let args   = List.map WTerm.t_var params in
      params, trans_app (genv, lenv) topbody args in
  let body = Cast.arg body wcodom in
  let body =
    match wcodom, body.WTerm.t_ty with
    | None  , Some _ -> Cast.force_prop body
    | Some _, None   -> Cast.force_bool body
    | _, _ -> body

  in (params, body)

(* -------------------------------------------------------------------- *)
and trans_fix (genv, lenv) (wdom, o) =
  let (lenv, vs) = trans_lvars genv lenv o.opf_args in
  let pterm   = List.map (List.nth vs) (fst o.opf_struct) in
  let ptermty = List.map (fun x -> x.WTerm.vs_ty) pterm in
  let ptermc  = List.length ptermty in

  let eparams =
    let preid = WIdent.id_fresh "x" in
    List.map (WTerm.create_vsymbol preid) (List.drop (List.length vs) wdom) in

  let eargs = List.map WTerm.t_var eparams in

  let ptns =
    let rec compile ptns (ctors, m) =
      match m with
      | OPB_Branch bs ->
          Parray.fold_left
            (fun ptns b ->
              let cl = oget (Hp.find_opt genv.te_op (fst b.opb_ctor)) in
              let cl = w3op_as_ldecl cl.w3op_fo in
              compile ptns (cl :: ctors, b.opb_sub))
            ptns bs

      | OPB_Leaf (locals, e) ->
          let ctors = List.rev ctors in
          let lenv, cvs = List.map_fold (trans_lvars genv) lenv locals in
          let fe = EcCoreFol.form_of_expr e in

          let we = trans_app (genv, lenv) fe eargs in

          let ptn =
            let for1 (cl, cvs) pty =
              let ptn = List.map WTerm.pat_var cvs in
              let ptn = WTerm.pat_app cl ptn pty in
                ptn
            in
              try  List.map2 for1 (List.combine ctors cvs) ptermty
              with Failure _ -> assert false
          in

          let ptn =
            if   ptermc > 1
            then WTerm.pat_app (wfs_tuple genv ptermc) ptn (wty_tuple genv ptermty)
            else oget (List.ohead ptn)
          in (ptn, we) :: ptns

    in compile [] ([], o.opf_branches)
  in

  let ptns = Cast.merge_branches ptns in
  let ptns =
    List.rev_map
      (fun (p, e) -> WTerm.t_close_branch p e)
      ptns in

  let mtch =
    if   ptermc > 1
    then wt_tuple genv (List.map WTerm.t_var pterm)
    else WTerm.t_var (oget (List.ohead pterm)) in

  let body = WTerm.t_case mtch ptns in

  (vs @ eparams, body)

(* -------------------------------------------------------------------- *)
and create_op ?(body = false) (genv : tenv) p =
  let op = EcEnv.Op.by_path p genv.te_env in
  (* Indexed operators take their indices as explicit leading [int]
     arguments (one per idxvar). Applications supply the concrete index
     terms; the symbol itself is index-agnostic, so [zerow<:5>] and
     [zerow<:n>] share the symbol [zerow : int -> word] applied at [5]
     resp. [n]. Plain bodies are exported as standard definitions over
     those index parameters (see below); matchfix bodies stay opaque. *)
  let widx = List.map (fun _ -> WTy.ty_int) op.op_tparams.idxvars in
  let lenv, wparams = lenv_of_tparams op.op_tparams in
  let dom, codom = EcEnv.Ty.signature genv.te_env op.op_ty in
  let textra =
    List.filter (fun tv -> not (Mid.mem tv (EcTypes.Tvar.fv op.op_ty))) op.op_tparams.tyvars in
  let textra =
    List.map (fun tv -> trans_ty (genv,lenv) (tvar tv)) textra in
  let wdom   = trans_tys (genv, lenv) dom in
  let wcodom =
    if   ER.EqTest.is_bool genv.te_env codom
    then None
    else Some (trans_ty (genv, lenv) codom) in

  (* FIXME: this is a ack for constructor, when the constructor is
   * translated before its type. Should the same be done for some
   * other kinds of operators, like projections? *)
  try Hp.find genv.te_op p with Not_found ->

  let known, ls =
    match Hp.find_opt genv.te_known_w3 p with
    | Some (ls, th) ->
      load_wtheory genv th; (true, ls)

    | None ->
        let ls = WTerm.create_lsymbol (preid_p p) (widx@textra@wdom) wcodom in
        (false, ls)
  in

  let w3op =
    let name = ls.WTerm.ls_name.WIdent.id_string in
    let w3op_ho =
      if EcDecl.is_fix op then
        let ls, decl, decl_s =
          mk_highorder_func name (widx@textra@wdom) wcodom (WTerm.t_app ls)
        in
          `HO_FIX (ls, decl, decl_s, ref false)
      else
        `HO_TODO (name, widx@textra@wdom, wcodom) in

    { w3op_fo = `LDecl ls;
      w3op_ta = instantiate wparams ~textra wdom wcodom;
      w3op_ho = w3op_ho; }
  in

  let register = OneShot.mk (fun () -> Hp.add genv.te_op p w3op) in

  if not known then begin
    let wextra = List.map (fun ty ->
                     WTerm.create_vsymbol (WIdent.id_fresh "_") ty) textra in

    (* Definitions of indexed operators are STANDARD Why3 definitions:
       one bound [int] variable per idxvar, prepended to the parameter
       list (matching [ls]'s domain), and registered in [le_lv] so that
       both the body's [Flocal n] occurrences and its index positions
       (which translate through [f_of_tindex]) resolve to it.  A
       definition is a conservative extension, so no [0 <= i] guard is
       needed (unlike the axioms about opaque symbols below): the
       intended model interprets the op at out-of-range indices by its
       body.  Matchfix bodies stay opaque at indexed ops (indexed
       datatypes are not exported); untranslatable bodies fall back to
       an opaque declaration instead of punting the goal. *)
    let widx_params, body_lenv =
      let mk lenv (id : EcIdent.t) =
        let vs = WTerm.create_vsymbol (preid id) WTy.ty_int in
        ({ lenv with le_lv = Mid.add id vs lenv.le_lv }, vs)
      in
      let body_lenv, vs = List.map_fold mk lenv op.op_tparams.idxvars in
      vs, body_lenv in

    let decl =
      let default () = WDecl.create_param_decl ls in

      if op.op_opaque.smt then
        default ()
      else
        match body, op.op_kind with
        | true, OB_oper (Some (OP_Plain body)) -> begin
            try
              let wparams, wbody =
                trans_body (genv, body_lenv) wdom wcodom body in
              WDecl.create_logic_decl
                [WDecl.make_ls_defn ls (widx_params@wextra@wparams) wbody]
            with CanNotTranslate when not (List.is_empty widx) ->
              default ()
          end

        | true, OB_oper (Some (OP_Fix body)) when List.is_empty widx ->
          OneShot.now register;
          let wparams, wbody = trans_fix (genv, lenv) (wdom, body) in
          let wbody = Cast.arg wbody ls.WTerm.ls_value in
          WDecl.create_logic_decl [WDecl.make_ls_defn ls (wextra@wparams) wbody]

        | true, OB_pred (Some (PR_Plain body)) -> begin
            try
              let wparams, wbody =
                trans_body (genv, body_lenv) wdom None body in
              WDecl.create_logic_decl
                [WDecl.make_ls_defn ls (widx_params@wextra@wparams) wbody]
            with CanNotTranslate when not (List.is_empty widx) ->
              default ()
          end

        | _, _ ->
            default ()

    in
      OneShot.now register;

      match w3op.w3op_ho with
      | `HO_FIX (ls, ho_decl, ho_decl_s, r) -> begin
          if !r then begin
            List.iter
              (fun d -> genv.te_task <- WTask.add_decl genv.te_task d)
              [ho_decl; decl; ho_decl_s];
            w3op.w3op_ho <- `HO_DONE ls
          end else begin
            genv.te_task <- WTask.add_decl genv.te_task decl;
            w3op.w3op_ho <-
              let name = ls.WTerm.ls_name.WIdent.id_string in
              `HO_TODO (name, textra@wdom, wcodom)
          end
        end
      | _ ->
          genv.te_task <- WTask.add_decl genv.te_task decl
  end;

  (* [f i>> x>> : t<:e(i)>]: record the result width,
     [forall i>> x>>, 0 <= i => size_k (f i>> x>>) = e_k(i>>)]. Justified by
     typing alone, so it holds for opaque operators too; the [0 <= i]
     premises keep the union-of-widths model satisfiable at
     out-of-range index arguments (EC types are inhabited, so every
     carrier at a natural width is non-empty). *)
  if not known then begin
    match binder_index_status genv.te_env codom with
    | `Guard (rp, rta) when List.for_all tindex_closed rta.indices -> begin
        try
          let idxvs =
            List.map
              (fun id -> WTerm.create_vsymbol (preid id) WTy.ty_int)
              op.op_tparams.idxvars in
          let lenv =
            { lenv with le_lv =
                List.fold_left2 (fun m id vs -> Mid.add id vs m)
                  lenv.le_lv op.op_tparams.idxvars idxvs } in
          let phvs =
            List.map
              (fun ty -> WTerm.create_vsymbol (WIdent.id_fresh "_") ty)
              textra in
          let argvs =
            List.map
              (fun ty -> WTerm.create_vsymbol (WIdent.id_fresh "x") ty)
              wdom in
          let allvs = idxvs @ phvs @ argvs in
          let wapp  = WTerm.t_app_infer ls (List.map WTerm.t_var allvs) in
          let weqs  =
            List.map2
              (fun szls ti ->
                WTerm.t_equ
                  (WTerm.t_app_infer szls [wapp])
                  (trans_form (genv, lenv) (EcCoreFol.f_of_tindex ti)))
              (size_syms genv rp) rta.indices in
          let wpre  =
            List.map (fun v -> w3_ge0 genv (WTerm.t_var v)) idxvs in
          let wconc =
            match weqs with
            | w :: ws -> List.fold_left WTerm.t_and w ws
            | []      -> assert false in
          let wbody =
            match wpre with
            | []      -> wconc
            | w :: ws ->
                WTerm.t_implies (List.fold_left WTerm.t_and w ws) wconc in
          let wax = WTerm.t_forall_close allvs [] wbody in
          let pr  =
            WDecl.create_prsymbol
              (WIdent.id_fresh (ls.WTerm.ls_name.WIdent.id_string ^ "_size")) in
          genv.te_task <-
            WTask.add_decl genv.te_task
              (WDecl.create_prop_decl WDecl.Paxiom pr wax)
        with CanNotTranslate -> ()
      end
    | _ -> ()
  end;

  w3op

(* -------------------------------------------------------------------- *)
let add_axiom ?(qvars = []) ((genv, _) as env) preid form =
  let w    = trans_form env form in
  let w    = Cast.force_prop w in
  (* [qvars] are idxvar quantifications: they range over the NATURALS
     (EC never proved anything at a negative index). *)
  let w    =
    match List.map (fun v -> w3_ge0 genv (WTerm.t_var v)) qvars with
    | []      -> w
    | g :: gs -> WTerm.t_implies (List.fold_left WTerm.t_and g gs) w in
  let w    = WTerm.t_forall_close qvars [] w in
  let pr   = WDecl.create_prsymbol preid in
  let decl = WDecl.create_prop_decl WDecl.Paxiom pr w in
  genv.te_task <- WTask.add_decl genv.te_task decl

(* -------------------------------------------------------------------- *)
let trans_hyp ((genv, lenv) as env) (x, ty) =
  match ty with
  | LD_var (ty, body) ->
    let dom, codom = EcEnv.Ty.signature genv.te_env ty in
    let wdom   = trans_tys env dom in
    let wcodom =
      if   ER.EqTest.is_bool genv.te_env codom
      then None
      else Some (trans_ty env codom) in

    let ls = WTerm.create_lsymbol (preid x) wdom wcodom in
    let w3op = {
      w3op_fo = `LDecl ls;
      w3op_ta = (fun _ -> ([], List.map some wdom, wcodom));
      w3op_ho = `HO_TODO (EcIdent.name x, wdom, wcodom);
    } in

    let decl =
      match body with
      | None -> WDecl.create_param_decl ls
      | Some body ->
        let wparams, wbody = trans_body env wdom wcodom body in
        let ld = WDecl.make_ls_defn ls wparams wbody in
        WDecl.create_logic_decl [ld]

    in
    genv.te_task <- WTask.add_decl genv.te_task decl;
    Hid.add genv.te_lc x w3op;
    (* A constant local at a head-indexed type carries its width as a
       fact: [size_k x = i_k]. (Function-typed locals into indexed
       types get no fact -- a completeness gap, not a soundness one.) *)
    (match dom with
     | [] -> begin
         match binder_index_status genv.te_env codom with
         | `Guard (p, ta) when List.for_all tindex_closed ta.indices ->
             List.iter2
               (fun szls ti ->
                 try
                   let widx =
                     trans_form env (EcCoreFol.f_of_tindex ti) in
                   let wfact =
                     WTerm.t_equ
                       (WTerm.t_app_infer szls
                          [WTerm.t_app_infer ls []])
                       widx in
                   let pr =
                     WDecl.create_prsymbol
                       (WIdent.id_fresh (EcIdent.name x ^ "_size")) in
                   genv.te_task <-
                     WTask.add_decl genv.te_task
                       (WDecl.create_prop_decl WDecl.Paxiom pr wfact)
                 with CanNotTranslate -> ())
               (size_syms genv p) ta.indices
         | _ -> ()
       end
     | _ -> ());
    env

  | LD_hyp f ->
      (* FIXME: Selection of hypothesis *)
    add_axiom env (preid x) f;
    env

  | LD_mem    mt ->
    let lenv = { lenv with le_mt = Mid.add x mt lenv.le_mt } in
    let wcodom = Some ty_mem in
      let ls =  WTerm.create_lsymbol (preid x) [] wcodom in
      let w3op = {
        w3op_fo = `LDecl ls;
        w3op_ta = (fun _ -> ([], [], wcodom));
        w3op_ho = `HO_TODO (EcIdent.name x, [], wcodom);
      } in

      genv.te_task <- WTask.add_param_decl genv.te_task ls;
      Hid.add genv.te_lc x w3op;
      (genv, lenv)

  | LD_modty  _ -> env

  | LD_abs_st _ -> env

(* -------------------------------------------------------------------- *)
let lenv_of_hyps genv (hyps : hyps) : lenv =
  let lenv = fst (lenv_of_tparams_for_hyp genv hyps.h_tvar) in
  snd (List.fold_left trans_hyp (genv, lenv) (List.rev hyps.h_local))

(* -------------------------------------------------------------------- *)
let trans_axiom genv (p, ax) =
(*  if not ax.ax_nosmt then *)
    let lenv = fst (lenv_of_tparams ax.ax_tparams) in
    (* A polymorphic lemma's idxvars are int-valued: bind each to a fresh
       Why3 int variable and universally quantify the emitted axiom over
       them (type variables are handled by Why3's own type polymorphism;
       int indices need explicit quantification). *)
    let idx_vs =
      List.map (fun id -> WTerm.create_vsymbol (preid id) WTy.ty_int)
        ax.ax_tparams.idxvars in
    let lenv =
      { lenv with le_lv =
          List.fold_left2 (fun m id vs -> Mid.add id vs m)
            lenv.le_lv ax.ax_tparams.idxvars idx_vs } in
    add_axiom ~qvars:idx_vs (genv, lenv) (preid_p p) ax.ax_spec

(* -------------------------------------------------------------------- *)
let mk_predb1 f l _ = f (Cast.force_prop (as_seq1 l))
let mk_predb2 f l _ = curry f (t2_map Cast.force_prop (as_seq2 l))

let mk_true  = fun _ _ -> WTerm.t_true
let mk_false = fun _ _ -> WTerm.t_false
let mk_not   = mk_predb1 WTerm.t_not
let mk_anda  = mk_predb2 WTerm.t_and_asym
let mk_and   = mk_predb2 WTerm.t_and
let mk_ora   = mk_predb2 WTerm.t_or_asym
let mk_or    = mk_predb2 WTerm.t_or
let mk_imp   = mk_predb2 WTerm.t_implies
let mk_iff   = mk_predb2 WTerm.t_iff

let core_types = [
  (CI_Unit.p_unit, WTy.ts_tuple 0);
  (CI_Bool.p_bool, WTy.ts_bool);
  (CI_Int .p_int , WTy.ts_int);
  (CI_Real.p_real, WTy.ts_real);
  (CI_Distr.p_distr, ts_distr);
]

let core_ops = [
  (CI_Bool.p_true , "TRUE" , 0, mk_true );
  (CI_Bool.p_false, "FALSE", 0, mk_false);
  (CI_Bool.p_not  , "NOT"  , 1, mk_not  );
  (CI_Bool.p_and  , "AND"  , 2, mk_and  );
  (CI_Bool.p_anda , "ANDA" , 2, mk_anda );
  (CI_Bool.p_or   , "OR"   , 2, mk_or   );
  (CI_Bool.p_ora  , "ORA"  , 2, mk_ora  );
  (CI_Bool.p_imp  , "IMP"  , 2, mk_imp  );
  (CI_Bool.p_iff  , "IFF"  , 2, mk_iff  );
]

let core_theories = [
  ((["int"], "Int"),
     [(CI_Int.p_int_opp, "prefix -");
      (CI_Int.p_int_add, "infix +" );
      (CI_Int.p_int_mul, "infix *" );
      (CI_Int.p_int_lt , "infix <" );
      (CI_Int.p_int_le , "infix <=")]);

  ((["real"], "Real"),
     [(CI_Real.p_real0,    "zero");
      (CI_Real.p_real1,    "one");
      (CI_Real.p_real_opp, "prefix -");
      (CI_Real.p_real_add, "infix +" );
      (CI_Real.p_real_inv, "inv"     );
      (CI_Real.p_real_mul, "infix *" );
      (CI_Real.p_real_lt , "infix <" );
      (CI_Real.p_real_le , "infix <=")]);

  ((["real"], "FromInt"),
     [(CI_Real.p_real_of_int, "from_int")]);

  ((["map"], "Map"),
     [(CI_Map.p_get, "get");
      (CI_Map.p_set, "set");
     ]);

  ((["map"], "Const"),
     [(CI_Map.p_cst, "const")]);
]

let core_ty_theories = [
  ((["map"], "Map"),
     [(CI_Map.p_map, "map")]);
]

let core_match_theories = [
    ((["int"], "EuclideanDivision"),
     [(KProj (KApp (CI_Int.p_int_edivz, [KHole; KHole]), 0), "div");
      (KProj (KApp (CI_Int.p_int_edivz, [KHole; KHole]), 1), "mod")])
]

let core_theories = Lazy.from_fun (fun () ->
  let add_core_theory tbl (thname, operators) =
    let theory = curry P.get_w3_th thname in
    let namesp = theory.WTheory.th_export in
    List.iter (fun (p, name) ->
      Hp.add tbl p (WTheory.ns_find_ls namesp [name], theory))
      operators
  in
  let known = Hp.create 27 in
  Hp.add known CI_Unit.p_tt (WTerm.fs_tuple 0, WTheory.tuple_theory 0);
  List.iter (add_core_theory known) core_theories;
  Hp.add known CI_Distr.p_mu (fs_mu, distr_theory);
  Hp.add known CI_Witness.p_witness (fs_witness, witness_theory);

  let add_core_ty tbl (thname, tys) =
    let theory = curry P.get_w3_th thname in
    let namesp = theory.WTheory.th_export in
    List.iter (fun (p, name) ->
      Hp.add tbl p (WTheory.ns_find_ts namesp [name], theory))
      tys in
  let ty_known = Hp.create 7 in
  List.iter (add_core_ty ty_known) core_ty_theories;

  let add_kwk thname (k, name) =
    let theory = curry P.get_w3_th thname in
    let namesp = theory.WTheory.th_export in
    (k, (WTheory.ns_find_ls namesp [name], theory))
  in

  let kwk =
    List.rev (List.flatten
      (List.map
         (fun (wth, syms) -> List.map (add_kwk wth) syms)
         core_match_theories)) in

  ty_known, known, kwk
)

(* -------------------------------------------------------------------- *)
let add_core_bindings (env : tenv) =
  (* Core types *)
  List.iter (curry (Hp.add env.te_ty)) core_types;

  (* Core operators *)
  List.iter (fun (p, id, arity, fo) ->
    Hp.add env.te_op p (prop_w3op ~name:id arity fo))
    core_ops;

  (* Add symbol for equality *)
  begin
    let mk_eq (t1, t2) =
      match t1.WTerm.t_ty with
      | None -> WTerm.t_iff (Cast.force_prop t1) (Cast.force_prop t2)
      | Some ty ->
        if   WTy.ty_equal ty WTy.ty_bool
        then WTerm.t_iff (Cast.force_prop t1) (Cast.force_prop t2)
        else WTerm.t_equ t1 t2 in

    let w3o_eq = {
      w3op_fo = `Internal (fun args _ -> mk_eq (as_seq2 args));
      w3op_ta = (fun tys -> let ty = Some (as_seq1 tys) in [], [ty;ty], None);
      w3op_ho = `HO_TODO ("eq", WTerm.ps_equ.WTerm.ls_args, None);
    }

    in Hp.add env.te_op CI_Bool.p_eq w3o_eq
  end;

  (* Add symbol for map *)
  begin
    (* Add Map theory *)
    let th_map = P.get_w3_th ["map"] "Map" in
    let namesp = th_map.WTheory.th_export in
    Hp.add env.te_ty CI_Map.p_map (WTheory.ns_find_ts namesp ["map"]);
  end;

  (* Add modules stuff *)
  env.te_task <- WTask.add_ty_decl env.te_task ts_mem

(* -------------------------------------------------------------------- *)
let unwanted_ops =
  Sp.of_list [
    CI_Unit.p_tt;

    CI_Bool.p_true;
    CI_Bool.p_false;

    CI_Bool.p_not;
    CI_Bool.p_anda;
    CI_Bool.p_and;
    CI_Bool.p_ora;
    CI_Bool.p_or;
    CI_Bool.p_imp;
    CI_Bool.p_iff;
    CI_Bool.p_eq;
  ]

(* -------------------------------------------------------------------- *)
(* See "Lightweight Relevance Filtering for Machine-Generated           *)
(* Resolution Problems" for a description of axioms selection.          *)

module Frequency = struct

  (* -------------------------------------------------------------------- *)
  type relevant = Sp.t * Sx.t

  let r_empty = Sp.empty, Sx.empty
  let r_union (sp1,sf1) (sp2,sf2) = Sp.union sp1 sp2, Sx.union sf1 sf2
  let r_inter (sp1,sf1) (sp2,sf2) = Sp.inter sp1 sp2, Sx.inter sf1 sf2
  let r_diff  (sp1,sf1) (sp2,sf2) = Sp.diff  sp1 sp2, Sx.diff sf1 sf2
  let r_card  (sp ,sf )           = Sp.cardinal sp + Sx.cardinal sf

  type all_rel = [ `OP of path | `PROC of xpath]

  let r_fold g (sp,sf) a =
    Sp.fold (fun p a -> g (`OP p) a) sp
      (Sx.fold (fun f a -> g (`PROC f) a) sf a)

  (* -------------------------------------------------------------------- *)
  let f_ops unwanted_op f : relevant =
    let sp = ref Sp.empty in
    let sf = ref Sx.empty in
    let rec doit f =
      match f.f_node with
      | Fint _ | Flocal _ | Fpvar _ | Fglob _ -> ()
      | Fop (p,_) ->
        if not (Sp.mem p unwanted_op) then sp := Sp.add p !sp
      | Fquant (_ , _ , f1) -> doit f1
      | Fif      (f1, f2, f3) -> List.iter doit [f1; f2; f3]
      | Fmatch   (b, fs, _)   -> List.iter doit (b :: fs)
      | Flet     (_, f1, f2)  -> List.iter doit [f1; f2]
      | Fapp     (e, es)      -> List.iter doit (e :: es)
      | Ftuple   es           -> List.iter doit es
      | Fproj    (e, _)       -> doit e

      | FhoareF _   | FhoareS _
      | FeHoareF _ | FeHoareS _
      | FbdHoareF _ | FbdHoareS _
      | FequivF _   | FequivS _
      | FeagerF _ -> ()

      | Fpr pr ->
        sf := Sx.add pr.pr_fun.xf_path !sf;
        doit pr.pr_event.inv; doit pr.pr_args in
    doit f;
    if not (Sx.is_empty !sf) then sp := Sp.add CI_Distr.p_mu !sp;
    !sp, !sf


  let f_ops_hyp unwanted_op rs (_,ld) =
    match ld with
    | LD_var(_ty, b) ->
      begin match b with
      | None -> rs
      | Some b ->  r_union rs (f_ops unwanted_op b)
      end
    | LD_hyp f       ->
      r_union rs (f_ops unwanted_op f)
    | LD_mem _ | LD_modty _ | LD_abs_st _ ->
      rs

  let f_ops_hyps unwanted_op = List.fold_left (f_ops_hyp unwanted_op)

  let f_ops_goal unwanted_op hyps concl =
    f_ops_hyps unwanted_op (f_ops unwanted_op concl) hyps

  let f_ops_oper unwanted_op env p rs =
    match EcEnv.Op.by_path_opt p env with
    | Some op -> begin
      if op.op_opaque.smt then
        rs
      else
        match op with
        | {op_kind = OB_pred (Some (PR_Plain f)) } ->
          r_union rs (f_ops unwanted_op f)
        | {op_kind = OB_oper (Some (OP_Plain f)) } ->
          r_union rs (f_ops unwanted_op f)
        | {op_kind = OB_oper (Some (OP_Fix e)) } ->
          let rec aux rs = function
            | OPB_Leaf (_, e) -> r_union rs (f_ops unwanted_op (form_of_expr e))
            | OPB_Branch bs -> Parray.fold_left (fun rs b -> aux rs b.opb_sub) rs bs
          in
          aux rs e.opf_branches
        | {op_kind = OB_pred (Some (PR_Ind pri)) } ->
          let for1 rs ctor =
            List.fold_left
              (fun rs f -> r_union rs (f_ops unwanted_op f))
              rs ctor.prc_spec
          in List.fold_left for1 rs pri.pri_ctors
        | _ -> rs
        end

      | None ->
        rs

  (* -------------------------------------------------------------------- *)
  type frequency = {
    f_unwanted_op : Sp.t;
    f_tabp : int Hp.t;
    f_tabf : int Hx.t;
  }

  let add fr form =
    let addp p =
      if not (Sp.mem p fr.f_unwanted_op) then
        let n = Hp.find_def fr.f_tabp 0 p in
        Hp.replace fr.f_tabp p (n+1) in
    let addx f =
      let n = Hx.find_def fr.f_tabf 0 f in
      Hx.replace fr.f_tabf f (n+1);
      addp CI_Distr.p_mu in

    let rec add f =
      match f.f_node with
      | Fop      (p,_)        -> addp p
      | Fquant   (_ , _ , f1) -> add f1
      | Fif      (f1, f2, f3) -> List.iter add [f1; f2; f3]
      | Fmatch   (b, fs, _)   -> List.iter add (b :: fs)
      | Flet     (_, f1, f2)  -> List.iter add [f1; f2]
      | Fapp     (e, es)      -> List.iter add (e :: es)
      | Ftuple   es           -> List.iter add es
      | Fproj    (e, _)       -> add e
      | Fpr      pr           -> addx pr.pr_fun.xf_path;add pr.pr_event.inv;add pr.pr_args
      | _ -> () in
    add form

  let create unwanted_op : frequency =
    { f_unwanted_op = unwanted_op;
      f_tabp        = Hp.create 0;
      f_tabf        = Hx.create 0 }

  let init unwanted_op all : frequency =
    let fr = create unwanted_op in
    List.iter (fun (_,ax) -> add fr ax) all;
    fr

  let frequency fr = function
    | `OP p   -> Hp.find_def fr.f_tabp 0 p
    | `PROC f -> Hx.find_def fr.f_tabf 0 f

end

type relevant_info = {
  (*---*) ri_env : EcEnv.env;
  mutable ri_p   : float;
  (*---*) ri_c   : float;
  (*---*) ri_fr  : Frequency.frequency;
  mutable ri_max : int;                   (* maximun number of axioms  *)
  mutable toadd  : (path * axiom) list;
  mutable rs0    : Frequency.relevant;
  mutable rs1    : Frequency.relevant;
}

let push_ax ri ax =
  ri.ri_max <- ri.ri_max - 1;
  ri.toadd  <- ax::ri.toadd

let update_rs ri rel =
  let doax rs (ax, ars) = push_ax ri ax;  Frequency.r_union rs ars in
  let rs = List.fold_left doax ri.rs1 rel in
  let new_s = fst (Frequency.r_diff ri.rs1 ri.rs0) in
  let rs = Sp.fold (Frequency.f_ops_oper unwanted_ops ri.ri_env) new_s rs in
  ri.rs0 <- ri.rs1;
  ri.rs1 <- rs

let init_relevant env pi rs =
  let unwanted_ax p  = P.Hints.mem p pi.P.pr_unwanted in
  let wanted_ax   p  = P.Hints.mem p pi.P.pr_wanted in
  (* [ftab] frequency table number of occurency of operators *)
  let fr = Frequency.create unwanted_ops in
  let rel = ref [] in
  let other = ref [] in
  let push e r = r := e :: !r in
  let do1 p ax =
    let wanted = wanted_ax p in
    if wanted || (ax.ax_smt && not (unwanted_ax p)) then begin
      Frequency.add fr ax.ax_spec;
      let used = Frequency.f_ops unwanted_ops ax.ax_spec in
      let paxu = (p,ax), used in
      if wanted then push paxu rel else push paxu other
    end in
  EcEnv.Ax.iter do1 env;
  let ri = {
    ri_env = env;
    ri_p   = 0.6;
    ri_c   = 2.4;
    ri_fr  = fr;
    ri_max = pi.P.pr_max;
    toadd  = [];
    rs0    = Frequency.r_empty;
    rs1    = rs; } in
  update_rs ri !rel;
  ri, !other

let relevant_clause ri other =
  let symbols_of (_,s) = s in
  let frequency_function freq = 1. +. log1p (float_of_int freq) in

  let clause_mark p other =
    let rel = ref [] in
    let newo = ref [] in
    let do1 ax =
      let cs = symbols_of ax in
      let r  = Frequency.r_inter cs ri.rs1 in
      let ir = Frequency.r_diff cs r in
      let weight path m =
        let freq = Frequency.frequency ri.ri_fr path in
        let w = frequency_function freq in
        m +. w in
      let m = Frequency.r_fold weight r 0. in
      let m = m /. (m +. float_of_int (Frequency.r_card ir)) in
      if p <= m then rel := ax :: !rel else newo := ax :: !newo in
    List.iter do1 other;
    !rel, !newo in

  let rec aux p other =
    if ri.ri_max <= 0 then other
    else
      let rel, other = clause_mark p other in
      if rel = [] then other
      else
        let p = p +. (1. -. p) /. ri.ri_c in
        update_rs ri rel;
        aux p other

  in aux ri.ri_p other

(* -------------------------------------------------------------------- *)
let create_global_task () =
  let task  = (None : WTask.task) in
  let task  = WTask.use_export task WTheory.builtin_theory in
  let task  = WTask.use_export task (WTheory.tuple_theory 0) in
  let task  = WTask.use_export task WTheory.bool_theory in
  let task  = WTask.use_export task WTheory.highord_theory in
  let task  = WTask.use_export task distr_theory in
  let task  = WTask.use_export task witness_theory in
  let thmap = P.get_w3_th ["map"] "Map" in
  let task  = WTask.use_export task thmap in
  task

let dump_why3 (env : EcEnv.env) (filename : string) =
  let known = Lazy.force core_theories in
  let tenv  = empty_tenv env (create_global_task ()) known in
  let ()    = add_core_bindings tenv in

  List.iter (trans_axiom tenv) (EcEnv.Ax.all env);
  dump_tasks tenv.te_task filename

let init hyps concl =
  let env   = LDecl.toenv hyps in
  let hyps  = LDecl.tohyps hyps in
  let task  = create_global_task () in
  let known = Lazy.force core_theories in
  let tenv  = empty_tenv env task known in
  let ()    = add_core_bindings tenv in
  let lenv  = lenv_of_hyps tenv hyps in
  let wterm = Cast.force_prop (trans_form (tenv, lenv) concl) in
  let pr    = WDecl.create_prsymbol (WIdent.id_fresh "goal") in
  let decl  = WDecl.create_prop_decl WDecl.Pgoal pr wterm in
  env,hyps,tenv,decl

(* -------------------------------------------------------------------- *)

let select env pi hyps concl execute_task =
  if pi.P.pr_all then
    let init_select p ax =
      ax.ax_smt && not (P.Hints.mem p pi.P.pr_unwanted) in
    (execute_task (EcEnv.Ax.all ~check:init_select env) = Some true)
  else if pi.P.pr_max <= 0 then
    (* No lemma is selected beyond the ones given (this is the case of
       `smt(lemmas)` without `maxlemmas`): the relevance tables, which
       scan every axiom of the environment, are not built, and the given
       lemmas are resolved by their path, the given theories walked. The
       items of abstract theories are not bound in the environment and
       are skipped, as the scan would have. *)
    let wanted = pi.P.pr_wanted in
    let rec of_theory (p : EcPath.path) (cth : EcTheory.ctheory) acc =
      if cth.EcTheory.cth_mode = `Abstract then acc else
      List.fold_left (fun acc (item : EcTheory.theory_item) ->
          match item.ti_item with
          | EcTheory.Th_axiom (x, ax) ->
              let p = EcPath.pqname p x in
              if P.Hints.mem p wanted then (p, ax) :: acc else acc
          | EcTheory.Th_theory (x, sub) ->
              of_theory (EcPath.pqname p x) sub acc
          | _ -> acc)
        acc cth.cth_items in
    let toadd =
      List.fold_left (fun acc h ->
          match h with
          | `All ->
              EcEnv.Ax.all ~check:(fun p _ -> P.Hints.mem p wanted) env @ acc
          | `Lemma p ->
              Option.fold ~none:acc ~some:(fun ax -> (p, ax) :: acc)
                (EcEnv.Ax.by_path_opt p env)
          | `Theory p ->
              Option.fold ~none:acc ~some:(fun cth -> of_theory p cth acc)
                (EcEnv.Theory.by_path_opt ~mode:`All p env))
        [] (P.Hints.included wanted) in
    (execute_task toadd = Some true)
  else
    let rs = Frequency.f_ops_goal unwanted_ops hyps.h_local concl in
    let ri, other = init_relevant env pi rs in
    ignore (relevant_clause ri other);
    (execute_task ri.toadd = Some true)

(* -------------------------------------------------------------------- *)
let cnt = Counter.create ()

let make_task tenv toadd decl=
    List.iter (trans_axiom tenv) toadd;
    WTask.add_decl tenv.te_task decl

let check ?notify (pi : P.prover_infos) (hyps : LDecl.hyps) (concl : form) =
  let out_task filename task =
    let stream = open_out filename in
    EcUtils.try_finally
      (fun () -> Format.fprintf
        (Format.formatter_of_out_channel stream)
        "%a@." Why3.Pretty.print_task task)
      (fun () -> close_out stream) in

  (* If the goal contains anything we cannot translate to Why3
     (currently: indexed types), bail out with [false] — the user
     will see the standard "no provers" failure rather than a crash. *)
  match
    try Some (init hyps concl)
    with CanNotTranslate ->
      notify |> oiter (fun notify -> notify `Warning (lazy
        "SMT: skipped goal containing constructs not yet exported \
         to Why3 (e.g. indexed types)"));
      None
  with
  | None -> false
  | Some (env,hyps,tenv,decl) ->

  let execute_task toadd =
    if pi.P.pr_selected then begin
      let buffer = Buffer.create 0 in
      let fmt    = Format.formatter_of_buffer buffer in
      let ppe    = EcPrinting.PPEnv.ofenv env in
      let l      = List.map fst toadd in
      let pp fmt = EcPrinting.pp_list "@ " (EcPrinting.pp_axname ppe) fmt in
      Format.fprintf fmt "selected lemmas: @[%a@]@." pp l;
      notify |> oiter (fun notify -> notify `Warning
        (lazy (Buffer.contents buffer)))
    end;

    (* An added hypothesis may itself mention an indexed type — skip
       it cleanly the same way the goal-level path does. *)
    let task =
      try Some (make_task tenv toadd decl)
      with CanNotTranslate -> None
    in
    match task with
    | None -> Some false
    | Some task ->
    let tkid = Counter.next cnt in

    let dumpin_opt =
      match pi.pr_dumpin with
      | None -> Os.getenv "EC_WHY3"
      | Some filename -> Some (EcLocation.unloc filename)
    in
    ( dumpin_opt |> oiter (fun filename ->
          Format.eprintf "dumping in %s" filename;
      let filename = Printf.sprintf "%.4d-%s" tkid filename in
      out_task filename task));
    let (tp, res) = EcUtils.timed (fun task ->
        if Sys.ocaml_release.major = 5 then begin
          let control = Gc.get () in
          Gc.set { control with space_overhead = min 20 control.space_overhead; };
          EcUtils.try_finally
            (fun () -> P.execute_task ?notify pi task)
            (fun () -> Gc.set control)
        end else P.execute_task ?notify pi task
      ) task in

    if 1 <= pi.P.pr_verbose then
      notify |> oiter (fun notify -> notify `Warning (lazy (
        Printf.sprintf "SMT done: %.5f\n%!" tp)));
    res
  in
  select env pi hyps concl execute_task
