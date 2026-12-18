(* -------------------------------------------------------------------- *)
open EcUtils
open EcSymbols
open EcPath
open EcAst
open EcTypes
open EcDecl
open EcModules
open EcTheory
open EcFol

module Sid  = EcIdent.Sid
module Mid  = EcIdent.Mid
module MSym = EcSymbols.Msym

(* -------------------------------------------------------------------- *)
type cbarg = [
  | `Type       of path
  | `Op         of path
  | `Ax         of path
  | `Module     of mpath
  | `ModuleType of path
  | `Typeclass  of path
  | `Instance   of tcinstance
  | `Crbind     of crbinding * is_local
]

type cb = cbarg -> unit

(* -------------------------------------------------------------------- *)
(* Non-global items reachable through the declarations of the operators
   and types bound so far, keyed by the path of the operator or type. *)
module Deps : sig
  type t

  val empty : t
  val find  : path -> t -> cbarg list
  val add   : path -> cbarg list -> t -> t
end = struct
  type t = cbarg list Mp.t

  let empty : t = Mp.empty

  let find (p : path) (deps : t) : cbarg list =
    odfl [] (Mp.find_opt p deps)

  let add (p : path) (whos : cbarg list) (deps : t) : t =
    Mp.add p whos deps
end

(* -------------------------------------------------------------------- *)
type dep_error =
  { e_env : EcEnv.env;
    e_who : locality * cbarg;
    e_dep : locality * cbarg;
  }

let pp_cbarg env fmt (who : cbarg) =
  let ppe = EcPrinting.PPEnv.ofenv env in
  match who with
  | `Type p -> Format.fprintf fmt "type %a" (EcPrinting.pp_tyname ppe) p
  | `Op   p ->
    begin
      let op = EcEnv.Op.by_path p env in
      match op.op_kind with
      | OB_oper (Some (OP_Exn _)) ->
        Format.fprintf fmt "exception %a" (EcPrinting.pp_opname ppe) p
      | _ -> Format.fprintf fmt "operator %a" (EcPrinting.pp_opname ppe) p
    end
  | `Ax   p -> Format.fprintf fmt "lemma/axiom %a" (EcPrinting.pp_axname ppe) p
  | `Module mp ->
    let ppe =
      match mp.m_top with
      | `Local id ->
        if EcEnv.Mod.is_declared id env then
          ppe
        else EcPrinting.PPEnv.add_locals ppe [id]
      | _ -> ppe in
    Format.fprintf fmt "module %a" (EcPrinting.pp_topmod ppe) mp
  | `ModuleType p ->
    let mty = EcEnv.ModTy.modtype p env in
    Format.fprintf fmt "module type %a" (EcPrinting.pp_modtype1 ppe) mty
  | `Typeclass p ->
    Format.fprintf fmt "typeclass %a" (EcPrinting.pp_tcname ppe) p
  | `Instance tci -> begin
    match tci with
    | `Ring _ -> Format.fprintf fmt "ring instance"
    | `Field _ -> Format.fprintf fmt "field instance"
    | `General _ -> Format.fprintf fmt "instance"
  end
  | `Crbind (CRB_Bitstring  _, _) ->
    Format.fprintf fmt "bitstring binding"
  | `Crbind (CRB_Array      _, _) ->
    Format.fprintf fmt "array binding"
  | `Crbind (CRB_BvOperator _, _) ->
    Format.fprintf fmt "bitstring operator binding"
  | `Crbind (CRB_Circuit    _, _) ->
    Format.fprintf fmt "circuit binding"

let pp_locality fmt = function
  | `Local -> Format.fprintf fmt "local"
  | `Global -> ()
  | `Declare -> Format.fprintf fmt "declared"

let pp_lc_cbarg env fmt (lc, who) =
  Format.fprintf fmt "%a %a" pp_locality lc (pp_cbarg env) who

let pp_error fmt err =
  let pp = pp_lc_cbarg err.e_env in
  Format.fprintf fmt "%a cannot depend on %a" pp err.e_who pp err.e_dep

(* -------------------------------------------------------------------- *)
exception SectionError of string

let pp_section_error fmt exn =
  match exn with
  | SectionError s ->
      Format.fprintf fmt "%s" s

  | _ -> raise exn

let _ = EcPException.register pp_section_error

let hierror fmt =
  let buf  = Buffer.create 127 in
  let bfmt = Format.formatter_of_buffer buf in

  Format.kfprintf
    (fun _ ->
      Format.pp_print_flush bfmt ();
      raise (SectionError (Buffer.contents buf)))
    bfmt fmt

(* -------------------------------------------------------------------- *)
type aenv = {
  env   : EcEnv.env;          (* Global environment for dep. analysis *)
  cb    : cb;                 (* Dep. analysis callback *)
  cache : acache ref;         (* Dep. analysis cache *)
  deps  : Deps.t;             (* Recorded deps. of operators and types *)
  app   : mpath -> unit;      (* Called on every module path *)
}

and acache = {
  op    : Sp.t;               (* Operator declaration already handled *)
  type_ : Sp.t;               (* Type declaration already handled *) 
}

(* -------------------------------------------------------------------- *)
let empty_acache : acache =
  { op = Sp.empty; type_ = Sp.empty; }

(* -------------------------------------------------------------------- *)
let mkaenv
  ?(deps = Deps.empty) ?(app = fun _ -> ()) (env : EcEnv.env) (cb : cb) : aenv
=
  { env; cb; cache = ref empty_acache; deps; app; }

(* -------------------------------------------------------------------- *)
let rec on_mp (aenv : aenv) (mp : mpath) =
  aenv.app mp;
  aenv.cb (`Module (m_functor mp));
  List.iter (on_mp aenv) mp.m_args

(* -------------------------------------------------------------------- *)
and on_xp (aenv : aenv) (xp : xpath) =
  on_mp aenv xp.x_top

(* -------------------------------------------------------------------- *)
and on_memtype (aenv : aenv) (mt : EcMemory.memtype) =
  EcMemory.mt_iter_ty (on_ty aenv) mt

(* -------------------------------------------------------------------- *)
and on_memenv (aenv : aenv) (m : EcMemory.memenv) =
  on_memtype aenv (snd m)

(* -------------------------------------------------------------------- *)
and on_pv (aenv : aenv) (pv : prog_var)=
  match pv with
  | PVglob xp -> on_xp aenv xp
  | _         -> ()

(* -------------------------------------------------------------------- *)
and on_lp (aenv : aenv) (lp : lpattern) =
  match lp with
  | LSymbol (_, ty) -> on_ty aenv ty
  | LTuple  xs      -> List.iter (fun (_, ty) -> on_ty aenv ty) xs
  | LRecord (_, xs) -> List.iter (on_ty aenv -| snd) xs

(* -------------------------------------------------------------------- *)
and on_binding (aenv : aenv) ((_, ty) : (EcIdent.t * ty)) =
  on_ty aenv ty

(* -------------------------------------------------------------------- *)
and on_bindings (aenv : aenv) (bds : (EcIdent.t * ty) list) =
  List.iter (on_binding aenv) bds

(* -------------------------------------------------------------------- *)
and on_ty (aenv : aenv) (ty : ty) =
  match ty.ty_node with
  | Tunivar _        -> ()
  | Tvar    _        -> ()
  | Tglob   m        -> aenv.cb (`Module (mident m))
  | Ttuple tys       -> List.iter (on_ty aenv) tys
  | Tconstr (p, tys) -> on_tyname aenv p; List.iter (on_ty aenv) tys.types
  | Tfun (ty1, ty2)  -> List.iter (on_ty aenv) [ty1; ty2]

(* -------------------------------------------------------------------- *)
(* A reference to an operator or a type used to trigger a walk of its
   declaration, and transitively of everything it refers to. The callback
   only checks localities, and global items always pass, so that walk can
   only ever report the non-global items reachable from the declaration.
   That set is recorded once, when the operator or type is bound (see
   [record_deps]), and replayed here instead. *)
and on_tyname (aenv : aenv) (p : path) =
  aenv.cb (`Type p);
  if not (Sp.mem p !(aenv.cache).type_) then begin
    let cache = { !(aenv.cache) with type_ = Sp.add p !(aenv.cache).type_ } in
    aenv.cache := cache;
    List.iter aenv.cb (Deps.find p aenv.deps)
  end

(* -------------------------------------------------------------------- *)
and on_opname (aenv : aenv) (p : EcPath.path) =
  aenv.cb (`Op p);
  if not (Sp.mem p !(aenv.cache).op) then begin
    let cache = { !(aenv.cache) with op = Sp.add p !(aenv.cache).op } in
    aenv.cache := cache;
    List.iter aenv.cb (Deps.find p aenv.deps)
  end

(* -------------------------------------------------------------------- *)
and on_expr (aenv : aenv) (e : expr) =
  let cbrec = on_expr aenv in

  let fornode () =
    match e.e_node with
    | Eint   _            -> ()
    | Elocal _            -> ()
    | Equant (_, bds, e)  -> on_bindings aenv bds; cbrec e
    | Evar   pv           -> on_pv aenv pv
    | Elet   (lp, e1, e2) -> on_lp aenv lp; List.iter cbrec [e1; e2]
    | Etuple es           -> List.iter cbrec es
    | Eapp   (e, es)      -> List.iter cbrec (e :: es)
    | Eif    (c, e1, e2)  -> List.iter cbrec [c; e1; e2]
    | Ematch (e, es, ty)  -> on_ty aenv ty; List.iter cbrec (e :: es)
    | Eproj  (e, _)       -> cbrec e

    | Eop (p, tys) -> begin
      on_opname aenv p;
      List.iter (on_ty aenv) tys.types;
    end

  in on_ty aenv e.e_ty; fornode ()

(* -------------------------------------------------------------------- *)
and on_lv (aenv : aenv) (lv : lvalue) =
  let for1 (pv, ty) = on_pv aenv pv; on_ty aenv ty in

    match lv with
    | LvVar   pv  -> for1 pv
    | LvTuple pvs -> List.iter for1 pvs

(* -------------------------------------------------------------------- *)
and on_instr (aenv : aenv) (i : instr)=
  match i.i_node with
  | Srnd (lv, e) | Sasgn (lv, e) ->
      on_lv aenv lv;
      on_expr aenv e

  | Sraise e ->
      on_expr aenv e

  | Scall (lv, f, args) ->
      oiter (on_lv aenv) lv;
      on_xp aenv f.xf_path;
      List.iter (on_expr aenv) args

  | Sif (e, s1, s2) ->
      on_expr aenv e;
      List.iter (on_stmt aenv) [s1; s2]

  | Swhile (e, s) ->
      on_expr aenv e;
      on_stmt aenv s

  | Smatch (e, b) ->
      let forb (bs, s) =
        List.iter (on_ty aenv -| snd) bs;
        on_stmt aenv s
      in on_expr aenv e; List.iter forb b

  | Sabstract _ -> ()

(* -------------------------------------------------------------------- *)
and on_stmt (aenv : aenv) (s : stmt) =
  List.iter (on_instr aenv) s.s_node

(* -------------------------------------------------------------------- *)
and on_form (aenv : aenv) (f : EcFol.form) =
  let cbrec = on_form aenv in

  let rec fornode () =
    match f.EcAst.f_node with
    | EcAst.Fint      _            -> ()
    | EcAst.Flocal    _            -> ()
    | EcAst.Fquant    (_, b, f)    -> on_gbindings aenv b; cbrec f
    | EcAst.Fif       (f1, f2, f3) -> List.iter cbrec [f1; f2; f3]
    | EcAst.Fmatch    (b, fs, ty)  -> on_ty aenv ty; List.iter cbrec (b :: fs)
    | EcAst.Flet      (lp, f1, f2) -> on_lp aenv lp; List.iter cbrec [f1; f2]
    | EcAst.Fapp      (f, fs)      -> List.iter cbrec (f :: fs)
    | EcAst.Ftuple    fs           -> List.iter cbrec fs
    | EcAst.Fproj     (f, _)       -> cbrec f
    | EcAst.Fpvar     (pv, _)      -> on_pv aenv pv
    | EcAst.Fglob     _            -> ()
    | EcAst.FhoareF   hf           -> on_hf   aenv hf
    | EcAst.FhoareS   hs           -> on_hs   aenv hs
    | EcAst.FeHoareF  hf           -> on_ehf  aenv hf
    | EcAst.FeHoareS  hs           -> on_ehs  aenv hs
    | EcAst.FequivF   ef           -> on_ef   aenv ef
    | EcAst.FequivS   es           -> on_es   aenv es
    | EcAst.FeagerF   eg           -> on_eg   aenv eg
    | EcAst.FbdHoareS bhs          -> on_bhs  aenv bhs
    | EcAst.FbdHoareF bhf          -> on_bhf  aenv bhf
    | EcAst.Fpr       pr           -> on_pr   aenv pr
    | EcAst.Fop (p, tys) -> begin
      on_opname aenv p;
      List.iter (on_ty aenv) tys.types;
    end

  and on_hf (aenv : aenv) hf =
    on_form aenv (hf_pr hf).inv;
    POE.iter (on_form aenv) (hf_po hf).hsi_inv;
    on_xp aenv hf.EcAst.hf_f.xf_path

  and on_hs (aenv : aenv) hs =
    on_form aenv (hs_pr hs).inv;
    POE.iter (on_form aenv) (hs_po hs).hsi_inv;
    on_stmt aenv hs.EcAst.hs_s;
    on_memenv aenv hs.EcAst.hs_m

  and on_ef (aenv : aenv) ef =
    on_form aenv (EcAst.ef_pr ef).inv;
    on_form aenv (EcAst.ef_po ef).inv;
    on_xp aenv ef.EcAst.ef_fl.xf_path;
    on_xp aenv ef.EcAst.ef_fr.xf_path

  and on_es (aenv : aenv) es =
    on_form aenv (EcAst.es_pr es).inv;
    on_form aenv (EcAst.es_po es).inv;
    on_stmt aenv es.EcAst.es_sl;
    on_stmt aenv es.EcAst.es_sr;
    on_memenv aenv es.EcAst.es_ml;
    on_memenv aenv es.EcAst.es_mr

  and on_eg (aenv : aenv) eg =
    on_form aenv (EcAst.eg_pr eg).inv;
    on_form aenv (EcAst.eg_po eg).inv;
    on_xp aenv eg.EcAst.eg_fl.xf_path;
    on_xp aenv eg.EcAst.eg_fr.xf_path;
    on_stmt aenv eg.EcAst.eg_sl;
    on_stmt aenv eg.EcAst.eg_sr;

  and on_ehf (aenv : aenv) hf =
    on_form aenv (EcAst.ehf_pr hf).inv;
    on_form aenv (EcAst.ehf_po hf).inv;
    on_xp aenv hf.EcAst.ehf_f.xf_path

  and on_ehs (aenv : aenv) hs =
    on_form aenv (EcAst.ehs_pr hs).inv;
    on_form aenv (EcAst.ehs_po hs).inv;
    on_stmt aenv hs.EcAst.ehs_s;
    on_memenv aenv hs.EcAst.ehs_m

  and on_bhf (aenv : aenv)  bhf =
    on_form aenv (EcAst.bhf_pr bhf).inv;
    on_form aenv (EcAst.bhf_po bhf).inv;
    on_form aenv (EcAst.bhf_bd bhf).inv;
    on_xp aenv bhf.EcAst.bhf_f.xf_path

  and on_bhs (aenv : aenv)  bhs =
    on_form aenv (EcAst.bhs_pr bhs).inv;
    on_form aenv (EcAst.bhs_po bhs).inv;
    on_form aenv (EcAst.bhs_bd bhs).inv;
    on_stmt aenv bhs.EcAst.bhs_s;
    on_memenv aenv bhs.EcAst.bhs_m


  and on_pr (aenv : aenv) pr =
    on_xp aenv pr.EcAst.pr_fun.xf_path;
    List.iter (on_form aenv) [pr.EcAst.pr_event.inv; pr.EcAst.pr_args]

  in
    on_ty aenv f.EcAst.f_ty; fornode ()

(* -------------------------------------------------------------------- *)
and on_restr (aenv : aenv) (restr : mod_restr) =
  let doit (xs, ms) = Sx.iter (on_xp aenv) xs; Sm.iter (on_mp aenv) ms in
  oiter doit restr.ur_pos;
  doit restr.ur_neg

(* -------------------------------------------------------------------- *)
and on_modty (aenv : aenv) (mty : module_type) =
  aenv.cb (`ModuleType mty.mt_name);
  List.iter (fun (_, mty) -> on_modty aenv mty) mty.mt_params;
  List.iter (on_mp aenv) mty.mt_args

(* -------------------------------------------------------------------- *)
and on_mty_mr (aenv : aenv) ((mty, mr) : mty_mr) =
  on_modty aenv mty; on_restr aenv mr

(* -------------------------------------------------------------------- *)
and on_gbinding (aenv : aenv) (b : gty) =
  match b with
  | EcAst.GTty ty ->
      on_ty aenv ty
  | EcAst.GTmodty mty ->
      on_mty_mr aenv mty
  | EcAst.GTmem m ->
      on_memtype aenv m

(* -------------------------------------------------------------------- *)
and on_gbindings (aenv : aenv) (b : (EcIdent.t * gty) list) =
  List.iter (fun (_, b) -> on_gbinding aenv b) b

(* -------------------------------------------------------------------- *)
and on_module (aenv : aenv) (me : module_expr) =
  match me.me_body with
  | ME_Alias (_, mp)  -> on_mp aenv mp
  | ME_Structure st   -> on_mstruct aenv st
  | ME_Decl mty       -> on_mty_mr aenv mty

(* -------------------------------------------------------------------- *)
and on_mstruct (aenv : aenv) (st : module_structure) =
  List.iter (on_mstruct1 aenv) st.ms_body

(* -------------------------------------------------------------------- *)
and on_mstruct1 (aenv : aenv) (item : module_item) =
  match item with
  | MI_Module   me -> on_module aenv me
  | MI_Variable x  -> on_ty aenv x.v_type
  | MI_Function f  -> on_fun aenv f

(* -------------------------------------------------------------------- *)
and on_fun (aenv : aenv) (fun_ : function_) =
  on_fun_sig  aenv fun_.f_sig;
  on_fun_body aenv fun_.f_def

(* -------------------------------------------------------------------- *)
and on_fun_sig (aenv : aenv) (fsig : funsig) =
  on_ty aenv fsig.fs_arg;
  on_ty aenv fsig.fs_ret

(* -------------------------------------------------------------------- *)
and on_fun_body (aenv : aenv) (fbody : function_body) =
  match fbody with
  | FBalias xp -> on_xp aenv xp
  | FBdef fdef -> on_fun_def aenv fdef
  | FBabs oi   -> on_oi aenv oi

(* -------------------------------------------------------------------- *)
and on_fun_def (aenv : aenv) (fdef : function_def) =
  List.iter (fun v -> on_ty aenv v.v_type) fdef.f_locals;
  on_stmt aenv fdef.f_body;
  fdef.f_ret |> oiter (on_expr aenv);
  on_uses aenv fdef.f_uses

(* -------------------------------------------------------------------- *)
and on_uses (aenv : aenv) (uses : uses) =
  List.iter (on_xp aenv) uses.us_calls;
  Sx.iter   (on_xp aenv) uses.us_reads;
  Sx.iter   (on_xp aenv) uses.us_writes

(* -------------------------------------------------------------------- *)
and on_oi (aenv : aenv) (oi : OI.t) =
  List.iter (on_xp aenv) (OI.allowed oi)

(* -------------------------------------------------------------------- *)
and on_typarams (_aenv : aenv) (_typarams : ty_params) =
  ()

(* -------------------------------------------------------------------- *)
and on_tydecl (aenv : aenv) (tyd : tydecl) =
  on_typarams aenv tyd.tyd_params;
  match tyd.tyd_type with
  | Concrete ty -> on_ty aenv ty
  | Abstract    -> ()
  | Record (f, fds) ->
      on_form aenv f;
      List.iter (on_ty aenv -| snd) fds
  | Datatype dt ->
     List.iter (List.iter (on_ty aenv) -| snd) dt.tydt_ctors;
     List.iter (on_form aenv) [dt.tydt_schelim; dt.tydt_schcase]

and on_typeclass (aenv : aenv) tc =
  oiter (fun p -> aenv.cb (`Typeclass p)) tc.tc_prt;
  List.iter (fun (_,ty) -> on_ty aenv ty) tc.tc_ops;
  List.iter (fun (_,f)  -> on_form aenv f) tc.tc_axs

(* -------------------------------------------------------------------- *)
and on_opdecl (aenv : aenv) (opdecl : operator) =
  on_typarams aenv opdecl.op_tparams;
  let for_kind () =
    match opdecl.op_kind with
   | OB_pred None -> ()

   | OB_pred (Some (PR_Plain f)) ->
      on_form aenv f

   | OB_pred (Some (PR_Ind pri)) ->
     on_bindings aenv pri.pri_args;
     List.iter (fun ctor ->
         on_gbindings aenv ctor.prc_bds;
         List.iter (on_form aenv) ctor.prc_spec)
       pri.pri_ctors

   | OB_nott nott ->
     List.iter (on_ty aenv -| snd) nott.ont_args;
     on_ty aenv nott.ont_resty;
     on_expr aenv nott.ont_body

   | OB_oper None   -> ()
   | OB_oper Some b ->
     match b with
     | OP_Exn ty -> List.iter (on_ty aenv) ty
     | OP_Constr _ | OP_Record _ | OP_Proj _ | OP_TC -> ()
     | OP_Plain  f -> on_form aenv f
     | OP_Fix    f ->
       let rec on_mpath_branches br =
         match br with
         | OPB_Leaf (bds, e) ->
           List.iter (on_bindings aenv) bds;
           on_expr aenv e
         | OPB_Branch br ->
           Parray.iter on_mpath_branch br

       and on_mpath_branch br =
         on_mpath_branches br.opb_sub

       in on_mpath_branches f.opf_branches

  in on_ty aenv opdecl.op_ty; for_kind ()

(* -------------------------------------------------------------------- *)
and on_axiom (aenv : aenv) (ax : axiom) =
  on_typarams aenv ax.ax_tparams;
  on_form aenv ax.ax_spec

(* -------------------------------------------------------------------- *)
and on_modsig (aenv : aenv) (ms:module_sig) =
  List.iter (fun (_,mt) -> on_modty aenv mt) ms.mis_params;
  List.iter (fun (Tys_function fs) ->
      on_ty aenv fs.fs_arg;
      List.iter (fun x -> on_ty aenv x.ov_type) fs.fs_anames;
      on_ty aenv fs.fs_ret;) ms.mis_body;
  Msym.iter (fun _ oi -> on_oi aenv oi) ms.mis_oinfos

(* -------------------------------------------------------------------- *)
and on_ring (aenv : aenv) (r : ring) =
  on_ty aenv r.r_type;
  List.iter (on_ty aenv) r.r_insts.EcAst.types;
  let on_p p = on_opname aenv p in
  List.iter on_p [r.r_zero; r.r_one; r.r_add; r.r_mul];
  List.iter (oiter on_p) [r.r_opp; r.r_exp; r.r_sub];
  match r.r_embed with
  | `Direct | `Default -> ()
  | `Embed p -> on_p p

(* -------------------------------------------------------------------- *)
and on_field (aenv : aenv) (f : field) =
  on_ring aenv f.f_ring;
  let on_p p = on_opname aenv p in
  on_p f.f_inv; oiter on_p f.f_div

(* -------------------------------------------------------------------- *)
and on_instance (aenv : aenv) ty tci =
  on_typarams aenv (fst ty);
  on_ty aenv (snd ty);
  match tci with
  | `Ring r    -> on_ring  aenv r
  | `Field f   -> on_field aenv f
  | `General p ->
    (* The [`General] cross-links a [`Ring]/[`Field] instance registers
       (zmodule/ring/idomain markers) point at synthetic type-class paths
       that do not exist as real declarations. They carry no section
       dependency, so only check the ones that resolve. *)
    if EcEnv.TypeClass.by_path_opt p aenv.env <> None then
      aenv.cb (`Typeclass p)

(* -------------------------------------------------------------------- *)
type sc_name =
  | Th of symbol * is_local * thmode
  | Sc of symbol option
  | Top

type scenv = {
  sc_env   : EcEnv.env;
  sc_top   : scenv option;
  sc_loca  : is_local;
  sc_name  : sc_name;
  sc_insec : bool;
  sc_abstr : bool;
  sc_items : sc_items;
  sc_deps  : Deps.t;
}

and sc_item =
  | SC_th_item  of EcTheory.theory_item
  | SC_th       of EcEnv.Theory.compiled_theory
  | SC_decl_mod of EcIdent.t * mty_mr
  | SC_decl_idx of EcIdent.t

and sc_items =
  sc_item list

let initial env =
  { sc_env     = env;
    sc_top     = None;
    sc_loca    = `Global;
    sc_name    = Top;
    sc_insec   = false;
    sc_abstr   = false;
    sc_items   = [];
    sc_deps    = Deps.empty;
  }

let env scenv = scenv.sc_env

(* -------------------------------------------------------------------- *)
let pp_axname scenv =
  EcPrinting.pp_axname (EcPrinting.PPEnv.ofenv scenv.sc_env)

let pp_thname scenv =
  EcPrinting.pp_thname (EcPrinting.PPEnv.ofenv scenv.sc_env)

(* -------------------------------------------------------------------- *)
let locality (env : EcEnv.env) (who : cbarg) =
  match who with
  | `Type p -> (EcEnv.Ty.by_path p env).tyd_loca
  | `Op   p -> (EcEnv.Op.by_path p env).op_loca
  | `Ax   p -> (EcEnv.Ax.by_path p env).ax_loca
  | `Typeclass p -> ((EcEnv.TypeClass.by_path p env).tc_loca :> locality)
  | `Module mp -> begin
    match EcEnv.Mod.by_mpath_opt mp env with
    | Some (_, Some lc) -> lc
    | _ ->
      let id = EcPath.mget_ident mp in
      if EcEnv.Mod.is_declared id env then `Declare else `Global
    end
  | `ModuleType p -> ((EcEnv.ModTy.by_path p env).tms_loca :> locality)
  | `Crbind (_, lc) -> (lc :> locality)
  | `Instance _ -> assert false

(* -------------------------------------------------------------------- *)
(* Recording of the non-global items reachable from the declaration of an
   operator or a type, replayed by [on_tyname] and [on_opname]. The walk
   below replays the records of the items the declaration refers to, so
   the recorded set is transitive by construction. *)
let aenv_of (scenv : scenv) (cb : cb) : aenv =
  mkaenv ~deps:scenv.sc_deps scenv.sc_env cb

let deps_of_decl (scenv : scenv) (walk : aenv -> unit) : cbarg list =
  let deps = ref [] in
  let cb (who : cbarg) =
    match who with
    | `Type _ | `Op _ | `Module _ | `Typeclass _
        when locality scenv.sc_env who <> `Global ->
      if not (List.mem who !deps) then deps := who :: !deps
    | _ -> () in
  walk (aenv_of scenv cb); !deps

let record_deps (prefix : path) (item : theory_item) (scenv : scenv) : scenv =
  let record s walk =
    { scenv with sc_deps =
        Deps.add (pqname prefix s) (deps_of_decl scenv walk) scenv.sc_deps } in
  match item.ti_item with
  | Th_type     (s, tyd) -> record s (fun aenv -> on_tydecl aenv tyd)
  | Th_operator (s, op)  -> record s (fun aenv -> on_opdecl aenv op)
  | _ -> scenv

(* Abstract theories are not bound in the environment until cloned. *)
let rec record_deps_th (prefix : path) (cth : ctheory) (scenv : scenv) : scenv =
  if cth.cth_mode = `Abstract then scenv else
  List.fold_left (fun scenv item ->
    match item.ti_item with
    | Th_theory (s, cth) -> record_deps_th (pqname prefix s) cth scenv
    | _ -> record_deps prefix item scenv)
    scenv cth.cth_items

(* -------------------------------------------------------------------- *)
type to_clear =
  { lc_theory    : Sp.t;
    lc_axioms    : Sp.t;
    lc_baserw    : Sp.t; }

type to_gen =
  { tg_env     : scenv;
    tg_params  : ty_params;
    tg_binds   : bind list;
    tg_subst   : EcSubst.subst;
    tg_clear   : to_clear;
    tg_bodyidx : Sx.t;
    (* The generalized procedures (argument-free paths) with an extra
       index that does not occur in their signature. *) }

and bind =
  | Binding of binding
  | Imply    of form

let empty_locals =
  { lc_theory    = Sp.empty;
    lc_axioms    = Sp.empty;
    lc_baserw    = Sp.empty; }

let add_clear to_gen who =
  let tg_clear = to_gen.tg_clear in
  let tg_clear =
    match who with
    | `Th         p -> {tg_clear with lc_theory  = Sp.add p tg_clear.lc_theory  }
    | `Ax         p -> {tg_clear with lc_axioms  = Sp.add p tg_clear.lc_axioms  }
    | `Baserw     p -> {tg_clear with lc_baserw  = Sp.add p tg_clear.lc_baserw  }
  in
  { to_gen with tg_clear }

let add_bind binds bd = binds @ [Binding bd]
let add_imp binds f   = binds @ [Imply f]


let to_clear to_gen who =
  match who with
  | `Th p -> Sp.mem p to_gen.tg_clear.lc_theory
  | `Ax p -> Sp.mem p to_gen.tg_clear.lc_axioms
  | `Baserw p -> Sp.mem p to_gen.tg_clear.lc_baserw

let to_keep to_gen who = not (to_clear to_gen who)

let generalize_type to_gen ty =
  EcSubst.subst_ty to_gen.tg_subst ty

let add_declared_mod to_gen id modty =
  { to_gen with
    tg_binds  = add_bind to_gen.tg_binds (id, gtmodty modty);
    tg_subst  = EcSubst.add_module to_gen.tg_subst id (mpath_abs id [])
  }

(* A section-declared index [n] is a natural-number parameter.  Typing
   resolved [word<:n>] against the very ident [id], so generalization only
   needs to make [id] available as an on-demand [{n}] binder — no subst. *)
let add_declared_idx to_gen id =
  { to_gen with
    tg_params = { to_gen.tg_params with
                  idxvars = to_gen.tg_params.idxvars @ [id] }; }

let add_declared_ty to_gen path tydecl =
  assert (tydecl.tyd_params.tyvars = [] && tydecl.tyd_params.idxvars = []);
  let name = "'" ^ basename path in
  let id = EcIdent.create name in
  { to_gen with
    tg_params = { to_gen.tg_params with
                  tyvars = to_gen.tg_params.tyvars @ [id] };
    tg_subst  = EcSubst.add_tydef to_gen.tg_subst path ([], [], tvar id);
  }

let add_declared_op to_gen path opdecl =
  assert (
      opdecl.op_tparams.tyvars = [] && opdecl.op_tparams.idxvars = [] &&
      match opdecl.op_kind with
      | OB_oper None | OB_pred None -> true
      | _ -> false);
  let name = basename path in
  let id = EcIdent.create name in
  let ty = generalize_type to_gen opdecl.op_ty in
  {
    to_gen with
    tg_binds = add_bind to_gen.tg_binds (id, gtty ty);
    tg_subst =
      match opdecl.op_kind with
      | OB_oper _ -> EcSubst.add_opdef to_gen.tg_subst path ([], e_local id ty)
      | OB_pred _ ->  EcSubst.add_pddef to_gen.tg_subst path ([], f_local id ty)
      | _ -> assert false }

  let tvar_fv ty = Mid.map (fun () -> 1) (EcTypes.Tvar.fv ty)
  let fv_and_tvar_e e =
    let rec aux fv e =
      let fv = EcIdent.fv_union fv (tvar_fv e.e_ty) in
      match e.e_node with
      | Eop(_, tys) -> List.fold_left (fun fv ty -> EcIdent.fv_union fv (tvar_fv ty)) fv tys.types
      | Equant(_,d,e) ->
        let fv = List.fold_left (fun fv (_,ty) -> EcIdent.fv_union fv (tvar_fv ty)) fv d in
        aux fv e
      | _ -> e_fold aux fv e
    in aux e.e_fv e

let rec gty_fv_and_tvar : gty -> int Mid.t = function
  | GTty ty ->
    EcTypes.ty_fv_and_tvar ty

  | GTmodty mty ->
    EcAst.mty_mr_fv mty

  | GTmem mt ->
    EcMemory.mt_fv mt

and fv_and_tvar_f f =
  let fv = ref f.f_fv in
  let rec aux f =
    fv := EcIdent.fv_union !fv (tvar_fv f.f_ty);
    match f.f_node with
    | Fop(_, tys) -> fv := List.fold_left (fun fv ty -> EcIdent.fv_union fv (tvar_fv ty)) !fv tys.types
    | Fquant(_, d, f) ->
      fv := List.fold_left (fun fv (_,gty) -> EcIdent.fv_union fv (gty_fv_and_tvar gty)) !fv d;
      aux f
    | Fmatch (b, bs, ty) ->
      fv := EcIdent.fv_union (tvar_fv ty) !fv;
      List.iter aux (b :: bs)
    | _ -> EcFol.f_iter aux f
  in
  aux f; !fv

let tydecl_fv tyd =
  let fv =
    match tyd.tyd_type with
    | Concrete ty -> ty_fv_and_tvar ty
    | Abstract -> Mid.empty
    | Datatype tydt ->
      List.fold_left (fun fv (_, l) ->
        List.fold_left (fun fv ty ->
            EcIdent.fv_union fv (ty_fv_and_tvar ty)) fv l)
        Mid.empty tydt.tydt_ctors
    | Record (_f, l) ->
      List.fold_left (fun fv (_, ty) ->
          EcIdent.fv_union fv (ty_fv_and_tvar ty)) Mid.empty l in
  let fv =
    match tyd.tyd_subtype with
    | None -> fv
    | Some (carrier, pred) ->
      EcIdent.fv_union
        (EcIdent.fv_union fv (ty_fv_and_tvar carrier))
        (fv_and_tvar_f pred) in
  List.fold_left (fun fv id -> Mid.remove id fv) fv tyd.tyd_params.tyvars

let op_body_fv body ty =
  let fv = ty_fv_and_tvar ty in
  match body with
  | OP_Plain f -> EcIdent.fv_union fv (fv_and_tvar_f f)
  | OP_Constr _ | OP_Record _ | OP_Proj _ | OP_TC | OP_Exn _ -> fv
  | OP_Fix opfix ->
    let fv =
      List.fold_left (fun fv (_, ty) -> EcIdent.fv_union fv (ty_fv_and_tvar ty))
        fv opfix.opf_args in
    let fv = EcIdent.fv_union fv (ty_fv_and_tvar opfix.opf_resty) in
    let rec fv_branches fv = function
      | OPB_Leaf (l, e) ->
        let fv = EcIdent.fv_union fv (fv_and_tvar_e e) in
        List.fold_left (fun fv l ->
            List.fold_left (fun fv (_, ty) ->
                EcIdent.fv_union fv (ty_fv_and_tvar ty)) fv l) fv l
      | OPB_Branch p ->
        Parray.fold_left (fun fv ob -> fv_branches fv ob.opb_sub) fv p in
    fv_branches fv opfix.opf_branches

let pr_body_fv body ty =
  let fv = ty_fv_and_tvar ty in
  match body with
  | PR_Plain f -> EcIdent.fv_union fv (fv_and_tvar_f f)
  | PR_Ind pri ->
    let fv =
      List.fold_left (fun fv (_, ty) -> EcIdent.fv_union fv (ty_fv_and_tvar ty))
        fv pri.pri_args in
    let fv_prctor fv ctor =
      let fv1 =
        List.fold_left (fun fv f -> EcIdent.fv_union fv (fv_and_tvar_f f))
          Mid.empty ctor.prc_spec in
      let fv1 = List.fold_left (fun fv (id, gty) ->
          EcIdent.fv_union (Mid.remove id fv) (gty_fv_and_tvar gty)) fv1 ctor.prc_bds in
      EcIdent.fv_union fv fv1 in
    List.fold_left fv_prctor fv pri.pri_ctors

let notation_fv nota =
  let fv = EcIdent.fv_union (fv_and_tvar_e nota.ont_body) (ty_fv_and_tvar nota.ont_resty) in
  List.fold_left (fun fv (id,ty) ->
      EcIdent.fv_union (Mid.remove id fv) (ty_fv_and_tvar ty)) fv nota.ont_args

let generalize_extra_ty to_gen fv =
  List.filter (fun id -> Mid.mem id fv) to_gen.tg_params.tyvars

let generalize_extra_idx to_gen fv =
  List.filter (fun id -> Mid.mem id fv) to_gen.tg_params.idxvars

(* Free index variables: idents used as [TIVar] inside index arguments,
   plus idxvars used as int-typed formula locals (already in [f_fv]). *)
let rec tindex_fv acc (ti : tindex) =
  match ti with
  | TIVar id -> Mid.add id 1 acc
  | TIConst _ | TIUnivar _ -> acc
  | TIAdd (a, b) | TIMul (a, b) -> tindex_fv (tindex_fv acc a) b

let rec ty_idx_fv acc (ty : ty) =
  match ty.ty_node with
  | Tconstr (_, ta) ->
    let acc = List.fold_left tindex_fv acc ta.indices in
    List.fold_left ty_idx_fv acc ta.types
  | Tfun (t1, t2) -> ty_idx_fv (ty_idx_fv acc t1) t2
  | Ttuple ts -> List.fold_left ty_idx_fv acc ts
  | Tvar _ | Tunivar _ | Tglob _ -> acc

let lp_idx_fv acc (lp : lpattern) =
  match lp with
  | LSymbol (_, ty) -> ty_idx_fv acc ty
  | LTuple xs -> List.fold_left (fun acc (_, ty) -> ty_idx_fv acc ty) acc xs
  | LRecord (_, xs) -> List.fold_left (fun acc (_, ty) -> ty_idx_fv acc ty) acc xs

(* Free index variables of an expression, including the ones that only
   occur in the types of its binders ([e_fv] does not see them, e.g. in
   [exists (x : int array<:n>), true]). *)
let rec expr_idx_fv acc (e : expr) =
  let acc = EcIdent.fv_union acc e.e_fv in
  let acc =
    match e.e_node with
    | Equant (_, bds, _) ->
      List.fold_left (fun acc (_, ty) -> ty_idx_fv acc ty) acc bds
    | Elet (lp, _, _) -> lp_idx_fv acc lp
    | Ematch (_, _, ty) -> ty_idx_fv acc ty
    | _ -> acc in
  e_fold expr_idx_fv acc e

let lv_idx_fv acc (lv : lvalue) =
  match lv with
  | LvVar (_, ty) -> ty_idx_fv acc ty
  | LvTuple xs -> List.fold_left (fun acc (_, ty) -> ty_idx_fv acc ty) acc xs

(* Free index variables of a statement (see [expr_idx_fv]). *)
let rec stmt_idx_fv acc (s : stmt) =
  List.fold_left instr_idx_fv (EcIdent.fv_union acc s.s_fv) s.s_node

and instr_idx_fv acc (i : instr) =
  let acc = EcIdent.fv_union acc i.i_fv in
  match i.i_node with
  | Sasgn (lv, e) | Srnd (lv, e) -> expr_idx_fv (lv_idx_fv acc lv) e
  | Scall (lv, _, es) ->
    let acc = ofold (fun lv acc -> lv_idx_fv acc lv) acc lv in
    List.fold_left expr_idx_fv acc es
  | Sif (e, s1, s2) -> stmt_idx_fv (stmt_idx_fv (expr_idx_fv acc e) s1) s2
  | Swhile (e, s) -> stmt_idx_fv (expr_idx_fv acc e) s
  | Smatch (e, bs) ->
    List.fold_left (fun acc (bds, s) ->
        let acc = List.fold_left (fun acc (_, ty) -> ty_idx_fv acc ty) acc bds in
        stmt_idx_fv acc s)
      (expr_idx_fv acc e) bs
  | Sraise e -> expr_idx_fv acc e
  | Sabstract _ -> acc

let form_idx_fv (f : form) : int Mid.t =
  let acc = ref f.f_fv in
  let rec aux f =
    acc := ty_idx_fv !acc f.f_ty;
    (match f.f_node with
     | Fop (_, ta) ->
       acc := List.fold_left tindex_fv !acc ta.indices;
       acc := List.fold_left ty_idx_fv !acc ta.types
     | Fquant (_, d, _) ->
       List.iter (fun (_, gty) ->
         match gty with GTty ty -> acc := ty_idx_fv !acc ty | _ -> ()) d
     | Flet (lp, _, _) ->
       acc := lp_idx_fv !acc lp
     | Fmatch (_, _, ty) ->
       acc := ty_idx_fv !acc ty
     | _ -> ());
    EcFol.f_iter aux f
  in aux f; !acc

(* Free index variables of the body of a recursive operator. *)
let opfix_idx_fv (opfix : opfix) : int Mid.t =
  let fv =
    List.fold_left (fun fv (_, ty) -> ty_idx_fv fv ty)
      (ty_idx_fv Mid.empty opfix.opf_resty) opfix.opf_args in
  let rec fv_branches fv = function
    | OPB_Leaf (l, e) ->
      let fv = expr_idx_fv fv e in
      List.fold_left (fun fv l ->
          List.fold_left (fun fv (_, ty) -> ty_idx_fv fv ty) fv l) fv l
    | OPB_Branch p ->
      Parray.fold_left (fun fv ob -> fv_branches fv ob.opb_sub) fv p in
  fv_branches fv opfix.opf_branches

(* Free index variables of a notation. *)
let notation_idx_fv (nott : notation) : int Mid.t =
  let fv = expr_idx_fv (ty_idx_fv Mid.empty nott.ont_resty) nott.ont_body in
  List.fold_left (fun fv (_, ty) -> ty_idx_fv fv ty) fv nott.ont_args

(* Free index variables of the body of a predicate. *)
let pr_body_idx_fv (body : prbody) : int Mid.t =
  match body with
  | PR_Plain f -> form_idx_fv f
  | PR_Ind pri ->
    let fv =
      List.fold_left (fun fv (_, ty) -> ty_idx_fv fv ty) Mid.empty pri.pri_args in
    List.fold_left (fun fv ctor ->
        let fv1 =
          List.fold_left
            (fun fv f -> EcIdent.fv_union fv (form_idx_fv f))
            Mid.empty ctor.prc_spec in
        let fv1 =
          List.fold_left (fun fv (id, gty) ->
              let fv = Mid.remove id fv in
              match gty with GTty ty -> ty_idx_fv fv ty | _ -> fv)
            fv1 ctor.prc_bds in
        EcIdent.fv_union fv fv1)
      fv pri.pri_ctors

let rec generalize_extra_args binds fv =
  match binds with
  | [] -> []
  | Binding (id, gt) :: binds ->
    let args = generalize_extra_args binds fv in
    if Mid.mem id fv then
      match gt with
      | GTty ty -> (id, ty) :: args
      | GTmodty  _ -> assert false
      | GTmem _    -> assert false
    else args
  | Imply _ :: binds -> generalize_extra_args binds fv

let rec generalize_extra_forall ~imply binds f =
  match binds with
  | [] -> f
  | Binding (id,gt) :: binds ->
    let f = generalize_extra_forall ~imply binds f in
    if Mid.mem id f.f_fv then
      f_forall [id,gt] f
    else f
  | Imply f1 :: binds ->
    let f = generalize_extra_forall ~imply binds f in
    if imply then f_imp f1 f else f

(* The first of [idxs] that occurs in [fv]. *)
let first_idx (idxs : EcIdent.t list) (fv : int Mid.t) =
  List.find_opt (fun id -> Mid.mem id fv) idxs

(* Rename the index parameters [iparams] of an operator, a lemma, a type
   or a procedure that clash, by name, with the declared indices [extra]
   it gets (index parameters of procedures are referred to by name, and
   two parameters with the same name are confusing).  Returns the
   renaming. *)
let rename_iparams (extra : EcIdent.t list) (iparams : EcIdent.t list) =
  let used s taken = List.exists (fun x -> EcIdent.name x = s) taken in
  let clash = List.exists (fun x -> used (EcIdent.name x) extra) iparams in
  if not clash then None else
    let taken = ref (extra @ iparams) in
    let rename x =
      if not (used (EcIdent.name x) extra) then x else
        let rec aux i =
          let s = Printf.sprintf "%s%d" (EcIdent.name x) i in
          if used s !taken then aux (i+1) else s in
        let y = EcIdent.create (aux 0) in
        taken := y :: !taken; y in
    let iparams' = List.map rename iparams in
    Some (EcSubst.add_idxvars EcSubst.empty iparams
            (List.map (fun x -> TIVar x) iparams'), iparams')

(* Rename, in a declaration, its own index parameters [ids] that clash
   with the declared indices [extra] it gets.  [subst] applies a
   substitution to the declaration whose own index parameters are
   removed (the substitution functions freshen the parameters they
   bind, keeping their names). *)
let rename_own_idx
  (extra : EcIdent.t list) (ids : EcIdent.t list)
  (subst : EcSubst.subst -> EcIdent.t list -> 'a) (dfl : 'a) : 'a
=
  match rename_iparams extra ids with
  | None -> dfl
  | Some (s, ids) -> subst s ids

let generalize_tydecl to_gen prefix (name, tydecl) =
  let path = pqname prefix name in
  match tydecl.tyd_loca with
  | `Local -> to_gen, None
  | `Global ->
    let tydecl = EcSubst.subst_tydecl to_gen.tg_subst tydecl in
    let fv = tydecl_fv tydecl in
    let extra = generalize_extra_ty to_gen fv in
    let extra_i = generalize_extra_idx to_gen fv in
    let tydecl =
      rename_own_idx extra_i tydecl.tyd_params.idxvars (fun s ids ->
        let noidx = { tydecl.tyd_params with idxvars = [] } in
        let tyd = EcSubst.subst_tydecl s { tydecl with tyd_params = noidx } in
        { tyd with tyd_params = { tyd.tyd_params with idxvars = ids } })
        tydecl in
    let tyd_params : ty_params =
      { idxvars = extra_i @ tydecl.tyd_params.idxvars;
        tyvars  = extra @ tydecl.tyd_params.tyvars; } in
    let args = List.map tvar tyd_params.tyvars in
    let params = tydecl.tyd_params.tyvars in
    let idxparams = tydecl.tyd_params.idxvars in
    let indices = List.map (fun x -> TIVar x) tyd_params.idxvars in
    let tosubst = (idxparams, params, tconstr ~indices ~tyargs:args path) in
    let tg_subst, tyd_type =
      match tydecl.tyd_type with
      | Concrete _ | Abstract ->
        EcSubst.add_tydef to_gen.tg_subst path tosubst, tydecl.tyd_type
      | Record (f, prs) ->
        let subst    = EcSubst.empty in
        let tg_subst = to_gen.tg_subst in
        let subst    = EcSubst.add_tydef subst path tosubst in
        let tg_subst = EcSubst.add_tydef tg_subst path tosubst in
        let rsubst   = ref subst in
        let rtg_subst = ref tg_subst in
        let tin = tconstr ~indices ~tyargs:args path in
        let add_op (s, ty) =
          let p = pqname prefix s in
          let tosubst = params, e_op p ~indices ~tyargs:args (tfun tin ty) in
          rsubst := EcSubst.add_opdef ~idxs:idxparams !rsubst p tosubst;
          rtg_subst := EcSubst.add_opdef ~idxs:idxparams !rtg_subst p tosubst;
          s, ty
        in
        let prs = List.map add_op prs in
        let f = EcSubst.subst_form !rsubst f in
        !rtg_subst, Record (f, prs)
      | Datatype dt ->
        let subst    = EcSubst.empty in
        let tg_subst = to_gen.tg_subst in
        let subst    = EcSubst.add_tydef subst path tosubst in
        let tg_subst = EcSubst.add_tydef tg_subst path tosubst in
        let subst_ty = EcSubst.subst_ty subst in
        let rsubst   = ref subst in
        let rtg_subst = ref tg_subst in
        let tout = tconstr ~indices ~tyargs:args path in
        let add_op (s,tys) =
          let tys = List.map subst_ty tys in
          let p = pqname prefix s in
          let pty = toarrow tys tout in
          let tosubst = params, e_op p ~indices ~tyargs:args pty in
          rsubst := EcSubst.add_opdef ~idxs:idxparams !rsubst p tosubst;
          rtg_subst := EcSubst.add_opdef ~idxs:idxparams !rtg_subst p tosubst ;
          s, tys in
        let tydt_ctors   = List.map add_op dt.tydt_ctors in
        let tydt_schelim = EcSubst.subst_form !rsubst dt.tydt_schelim in
        let tydt_schcase = EcSubst.subst_form !rsubst dt.tydt_schcase in
        !rtg_subst, Datatype {tydt_ctors; tydt_schelim; tydt_schcase }

    in

    let to_gen = { to_gen with tg_subst} in
    let tydecl = {
        tyd_params; tyd_type;
        tyd_loca     = `Global;
        tyd_clinline = tydecl.tyd_clinline;
        tyd_subtype  = tydecl.tyd_subtype; } in
    to_gen, Some (Th_type (name, tydecl))

  | `Declare ->
    let to_gen = add_declared_ty to_gen path tydecl in
    to_gen, None

let rename_op (extra : EcIdent.t list) (op : operator) =
  rename_own_idx extra op.op_tparams.idxvars (fun s ids ->
    let noidx = { op.op_tparams with idxvars = [] } in
    let op = EcSubst.subst_op s { op with op_tparams = noidx } in
    { op with op_tparams = { op.op_tparams with idxvars = ids } }) op

let generalize_opdecl to_gen prefix (name, operator) =
  let path = pqname prefix name in
  match operator.op_loca with
  | `Local -> to_gen, None
  | `Global ->
    let operator = EcSubst.subst_op to_gen.tg_subst operator in
    let tg_subst, operator =
      match operator.op_kind with
      | OB_oper None ->
        let fv = ty_fv_and_tvar operator.op_ty in
        let extra = generalize_extra_ty to_gen fv in
        let extra_i =
          generalize_extra_idx to_gen (ty_idx_fv Mid.empty operator.op_ty) in
        let operator = rename_op extra_i operator in
        let tparams : ty_params =
          { idxvars = extra_i @ operator.op_tparams.idxvars;
            tyvars  = extra @ operator.op_tparams.tyvars; } in
        let opty = operator.op_ty in
        let args = List.map tvar tparams.tyvars in
        let idxs = operator.op_tparams.idxvars in
        let indices = List.map (fun x -> TIVar x) tparams.idxvars in
        let tosubst = (operator.op_tparams.tyvars, e_op path ~indices ~tyargs:args opty) in
        let tg_subst =
          EcSubst.add_opdef ~idxs to_gen.tg_subst path tosubst in
        tg_subst, mk_op ~opaque:operator.op_opaque tparams opty None `Global

      | OB_pred None ->
        let fv = ty_fv_and_tvar operator.op_ty in
        let extra = generalize_extra_ty to_gen fv in
        let extra_i =
          generalize_extra_idx to_gen (ty_idx_fv Mid.empty operator.op_ty) in
        let operator = rename_op extra_i operator in
        let tparams : ty_params =
          { idxvars = extra_i @ operator.op_tparams.idxvars;
            tyvars  = extra @ operator.op_tparams.tyvars; } in
        let opty = operator.op_ty in
        let args = List.map tvar tparams.tyvars in
        let idxs = operator.op_tparams.idxvars in
        let indices = List.map (fun x -> TIVar x) tparams.idxvars in
        let tosubst = (operator.op_tparams.tyvars, f_op path ~indices ~tyargs:args opty) in
        let tg_subst =
          EcSubst.add_pddef ~idxs to_gen.tg_subst path tosubst in
        tg_subst, mk_op ~opaque:operator.op_opaque tparams opty None `Global

      | OB_oper (Some body) ->
        let fv = op_body_fv body operator.op_ty in
        let extra_t = generalize_extra_ty to_gen fv in
        let idxfv =
          ty_idx_fv
            (match body with
             | OP_Plain f -> form_idx_fv f
             | OP_Fix opfix -> opfix_idx_fv opfix
             | _ -> Mid.empty)
            operator.op_ty in
        let extra_i = generalize_extra_idx to_gen idxfv in
        let operator = rename_op extra_i operator in
        let body =
          match operator.op_kind with
          | OB_oper (Some body) -> body
          | _ -> assert false in
        let tparams : ty_params =
          { idxvars = extra_i @ operator.op_tparams.idxvars;
            tyvars  = extra_t @ operator.op_tparams.tyvars; } in
        let extra_a = generalize_extra_args to_gen.tg_binds fv in
        let opty = toarrow (List.map snd extra_a) operator.op_ty in
        let t_args = List.map tvar tparams.tyvars in
        let i_args = List.map (fun id -> TIVar id) tparams.idxvars in
        let eop = e_op path ~indices:i_args ~tyargs:t_args opty in
        let e   =
          e_app eop (List.map (fun (id,ty) -> e_local id ty) extra_a)
            operator.op_ty in
        let tosubst = (operator.op_tparams.tyvars, e) in
        let tg_subst =
          EcSubst.add_opdef ~idxs:operator.op_tparams.idxvars
            to_gen.tg_subst path tosubst in
        let body =
          match body with
          | OP_Constr _ | OP_Record _ | OP_Proj _ | OP_Exn _ -> assert false
          | OP_TC -> assert false (* ??? *)
          | OP_Plain f ->
            OP_Plain (f_lambda (List.map (fun (x, ty) -> (x, GTty ty)) extra_a) f)
          | OP_Fix opfix ->
            let subst =
              EcSubst.add_opdef ~idxs:operator.op_tparams.idxvars
                EcSubst.empty path tosubst in
            let nb_extra = List.length extra_a in
            let opf_struct =
              let (l,i) = opfix.opf_struct in
              (List.map (fun i -> i + nb_extra) l, i + nb_extra) in
            OP_Fix {
                opf_recp     = opfix.opf_recp;
                opf_args     = extra_a @ opfix.opf_args;
                opf_resty    = opfix.opf_resty;
                opf_struct;
                opf_branches = EcSubst.subst_branches subst opfix.opf_branches;
              }
        in
        let operator =
          mk_op ~opaque:operator.op_opaque tparams opty (Some body) `Global in
        tg_subst, operator

      | OB_pred (Some body) ->
        let fv = pr_body_fv body operator.op_ty in
        let extra_t = generalize_extra_ty to_gen fv in
        let idxfv = ty_idx_fv (pr_body_idx_fv body) operator.op_ty in
        let extra_i = generalize_extra_idx to_gen idxfv in
        let operator = rename_op extra_i operator in
        let body =
          match operator.op_kind with
          | OB_pred (Some body) -> body
          | _ -> assert false in
        let op_tparams : ty_params =
          { idxvars = extra_i @ operator.op_tparams.idxvars;
            tyvars  = extra_t @ operator.op_tparams.tyvars; } in
        let extra_a = generalize_extra_args to_gen.tg_binds fv in
        let op_ty   = toarrow (List.map snd extra_a) operator.op_ty in
        let t_args  = List.map tvar op_tparams.tyvars in
        let i_args  = List.map (fun id -> TIVar id) op_tparams.idxvars in
        let fop = f_op path ~indices:i_args ~tyargs:t_args op_ty in
        let f   =
          f_app fop (List.map (fun (id,ty) -> f_local id ty) extra_a)
            operator.op_ty in
        let tosubst = (operator.op_tparams.tyvars, f) in
        let tg_subst =
          EcSubst.add_pddef ~idxs:operator.op_tparams.idxvars
            to_gen.tg_subst path tosubst in
        let body =
          match body with
          | PR_Plain f ->
            PR_Plain (f_lambda (List.map (fun (x,ty) -> (x,GTty ty)) extra_a) f)
          | PR_Ind pri ->
            let pri_args = extra_a @ pri.pri_args in
            PR_Ind { pri with pri_args }
        in
        let operator =
          { op_tparams; op_ty;
            op_kind     = OB_pred (Some body);
            op_loca     = `Global;
            op_opaque   = operator.op_opaque;
            op_clinline = operator.op_clinline;
            op_unfold   = operator.op_unfold; } in
        tg_subst, operator

      | OB_nott nott ->
        (* A notation is generalized over the declared indices that occur
           in its types and indices: they are instantiated by unification
           at its use sites, where it is expanded.  An index used as an
           integer has no counterpart there: it is rejected. *)
        let rec int_locals acc e =
          match e.e_node with
          | Elocal x -> Mid.add x 1 acc
          | _ -> e_fold int_locals acc e in
        first_idx to_gen.tg_params.idxvars (int_locals Mid.empty nott.ont_body)
        |> oiter (fun x ->
          hierror "the abbreviation %s cannot use the declared index %s \
                   as an integer" name (EcIdent.name x));
        let extra_i =
          generalize_extra_idx to_gen
            (ty_idx_fv (notation_idx_fv nott) operator.op_ty) in
        let operator = rename_op extra_i operator in
        let nott =
          match operator.op_kind with
          | OB_nott nott -> nott
          | _ -> assert false in
        let fv = notation_fv nott in
        let extra_t = generalize_extra_ty to_gen fv in
        let op_tparams : ty_params =
          { idxvars = extra_i @ operator.op_tparams.idxvars;
            tyvars  = extra_t @ operator.op_tparams.tyvars; } in
        let extra_a = generalize_extra_args to_gen.tg_binds fv in
        let op_ty   = toarrow (List.map snd extra_a) operator.op_ty in
        let nott = { nott with ont_args = extra_a @ nott.ont_args; } in
        to_gen.tg_subst,
          { op_tparams; op_ty;
            op_kind     = OB_nott nott;
            op_loca     = `Global;
            op_opaque   = operator.op_opaque;
            op_clinline = operator.op_clinline;
            op_unfold   = operator.op_unfold; }
    in
    let to_gen = {to_gen with tg_subst} in
    to_gen, Some (Th_operator (name, operator))

  | `Declare ->
    let to_gen = add_declared_op to_gen path operator in
    to_gen, None

let generalize_axiom to_gen prefix (name, ax) =
  let ax = EcSubst.subst_ax to_gen.tg_subst ax in
  let path = pqname prefix name in
  match ax.ax_loca with
  | `Local ->
    assert (not (is_axiom ax.ax_kind));
    add_clear to_gen (`Ax path), None
  | `Global ->
    let ax_spec =
      match ax.ax_kind with
      | `Axiom _ ->
        generalize_extra_forall ~imply:false to_gen.tg_binds ax.ax_spec
      | `Lemma   ->
        generalize_extra_forall ~imply:true to_gen.tg_binds ax.ax_spec
    in
    let extra_t = generalize_extra_ty to_gen (fv_and_tvar_f ax_spec) in
    let extra_i = generalize_extra_idx to_gen (form_idx_fv ax_spec) in
    let ax, ax_spec =
      rename_own_idx extra_i ax.ax_tparams.idxvars (fun s ids ->
        let noidx = { ax.ax_tparams with idxvars = [] } in
        let ax = EcSubst.subst_ax s { ax with ax_tparams = noidx; ax_spec } in
        ({ ax with ax_tparams = { ax.ax_tparams with idxvars = ids } },
         ax.ax_spec))
        (ax, ax_spec) in
    let ax_tparams : ty_params =
      { idxvars = extra_i @ ax.ax_tparams.idxvars;
        tyvars  = extra_t @ ax.ax_tparams.tyvars; } in
    to_gen, Some (Th_axiom (name, {ax with ax_tparams; ax_spec}))
  | `Declare ->
    assert (is_axiom ax.ax_kind);
    assert (ax.ax_tparams.tyvars = [] && ax.ax_tparams.idxvars = []);
    let to_gen = add_clear to_gen (`Ax path) in
    let to_gen =
      { to_gen with tg_binds = add_imp to_gen.tg_binds ax.ax_spec } in
    to_gen, None

(* -------------------------------------------------------------------- *)
(* Modules, module types and the declared indices.

   A procedure that depends on a declared index [n] is generalized over
   it on section close: [n] becomes a leading index parameter of the
   procedure, before its own ([proc f {k}] becomes [proc f {n k}]; the
   declared indices in declaration order, as for operators).

   A procedure depends on [n] when [n] occurs, once the generalized
   operators have been substituted ([op c = n] becomes [op c {n}] and a
   use of [c] becomes [c[:n]]), in the types of its arguments, result or
   local variables, or in its body: as an integer, in an index (types
   of the binders of its expressions included), or in the indices of a
   call.  A call to a generalized procedure gets the
   extra indices [n] (see [EcSubst.add_xfext_proc]): the procedures of a
   module being generalized in order, the dependency is transitive.  An
   alias, and a procedure of a module alias, have the index parameters
   of the aliased procedure.

   A procedure of a module type depends on [n] when [n] occurs in its
   types; it gets [n] the same way, and so do the calls to the
   procedures of the modules bound with this module type (functor
   parameters, quantified modules).  Restrictions and oracle infos name
   procedures and are not changed.

   The lemmas are generalized over [n] as soon as their statement
   mentions a generalized procedure: its judgments and probabilities
   get the extra indices.

   Rejected, since they have no index binder:
   - a global variable whose type depends on [n] (the state of a module
     is shared by all the indices);
   - a declared module whose module type depends on [n];
   - a module type with a parameter whose module type depends on [n]
     (see [check_modtype_params]);
   - the application of a functor to a module whose procedure does not
     have the index parameters of the procedure of the module type of
     the functor parameter (it depends on [n] through its body only). *)
let funsig_fv (fv : int Mid.t) (fs : funsig) =
  let fv = EcIdent.fv_union fv fs.fs_arg.ty_fv in
  let fv = EcIdent.fv_union fv fs.fs_ret.ty_fv in
  List.fold_left
    (fun fv x -> EcIdent.fv_union fv x.ov_type.ty_fv)
    fv fs.fs_anames

let modsig_fv (ms : module_sig) =
  List.fold_left
    (fun fv (Tys_function fs) -> funsig_fv fv fs)
    Mid.empty ms.mis_body

let function_fv (f : function_) =
  let fv = funsig_fv Mid.empty f.f_sig in
  match f.f_def with
  | FBalias _ | FBabs _ -> fv
  | FBdef def ->
    let fv =
      List.fold_left
        (fun fv x -> EcIdent.fv_union fv x.v_type.ty_fv)
        fv def.f_locals in
    let fv = stmt_idx_fv fv def.f_body in
    ofold (fun e fv -> expr_idx_fv fv e) fv def.f_ret

let tindex_of_ids (ids : EcIdent.t list) =
  List.map (fun x -> TIVar x) ids

let ids_of_tindex (idx : tindex list) =
  List.map (function TIVar x -> x | _ -> assert false) idx

(* -------------------------------------------------------------------- *)
(* [top]: the top-level module, [sub]: the path of the variable in it. *)
let check_global env (idxs : EcIdent.t list) (top : mpath) sub (v : variable) =
  first_idx idxs v.v_type.ty_fv |> oiter (fun id ->
    let name = String.concat "." (sub @ [v.v_name]) in
    hierror "%a: the global variable %s cannot depend on the declared index %s"
      (pp_cbarg env) (`Module top) name (EcIdent.name id))

let rec check_globals env idxs (top : mpath) sub (me : module_expr) =
  match me.me_body with
  | ME_Alias _ | ME_Decl _ -> ()
  | ME_Structure st ->
    List.iter (function
      | MI_Variable v  -> check_global env idxs top sub v
      | MI_Module   me -> check_globals env idxs top (sub @ [me.me_name]) me
      | MI_Function _  -> ())
      st.ms_body

(* The first declared index that the module type [mty] depends on,
   through the procedures of its signature or of the module types of
   its parameters. *)
let rec modtype_idx env (idxs : EcIdent.t list) (mty : module_type) =
  let sig_ = EcEnv.ModTy.sig_of_mt env mty in
  match first_idx idxs (modsig_fv sig_) with
  | Some id -> Some id
  | None ->
    List.opick
      (fun (_, mty) -> modtype_idx env idxs mty)
      (mty.mt_params @ sig_.mis_params)

let check_declared_mod env idxs (id : EcIdent.t) ((mty, _) : mty_mr) =
  modtype_idx env idxs mty |> oiter (fun x ->
    hierror "declared module %s cannot have a module type \
             that depends on the declared index %s"
      (EcIdent.name id) (EcIdent.name x))

(* A module type with a parameter whose module type depends on a
   declared index is rejected: a procedure of a module of this module
   type could, once the section is closed, call the procedures of its
   parameter at any index, whereas in the section it could only call
   them at the declared index, and the facts proved of it (e.g. oracle
   invariants for an adversary) only hold at that index. *)
let check_modtype_params env idxs (name : symbol) (ms : module_sig) =
  List.iter (fun (x, mty) ->
    modtype_idx env idxs mty |> oiter (fun id ->
      hierror "the module type %s cannot have a parameter (%s) whose \
               module type depends on the declared index %s"
        name (EcIdent.name x) (EcIdent.name id)))
    ms.mis_params

(* -------------------------------------------------------------------- *)
let generalize_modtype to_gen prefix (name, ms) =
  match ms.tms_loca with
  | `Local -> to_gen, None
  | `Global ->
    let ms = EcSubst.subst_top_modsig to_gen.tg_subst ms in
    check_modtype_params to_gen.tg_env.sc_env to_gen.tg_params.idxvars
      name ms.tms_sig;
    let extras = ref Msym.empty in
    let for1 (Tys_function fs) =
      let extra = generalize_extra_idx to_gen (funsig_fv Mid.empty fs) in
      if not (List.is_empty extra) then
        extras := Msym.add fs.fs_name (tindex_of_ids extra) !extras;
      let fs =
        match rename_iparams extra fs.fs_iparams with
        | None -> fs
        | Some (s, iparams) ->
          { (EcSubst.subst_funsig s fs) with fs_iparams = iparams } in
      Tys_function { fs with fs_iparams = extra @ fs.fs_iparams } in
    let mis_body = List.map for1 ms.tms_sig.mis_body in
    let ms = { ms with tms_sig = { ms.tms_sig with mis_body } } in
    let tg_subst =
      EcSubst.add_xfext_modtype to_gen.tg_subst (pqname prefix name) !extras in
    { to_gen with tg_subst }, Some (Th_modtype (name, ms))

(* -------------------------------------------------------------------- *)
(* Generalize the module expression [me], at path [self] in the
   top-level module [top] ([sub] is the path of [self] in [top]).
   [target] is the module that [me] is an alias of, if any.  Returns
   the substitution extended with the generalized procedures. *)
let rec generalize_module_expr
  (to_gen : to_gen) (bodyidx : xpath list ref) (s : EcSubst.subst)
  ~(top : mpath) ~(sub : symbol list) ~(self : mpath)
  ~(target : mpath option) (me : module_expr)
=
  let env  = to_gen.tg_env.sc_env in
  let idxs = to_gen.tg_params.idxvars in

  (* The procedures of the functor parameters have the extra indices
     of their module type. *)
  let me_params =
    List.map (fun (a, aty) -> (a, EcSubst.subst_modtype s aty)) me.me_params in
  let s =
    List.fold_left
      (fun s (a, aty) -> EcSubst.bind_xfext_local s a aty)
      s me_params in

  let target =
    match me.me_body with
    | ME_Alias (_, mp) -> Some (EcSubst.subst_mpath s mp)
    | _ -> target in

  let gen_item (s : EcSubst.subst) (item : module_item) =
    match item with
    | MI_Variable v ->
      let v = { v with v_type = EcSubst.subst_ty s v.v_type } in
      check_global env idxs top sub v;
      (s, MI_Variable v)

    | MI_Module me ->
      let s, me =
        generalize_module_expr to_gen bodyidx s
          ~top ~sub:(sub @ [me.me_name]) ~self:(mqname self me.me_name)
          ~target:(omap (fun t -> mqname t me.me_name) target) me in
      (s, MI_Module me)

    | MI_Function f ->
      let f = EcSubst.subst_function s f in
      let extra =
        match target, f.f_def with
        | Some t, _ ->
          ids_of_tindex (EcSubst.xfext_proc s (xpath t f.f_name))
        | None, FBalias xp ->
          ids_of_tindex (EcSubst.xfext_proc s xp)
        | None, _ ->
          generalize_extra_idx to_gen (function_fv f) in
      let sigidx = generalize_extra_idx to_gen (funsig_fv Mid.empty f.f_sig) in
      let xp = xpath self f.f_name in
      if not (List.equal EcIdent.id_equal extra sigidx) then
        bodyidx := xp :: !bodyidx;
      let f =
        match rename_iparams extra f.f_sig.fs_iparams with
        | None -> f
        | Some (s, iparams) ->
          let f = EcSubst.subst_function s f in
          { f with f_sig = { f.f_sig with fs_iparams = iparams } } in
      let f_sig = { f.f_sig with fs_iparams = extra @ f.f_sig.fs_iparams } in
      let s = EcSubst.add_xfext_proc s xp (tindex_of_ids extra) in
      (s, MI_Function { f with f_sig })
  in

  let s, me_body, me_comps =
    match me.me_body with
    | ME_Structure st ->
      let s, items = List.fold_left_map gen_item s st.ms_body in
      (s, ME_Structure { ms_body = items }, items)
    | ME_Alias (arity, _) ->
      let s, comps = List.fold_left_map gen_item s me.me_comps in
      (s, ME_Alias (arity, oget target), comps)
    | ME_Decl _ ->
      assert false in

  (* The signature of the module: the one of its generalized procedures. *)
  let me_sig_body =
    let for1 (Tys_function fs) =
      let fs' =
        List.opick (function
          | MI_Function f when f.f_name = fs.fs_name ->
            Some { f.f_sig with fs_name = fs.fs_name }
          | _ -> None) me_comps in
      Tys_function (ofdfl (fun () -> EcSubst.subst_funsig s fs) fs') in
    List.map for1 me.me_sig_body in

  let me =
    { me_name     = me.me_name;
      me_params;
      me_body;
      me_comps;
      me_sig_body;
      me_oinfos   = EcSubst.subst_oracle_infos s me.me_oinfos; } in

  (s, me)

let generalize_module_expr to_gen ~top me =
  let bodyidx = ref [] in
  let s, me =
    generalize_module_expr to_gen bodyidx to_gen.tg_subst
      ~top ~sub:[] ~self:top ~target:None me in
  let tg_bodyidx =
    List.fold_left (fun sx xp -> Sx.add xp sx) to_gen.tg_bodyidx !bodyidx in
  ({ to_gen with tg_subst = s; tg_bodyidx; }, me)

let generalize_module to_gen prefix me =
  match me.tme_loca with
  | `Local -> to_gen, None

  | `Global -> begin
    let top = EcPath.mpath_crt (EcPath.pqname prefix me.tme_expr.me_name) [] None in

    let generalize () =
      let to_gen, tme_expr = generalize_module_expr to_gen ~top me.tme_expr in
      to_gen, Some (Th_module { me with tme_expr }) in

    match me.tme_expr.me_body with
    | ME_Alias (_, mp) -> begin
      let mp = EcSubst.subst_mpath to_gen.tg_subst mp in
      let bds = to_gen.tg_binds in
      let bds = List.filter_map (function Binding (m, GTmodty _) -> Some m | _ -> None) bds in
      let bds = Sid.of_list bds in

      let exception Inline in

      let check_gen (x : cbarg) =
        match x with
        | `Module { m_top = `Local x } ->
          if Sid.mem x bds then raise Inline
        | _ -> () in

      try
        on_mp (aenv_of to_gen.tg_env check_gen) mp;
        generalize ()

      with Inline ->
        let to_gen = { to_gen with tg_subst =
          EcSubst.add_moddef ~src:top ~dst:mp to_gen.tg_subst } in
        to_gen, None
    end

    | _ ->
      (* FIXME section: we can generalize declare module *)
      generalize ()
  end

  | `Declare -> assert false (* should be a LC_decl_mod *)

(* -------------------------------------------------------------------- *)
(* A functor applied to concrete modules: each procedure of the module
   type of a parameter and the corresponding procedure of the argument
   must have the same extra indices.  When the module type of the
   parameters is not known (a quantified functor), the argument must
   have no procedure that depends on a declared index through its body
   only. *)
let check_mod_app (to_gen : to_gen) (mp : mpath) =
  let env  = to_gen.tg_env.sc_env in
  let idxs = to_gen.tg_params.idxvars in
  let ppe  = EcPrinting.PPEnv.ofenv env in

  let pp_mod fmt (mp : mpath) =
    let ppe =
      match mp.m_top with
      | `Local id when not (EcEnv.Mod.is_declared id env) ->
        EcPrinting.PPEnv.add_locals ppe [id]
      | _ -> ppe in
    EcPrinting.pp_topmod ppe fmt mp in

  let fct = m_functor mp in

  let params =
    match mp.m_top with
    | `Concrete _ ->
      EcEnv.Mod.by_mpath_opt fct env
      |> omap (fun (me, _) -> me.me_params)
    | `Local id ->
      List.opick (function
        | Binding (x, GTmodty (mty, _)) when EcIdent.id_equal x id ->
          Some mty.mt_params
        | _ -> None) to_gen.tg_binds in

  let check1 (param : (EcIdent.t * module_type) option) (arg : mpath) =
    if EcPath.is_concrete arg then
      match param with
      | Some (_, aty) ->
        let sig_ = EcEnv.ModTy.sig_of_mt env aty in
        List.iter (fun (Tys_function fs) ->
          let tidx = generalize_extra_idx to_gen (funsig_fv Mid.empty fs) in
          let xp = xpath arg fs.fs_name in
          let aidx = ids_of_tindex (EcSubst.xfext_proc to_gen.tg_subst xp) in
          if not (List.equal EcIdent.id_equal tidx aidx) then
            let id =
              List.find
                (fun x -> not (List.mem x tidx) || not (List.mem x aidx))
                idxs in
            hierror "%a cannot be applied to %a: the procedure %a \
                     depends on the declared index %s, the procedure %s \
                     of the module type %a %s"
              pp_mod fct pp_mod arg (EcPrinting.pp_funname ppe) xp
              (EcIdent.name id) fs.fs_name
              (EcPrinting.pp_modtype1 ppe) aty
              (if List.mem id tidx then "too" else "does not"))
          sig_.mis_body

      | None ->
        let key =
          match arg.m_top with
          | `Concrete (p, sub) -> mpath_crt p [] sub
          | `Local _ -> assert false in
        Sx.iter (fun xp ->
          if EcPath.m_equal xp.x_top key then
            let aidx = ids_of_tindex (EcSubst.xfext_proc to_gen.tg_subst xp) in
            hierror "%a cannot be applied to %a: the procedure %a \
                     depends on the declared index %s through its body"
              pp_mod fct pp_mod arg (EcPrinting.pp_funname ppe) xp
              (EcIdent.name (List.hd aidx)))
          to_gen.tg_bodyidx in

  if not (List.is_empty mp.m_args) && not (List.is_empty idxs) then
    let params =
      match params with
      | None -> List.map (fun _ -> None) mp.m_args
      | Some params ->
        List.map Option.some (fst (List.takedrop (List.length mp.m_args) params)) in
    if List.length params = List.length mp.m_args then
      List.iter2 check1 params mp.m_args

(* Check the functor applications of a generalized item. *)
let check_mod_apps (to_gen : to_gen) (item : theory_item_r) =
  if not (List.is_empty to_gen.tg_params.idxvars) then
    let aenv =
      mkaenv ~app:(check_mod_app to_gen)
        to_gen.tg_env.sc_env (fun _ -> ()) in
    match item with
    | Th_module me        -> on_module aenv me.tme_expr
    | Th_axiom (_, ax)    -> on_axiom aenv ax
    | Th_operator (_, op) -> on_opdecl aenv op
    | Th_modtype (_, ms)  -> on_modsig aenv ms.tms_sig
    | _ -> ()

let generalize_export to_gen (p,lc) =
  if lc = `Local || to_clear to_gen (`Th p) then to_gen, None
  else to_gen, Some (Th_export (p,lc))

let generalize_instance to_gen (ty,tci, lc) =
  if lc = `Local then to_gen, None
  (* FIXME: be sure that we have no dep to declare or local,
     or fix this code *)
  else
    (* Generalize the instance over the section's declared indices that its
       carrier depends on, e.g. a ring registered in-section over
       [word<:n+1>] becomes an [{n}]-parametric instance. (Type-variable
       polymorphism of instances stays forbidden; only indices generalize.) *)
    let idxfv = ty_idx_fv Mid.empty (snd ty) in
    let extra_i = generalize_extra_idx to_gen idxfv in
    let params = fst ty in
    let ty = ({ params with idxvars = extra_i @ params.idxvars }, snd ty) in
    to_gen, Some (Th_instance (ty,tci,lc))

let generalize_baserw to_gen prefix (s,lc) =
  if lc = `Local then
    add_clear to_gen (`Baserw (pqname prefix s)), None
  else to_gen, Some (Th_baserw (s,lc))

let generalize_addrw to_gen (p, ps, lc) =
  if lc = `Local || to_clear to_gen (`Baserw p) then
    to_gen, None
  else
    let ps = List.filter (fun p -> to_keep to_gen (`Ax p)) ps in
    if ps = [] then to_gen, None
    else to_gen, Some (Th_addrw (p, ps, lc))

let generalize_reduction to_gen _rl = to_gen, None

let generalize_auto to_gen auto_rl =
  if auto_rl.locality = `Local then
    to_gen, None
  else
    let axioms =
      List.filter (fun (p, _) -> to_keep to_gen (`Ax p)) auto_rl.axioms in
    if List.is_empty axioms then
      to_gen, None
    else
      to_gen, Some (Th_auto {auto_rl with axioms})

let generalize_crbinding (to_gen : to_gen) ((bd, lc) : crbinding * is_local) =
  (* FIXME PY: not complete? *)
  let bd = EcSubst.subst_crbinding to_gen.tg_subst bd in
  let item =
    if lc = `Local then None else Some (Th_crbinding (bd, lc))
  in to_gen, item

(* --------------------------------------------------------------- *)
let get_locality scenv = scenv.sc_loca

let id_lc = function
  | `Global -> `Global
  | `Local -> `Local

let set_lc lc = function
  | `Global | `Local -> id_lc lc
  | l -> l

let rec set_lc_item lc_override item =
  let lcitem =
    match item.ti_item with
    | Th_type         (s,ty) -> Th_type      (s, { ty with tyd_loca = set_lc lc_override ty.tyd_loca })
    | Th_operator     (s,op) -> Th_operator  (s, { op with op_loca  = set_lc lc_override op.op_loca   })
    | Th_axiom        (s,ax) -> Th_axiom     (s, { ax with ax_loca  = set_lc lc_override ax.ax_loca   })
    | Th_modtype      (s,ms) -> Th_modtype   (s, { ms with tms_loca = set_lc lc_override ms.tms_loca  })
    | Th_module          me  -> Th_module        { me with tme_loca = set_lc lc_override me.tme_loca  }
    | Th_theory      (s, th) -> Th_theory    (s, set_local_th lc_override th)
    | Th_export       (p,lc) -> Th_export    (p, set_lc lc_override lc)
    | Th_instance (ty,ti,lc) -> Th_instance  (ty,ti, set_lc lc_override lc)
    | Th_baserw       (s,lc) -> Th_baserw    (s, set_lc lc_override lc)
    | Th_addrw     (p,ps,lc) -> Th_addrw     (p, ps, set_lc lc_override lc)
    | Th_reduction       r   -> Th_reduction r
    | Th_crbinding (bd, lc)  -> Th_crbinding (bd, set_lc lc_override lc)
    | Th_auto       auto_rl  -> Th_auto      {auto_rl with locality=set_lc lc_override auto_rl.locality}
    | Th_alias         alias -> Th_alias     alias

  in { item with ti_item = lcitem }

and set_local_th lc_override th =
  { th with cth_items = List.map (set_lc_item lc_override) th.cth_items;
            cth_loca  = set_lc lc_override th.cth_loca; }

let sc_decl_mod (id,mt) = SC_decl_mod (id,mt)

(* ---------------------------------------------------------------- *)
let is_abstract_ty = function
  | Abstract -> true
  | _        -> false

(*
let rec check_glob_mp_ty s scenv mp =
  let mtop = `Module (mastrip mp) in
  if is_declared scenv mtop then
    hierror "global %s can't depend on declared module" s;
  if is_local scenv mtop then
    hierror "global %s can't depend on local module" s;
  List.iter (check_glob_mp_ty s scenv) mp.m_args

let rec check_glob_mp scenv mp =
  let mtop = `Module (mastrip mp) in
  if is_local scenv mtop then
    hierror "global definition can't depend on local module";
  List.iter (check_glob_mp scenv) mp.m_args
 *)

let check s scenv who b =
  if not b then
    hierror "%a %s" (pp_lc_cbarg scenv.sc_env) who s

let check_section scenv who =
  check "is only allowed in section" scenv who (scenv.sc_insec)

let check_polymorph scenv who (typarams : ty_params) =
  check "cannot be polymorphic" scenv who (typarams.tyvars = [] && typarams.idxvars = [])

let check_abstract = check "should be abstract"

type can_depend = {
    d_ty    : locality list;
    d_op    : locality list;
    d_ax    : locality list;
    d_sc    : locality list;
    d_mod   : locality list;
    d_modty : locality list;
    d_tc    : locality list;
  }

let cd_glob =
  { d_ty    = [`Global];
    d_op    = [`Global];
    d_ax    = [`Global];
    d_sc    = [`Global];
    d_mod   = [`Global];
    d_modty = [`Global];
    d_tc    = [`Global];
  }

let can_depend (cd : can_depend) (who : cbarg) =
  match who with
  | `Type       _ -> cd.d_ty
  | `Op         _ -> cd.d_op
  | `Ax         _ -> cd.d_ax
  | `Module     _ -> cd.d_mod
  | `ModuleType _ -> cd.d_modty
  | `Typeclass  _ -> cd.d_tc
  | `Instance   _ -> assert false
  | `Crbind     _ -> assert false (* FIXME PY *)

let cb scenv from cd who =
  let env = scenv.sc_env in
  let lc = locality env who in
  let lcs = can_depend cd who in
  if not (List.mem lc lcs) then
    hierror "%a" pp_error { e_env = env;
                            e_who = from;
                            e_dep = (lc, who); }

(* FIXME section: check all callback.
   Did we need a different callback for type and expr/form *)
let check_tyd scenv prefix name tyd =
  let path = EcPath.pqname prefix name in
  let from = tyd.tyd_loca, `Type path in
  match tyd.tyd_loca with
  | `Local -> check_section scenv from
  | `Declare ->
    check_section scenv from;
    check_polymorph scenv from tyd.tyd_params;
    check_abstract scenv from (is_abstract_ty tyd.tyd_type)
  | `Global ->
    let cd = {
        d_ty    = [`Declare; `Global];
        d_op    = [`Global];
        d_ax    = [];
        d_sc    = [];
        d_mod   = [`Global];
        d_modty = [];
        d_tc    = [`Global];
      } in
    on_tydecl (aenv_of scenv (cb scenv from cd)) tyd

let is_abstract_op op =
  match op.op_kind with
  | OB_oper None | OB_pred None -> true
  | _ -> false

let check_op scenv prefix name op =
  let path = EcPath.pqname prefix name in
  let from = op.op_loca, `Op path in
  match op.op_loca with
  | `Local -> check_section scenv from
  | `Declare ->
    check_section scenv from;
    check_polymorph scenv from op.op_tparams;
    check_abstract scenv from (is_abstract_op op);
    (* The call back is used only for the type *)
    let cd = {
        d_ty    = [`Declare; `Global];
        d_op    = [`Declare; `Global];
        d_ax    = [];
        d_sc    = [];
        d_mod   = [`Declare; `Global];
        d_modty = [];
        d_tc    = [`Global];
      } in
    on_opdecl (aenv_of scenv (cb scenv from cd)) op

  | `Global ->
    let cd = {
        d_ty    = [`Declare; `Global];
        d_op    = [`Declare; `Global];
        d_ax    = [];
        d_sc    = [];
        d_mod   = [`Global];
        d_modty = [];
        d_tc    = [`Global];
      } in
    on_opdecl (aenv_of scenv (cb scenv from cd)) op

let is_inth scenv =
  match scenv.sc_name with
  | Th _ -> true
  | _    -> false

let check_ax (scenv : scenv) (prefix : path) (name : symbol) (ax : axiom) =
  let path = EcPath.pqname prefix name in
  let from = ax.ax_loca, `Ax path in
  let cd = {
      d_ty    = [`Declare; `Global];
      d_op    = [`Declare; `Global];
      d_ax    = [];
      d_sc    = [];
      d_mod   = [`Declare; `Global];
      d_modty = [`Global];
      d_tc    = [`Global];
    } in
  let doit = on_axiom (aenv_of scenv (cb scenv from cd)) in
  let error b s1 s =
    if b then hierror "%s %a %s" s1 (pp_axname scenv) path s in

  match ax.ax_loca with
  | `Local ->
    check_section scenv from;
    error (is_axiom ax.ax_kind && not scenv.sc_abstr) "axiom" "cannot be local"

  | `Declare ->
    check_section scenv from;
    check_polymorph scenv from ax.ax_tparams;
    error (is_lemma ax.ax_kind) "declare lemma" "is not allowed";
    doit ax

  | `Global ->
    if scenv.sc_insec then
      begin
        (* FIXME section: is it the correct way to do a warning *)
        if is_axiom ax.ax_kind then
           EcEnv.notify ~immediate:true scenv.sc_env `Warning
             "global axiom %a in section" (pp_axname scenv) path;
        doit ax
      end

let check_modtype scenv prefix name ms =
  let path = pqname prefix name in
  let from = ((ms.tms_loca :> locality), `ModuleType path) in
  match ms.tms_loca with
  | `Local -> check_section scenv from
  | `Global ->
    if scenv.sc_insec then begin
      on_modsig (aenv_of scenv (cb scenv from cd_glob)) ms.tms_sig;
      check_modtype_params scenv.sc_env
        (EcEnv.declared_indices scenv.sc_env) name ms.tms_sig
    end


let check_module scenv prefix tme =
  let me = tme.tme_expr in
  let path = pqname prefix me.me_name in
  let from = ((tme.tme_loca :> locality), `Module (mpath_crt path [] None)) in
  match tme.tme_loca with
  | `Local -> check_section scenv from
  | `Global ->
    if scenv.sc_insec then begin
      let isalias = EcModules.is_me_body_alias tme.tme_expr.me_body in
      let cd =
        { d_ty    = [`Global];
          d_op    = [`Global];
          d_ax    = [];
          d_sc    = [];
          d_mod   = [`Global] @ (if isalias then [`Declare] else []);
          d_modty = [`Global];
          d_tc    = [`Global];
        } in
      on_module (aenv_of scenv (cb scenv from cd)) me;
      check_globals scenv.sc_env
        (EcEnv.declared_indices scenv.sc_env) (snd from |> function
          | `Module mp -> mp | _ -> assert false) [] me
    end
  | `Declare -> (* Should be SC_decl_mod ... *)
    assert false

let check_typeclass scenv prefix name tc =
  let path = pqname prefix name in
  let from = ((tc.tc_loca :> locality), `Typeclass path) in
  if tc.tc_loca = `Local then check_section scenv from
  else
    on_typeclass (aenv_of scenv (cb scenv from cd_glob)) tc

let check_instance scenv ty tci lc =
  let from = (lc :> locality), `Instance tci in
  if lc = `Local then check_section scenv from
  else
    if scenv.sc_insec then
      match tci with
      | `Ring _ | `Field _ ->
        on_instance (aenv_of scenv (cb scenv from cd_glob) )ty tci
      | `General _ ->
        let cd = { cd_glob with d_ty = [`Declare; `Global]; } in
        on_instance (aenv_of scenv (cb scenv from cd)) ty tci

let check_crb_bitstring (scenv : scenv) ((bs, lc) : crb_bitstring * is_local) =
  let from = (lc :> locality), `Crbind (CRB_Bitstring bs, lc) in
  if lc = `Local then
    check_section scenv from
  else if scenv.sc_insec then begin
    List.iter (fun p -> cb scenv from cd_glob (`Op p)) [bs.from_; bs.to_];
    cb scenv from cd_glob (`Type bs.type_)
  end

let check_crb_array (scenv : scenv) ((ba, lc) : crb_array * is_local) =
  let from = (lc :> locality), `Crbind (CRB_Array ba, lc) in
  if lc = `Local then
    check_section scenv from
  else if scenv.sc_insec then begin
    List.iter (fun p -> cb scenv from cd_glob (`Op p)) [ba.get; ba.set; ba.tolist; ba.oflist];
    cb scenv from cd_glob (`Type ba.type_)
  end
  
let check_crb_bvoperator (scenv : scenv) ((op, lc) : crb_bvoperator * is_local) =
  let from = (lc :> locality), `Crbind (CRB_BvOperator op, lc) in
  if lc = `Local then
    check_section scenv from
  else if scenv.sc_insec then begin
    cb scenv from cd_glob (`Op op.operator);
    List.iter (fun ty -> cb scenv from cd_glob (`Type ty)) op.types
  end

let check_crb_circuit (scenv : scenv) ((cr, lc) : crb_circuit * is_local) =
  let from = (lc :> locality), `Crbind (CRB_Circuit cr, lc) in
  if lc = `Local then
    check_section scenv from
  else if scenv.sc_insec then
    cb scenv from cd_glob (`Op cr.operator)

let check_crbinding (scenv : scenv) ((crb, lc) : crbinding * is_local) =
  match crb with
  | CRB_Bitstring  bs -> check_crb_bitstring  scenv (bs, lc)
  | CRB_Array      ba -> check_crb_array      scenv (ba, lc)
  | CRB_BvOperator op -> check_crb_bvoperator scenv (op, lc)
  | CRB_Circuit    cr -> check_crb_circuit    scenv (cr, lc)

(* -----------------------------------------------------------*)
let enter_theory (name:symbol) (lc:is_local) (mode:thmode) scenv : scenv =
  if not scenv.sc_insec && lc = `Local then
     hierror "can not start a local theory outside of a section";
  { sc_env   = EcEnv.Theory.enter name scenv.sc_env;
    sc_top   = Some scenv;
    sc_loca  = lc;
    sc_abstr = scenv.sc_abstr || mode = `Abstract;
    sc_insec = scenv.sc_insec;
    sc_name  = Th (name, lc, mode);
    sc_items = [];
    sc_deps  = scenv.sc_deps; }

let exit_theory ?clears ?pempty scenv =
  match scenv.sc_name with
  | Sc _    -> hierror "cannot close a theory containing pending sections"
  | Top     -> hierror "no theory to close"
  | Th (name, lc, mode) ->
    let cth = EcEnv.Theory.close ?clears ?pempty lc mode scenv.sc_env in
    let scenv = { (oget scenv.sc_top) with sc_deps = scenv.sc_deps } in
    name, cth, scenv

(* -----------------------------------------------------------*)
let add_item_ ?(override_locality=None) (item : theory_item) (scenv:scenv) =
  let item = match override_locality, scenv.sc_loca with
    | Some lc, _ | None, (`Local as lc) -> set_lc_item lc item
    | _ -> item
  in
  let env = scenv.sc_env in
  let import = item.ti_import in
  let env =
    match item.ti_item with
    | Th_type    (s,tyd)     -> EcEnv.Ty.bind ~import s tyd env
    | Th_operator (s,op)     -> EcEnv.Op.bind ~import s op env
    | Th_axiom   (s, ax)     -> EcEnv.Ax.bind ~import s ax env
    | Th_modtype (s, ms)     -> EcEnv.ModTy.bind ~import s ms env
    | Th_module       me     -> EcEnv.Mod.bind ~import me.tme_expr.me_name me env
    | Th_export  (p, lc)     -> EcEnv.Theory.export p lc env
    | Th_crbinding (bd, lc)  -> EcEnv.Circuit.bind_crbinding lc bd env
    | Th_theory _            -> assert false
    | Th_instance (tys,i,lc) -> EcEnv.TypeClass.add_instance ~import tys i lc env (*FIXME: import? *)
    | Th_baserw   (s,lc)     -> EcEnv.BaseRw.add ~import s lc env
    | Th_addrw (p,ps,lc)     -> EcEnv.BaseRw.addto ~import p ps lc env
    | Th_auto auto           -> EcEnv.Auto.add
                                  ~import ~level:auto.level ?base:auto.base
                                  auto.axioms auto.locality env
    | Th_alias     (n,p)     -> EcEnv.Theory.alias ~import n p env
    | Th_reduction r         -> EcEnv.Reduction.add ~import r env
  in
  let scenv = { scenv with sc_env = env } in
  let scenv = record_deps (EcEnv.root env) item scenv in
  (item, { scenv with sc_items = SC_th_item item :: scenv.sc_items })

let add_th ~import (cth : EcEnv.Theory.compiled_theory) scenv =
  let env = EcEnv.Theory.bind ~import cth scenv.sc_env in
  let scenv = { scenv with sc_env = env } in
  let scenv =
    record_deps_th (pqname (EcEnv.root env) cth.name) cth.ctheory scenv in
  { scenv with sc_items = SC_th cth :: scenv.sc_items; }

(* -----------------------------------------------------------*)
let rec generalize_th_item (to_gen : to_gen) (prefix : path) (th_item : theory_item) =
  let to_gen, item =
    match th_item.ti_item with
    | Th_crbinding (bd, lc) -> generalize_crbinding to_gen (bd, lc)
    | Th_type tydecl     -> generalize_tydecl to_gen prefix tydecl
    | Th_operator opdecl -> generalize_opdecl to_gen prefix opdecl
    | Th_axiom  ax       -> generalize_axiom  to_gen prefix ax
    | Th_modtype ms      -> generalize_modtype to_gen prefix ms
    | Th_module me       -> generalize_module  to_gen prefix me
    | Th_theory th       -> (generalize_ctheory to_gen prefix th, None)
    | Th_export (p,lc)   -> generalize_export to_gen (p,lc)
    | Th_instance (ty,i,lc) -> generalize_instance to_gen (ty,i,lc)
    | Th_baserw (s,lc)   -> generalize_baserw to_gen prefix (s,lc)
    | Th_addrw (p,ps,lc) -> generalize_addrw to_gen (p, ps, lc)
    | Th_reduction rl    -> generalize_reduction to_gen rl
    | Th_auto hints      -> generalize_auto to_gen hints
    | Th_alias _         -> (to_gen, None) (* FIXME:ALIAS *)
  in

  oiter (check_mod_apps to_gen) item;

  let scenv =
    item |> Option.fold ~none:to_gen.tg_env ~some:(fun item ->
      let item = { ti_import = th_item.ti_import; ti_item = item; } in
      add_item_ item to_gen.tg_env |> snd
    )
  in

  { to_gen with tg_env = scenv }

and generalize_ctheory
  (genenv      : to_gen)
  (prefix      : path)
  ((name, cth) : symbol * ctheory)
: to_gen
=
  let path = pqname prefix name in

  if cth.cth_mode = `Abstract && cth.cth_loca = `Local then
    add_clear genenv (`Th path)
  else
    let scenv = enter_theory name `Global cth.cth_mode genenv.tg_env in
    let genenv_thy = List.fold_left
      (fun x -> generalize_th_item x path)
      { genenv with tg_env = scenv } cth.cth_items in

    let _, compiled, _ = exit_theory genenv_thy.tg_env in

    match compiled with
    | None ->
      { genenv_thy with tg_env = genenv.tg_env }
    | Some compiled when List.is_empty compiled.ctheory.cth_items ->
      { genenv_thy with tg_env = genenv.tg_env }
    | Some compiled ->
      let scenv = add_th ~import:true compiled genenv.tg_env in
      { genenv_thy with tg_env = scenv; }

and generalize_lc_item (genenv : to_gen) (prefix : path) (item : sc_item) =
  match item with
  | SC_decl_mod (id, modty) ->
    check_declared_mod genenv.tg_env.sc_env genenv.tg_params.idxvars id modty;
    add_declared_mod genenv id modty
  | SC_decl_idx id ->
    add_declared_idx genenv id
  | SC_th_item th_item ->
    generalize_th_item genenv prefix th_item
  | SC_th cth ->
    generalize_ctheory genenv prefix (cth.name, cth.ctheory)

and generalize_lc_items (genenv : to_gen) (prefix : path) (items : sc_item list) =
  List.fold_left
    (fun genenv item ->
      generalize_lc_item genenv prefix item)
    genenv items

let genenv_of_scenv (scenv : scenv) : to_gen =
  { tg_env    = Option.get (scenv.sc_top)
  ; tg_params = { idxvars = []; tyvars = [] }
  ; tg_binds  = []
  ; tg_subst  = EcSubst.empty
  ; tg_clear  = empty_locals
  ; tg_bodyidx = Sx.empty }

let generalize_lc_items scenv  =
  let togen =
    generalize_lc_items
      (genenv_of_scenv scenv)
      (EcEnv.root scenv.sc_env)
      (List.rev scenv.sc_items)
  in togen.tg_env

(* -----------------------------------------------------------*)
let import p scenv =
  { scenv with sc_env = EcEnv.Theory.import p scenv.sc_env }

(* [hint simplify disable / enable]: no theory item, never exported *)
let disable_reduction ?base (lemmas : EcPath.path list) scenv =
  { scenv with sc_env = EcEnv.Reduction.disable ?base lemmas scenv.sc_env }

let enable_reduction ?base (lemmas : EcPath.path list) scenv =
  { scenv with sc_env = EcEnv.Reduction.enable ?base lemmas scenv.sc_env }

let import_vars m scenv =
  { scenv with
    sc_env = EcEnv.Mod.import_vars scenv.sc_env m }

let require (cth : EcEnv.Theory.compiled_theory) (scenv : scenv) =
  (* FIXME section *)
  if scenv.sc_insec then hierror "cannot use `require' in sections";
  { scenv with sc_env = EcEnv.Theory.require cth scenv.sc_env }

let astop scenv =
  if scenv.sc_insec then hierror "can not require inside a section";
  { scenv with sc_env = EcEnv.astop scenv.sc_env }

(* -----------------------------------------------------------*)
let check_item scenv item =
  let prefix = EcEnv.root scenv.sc_env in
  match item.ti_item with
  | Th_type     (s,tyd) -> check_tyd scenv prefix s tyd
  | Th_operator  (s,op) -> check_op  scenv prefix s op
  | Th_axiom    (s, ax) -> check_ax  scenv prefix s ax
  | Th_modtype  (s, ms) -> check_modtype scenv prefix s ms
  | Th_module        me -> check_module  scenv prefix me
  | Th_export   (_, lc) -> assert (lc = `Global || scenv.sc_insec);
  | Th_instance  (ty,tci,lc) -> check_instance scenv ty tci lc
  | Th_baserw (_,lc) ->
    if (lc = `Local && not scenv.sc_insec) then
      hierror "local base rewrite can only be declared inside section";
  | Th_addrw (_,_,lc) ->
    if (lc = `Local && not scenv.sc_insec) then
      hierror "local hint rewrite can only be declared inside section";
  | Th_auto { locality } ->
    if (locality = `Local && not scenv.sc_insec) then
      hierror "local hint can only be declared inside section";
  | Th_reduction _ -> () (* FIXME PY *)
  | Th_crbinding (crb, lc) -> check_crbinding scenv (crb, lc)
  | Th_theory  _   -> assert false
  | Th_alias _     -> () (* FIXME:ALIAS *)

let rec add_item ?(override_locality=None) (item : theory_item) (scenv : scenv) =
  let item, scenv1 = add_item_ ~override_locality item scenv in
  begin match item.ti_item with
  | Th_theory (s,cth) ->
    if cth.cth_loca = `Local && not scenv.sc_insec then
      hierror "local theory %a can only be used inside section"
        (pp_thname scenv1) (pqname (EcEnv.root scenv.sc_env) s);
    let scenv = enter_theory s cth.cth_loca cth.cth_mode scenv in
    ignore (add_items cth.cth_items scenv)
  | _ -> check_item scenv1 item
  end;
  scenv1

and add_items (items : theory) (scenv : scenv) =
  let add scenv item = add_item item scenv in
  List.fold_left add scenv items

let add_decl_mod id mt scenv =
  match scenv.sc_name with
  | Th _ | Top ->
    hierror "declare module are only allowed inside section"
  | Sc _ ->
    let cd = {
      d_ty    = [`Global];
      d_op    = [`Global];
      d_ax    = [];
      d_sc    = [];
      d_mod   = [`Declare; `Global];
      d_modty = [`Global];
      d_tc    = [`Global];
    } in
    let from = `Declare, `Module (mpath_abs id []) in
    on_mty_mr (aenv_of scenv (cb scenv from cd)) mt;
    check_declared_mod scenv.sc_env (EcEnv.declared_indices scenv.sc_env) id mt;
    { scenv with
      sc_env = EcEnv.Mod.declare_local id mt scenv.sc_env;
      sc_items = SC_decl_mod (id, mt) :: scenv.sc_items }

let add_decl_index id scenv =
  match scenv.sc_name with
  | Th _ | Top ->
    hierror "declare index is only allowed inside a section"
  | Sc _ ->
    let env = EcEnv.push_declared_index id scenv.sc_env in
    let env = EcEnv.Var.bind_local id EcTypes.tint env in
    { scenv with
      sc_env   = env;
      sc_items = SC_decl_idx id :: scenv.sc_items }

(* -----------------------------------------------------------*)
let enter_section (name : symbol option) (scenv : scenv) =
  { sc_env = scenv.sc_env;
    sc_top = Some scenv;
    sc_loca = `Global;
    sc_name = Sc name;
    sc_insec = true;
    sc_abstr = false;
    sc_items = [];
    sc_deps  = scenv.sc_deps; }

let exit_section (name : symbol option) (scenv : scenv) =
  match scenv.sc_name with
  | Top  ->
    hierror "no section to close"
  | Th _ ->
    hierror "cannot close a section containing pending theories"
  | Sc sname ->
    let get = odfl "<empty>" in
    if sname <> name then
      hierror "expecting [%s], not [%s]" (get sname) (get name);
    generalize_lc_items scenv
