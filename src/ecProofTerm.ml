(* -------------------------------------------------------------------- *)
open EcUtils
open EcLocation
open EcParsetree
open EcIdent
open EcAst
open EcTypes
open EcFol
open EcEnv
open EcMatching
open EcCoreGoal

module L  = EcLocation
module PT = EcProofTyping

(* -------------------------------------------------------------------- *)
type pt_env = {
  pte_pe : proofenv;
  pte_hy : LDecl.hyps;
  pte_ue : EcUnify.unienv;
  pte_ev : EcMatching.mevmap ref;
  (* Idxvars opened by [pt_of_uglobal_r] live in two namespaces
     simultaneously: the lemma's body references them in tindex
     positions (substituted via [fs_idx] to a fresh [TIUnivar]) and
     in formula positions as int-typed [Flocal]. The tindex side
     resolves through the unifier; the formula side does not, so
     [concretize] would leave dangling [Flocal n_lem] nodes. We
     record the (lemma idxvar ident, fresh tindex univar) pairs
     here so [concretize_env] can synthesise the missing form
     bindings once the tindex univar is resolved. *)
  pte_idx_link : (EcIdent.t * EcUid.uid) list ref;
  pte_lc : EcEnv.simplify_context;  (* proof-local simplify context *)
}

type pt_ev = {
  ptev_env : pt_env;
  ptev_pt  : proofterm;
  ptev_ax  : form;
}

type pt_ev_arg = {
  ptea_env : pt_env;
  ptea_arg : pt_ev_arg_r;
}

and pt_ev_arg_r =
| PVAFormula of EcFol.form
| PVAMemory  of EcMemory.memory
| PVAModule  of (EcPath.mpath * EcModules.module_sig)
| PVASub     of pt_ev

(* -------------------------------------------------------------------- *)
type apperror =
  | AE_WrongArgKind of (argkind * argkind)
  | AE_CannotInfer
  | AE_CannotInferMod
  | AE_NotFunctional
  | AE_InvalidArgForm     of invalid_arg_form
  | AE_InvalidArgMod      of EcTyping.tymod_cnv_failure
  | AE_InvalidArgProof    of (form * form)
  | AE_InvalidArgModRestr of EcTyping.restriction_error

and argkind = [`Form | `Mem | `Mod | `PTerm]

and invalid_arg_form =
  | IAF_Mismatch of (ty * ty)
  | IAF_TyError of env * EcTyping.tyerror

type pterror = (LDecl.hyps * EcUnify.unienv * EcMatching.mevmap) * apperror

exception ProofTermError of pterror

(* -------------------------------------------------------------------- *)
let argkind_of_parg arg : argkind option =
  match arg with
  | EA_mod    _ -> Some `Mod
  | EA_mem    _ -> Some `Mem
  | EA_form   _ -> Some `Form
  | EA_proof  _ -> Some `PTerm
  | EA_tactic _ -> Some `PTerm
  | EA_none     -> None

(* -------------------------------------------------------------------- *)
let argkind_of_ptarg arg : argkind =
  match arg with
  | PVAFormula _ -> `Form
  | PVAMemory  _ -> `Mem
  | PVAModule  _ -> `Mod
  | PVASub     _ -> `PTerm

(* -------------------------------------------------------------------- *)
let ptenv ?(simpl = EcEnv.SimplifyContext.empty) pe hyps (ue, ev) =
  { pte_pe = pe;
    pte_hy = hyps;
    pte_ue = EcUnify.UniEnv.copy ue;
    pte_ev = ref ev;
    pte_idx_link = ref [];
    pte_lc = simpl; }

(* -------------------------------------------------------------------- *)
let copy pe =
  let cp = ptenv ~simpl:pe.pte_lc pe.pte_pe pe.pte_hy (pe.pte_ue, !(pe.pte_ev)) in
  cp.pte_idx_link := !(pe.pte_idx_link);
  cp

(* -------------------------------------------------------------------- *)
let ptenv_of_penv ?(simpl = EcEnv.SimplifyContext.empty) (hyps : LDecl.hyps) (pe : proofenv) =
  { pte_pe = pe;
    pte_hy = hyps;
    pte_ue = PT.unienv_of_hyps hyps;
    pte_ev = ref EcMatching.MEV.empty;
    pte_idx_link = ref [];
    pte_lc = simpl; }

(* -------------------------------------------------------------------- *)
let rec get_head_symbol (pt : pt_env) (f : form) =
  match f_node f with
  | Flocal x -> begin
      match MEV.get x `Form !(pt.pte_ev) with
      | Some (`Set (`Form f)) -> get_head_symbol pt f
      | _ -> f
    end
  | _ -> f

(* -------------------------------------------------------------------- *)
(* Bridge bound form-evars and tindex univars in [pte_idx_link]:

   - If the form-evar [fresh] got bound to a form that projects into a
     [tindex] (e.g. [Flocal m_lem]), resolve the tindex univar [u]
     accordingly so [closed ue] succeeds.
   - If the tindex univar [u] got resolved to a [TIVar tid] / [TIConst k]
     by index unification (e.g. via [word<:?u> = word<:m_lem>] in a
     bound-var type), set the form-evar [fresh] to the matching form
     so [MEV.filled] succeeds.

   The matcher binds either side independently; this bridge keeps the
   two namespaces in sync prior to the [can_concretize] check. *)
(* Returns [false] when some link is INCONSISTENT: the matcher bound
   the evar to one index while unification resolved the univar to a
   conflicting one. Callers must treat that as non-concretizable
   (silently preferring either side would instantiate the lemma at an
   index the other namespace disagrees with). *)
let propagate_idx_link (pt : pt_env) : bool =
  (* SOUNDNESS GATE. This is the trust boundary where the matcher's
     binding of a lemma idxvar (as an int [Flocal] evar) enters the
     index world. Indices range over the NATURALS, and the only
     natural-by-construction terms are the goal's own index variables:
     an idxvar evar may be resolved to a [tindex] ONLY when every free
     variable of that index is a declared index variable of the goal.
     Without this, matching [plus : 0 <= n] against [0 <= k] for an
     arbitrary int local [k] would bind [n := k] and let one prove
     [0 <= k] for every [k], hence [false]. *)
  let idxok =
    let ids = (LDecl.tohyps pt.pte_hy).EcBaseLogic.h_tvar.EcDecl.idxvars in
    let ids = List.fold_right EcIdent.Sid.add ids EcIdent.Sid.empty in
    fun (ti : EcAst.tindex) ->
      EcIdent.Mid.for_all
        (fun id _ -> EcIdent.Sid.mem id ids)
        (EcAst.tindex_fv ti)
  in
  let ok = ref true in
  List.iter (fun (fresh, u) ->
    let fresh_set =
      match EcMatching.MEV.get fresh `Form !(pt.pte_ev) with
      | Some (`Set (`Form _)) -> true
      | _ -> false
    in
    (* Chase assignment chains: [?u := ?v] with [?v := 5] must read
       as resolved-to-5, and compound assignments count as resolved
       once univar-free. *)
    let u_resolved =
      match EcUnify.UniEnv.repr_tindex pt.pte_ue (EcAst.TIUnivar u) with
      | EcAst.TIUnivar _ -> None
      | ti -> Some ti
    in
    match fresh_set, u_resolved with
    | true, _ ->
        (match EcMatching.MEV.get fresh `Form !(pt.pte_ev) with
         | Some (`Set (`Form f)) ->
             (match EcCoreFol.tindex_of_form f with
              | Some ti when idxok ti ->
                  (try EcUnify.unify_idx (LDecl.toenv pt.pte_hy)
                         pt.pte_ue (EcAst.TIUnivar u) ti
                   with EcUnify.UnificationFailure _ -> ok := false)
              | _ -> ())
         | _ -> ())
    | false, Some ti ->
        (match EcCoreFol.f_of_tindex_opt ti with
         | Some f when EcMatching.MEV.mem fresh `Form !(pt.pte_ev)
                    && not (EcMatching.MEV.isset fresh `Form !(pt.pte_ev)) ->
             pt.pte_ev := EcMatching.MEV.set fresh (`Form f) !(pt.pte_ev)
         | _ -> ())
    | false, None -> ())
    !(pt.pte_idx_link);
  !ok

let can_concretize (pt : pt_env) =
  propagate_idx_link pt
  && EcMatching.can_concretize !(pt.pte_ev) pt.pte_ue

(* -------------------------------------------------------------------- *)
let concretize_env pe =
  let subst = EcMatching.MEV.assubst pe.pte_ue !(pe.pte_ev)
                (LDecl.toenv pe.pte_hy) in
  (* For each (idxvar ident, tindex univar) link recorded by
     [pt_of_uglobal_r]: if the tindex univar resolved to a [TIVar
     concrete] in the unifier, add a form-level binding
     [n_lem -> Flocal concrete] (typed int) so dangling references
     in the lemma's body get resolved alongside the tindex side. *)
  let subst =
    List.fold_left (fun s (id, u) ->
      let ti =
        EcUnify.UniEnv.repr_tindex pe.pte_ue (EcAst.TIUnivar u) in
      match EcCoreFol.f_of_tindex_opt ti with
      | Some f -> EcCoreSubst.Fsubst.f_bind_local s id f
      | None   -> s)
      subst !(pe.pte_idx_link)
  in
  CPTEnv subst

(* -------------------------------------------------------------------- *)
let concretize_e_form_gen (CPTEnv subst) ids f =
  let f = Fsubst.f_subst subst f in
  let ids = List.map (snd_map (Fsubst.gty_subst subst)) ids in
  f_forall ids f

(* -------------------------------------------------------------------- *)
let concretize_e_form cptenv f =
   concretize_e_form_gen cptenv [] f

(* -------------------------------------------------------------------- *)
let rec concretize_e_arg ((CPTEnv subst) as cptenv) arg =
  match arg with
  | PAFormula f        -> PAFormula (Fsubst.f_subst subst f)
  | PAMemory  m        -> PAMemory (Fsubst.m_subst subst m)
  | PAModule  (mp, ms) -> PAModule (mp, ms)
  | PASub     pt       -> PASub (pt |> omap (concretize_e_pt cptenv))


and concretize_e_head ((CPTEnv subst) as cptenv) head =
  match head with
  | PTCut    (f, s)   -> PTCut    (Fsubst.f_subst subst f, s)
  | PTHandle h        -> PTHandle h
  | PTLocal  x        -> PTLocal  x
  | PTGlobal (p, idxs, tys) ->
      PTGlobal (p,
                List.map (EcCoreSubst.tindex_subst subst) idxs,
                List.map (ty_subst subst) tys)
  | PTTerm   pt       -> PTTerm (concretize_e_pt cptenv pt)

and concretize_e_pt ((CPTEnv subst) as cptenv) pt =
  match pt with
  | PTApply { pt_head; pt_args } ->
    PTApply {
      pt_head = concretize_e_head cptenv pt_head;
      pt_args = List.map (concretize_e_arg cptenv) pt_args;
    }

  | PTQuant ((x, ty), pt) ->    (* FIXME: what to do with the binding? *)
    PTQuant ((x, Fsubst.gty_subst subst ty), concretize_e_pt cptenv pt)

(* -------------------------------------------------------------------- *)
let concretize_form pe f =
  concretize_e_form (concretize_env pe) f

(* -------------------------------------------------------------------- *)
let concretize_gen ({ ptev_env = pe } as pt) ids =
  let cptenv = concretize_env pe in
  (concretize_e_pt cptenv pt.ptev_pt,
   concretize_e_form_gen cptenv ids pt.ptev_ax)

(* -------------------------------------------------------------------- *)
let concretize ({ ptev_env = pe } as pt) =
  let (CPTEnv subst) as cptenv = concretize_env pe in
  (concretize_e_pt cptenv pt.ptev_pt, Fsubst.f_subst subst pt.ptev_ax)

(* -------------------------------------------------------------------- *)
let tc_pterm_apperror pte ?loc (kind : apperror) =
  let ue = EcUnify.UniEnv.copy pte.pte_ue in
  let pe = !(pte.pte_ev) in
  let hy = pte.pte_hy in
  tc_error_exn ?loc pte.pte_pe (ProofTermError ((hy, ue, pe), kind))

(* -------------------------------------------------------------------- *)
let pt_of_hyp pf hyps x =
  let ptenv = ptenv_of_penv hyps pf in
  let ax    = LDecl.hyp_by_id x hyps in

  { ptev_env = ptenv;
    ptev_pt  = ptlocal x;
    ptev_ax  = ax; }

(* -------------------------------------------------------------------- *)
let pt_of_hyp_r ptenv x =
  let ax = LDecl.hyp_by_id x ptenv.pte_hy in

  { ptev_env = ptenv;
    ptev_pt  = ptlocal x;
    ptev_ax  = ax; }

(* -------------------------------------------------------------------- *)
let pt_of_global pf hyps p tys =
  let ptenv = ptenv_of_penv hyps pf in
  let ax    = EcEnv.Ax.instantiate p tys (LDecl.toenv hyps) in

  { ptev_env = ptenv;
    ptev_pt  = ptglobal ~tys p;
    ptev_ax  = ax; }

(* -------------------------------------------------------------------- *)
let pt_of_global_r ptenv p tys =
  let env = LDecl.toenv ptenv.pte_hy in
  let ax  = EcEnv.Ax.instantiate p tys env in

  { ptev_env = ptenv;
    ptev_pt  = ptglobal ~tys p;
    ptev_ax  = ax; }

(* -------------------------------------------------------------------- *)
let pt_of_handle_r ptenv hd =
  let g = FApi.get_pregoal_by_id hd ptenv.pte_pe in

  { ptev_env = ptenv;
    ptev_pt  = pthandle hd;
    ptev_ax  = g.g_concl; }

(* -------------------------------------------------------------------- *)
let pt_of_uglobal_r ptenv p =
  let env     = LDecl.toenv ptenv.pte_hy in
  let ax      = oget (EcEnv.Ax.by_path_opt p env) in
  let typ, ax = (ax.EcDecl.ax_tparams, ax.EcDecl.ax_spec) in

  (* FIXME: TC HOOK *)
  let tv  = EcUnify.UniEnv.opentvi ptenv.pte_ue typ None in
  let ix  = EcUnify.UniEnv.openidx ptenv.pte_ue typ None in
  (* Idxvars also appear as int-typed [Flocal] in the body
     (Phase 2). For each idxvar that is REFERENCED as a [Flocal]
     in the body, substitute it to a fresh int evar registered in
     [pte_ev], so the matcher can bind it via term matching against
     the goal's idxvar Flocal. The fresh evar is linked (via
     [pte_idx_link]) to the corresponding tindex univar so
     [concretize_env] keeps the two sides consistent. Idxvars NOT
     referenced as Flocal don't need an evar — leaving one would
     block [can_concretize] with an orphan binding. *)
  let body_fv = EcAst.f_fv ax in
  let loc_subst = ref EcIdent.Mid.empty in
  List.iter (fun id ->
    if EcIdent.Mid.mem id body_fv then
      match EcIdent.Mid.find_opt id ix with
      | Some (EcAst.TIUnivar u) ->
          let fresh = EcIdent.fresh id in
          ptenv.pte_ev :=
            EcMatching.MEV.add fresh `Form !(ptenv.pte_ev);
          ptenv.pte_idx_link := (fresh, u) :: !(ptenv.pte_idx_link);
          loc_subst :=
            EcIdent.Mid.add id (f_local fresh tint) !loc_subst
      | _ -> ())
    typ.idxvars;
  let ax  =
    let fs =
      EcCoreSubst.Fsubst.f_subst_init ~freshen:true ~tv ~idx:ix () in
    let fs =
      EcIdent.Mid.fold
        (fun id f s -> EcCoreSubst.Fsubst.f_bind_local s id f)
        !loc_subst fs in
    EcCoreSubst.Fsubst.f_subst fs ax
  in
  let idxs = List.map (fun a -> EcIdent.Mid.find a ix) typ.idxvars in
  let typ  = List.map (fun a -> EcIdent.Mid.find a tv) typ.tyvars in

  { ptev_env = ptenv;
    ptev_pt  = ptglobal ~idxs ~tys:typ p;
    ptev_ax  = ax; }

(* -------------------------------------------------------------------- *)
let pt_of_uglobal pf hyps p =
  let ptenv = ptenv_of_penv hyps pf in
  pt_of_uglobal_r ptenv p

(* -------------------------------------------------------------------- *)
let get_implicits (hyps : LDecl.hyps) (f : form) : bool list =
  let rec doit acc f =
    match PT.destruct_product hyps f with
    | Some (`Forall (x, GTty _, f)) ->
        doit (`Var x :: acc) f
    | Some (`Forall (_, _, f)) ->
        doit (`Direct false :: acc) f
    | Some (`Imp (_, f)) ->
        doit (`Direct false :: acc) f
    | _ ->
       List.rev_map (function
         | `Var    x -> Mid.mem x f.f_fv
         | `Direct b -> b)
         acc
  in doit [] f

(* -------------------------------------------------------------------- *)
let pattern_form ?name hyps ~ptn subject =
  let dfl () = Printf.sprintf "?%d" (EcUid.unique ()) in

  let x    = EcIdent.create (ofdfl dfl name) in
  let fx   = EcFol.f_local x ptn.f_ty in
  let body =
    Hf.memo_rec 107
      (fun aux f ->
        if   EcReduction.is_alpha_eq hyps f ptn
        then fx
        else f_map (fun ty -> ty) aux f)
      subject
  in (x, body)

(* -------------------------------------------------------------------- *)
let pf_form_match (pt : pt_env) ?mode ~ptn subject =
  let mode = mode |> odfl EcMatching.fmrigid in

  (* conversion during matching sees the proof-local simplify context *)
  let conv_ri =
    { EcReduction.full_compat with EcReduction.user_local = pt.pte_lc } in

  try
    let (ue, ev) =
      EcMatching.f_match_core ~conv_ri mode pt.pte_hy
        (pt.pte_ue, !(pt.pte_ev)) ptn subject
    in
      EcUnify.UniEnv.restore ~dst:pt.pte_ue ~src:ue;
      pt.pte_ev := ev
  with EcMatching.MatchFailure as exn ->
    (* FIXME: should we check for empty inters. with ecmap? *)
    if not mode.fm_conv ||
       not (EcReduction.is_conv ~ri:conv_ri pt.pte_hy ptn subject) then
      raise exn

(* -------------------------------------------------------------------- *)
exception FindOccFailure of [`MatchFailure | `IncompleteMatch]

type occmode = {
  k_keyed : bool;
  k_conv  : bool;
  k_delta : bool;
}

let om_rigid = { k_keyed = true; k_conv = false; k_delta = true; }

let pf_find_occurence
  (pt : pt_env) ?(full = true) ?(rooted = false) ?occmode ~ptn subject
=
  let module E = struct exception MatchFound of form end in

  let occmode = odfl { k_keyed = false; k_conv = true; k_delta = true; } occmode in

  let na = List.length (snd (EcFol.destr_app ptn)) in
  let ho =
    match EcFol.destr_app ptn with
    | { f_node = Flocal x }, _
        when EcMatching.MEV.mem x `Form !(pt.pte_ev)
      -> true

    | _, _ -> false
  in

  let kmatch key tp =
    match key, (fst (destr_app tp)).f_node with
    | `NoKey , _           -> true
    | `Path p, Fop (p', _) -> EcPath.p_equal p p'
    | `Path _, _           -> false
    | `Var  x, Flocal x'   -> id_equal x x'
    | `Var  _, _           -> false
  in

  let keycheck tp key = not occmode.k_keyed || kmatch key tp in

  (* Extract key from pattern *)
  let key =
    match (fst (destr_app ptn)).f_node with
    | Fop (p, _) -> `Path p
    | Flocal x   ->
        if   is_none (EcMatching.MEV.get x `Form !(pt.pte_ev))
        then `Var x
        else `NoKey
    | _ -> `NoKey
  in

  let mode =
    if   key = `NoKey
    then EcMatching.fmrigid
    else EcMatching.fmdelta in

  let mode = { mode with
    fm_conv  = occmode.k_conv;
    fm_delta = mode.fm_delta && occmode.k_delta;
  } in

  let trymatch mode bds tp =
    if not (keycheck tp key) then `Continue else

    let tps =
      match tp.f_node with
      | Fapp (h, hargs) when List.length hargs > na ->
          let (a1, a2) = List.takedrop na hargs in
          let tp' = f_app h a1 (toarrow (List.map f_ty a2) tp.f_ty) in
          if ho then [tp; tp'] else [tp']
      | _ -> [tp]
    in

    try
      tps |> List.iter (fun tp ->
        if Mid.set_disjoint bds tp.f_fv then begin
          try
            pf_form_match ~mode pt ~ptn tp;
            raise (E.MatchFound tp)
          with EcMatching.MatchFailure -> ()
      end);
      raise EcMatching.MatchFailure
    with EcMatching.MatchFailure -> `Continue
  in

  let (ue, pe) = (EcUnify.UniEnv.copy pt.pte_ue, !(pt.pte_ev)) in

  try
    let _ =
      if   rooted
      then ignore (trymatch mode Mid.empty subject)
      else ignore (EcMatching.FPosition.select (trymatch mode) subject)
    in raise (FindOccFailure `MatchFailure)
  with E.MatchFound subf ->
     if full && not (can_concretize pt) then begin
       EcUnify.UniEnv.restore ~dst:pt.pte_ue ~src:ue; pt.pte_ev := pe;
       raise (FindOccFailure `IncompleteMatch)
     end;
     subf

(* -------------------------------------------------------------------- *)
let default_modes = [
  { k_keyed =  true; k_conv = false; k_delta = true; };
  { k_keyed =  true; k_conv =  true; k_delta = true; };
  { k_keyed = false; k_conv =  true; k_delta = true; };
]

let pf_find_occurence_lazy
  (pt : pt_env) ?full ?rooted ?(modes = default_modes) ~ptn subject
=
  let rec doit (modes : occmode list) =
    match modes with
    | [] ->
        assert false
    | [occmode] ->
        (pf_find_occurence ?full ?rooted pt ~occmode ~ptn subject, occmode)
    | occmode :: modes ->
      try  (pf_find_occurence ?full ?rooted pt ~occmode ~ptn subject, occmode)
      with FindOccFailure _ -> doit modes in

  doit modes

(* --------------------------------------------------------------------- *)
let pf_find_occurence (pt : pt_env) ?full ?rooted ?occmode ~ptn subject =
  match occmode with
  | Some occmode ->
      (pf_find_occurence ?full ?rooted pt ~occmode ~ptn subject, occmode)
  | None ->
      pf_find_occurence_lazy ?full ?rooted pt ~ptn subject

(* -------------------------------------------------------------------- *)
let pf_unify (pt : pt_env) ty1 ty2 =
  let ue = EcUnify.UniEnv.copy pt.pte_ue in
  EcUnify.unify (LDecl.toenv pt.pte_hy) ue ty1 ty2;
  EcUnify.UniEnv.restore ~dst:pt.pte_ue ~src:ue

(* -------------------------------------------------------------------- *)
let rec pmsymbol_of_pform fp : pmsymbol option =
  match unloc fp with
  | PFident ({ pl_desc = (nm, x); pl_loc = loc }, _) when EcIo.is_mod_ident x ->
      Some (List.map (fun nm1 -> (mk_loc loc nm1, None)) (nm @ [x]))

  | PFapp ({ pl_desc = PFident ({ pl_desc = (nm, x); pl_loc = loc }, _) },
           [{ pl_desc = PFtuple args; }]) -> begin

    let mod_ = List.map (fun nm1 -> (mk_loc loc nm1, None)) nm in
    let args =
      List.map
        (fun a -> pmsymbol_of_pform a |> omap (mk_loc a.pl_loc))
        args
    in

    match List.exists (fun x -> x = None) args with
    | true  -> None
    | false ->
        let args = List.map (fun a -> oget a) args in
          Some (mod_ @ [mk_loc loc x, Some args])
  end

  | PFtuple [fp] -> pmsymbol_of_pform fp

  | _ -> None

(* ------------------------------------------------------------------ *)
let lookup_named_psymbol (hyps : LDecl.hyps) ~hastyp fp =
  match fp with
  | ([], x) when LDecl.hyp_exists x hyps && not hastyp ->
      let (x, fp) = LDecl.hyp_by_name x hyps in
        Some (`Local x, ({ EcDecl.idxvars = []; tyvars = [] }, fp))

  | _ ->
    match EcEnv.Ax.lookup_opt fp (LDecl.toenv hyps) with
    | Some (p, ({ EcDecl.ax_spec = fp } as ax)) ->
        Some (`Global p, (ax.EcDecl.ax_tparams, fp))
    | _ -> None

(* -------------------------------------------------------------------- *)
(* Try to extract a ffpattern parse-tree from a genpattern parse-tree.
 * This allows to mix proof-terms and formulas/values in tactic
 * arguments. Priority should always been given to ffpattern as it is
 * always possible to force the interpretation of a genpattern as a
 * formula with holes by annotating it with an empty {} occurences
 * selector *)

let ffpattern_of_form hyps fp : ppterm option =
  let rec destr_app fp =
    match unloc fp with
    | PFtuple [fp] -> destr_app fp
    | PFapp (fh, fargs) -> (fh, fargs)
    | _ -> (fp, [])

  and ae_of_form fp =
    match unloc fp with
    | PFhole -> mk_loc fp.pl_loc EA_none
    | _      -> mk_loc fp.pl_loc (EA_form fp)
  in
    match destr_app fp with
    | ({ pl_desc = PFident (p, tya) }, args) ->
        let hastyp = not (EcUtils.is_none tya) in
        if lookup_named_psymbol hyps ~hastyp (unloc p) <> None then
          Some ({ fp_mode = `Implicit;
                  fp_head = FPNamed (p, tya);
                  fp_args = List.map ae_of_form args; })
        else
          None

    | _ -> None

let ffpattern_of_genpattern hyps (ge : genpattern) =
  match ge with
  | `ProofTerm pe     -> Some pe
  | `Form (Some _, _) -> None
  | `Form (None, fp)  -> ffpattern_of_form hyps fp
  | `LetIn _          -> None

(* -------------------------------------------------------------------- *)
let process_named_pterm pe (tvi, fp) =
  let env = LDecl.toenv pe.pte_hy in

  let (p, (typ, ax)) =
    match lookup_named_psymbol pe.pte_hy ~hastyp:(tvi <> None) (unloc fp) with
    | Some (p, ax) -> (p, ax)
    | None -> tc_lookup_error pe.pte_pe `Lemma (unloc fp)
  in

  let tvi =
    Exn.recast_pe pe.pte_pe pe.pte_hy
      (fun () -> omap (EcTyping.transtvi env pe.pte_ue) tvi)
  in

  PT.pf_check_tvi pe.pte_pe typ tvi;

  (* FIXME: TC HOOK *)
  let tv = EcUnify.UniEnv.opentvi pe.pte_ue typ tvi in
  let ix = EcUnify.UniEnv.openidx pe.pte_ue typ tvi in
  (* Idxvars are also int-typed formula locals (Phase 2). Three cases:
     - [f_of_tindex_opt ti] succeeds (user-provided concrete index):
       substitute [Flocal id -> f] directly.
     - [TIUnivar u] AND [id] appears in [f_fv ax]: substitute
       [Flocal id] to a fresh form-evar registered in [pte_ev], and
       link the evar to [u] so [can_concretize] can bridge the two
       namespaces on either binding direction.
     - otherwise: no substitution needed. *)
  let body_fv = EcAst.f_fv ax in
  let loc_subst = ref EcIdent.Mid.empty in
  EcIdent.Mid.iter (fun id ti ->
    match EcCoreFol.f_of_tindex_opt ti with
    | Some f ->
        loc_subst := EcIdent.Mid.add id f !loc_subst
    | None ->
        match ti with
        | EcAst.TIUnivar u when EcIdent.Mid.mem id body_fv ->
            let fresh = EcIdent.fresh id in
            pe.pte_ev := EcMatching.MEV.add fresh `Form !(pe.pte_ev);
            pe.pte_idx_link := (fresh, u) :: !(pe.pte_idx_link);
            loc_subst := EcIdent.Mid.add id (f_local fresh tint) !loc_subst
        | _ -> ())
    ix;
  let ax =
    let fs =
      EcCoreSubst.Fsubst.f_subst_init ~freshen:false ~tv ~idx:ix () in
    let fs =
      EcIdent.Mid.fold
        (fun id f s -> EcCoreSubst.Fsubst.f_bind_local s id f)
        !loc_subst fs in
    EcCoreSubst.Fsubst.f_subst fs ax
  in
  let typ_out  = List.map (fun a -> EcIdent.Mid.find a tv) typ.tyvars in
  let idxs_out = List.map (fun a -> EcIdent.Mid.find a ix) typ.idxvars in

  (p, (idxs_out, typ_out, ax))

(* ------------------------------------------------------------------ *)
let process_pterm_cut ~prcut pe pt =
  let (pt, ax) =
    match pt with
    | FPNamed (fp, tyargs) -> begin
        match process_named_pterm pe (tyargs, fp) with
        | (`Local  x, ([], [] , ax)) -> (PTLocal  x, ax)
        | (`Global p, (idxs, typ, ax)) -> (PTGlobal (p, idxs, typ), ax)

        | _ -> assert false
    end

    | FPCut fp -> let fp = prcut fp in (PTCut (fp, None), fp)
  in

  let pt = PTApply { pt_head = pt; pt_args = []; } in

  { ptev_env = pe; ptev_pt = pt; ptev_ax = ax; }

(* ------------------------------------------------------------------ *)
let process_pterm pe pt =
  let prcut fp =
    match fp with
    | None    -> tc_pterm_apperror pe AE_CannotInfer
    | Some fp -> PT.pf_process_formula pe.pte_pe pe.pte_hy fp
  in process_pterm_cut ~prcut pe pt

(* ------------------------------------------------------------------ *)
let rec trans_pterm_arg_impl pe ?cutsolve f =
  let pt = { ptev_env = pe; ptev_pt = ptcut ?cutsolve f; ptev_ax = f; } in
  { ptea_env = pe; ptea_arg = PVASub pt; }

(* ------------------------------------------------------------------ *)
and trans_pterm_arg_value pe ?name { pl_desc = arg; pl_loc = loc; } =
  let dfl () = Printf.sprintf "?%d" (EcUid.unique ()) in
  let name = name |> omap (Printf.sprintf "?%s") in

  match arg with
  | EA_mod _ | EA_mem _ | EA_proof _ | EA_tactic _ ->
      let ak = oget (argkind_of_parg arg) in
      tc_pterm_apperror ~loc pe (AE_WrongArgKind (ak, `Form))

  | EA_none ->
      let aty = EcUnify.UniEnv.fresh pe.pte_ue in
      let x   = EcIdent.create (ofdfl dfl name) in
      pe.pte_ev := EcMatching.MEV.add x `Form !(pe.pte_ev);
      { ptea_env = pe; ptea_arg = PVAFormula (f_local x aty); }

  | EA_form fp ->
      let env = LDecl.toenv pe.pte_hy in
      let ptn = ref Mid.empty in
      let fp  =

      try  EcTyping.trans_pattern env ptn pe.pte_ue fp
      with EcTyping.TyError (loc, env, err) ->
        tc_pterm_apperror ~loc pe (AE_InvalidArgForm (IAF_TyError (env, err)))
      in

      Mid.iter
        (fun x _ -> pe.pte_ev := EcMatching.MEV.add x `Form !(pe.pte_ev))
        !ptn;
      { ptea_env = pe; ptea_arg = PVAFormula fp; }

(* ------------------------------------------------------------------ *)
and trans_pterm_arg_mod pe { pl_desc = arg; pl_loc = loc; } =
  let mp =
    match arg with
    | EA_mod mp ->
       mp

    | EA_none ->
       tc_pterm_apperror ~loc pe AE_CannotInferMod

    | EA_mem _ | EA_proof _ | EA_tactic _ ->
       let ak = oget (argkind_of_parg arg) in
       tc_pterm_apperror ~loc pe (AE_WrongArgKind (ak, `Mod))

    | EA_form fp ->
      match pmsymbol_of_pform fp with
      | None    -> tc_pterm_apperror ~loc pe (AE_WrongArgKind (`Form, `Mod))
      | Some mp -> mk_loc loc mp
  in

  let env  = LDecl.toenv pe.pte_hy in

  let comp_sig (mp, _) =
    let msig = NormMp.sig_of_mp env mp in
    (mp, msig) in

  let mod_ = (fun () -> EcTyping.trans_msymbol env mp
                        |> comp_sig) in
  let mod_ = Exn.recast_pe pe.pte_pe pe.pte_hy mod_ in

    { ptea_env = pe; ptea_arg = PVAModule mod_; }

(* ------------------------------------------------------------------ *)
and trans_pterm_arg_mem pe ?name { pl_desc = arg; pl_loc = loc; } =
  let dfl () = Printf.sprintf "&m%d" (EcUid.unique ()) in

  match arg with
  | EA_form { pl_loc = lc; pl_desc = (PFmem m) } ->
      trans_pterm_arg_mem pe ?name (mk_loc lc (EA_mem m))

  | EA_mod  _ | EA_proof _ | EA_form _ | EA_tactic _ ->
      let ak = oget (argkind_of_parg arg) in
      tc_pterm_apperror ~loc pe (AE_WrongArgKind (ak, `Mem))

  | EA_none ->
      let x = EcIdent.create (ofdfl dfl name) in
      pe.pte_ev := EcMatching.MEV.add x `Mem !(pe.pte_ev);
      { ptea_env = pe; ptea_arg = PVAMemory x; }

  | EA_mem mem ->
      let env = LDecl.toenv pe.pte_hy in
      let mem = (fun () -> EcTyping.transmem env mem) in
      let mem = Exn.recast_pe pe.pte_pe pe.pte_hy mem in
      { ptea_env = pe; ptea_arg = PVAMemory mem; }

(* ------------------------------------------------------------------ *)
and process_pterm_arg
    ?implicits ({ ptev_env = pe } as pt) ({ pl_loc = loc; } as arg)
=
  match PT.destruct_product pe.pte_hy (get_head_symbol pe pt.ptev_ax) with
  | None -> tc_pterm_apperror ~loc pe AE_NotFunctional

  | Some (`Imp (f, _)) -> begin
      match unloc arg with
      | EA_none -> trans_pterm_arg_impl pe f

      | EA_form fp -> begin
          match ffpattern_of_form pe.pte_hy fp with
          | None ->
              tc_pterm_apperror ~loc pe (AE_WrongArgKind (`Form, `PTerm))

          | Some fp ->
              { ptea_env = pe;
                ptea_arg = PVASub (process_full_pterm ?implicits pe fp); }
      end

      | EA_proof fp ->
          { ptea_env = pe;
            ptea_arg = PVASub (process_full_pterm ?implicits pe fp); }

      | EA_mem _ | EA_mod _ ->
          let ak = oget (argkind_of_parg (unloc arg)) in
          tc_pterm_apperror ~loc pe (AE_WrongArgKind (ak, `PTerm))

      | EA_tactic cutsolve ->
          trans_pterm_arg_impl pe ~cutsolve f
  end

  | Some (`Forall (x, xty, _)) -> begin
      match xty with
      | GTty    _ -> trans_pterm_arg_value pe ~name:(EcIdent.name x) arg
      | GTmodty _ -> trans_pterm_arg_mod pe arg
      | GTmem   _ -> trans_pterm_arg_mem pe arg
  end

(* -------------------------------------------------------------------- *)
and hole_for_impl  pe f = trans_pterm_arg_impl  pe f
and hole_for_mem   pe   = trans_pterm_arg_mem   pe (L.mk_loc L._dummy EA_none)
and hole_for_mod   pe   = trans_pterm_arg_mod   pe (L.mk_loc L._dummy EA_none)
and hole_for_value pe   = trans_pterm_arg_value pe (L.mk_loc L._dummy EA_none)

(* -------------------------------------------------------------------- *)
and dfl_arg_for_impl  pe f arg = ofdfl (fun () -> (hole_for_impl  pe f).ptea_arg) arg
and dfl_arg_for_mem   pe   arg = ofdfl (fun () -> (hole_for_mem   pe  ).ptea_arg) arg
and dfl_arg_for_mod   pe   arg = ofdfl (fun () -> (hole_for_mod   pe  ).ptea_arg) arg
and dfl_arg_for_value pe   arg = ofdfl (fun () -> (hole_for_value pe  ).ptea_arg) arg

(* -------------------------------------------------------------------- *)
and check_pterm_oarg ?loc pe (x, xty) f arg =
  let env = LDecl.toenv (pe.pte_hy) in

  match xty with
  | GTty xty -> begin
      match dfl_arg_for_value pe arg with
      | PVAFormula arg -> begin
        try
          pf_unify pe xty arg.f_ty;
          (Fsubst.f_subst_local x arg f, PAFormula arg)
        with EcUnify.UnificationFailure _ ->
          tc_pterm_apperror ?loc pe
            (AE_InvalidArgForm (IAF_Mismatch (arg.f_ty, xty)))
      end
      | arg ->
         let ak = argkind_of_ptarg arg in
         tc_pterm_apperror ?loc pe (AE_WrongArgKind (ak, `Form))
  end

  | GTmem _ -> begin
      match dfl_arg_for_mem pe arg with
      | PVAMemory arg -> (Fsubst.f_subst_mem x arg f, PAMemory arg)
      | arg ->
         let ak = argkind_of_ptarg arg in
         tc_pterm_apperror ?loc pe (AE_WrongArgKind (ak, `Mem))
  end

  | GTmodty emt -> begin
      match dfl_arg_for_mod pe arg with
      | PVAModule (mp, mt) -> begin
          try
            EcTyping.check_modtype env mp mt emt;
            let ms = EcFol.f_bind_mod Fsubst.f_subst_id x mp env in
            let f = Fsubst.f_subst ms f in
          (f, PAModule (mp, mt))
        with
        | EcTyping.RestrictionError (_, e) ->
            tc_pterm_apperror ?loc pe (AE_InvalidArgModRestr e)
        | EcTyping.TymodCnvFailure e ->
            tc_pterm_apperror ?loc pe (AE_InvalidArgMod e)
      end
      | arg ->
         let ak = argkind_of_ptarg arg in
         tc_pterm_apperror ?loc pe (AE_WrongArgKind (ak, `Mod))
  end

(* -------------------------------------------------------------------- *)
and check_pterm_arg ?loc pe (x, xty) f arg =
  check_pterm_oarg ?loc pe (x, xty) f (Some arg)

(* -------------------------------------------------------------------- *)
and apply_pterm_to_oarg ?loc ({ ptev_env = pe; ptev_pt = rawpt; } as pt) oarg =
  assert (odfl true (oarg |> omap (fun arg -> pe == arg.ptea_env)));

  let oarg = oarg |> omap (fun arg -> arg.ptea_arg) in

  match PT.destruct_product pe.pte_hy (get_head_symbol pe pt.ptev_ax) with
  | None   -> tc_pterm_apperror ?loc pe AE_NotFunctional
  | Some t ->
      let (newax, newarg) =
        match t with
        | `Imp (f1, f2) -> begin
            match dfl_arg_for_impl pe f1 oarg with
            | PVASub arg -> begin
              try
                pf_form_match ~mode:EcMatching.fmdelta pe ~ptn:f1 arg.ptev_ax;

                (f2, PASub (Some arg.ptev_pt))
              with EcMatching.MatchFailure ->
                tc_pterm_apperror ?loc pe (AE_InvalidArgProof (arg.ptev_ax, f1))
            end
            | arg ->
               let ak = argkind_of_ptarg arg in
               tc_pterm_apperror ?loc pe (AE_WrongArgKind (ak, `Form))
        end

        | `Forall (x, xty, f) ->
             check_pterm_oarg ?loc pe (x, xty) f oarg
      in

      { pt with ptev_ax = newax; ptev_pt = ptapply rawpt [newarg]; }

(* -------------------------------------------------------------------- *)
and apply_pterm_to_arg ?loc pt arg =
  apply_pterm_to_oarg ?loc pt (Some arg)

(* -------------------------------------------------------------------- *)
and apply_pterm_to_arg_r ?loc pt arg =
  let arg = { ptea_arg = arg; ptea_env = pt.ptev_env; } in
  apply_pterm_to_arg ?loc pt arg

(* -------------------------------------------------------------------- *)
and apply_pterm_to_hole ?loc pt =
  apply_pterm_to_oarg ?loc pt None

(* -------------------------------------------------------------------- *)
and apply_pterm_to_holes ?loc n pt =
  EcUtils.iterop (apply_pterm_to_hole ?loc) n pt

(* -------------------------------------------------------------------- *)
and apply_pterm_to_max_holes (hyps : LDecl.hyps) (pt : pt_ev) =
  if is_some (PT.destruct_product ~reduce:true hyps pt.ptev_ax) then
    apply_pterm_to_max_holes hyps (apply_pterm_to_hole pt)
  else pt
  
(* -------------------------------------------------------------------- *)
and apply_pterm_to_local ?loc pt id =
  match LDecl.by_id id pt.ptev_env.pte_hy with
  | LD_var (ty, _) ->
      apply_pterm_to_arg_r ?loc pt (PVAFormula (f_local id ty))

  | LD_modty (mty, _) ->
      let env  = LDecl.toenv pt.ptev_env.pte_hy in
      let msig = EcEnv.ModTy.sig_of_mt env mty in
      apply_pterm_to_arg_r ?loc pt (PVAModule (EcPath.mident id, msig))

  | LD_hyp _ ->
      let sub = pt_of_hyp_r pt.ptev_env id in
      apply_pterm_to_arg_r ?loc pt (PVASub sub)

  | LD_mem _ ->
      apply_pterm_to_arg_r ?loc pt (PVAMemory id)

  | LD_abs_st _ -> assert false

(* -------------------------------------------------------------------- *)
and process_implicits ip ({ ptev_pt = pt; ptev_env = env; } as pe) =
  match ip with
  | [] -> ([], pe)
  | b :: ip ->
      if not b then ((b :: ip), pe) else
        match PT.destruct_product ~reduce:false env.pte_hy pe.ptev_ax with
        | Some (`Forall (x, xty, f)) ->
            let (newax, newarg) = check_pterm_oarg env (x, xty) f None in
            let pt = ptapply pt [newarg] in
            let pe = { pe with ptev_ax = newax; ptev_pt = pt } in
            process_implicits ip pe
        | _ -> ((b :: ip), pe)

(* -------------------------------------------------------------------- *)
and process_pterm_arg_app ?implicits ?(ip = []) pt ({ pl_loc = loc } as arg) =
  let ip, pt = process_implicits ip pt in
  let ip = odfl [] (List.otail ip) in
  (apply_pterm_to_arg ~loc pt (process_pterm_arg ?implicits pt arg), ip)

(* -------------------------------------------------------------------- *)
and process_pterm_args_app ?implicits ?(ip = []) pt args =
  List.fold_left
    (fun (pt, ip) arg ->
       process_pterm_arg_app ?implicits ~ip pt arg)
    (pt, ip) args

(* -------------------------------------------------------------------- *)
and process_full_pterm ?(implicits = false) pe pf =
  let pt = process_pterm pe pf.fp_head in
  if List.is_empty pf.fp_args then pt else
    let ip =
      match implicits && pf.fp_mode = `Implicit with
      | true  -> get_implicits pt.ptev_env.pte_hy pt.ptev_ax
      | false -> []
    in fst (process_pterm_args_app ~implicits ~ip pt pf.fp_args)

(* -------------------------------------------------------------------- *)
let process_full_pterm_cut ~prcut pe pf =
  let pt = process_pterm_cut ~prcut pe pf.fp_head in
  fst (process_pterm_args_app pt pf.fp_args)

(* -------------------------------------------------------------------- *)
(* A judgment names its procedure(s) with their indices.  When it comes
   from a lemma generalised over indices, these are unification
   variables that nothing else determines: they are the indices of the
   procedure(s) the judgment is used for. *)
type procs = [`Single of xfun | `Double of xfun * xfun]

let pt_unify_procs (pt : pt_ev) (procs : procs) =
  let hyps = pt.ptev_env.pte_hy in
  let env  = LDecl.toenv hyps in
  let ue   = pt.ptev_env.pte_ue in

  (* Failures are ignored on purpose: this only instantiates index
     variables. The tactic using the proof term checks afterwards, by
     conversion, that it proves the judgment for these procedures, so a
     mismatch is reported there. *)
  let unify (xf1 : xfun) (xf2 : xfun) =
    if List.compare_lengths xf1.xf_idx xf2.xf_idx = 0 then
      List.iter2
        (fun i1 i2 ->
          try  EcUnify.unify_idx env ue i1 i2
          with EcUnify.UnificationFailure _ -> ())
        xf1.xf_idx xf2.xf_idx
  in

  let ax =
    EcReduction.h_red_opt EcReduction.full_red hyps pt.ptev_ax
    |> odfl pt.ptev_ax in

  match ax.f_node, procs with
  | FhoareF   hf, `Single xf -> unify hf.hf_f  xf
  | FeHoareF  hf, `Single xf -> unify hf.ehf_f xf
  | FbdHoareF hf, `Single xf -> unify hf.bhf_f xf
  | FequivF   ef, `Double (xfl, xfr) ->
      unify ef.ef_fl xfl;
      unify ef.ef_fr xfr
  | FeagerF   eg, `Double (xfl, xfr) ->
      unify eg.eg_fl xfl;
      unify eg.eg_fr xfr
  | _, _ -> ()

(* -------------------------------------------------------------------- *)
let process_full_closed_pterm_cut ?procs ~prcut pe pf =
  let pt = process_pterm_cut ~prcut pe pf.fp_head in
  let pt = fst (process_pterm_args_app pt pf.fp_args) in
    oiter (pt_unify_procs pt) procs;
    (* FIXME: use core exception? *)
    if not (can_concretize pe) then
      tc_error pe.pte_pe "cannot infer all placeholders";
    concretize pt

(* -------------------------------------------------------------------- *)
let process_full_closed_pterm pe pf =
  let pt = process_pterm pe pf.fp_head in
  let pt = fst (process_pterm_args_app pt pf.fp_args) in
    (* FIXME: use core exception? *)
    if not (can_concretize pe) then
      tc_error pe.pte_pe "cannot infer all placeholders";
    concretize pt

(* -------------------------------------------------------------------- *)
let tc1_process_pterm_cut ~prcut tc ff =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_pterm_cut ~prcut (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
let tc1_process_pterm tc ff =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_pterm (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
let tc1_process_full_pterm_cut ~prcut (tc : tcenv1) (ff : 'a gppterm) =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_full_pterm_cut ~prcut (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
let tc1_process_full_pterm ?implicits (tc : tcenv1) (ff : ppterm) =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_full_pterm ?implicits (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
let tc1_process_full_closed_pterm_cut ?procs ~prcut (tc : tcenv1) (ff : 'a gppterm) =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_full_closed_pterm_cut ?procs ~prcut (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
let tc1_process_full_closed_pterm (tc : tcenv1) (ff : ppterm) =
  let pe   = FApi.tc1_penv tc in
  let hyps = FApi.tc1_hyps tc in
  process_full_closed_pterm (ptenv_of_penv ~simpl:(FApi.tc1_simplify_context tc) hyps pe) ff

(* -------------------------------------------------------------------- *)
type prept = [
  | `Hy   of EcIdent.t
  | `G    of EcPath.path * ty list
  | `UG   of EcPath.path
  | `HD   of handle
  | `PE   of pt_ev
  | `App  of prept * prept_arg list
]

and prept_arg =  [
  | `F   of form
  | `Mem of EcMemory.memory
  | `Mod of (EcPath.mpath * EcModules.module_sig)
  | `Sub of prept
  | `H_
]

(* -------------------------------------------------------------------- *)
let pt_of_prept_r (ptenv : pt_env) : prept -> pt_ev =
  let rec build_pt : prept -> pt_ev = function
    | `Hy  id         -> pt_of_hyp_r ptenv id
    | `G   (p, tys)   -> pt_of_global_r ptenv p tys
    | `UG  p          -> pt_of_global_r ptenv p []
    | `HD  hd         -> pt_of_handle_r ptenv hd
    | `PE  pe         -> pe
    | `App (pt, args) -> List.fold_left app_pt_ev (build_pt pt) args

  and app_pt_ev pt_ev = function
    | `F f    -> apply_pterm_to_arg_r pt_ev (PVAFormula f)
    | `Mem m  -> apply_pterm_to_arg_r pt_ev (PVAMemory m)
    | `Mod m  -> apply_pterm_to_arg_r pt_ev (PVAModule m)
    | `Sub pt -> apply_pterm_to_arg_r pt_ev (PVASub (build_pt pt))
    | `H_     -> apply_pterm_to_hole pt_ev

  in fun pt -> build_pt pt

(* -------------------------------------------------------------------- *)
let pt_of_prept (tc : tcenv1) (pt : prept) : pt_ev =
  let ptenv = ptenv_of_penv (FApi.tc1_hyps tc) !!tc in
  pt_of_prept_r ptenv pt

(* -------------------------------------------------------------------- *)
module Prept = struct
  let (@) f args = `App (f, args)

  let hyp   h     = `Hy h
  let glob  g tys = `G (g, tys)
  let uglob g     = `UG g
  let hdl   h     = `HD h

  let aform f   = `F f
  let amem m    = `Mem m
  let amod mp s = `Mod(mp,s)
  let asub pt   = `Sub pt
  let h_        = `H_
  let ahyp h    = asub (hyp h)
  let ahdl h    = asub (hdl h)
end

(* -------------------------------------------------------------------- *)
let pvcompare (pv1 : prog_var) (pv2 : prog_var) =
  match pv1, pv2 with
  | PVglob x1, PVglob x2 ->
    EcPath.x_compare x1 x2
  | PVloc s1, PVloc s2 ->
    EcSymbols.sym_compare s1 s2

  | PVglob _, PVloc  _ ->  1
  | PVloc  _, PVglob _ -> -1

module Mpv = Map.Make(struct
  type t = prog_var
  let compare = pvcompare
end)

type mpvars = (ty Mpv.t) Mid.t

(* -------------------------------------------------------------------- *)
let rec collect_pvars_from_pt (pvs : mpvars) (pt : proofterm) =
  match pt with
  | PTApply { pt_args = args } -> begin
    List.fold_left collect_pvars_from_ptarg pvs args
  end
  | PTQuant (_, pt) ->
    collect_pvars_from_pt pvs pt

and collect_pvars_from_ptarg (pvs : mpvars) (ptarg : pt_arg) =
  match ptarg with
  | PAFormula f -> collect_pvars_from_form pvs f
  | PAMemory _ -> pvs
  | PAModule _ -> pvs
  | PASub None -> pvs
  | PASub (Some pt) -> collect_pvars_from_pt pvs pt

and collect_pvars_from_form (pvs : mpvars) (f : form) =
  let rec doit (pvs : mpvars) (f : form) =
    match f.f_node with
    | Fpvar (pv, m) ->
      Mid.change (fun pvmap ->
        Some (Mpv.add pv f.f_ty (odfl Mpv.empty pvmap))
      ) m pvs
    | _ -> EcFol.f_fold doit pvs f
  in doit pvs f

(* -------------------------------------------------------------------- *)
let collect_pvars_from_pt (pt : proofterm) =
  Mid.map Mpv.bindings (collect_pvars_from_pt Mid.empty pt)

(* -------------------------------------------------------------------- *)
module PV = struct
  open EcPV.PVM

  let rec subst_pt (env : env) (subst : subst) (pt : proofterm) =
    match pt with
    | PTApply { pt_head; pt_args } ->
      PTApply
        { pt_head = subst_pt_head env subst pt_head
        ; pt_args = List.map (subst_pt_arg env subst) pt_args }
    | PTQuant (bds, pt) ->
      PTQuant (bds, subst_pt env subst pt)

  and subst_pt_head (env : env) (subst : subst) (pth : pt_head) =
    match pth with
    | PTHandle _
    | PTLocal _
    | PTGlobal _ -> pth
    | PTCut (f, cs) -> PTCut (subst_form env subst f, cs)
    | PTTerm pt -> PTTerm (subst_pt env subst pt)

  and subst_pt_arg (env : env) (subst : subst) (pta : pt_arg) =
    match pta with
    | PAFormula f -> PAFormula (subst_form env subst f)
    | PAMemory _  -> pta
    | PAModule _  -> pta
    | PASub    pt -> PASub (omap (subst_pt env subst) pt)

  and subst_form (env : env) (subst : subst) (f : form) =
    EcPV.PVM.subst env subst f
end

let subst_pv_pt (env : env) (subst : EcPV.PVM.subst) (pt : proofterm) =
  PV.subst_pt env subst pt

let subst_pv_pt_arg (env : env) (subst : EcPV.PVM.subst) (pt_arg : pt_arg) =
  PV.subst_pt_arg env subst pt_arg
