(* -------------------------------------------------------------------- *)
open EcUtils
open EcPath
open EcParsetree
open EcAst
open EcMatching.Position
open EcTypes
open EcModules
open EcFol
open EcEnv
open EcPV

open EcCoreGoal
open EcLowGoal
open EcLowPhlGoal

module TTC = EcProofTyping

(* -------------------------------------------------------------------- *)
(* A procedure named in a user specification: [sp_idx = None] when no
   index is given, the specification is then about all the instances
   of the procedure. *)
type sim_proc = {
  sp_path : xpath;
  sp_idx  : tindex list option;
}

type sim_info = {
  sim_pos  : codegap1 pair option;
  sim_hint : (sim_proc option * sim_proc option * EcPV.Mpv2.t) list * ts_inv option;
  sim_eqs  : EcPV.Mpv2.t option;
}

let empty_sim_info : sim_info =
  { sim_pos = None; sim_hint = ([], None); sim_eqs = None; }

(* -------------------------------------------------------------------- *)
let extend_body fsig body =
  let arg = pv_arg in
  let i =
    let args =
      let named_arg ov =
        match ov.ov_name with
        | None   -> assert false; (* only called on concrete procedures *)
        | Some v -> { v_name = v; v_type = ov.ov_type }
      in
      List.map named_arg fsig.fs_anames
    in
    match args with
    | []  -> []
    | [v] ->
        [i_asgn (LvVar (pv_loc v.v_name, v.v_type),
                 e_var arg fsig.fs_arg)]

    | lv ->
        let lv = List.map (fun v -> pv_loc v.v_name, v.v_type) lv in
        [i_asgn (LvTuple lv, e_var arg fsig.fs_arg)]

  in
    (arg, s_seq (stmt i) body)

(* -------------------------------------------------------------------- *)
(* Procedure specifications are about instances of procedures: a pair
   of procedures with their indices ([xfun]).

   An abstract procedure may call its oracles at any index: the oracles
   are analysed at fresh index variables, shared by the two sides
   ([sim_oidx], one list per pair of oracles, created once).  The
   specifications needed by the analysis of an oracle can mention them:
   the corresponding subgoals are stated in the hypotheses extended with
   these variables, i.e. for all indices ([ns_ids]). *)
type needed_spec = {
  ns_ids : EcIdent.t list;  (* fresh index variables of the subgoal *)
  ns_fl  : xfun;
  ns_fr  : xfun;
  ns_eq  : Mpv2.t;
}

(* Invariant ifvl,ifvr = PV.fv env ml inv, PV.fv env mr inv *)
type sim = {
  sim_env      : env;
  sim_hyps     : LDecl.hyps;
  sim_inv      : ts_inv;
  sim_ifvl     : PV.t;
  sim_ifvr     : PV.t;
  sim_spec     : (sim_proc option * sim_proc option * Mpv2.t) list;
  sim_oidx     : (xpath * xpath * EcIdent.t list) list ref;
  needed_spec  : needed_spec list;
}

let init_sim hyps spec inv =
  let env = LDecl.toenv hyps in
  { sim_env  = env;
    sim_hyps = hyps;
    sim_inv  = inv;
    sim_ifvl = PV.fv env inv.ml inv.inv;
    sim_ifvr = PV.fv env inv.mr inv.inv;
    sim_spec = spec;
    sim_oidx = ref [];
    needed_spec  = [];
  }

(* All the fresh index variables created by the analysis. *)
let sim_all_ids sim =
  List.flatten (List.map (fun (_, _, ids) -> ids) !(sim.sim_oidx))

(* The fresh index variables at which the oracles [o_l] and [o_r] of an
   abstract procedure are analysed.  The two oracles of a pair are
   called at the same indices. *)
let oracle_ids sim (o_l : xpath) (o_r : xpath) =
  let env = sim.sim_env in
  let iparams o =
    try (Fun.by_xpath o env).f_sig.fs_iparams
    with LookupFailure _ -> raise EqObsInError in
  let ipl = iparams o_l in
  let ipr = iparams o_r in
  if List.compare_lengths ipl ipr <> 0 then raise EqObsInError;
  if List.is_empty ipl then [] else
  let test (o_l', o_r', _) = EcPath.x_equal o_l o_l' && EcPath.x_equal o_r o_r' in
  match List.find_opt test !(sim.sim_oidx) with
  | Some (_, _, ids) -> ids
  | None ->
    let hyps = LDecl.add_idxvars (sim_all_ids sim) sim.sim_hyps in
    let ids  = LDecl.fresh_idxvars hyps (List.map EcIdent.name ipl) in
    sim.sim_oidx := !(sim.sim_oidx) @ [(o_l, o_r, ids)];
    ids

(* Does the procedure of a user specification name the instance [xf]? *)
let match_proc env (sp : sim_proc) (xf : xfun) =
  NormMp.x_equal env sp.sp_path xf.xf_path &&
    match sp.sp_idx with
    | None     -> true
    | Some idx -> EcAst.xf_idx_equal { xf with xf_idx = idx } xf

(* The specification of the instances [fl ~ fr] (with post-condition
   [eqo]) given by the user: it becomes a subgoal, for these
   instances. *)
let default_spec sim (fl : xfun) (fr : xfun) eqo =
  let env = sim.sim_env in
  (* The specification relates the arguments and the results of the
     instances ([={arg}], [={res}]): their types must be equal.  They may
     not be when a specification without index matches two different
     instances ([M.k[:3] ~ M.k[:5]] with [M.k : int array<:n>]): the call
     is then left in place. *)
  begin
    let sig_of xf =
      try (Fun.by_xfun xf env).f_sig
      with LookupFailure _ -> raise EqObsInError in
    let sigl = sig_of fl and sigr = sig_of fr in
    if not (   EcReduction.EqTest.for_type env sigl.fs_arg sigr.fs_arg
            && EcReduction.EqTest.for_type env sigl.fs_ret sigr.fs_ret) then
      raise EqObsInError
  end;
  let check_eq eqo' = Mpv2.subset eqo eqo' in
  let test1 (ofl', ofr', eqo') =
    match ofl', ofr' with
    | Some fl', Some fr' ->
      match_proc env fl' fl && match_proc env fr' fr && check_eq eqo'
    | _, _ -> false in
  let test2 (ofl', ofr', eqo') =
    match ofl', ofr' with
    | Some fl', None -> match_proc env fl' fl && check_eq eqo'
    | None, Some fr' -> match_proc env fr' fr && check_eq eqo'
    | _, _ -> false in
  let test3 (ofl', ofr', eqo') =
    match ofl', ofr' with
    | None, None -> check_eq eqo'
    | _, _ -> false in
  let get test () =
    List.opick
      (fun (_,_,eqo' as t) -> if test t then Some eqo' else None) sim.sim_spec in
  let eqi =
    match List.fpick [get test1; get test2; get test3] with
    | None ->
      let ppe = EcPrinting.PPEnv.ofenv env in
      EcEnv.notify env `Warning
        "warning default specification for %a %a not given"
        (EcPrinting.pp_xfun ppe) fl (EcPrinting.pp_xfun ppe) fr;
      raise EqObsInError
    | Some eq -> eq in

  (* The fresh index variables the instances depend on. *)
  let ids =
    let fv =
      List.fold_left (fun fv ti -> EcIdent.fv_union fv (tindex_fv ti))
        EcIdent.Mid.empty (fl.xf_idx @ fr.xf_idx) in
    List.filter (fun x -> EcIdent.Mid.mem x fv) (sim_all_ids sim) in

  let test ns =
       EcReduction.EqTest.for_xf env ~norm:true fl ns.ns_fl
    && EcReduction.EqTest.for_xf env ~norm:true fr ns.ns_fr
    && Mpv2.equal ns.ns_eq eqi in
  let sim =
    if List.exists test sim.needed_spec then sim
    else
      let ns = { ns_ids = ids; ns_fl = fl; ns_fr = fr; ns_eq = eqi; } in
      { sim with needed_spec = ns :: sim.needed_spec } in
  sim, eqi

let add_eqs sim local eqs e1 e2 = Mpv2.add_eqs_loc sim.sim_env local eqs e1 e2

let check sim pv fv = PV.check_notmod sim.sim_env pv fv

let checks sim pvs fv = List.for_all (fun (pv,_) -> check sim pv fv) pvs

let check_lvalue aux lv =
  match lv with
  | LvVar (xl,_)   -> aux xl
  | LvTuple ll -> List.for_all (fun (x,_) -> aux x)  ll

let check_not_l sim lvl eqo =
  let aux pv =
    check sim pv sim.sim_ifvl &&
      not (Mpv2.is_mod_pv' sim.sim_env pv eqo) &&
      not (Mpv2.mem_pv_l sim.sim_env pv eqo) in
  check_lvalue aux lvl

let check_not_r sim lvr eqo =
  let aux pv =
    check sim pv sim.sim_ifvr &&
      not (Mpv2.is_mod_pv' sim.sim_env pv eqo) &&
      not (Mpv2.mem_pv_r sim.sim_env pv eqo) in
  check_lvalue aux lvr

(* -------------------------------------------------------------------- *)
let remove sim lvl lvr eqs =
  let env = sim.sim_env in
  let aux eqs (pvl,tyl) (pvr,tyr) =
    if EcReduction.EqTest.for_type env tyl tyr then begin
      if not (check sim pvl sim.sim_ifvl && check sim pvr sim.sim_ifvr) then
        raise EqObsInError;
      Mpv2.remove env pvl pvr eqs
    end else
      raise EqObsInError in

  match lvl, lvr with
  | LvVar xl, LvVar xr -> aux eqs xl xr
  | LvTuple ll, LvTuple lr when List.length ll = List.length lr ->
    List.fold_left2 aux eqs ll lr
  | _, _ -> raise EqObsInError

(* -------------------------------------------------------------------- *)
let oremove sim lvl lvr eqs =
  match lvl, lvr with
  | None, None -> eqs
  | Some lvl, Some lvr -> remove sim lvl lvr eqs
  | _, _ -> raise EqObsInError

(* -------------------------------------------------------------------- *)
let rec check_deadcode_i check_lv i =
  match i.i_node with
  | Sasgn(lv,_) -> check_lv lv
  | Sif(_,s1,s2) -> check_deadcode_s check_lv s1 && check_deadcode_s check_lv s2
  | _ -> false
        (* TODO :
           Add case for Smatch.
           For random we need a way to known that the distribution
           is lossless;
           For while we can do the same if we are able to ensure
           the termination;
           As well for procedure *)
and check_deadcode_s check_lv s =
  List.for_all (check_deadcode_i check_lv) s.s_node

(* -------------------------------------------------------------------- *)
let rec s_eqobs_in_rev rsl rsr sim local (eqo:Mpv2.t) =
  match rsl, rsr with
  | { i_node = Sasgn(LvVar (xl,_), el)}::rsl, _
    when is_var el && check sim xl sim.sim_ifvl ->
    s_eqobs_in_rev rsl rsr sim local (Mpv2.subst_l sim.sim_env xl (destr_var el) eqo)
  | _, { i_node = Sasgn(LvVar (xr,_), er)} :: rsr
    when is_var er && check sim xr sim.sim_ifvr ->
    s_eqobs_in_rev rsl rsr sim local (Mpv2.subst_r sim.sim_env xr (destr_var er) eqo)

  | { i_node = Sasgn(LvTuple xls, el)}::rsl, _
    when is_tuple_var el && checks sim xls sim.sim_ifvl ->
    s_eqobs_in_rev rsl rsr sim local
      (Mpv2.substs_l sim.sim_env xls (destr_tuple_var el) eqo)
  | _, { i_node = Sasgn(LvTuple xrs, er)} :: rsr
    when is_tuple_var er && checks sim xrs sim.sim_ifvr ->
    s_eqobs_in_rev rsl rsr sim local
      (Mpv2.substs_r sim.sim_env xrs (destr_tuple_var er) eqo)

    (* this is dead code *)
  | il :: rsl, _ when check_deadcode_i (fun lv -> check_not_l sim lv eqo) il ->
    s_eqobs_in_rev rsl rsr sim local eqo
  | _, ir::rsr when check_deadcode_i (fun lv -> check_not_r sim lv eqo) ir ->
    s_eqobs_in_rev rsl rsr sim local eqo

  | il::rsl', ir::rsr' ->
    let o =
      try Some (i_eqobs_in il ir sim local eqo) with EqObsInError -> None in
    begin match o with
    | None -> rsl, rsr, sim, eqo
    | Some (sim, eqi) -> s_eqobs_in_rev rsl' rsr' sim local eqi
    end

  | _, _ -> rsl, rsr, sim, eqo

and i_eqobs_in il ir sim local (eqo:Mpv2.t) =
  match il.i_node, ir.i_node with
  | Sasgn(LvTuple lvls as lvl, ({e_node = Etuple els} as el)), Sasgn(LvTuple lvrs as lvr, ({e_node = Etuple ers} as er)) ->
    let unpack lvs es =
        let mk_assigns = List.map2 (fun lv e -> mk_instr (Sasgn (LvVar lv, e))) in
        let lvs' = List.mapi (
            (* These new variables will disappear after s_eqobs_in thanks
               to the two consecutive assignments. *)
            fun i (_, ty) -> PVloc (Format.sprintf "$i_eqobs_in_tup_tmp%i" i), ty
            ) lvs in
        let lvs2expr lvs = List.map (fun (lv, ty) -> mk_expr (Evar lv) ty) lvs in
        stmt ((mk_assigns lvs' es) @ (mk_assigns lvs (lvs2expr lvs')))
        in
    let l1, l2, sim', eqo' = s_eqobs_in (unpack lvls els) (unpack lvrs ers) sim local eqo in
    if l1 = [] && l2 = [] then
      (sim', eqo')
    else
      sim, add_eqs sim local (remove sim lvl lvr eqo) el er

  | Sasgn(lvl,el), Sasgn(lvr,er) | Srnd(lvl,el), Srnd(lvr,er) ->
    sim, add_eqs sim local (remove sim lvl lvr eqo) el er

  | Scall(lvl,fl,argsl), Scall(lvr,fr,argsr) ->
    (* The callees are analysed at the indices of the call. *)
    let eqo = oremove sim lvl lvr eqo in
    let env = sim.sim_env in
    let modl, modr = f_write env fl.xf_path, f_write env fr.xf_path in
    let eqnm = Mpv2.split_nmod env modl modr eqo in
    let outf = Mpv2.split_mod  env modl modr eqo in
    Mpv2.check_glob outf;
    let sim, eqi = f_eqobs_in fl fr sim outf in

    let argsl, argsr =
      match argsl, argsr with
      | _, _ when List.length argsl = List.length argsr -> argsl, argsr
      | [al], _ -> begin
        match al.e_node with
        | Etuple argsl -> argsl, argsr
        | _ -> raise EqObsInError
      end
      | _, [ar] -> begin
        match ar.e_node with
        | Etuple argsr -> argsl, argsr
        | _ -> raise EqObsInError
      end
      | _ -> raise EqObsInError
    in
    let eqi = List.fold_left2 (add_eqs sim local) (Mpv2.union eqnm eqi) argsl argsr in
    sim, eqi

  | Sif(el,stl,sfl), Sif(er,str,sfr) ->
    let sim, eqs1 = s_eqobs_in_full stl str sim local eqo in
    let sim, eqs2 = s_eqobs_in_full sfl sfr sim local eqo in
    let eqi = add_eqs sim local (Mpv2.union eqs1 eqs2) el er in
    sim, eqi

  | Swhile(el,sl), Swhile(er,sr) ->
    let rec aux eqo =
      let sim', eqi = s_eqobs_in_full sl sr sim local eqo in
      if Mpv2.subset eqi eqo then sim', eqo
      else aux (Mpv2.union eqi eqo) in
    aux (add_eqs sim local eqo el er)

  | Smatch(el,bsl), Smatch(er, bsr) ->
    let env = sim.sim_env in
    let typl, _, tyinstl = oget (EcEnv.Ty.get_top_decl el.e_ty env) in
    let typr, _, tyinstr = oget (EcEnv.Ty.get_top_decl er.e_ty env) in
    (* The indices of the types are not in [tyinstl], [tyinstr]. *)
    let test =
      EcReduction.EqTest.for_type env el.e_ty er.e_ty &&
      EcPath.p_equal typl typr &&
        List.for_all2 (EcReduction.EqTest.for_type env) tyinstl tyinstr in
    if not test then raise EqObsInError;
    let rsim = ref sim in
    let doit eqs1 (argsl,sl) (argsr, sr) =
      let local = Mpv2.enter_local env local argsl argsr in
      let sim, eqs2 = s_eqobs_in_full sl sr !rsim local eqo in
      rsim := sim;
      Mpv2.union eqs1 eqs2 in
    let eqs = List.fold_left2 doit Mpv2.empty bsl bsr in
    !rsim, add_eqs !rsim local eqs el er

  | _, _ -> raise EqObsInError

and s_eqobs_in_full sl sr sim local eqo =
  let r1,r2,sim, eqi = s_eqobs_in sl sr sim local eqo in
  if r1 <> [] || r2 <> [] then raise EqObsInError;
  sim, eqi

and s_eqobs_in sl sr sim local eqo =
  s_eqobs_in_rev (List.rev sl.s_node) (List.rev sr.s_node) sim local eqo

(* -------------------------------------------------------------------- *)
(* [f_eqobs_in fl fr sim eqO] analyses the instances [fl] and [fr]: the
   bodies are instantiated at their indices, independently on each side.
   It returns the set [eqi] of equalities such that
   [equiv [fl ~ fr : ={arg} /\ eqi /\ inv ==> ={res} /\ eqO /\ inv]],
   given the specifications [needed_spec]. *)
and f_eqobs_in (fl : xfun) (fr : xfun) sim eqO =
  let env = sim.sim_env in
  (* The indices are put in normal form: equal indices give the same
     expressions in the instantiated bodies ([n + 1] and [1 + n]). *)
  let norm xf = { xf with xf_idx = List.map tindex_normalize xf.xf_idx } in
  let nfl  = NormMp.norm_xf env fl in
  let nfr  = NormMp.norm_xf env fr in
  let modl, modr = f_write env fl.xf_path, f_write env fr.xf_path in
  let eqnm = Mpv2.split_nmod env modl modr eqO in
  let outf = Mpv2.split_mod  env modl modr eqO in

  (* TODO check that inv contain only global *)
  let sim, eqi =
    try
      let defl =
        try Fun.by_xfun (norm nfl) env with LookupFailure _ -> raise EqObsInError in
      let defr =
        try Fun.by_xfun (norm nfr) env with LookupFailure _ -> raise EqObsInError in
      match defl.f_def, defr.f_def with
      | FBabs oil, FBabs oir ->
        (* The same abstract procedure, at the same indices. *)
        let (topl,_,_,_), (topr,_,_,_) =
          try EcLowPhlGoal.abstract_info2_xf env fl fr
          with TcError _ -> raise EqObsInError in

        let top = EcPath.m_functor nfl.xf_path.EcPath.x_top in
        let sim, eqi =
          (* Try to infer the good invariant for oracle.  The oracles
             can be called at any index: they are analysed at fresh
             index variables (the same ones on both sides), so that the
             result holds for all indices.  It does not depend on these
             variables: it only mentions global variables, whose types
             cannot mention an index. *)
          let oil = OI.allowed oil and oir = OI.allowed oir in
          if List.compare_lengths oil oir <> 0 then raise EqObsInError;
          let oracles =
            List.map2 (fun o_l o_r ->
                let idx = List.map (fun x -> TIVar x) (oracle_ids sim o_l o_r) in
                (EcAst.xfun ~idx o_l, EcAst.xfun ~idx o_r))
              oil oir in
          let eqo = Mpv2.remove_glob top outf in
          let rec aux eqo =
            let sim, eqi =
              List.fold_left
                (fun (sim,eqo) (o_l, o_r) -> f_eqobs_in o_l o_r sim eqo)
                (sim,eqo) oracles in
            if Mpv2.subset eqi eqo then sim, eqo
            else aux (Mpv2.union eqi eqo) in
          aux eqo in
        begin
          try
            let inv = Mpv2.to_form_ts_inv eqi sim.sim_inv in
            let fvl = PV.fv env inv.ml inv.inv in
            let fvr = PV.fv env inv.mr inv.inv in
            PV.check_depend env fvl topl;
            PV.check_depend env fvr topr
          with TcError _ -> raise EqObsInError
        end;
        sim, (Mpv2.add_glob env top top eqi)

      | FBdef funl, FBdef funr ->
        let local = Mpv2.empty_local in
        let sigl, sigr = defl.f_sig, defr.f_sig in
        let testty =
          EcReduction.EqTest.for_type env sigl.fs_arg sigr.fs_arg
          && EcReduction.EqTest.for_type env sigl.fs_ret sigr.fs_ret
        in
        if not testty then raise EqObsInError;
        let eqo' =
          match funl.f_ret, funr.f_ret with
          | None, None -> outf
          | Some el, Some er -> add_eqs sim Mpv2.empty_local outf el er
          | _, _ -> raise EqObsInError in

        let argl, bodyl = extend_body sigl funl.f_body in
        let argr, bodyr = extend_body sigr funr.f_body in
        let sim, eqi    = s_eqobs_in_full bodyl bodyr sim local eqo' in

        let eqi = Mpv2.remove sim.sim_env argl argr eqi in
        Mpv2.check_glob eqi;
        sim, eqi
      | _, _ -> raise EqObsInError
    with EqObsInError ->
      default_spec sim nfl nfr outf in
  sim, Mpv2.union eqnm eqi

(* -------------------------------------------------------------------- *)
let mk_inv_spec2 env inv ((fl : xfun), (fr : xfun), eqi, eqo) =
  let ml, mr = inv.ml, inv.mr in
  let defl =
    try Fun.by_xfun fl env with LookupFailure _ -> raise EqObsInError in
  let defr =
    try Fun.by_xfun fr env with LookupFailure _ -> raise EqObsInError in
  let sigl, sigr = defl.f_sig, defr.f_sig in
  let testty =
    EcReduction.EqTest.for_type env sigl.fs_arg sigr.fs_arg
    && EcReduction.EqTest.for_type env sigl.fs_ret sigr.fs_ret in
  if not testty then raise EqObsInError;
  let eq_params =
    ts_inv_eqparams
      sigl.fs_arg sigl.fs_anames ml
      sigr.fs_arg sigr.fs_anames mr in
  let eq_res = ts_inv_eqres sigl.fs_ret ml sigr.fs_ret mr in
  let pre = map_ts_inv2 f_and eq_params (Mpv2.to_form_ts_inv eqi inv) in
  let post = map_ts_inv2 f_and eq_res (Mpv2.to_form_ts_inv eqo inv) in
  f_equivF pre fl fr post

(* -------------------------------------------------------------------- *)
(* The subgoals of the needed specifications, in the hypotheses extended
   with their fresh index variables. *)
let needed_subgoals hyps inv sim =
  let env = LDecl.toenv hyps in
  List.map (fun ns ->
      (LDecl.add_idxvars ns.ns_ids hyps,
       mk_inv_spec2 env inv (ns.ns_fl, ns.ns_fr, ns.ns_eq, ns.ns_eq)))
    sim.needed_spec

(* -------------------------------------------------------------------- *)
let t_eqobs_inS_r sim eqo tc =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let sim = { sim with sim_env = env; sim_hyps = hyps; } in
  let es = tc1_as_equivS tc in
  let sl, sr, sim, eqi =
    try s_eqobs_in es.es_sl es.es_sr sim Mpv2.empty_local eqo
    with EqObsInError -> tc_error !!tc "cannot apply sim ..."
  in
  let inv = sim.sim_inv in
  let post = Mpv2.to_form_ts_inv eqo inv in
  let pre  = Mpv2.to_form_ts_inv eqi inv in

  let sl = stmt (List.rev sl) and sr = stmt (List.rev sr) in
  if not (EcReduction.ts_inv_alpha_eq hyps post (es_po es)) then
    tc_error !!tc "cannot apply sim";

  let sg =
    try needed_subgoals hyps inv sim
    with EqObsInError -> tc_error !!tc "cannot apply sim" in
  let concl = f_equivS (snd es.es_ml) (snd es.es_mr) (es_pr es) sl sr pre in

  FApi.xmutate1_hyps tc `EqobsIn (sg @ [hyps, concl])

(* -------------------------------------------------------------------- *)
let t_eqobs_inS = FApi.t_low2 "eqobs-in" t_eqobs_inS_r

(* -------------------------------------------------------------------- *)
let t_eqobs_inF_r sim eqo tc =
  let env, hyps, concl = FApi.tc1_eflat tc in
  let sim = { sim with sim_env = env; sim_hyps = hyps; } in
  let ef = tc1_as_equivF tc in
  let sg, concl' =
    try
      let sim, eqi = f_eqobs_in ef.ef_fl ef.ef_fr sim eqo in
      let inv = sim.sim_inv in
      let sg = needed_subgoals hyps inv sim in
      let concl' = mk_inv_spec2 env inv (ef.ef_fl, ef.ef_fr, eqi, eqo) in
      sg, concl'
    with EqObsInError -> tc_error !!tc "cannot apply sim ..." in
  if not (EcReduction.is_alpha_eq hyps concl concl') then
    tc_error !!tc "cannot apply sim for fun";
  FApi.xmutate1_hyps tc `EqobsIn sg

(* -------------------------------------------------------------------- *)
let t_eqobs_inF = FApi.t_low2 "eqobs-in" t_eqobs_inF_r

(* -------------------------------------------------------------------- *)
let process_eqs (pe : proofenv) (env : env) (f : ts_inv) =
  try
    Mpv2.of_form env f
  with Not_found ->
    tc_error_lazy pe (fun fmt ->
      let ppe = EcPrinting.PPEnv.ofenv env in
      Format.fprintf fmt
        "cannot recognize %a as a set of equalities"
        (EcPrinting.pp_form ppe) f.inv)

(* -------------------------------------------------------------------- *)
let process_hint ml mr (pe : proofenv) (hyps : LDecl.hyps) (feqs, inv : _ * _) =
  let env = LDecl.toenv hyps in
  let ienv = LDecl.push_active_ts (EcMemory.abstract ml) (EcMemory.abstract mr) hyps in
  let doinv pf = {ml;mr;inv=TTC.pf_process_form pe ienv tbool pf} in 
  let doeq pf = process_eqs pe env (doinv pf) in
  (* A procedure without index is about all its instances. *)
  let dof g =
    g |> omap (fun ((gp, ix) : pgamexfun) ->
      match ix with
      | None -> { sp_path = EcTyping.trans_gamepath env gp; sp_idx = None; }
      | Some _ ->
        let ue = TTC.unienv_of_hyps hyps in
        let xf = EcTyping.trans_gamexfun env ue (gp, ix) in
        if not (EcUnify.UniEnv.closed ue) then
          tc_error pe "cannot infer all the indices of the procedure";
        let xf = EcCoreSubst.Fsubst.xf_subst (EcUnify.UniEnv.close_subst ue) xf in
        { sp_path = xf.xf_path; sp_idx = Some xf.xf_idx; }) in
  let geqs =
    List.map
      (fun ((f1, f2), geq) -> dof f1, dof f2, doeq geq)
      feqs in
  let ginv = (omap doinv inv) in (* FIXME: check *) 
  geqs, ginv

(* -------------------------------------------------------------------- *)
(* The index variables and the local variables of the goal: they have
   the same value on both sides ([res{1} + k = res{2} + k]). *)
let is_rigid hyps x =
     List.exists (EcIdent.id_equal x)
       (  (LDecl.tohyps hyps).h_tvar.idxvars
        @ declared_indices (LDecl.toenv hyps))
  || (try
        match LDecl.by_id x hyps with
        | EcBaseLogic.LD_var _ -> true
        | _ -> false
      with LDecl.LdeclError _ -> false)

(* -------------------------------------------------------------------- *)
let pre_eqobs (cm : crushmode) (tc : tcenv1) =
  let dt, ts = EcHiGoal.process_crushmode cm in
  EcPhlConseq.t_conseqauto ~delta:dt ?tsolve:ts tc

(* -------------------------------------------------------------------- *)
let t_eqobs_inS_ (info : sim_info) (tc : tcenv1) =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let es = tc1_as_equivS tc in
  let spec, inv = info.sim_hint in

  let inv = match inv with
  | Some inv -> inv
  | None -> let ml, mr = fst es.es_ml, fst es.es_mr in
  {ml;mr;inv=f_true}
  in

  let eqo =
    match info.sim_eqs with Some eqo -> eqo | None ->
      try  Mpv2.needed_eq ~rigid:(is_rigid hyps) env (es_po es)
      with _ -> tc_error !!tc "cannot infer the set of equalities" in
  
  let sim = init_sim hyps spec inv in
  let post = Mpv2.to_form_ts_inv eqo inv in

  let t_main tc =
    match info.sim_pos with
    | None ->
      FApi.t_last
        (FApi.t_try (FApi.t_seq EcPhlSkip.t_skip t_trivial))
        (t_eqobs_inS sim eqo tc)
    | Some(p1,p2) ->
      let _,sl2 = s_split env p1 es.es_sl in
      let _,sr2 = s_split env p2 es.es_sr in
      let _, eqi =
        try s_eqobs_in_full (stmt sl2) (stmt sr2) sim Mpv2.empty_local eqo
        with EqObsInError -> tc_error !!tc "cannot apply sim" in
      (EcPhlSeq.t_equiv_seq (p1, p2) (Mpv2.to_form_ts_inv eqi inv) @+ [
        t_id;
        fun tc ->
          FApi.t_last
            (EcPhlSkip.t_skip @! t_trivial)
            (t_eqobs_inS sim eqo tc)
      ]) tc in
  (EcPhlConseq.t_equivS_conseq (es_pr es) post @+
    [t_trivial;
      t_trivial;
      t_main]) tc
  
(* -------------------------------------------------------------------- *)
let t_eqobs_inS (cm : crushmode option) (info : sim_info) (tc : tcenv1) =
  FApi.t_last (t_eqobs_inS_ info) ((omap pre_eqobs cm |> odfl t_id) tc)

(* -------------------------------------------------------------------- *)
let process_eqobs_inS (cm : crushmode option) (info : psim_info) (tc : tcenv1) =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let es = tc1_as_equivS tc in
  let ml, mr = fst es.es_ml, fst es.es_mr in
  let sim_hint = process_hint ml mr !!tc hyps info.psim_hint in
  let sim_eqs =
    let process pf =
      process_eqs !!tc env (TTC.tc1_process_prhl_formula tc pf)
    in Option.map process info.psim_eqs in
  let sim_pos =
    info.psim_pos |>
      Option.map (fun (p1, p2) ->
        let p1 = EcLowPhlGoal.tc1_process_codegap1 tc (Some `Left , p1) in
        let p2 = EcLowPhlGoal.tc1_process_codegap1 tc (Some `Right, p2) in
        (p1, p2)
      )
  in

  let info = { sim_pos; sim_hint; sim_eqs; } in

  t_eqobs_inS cm info tc

(* -------------------------------------------------------------------- *)
let t_eqobs_inF_ (info : sim_info) (tc : tcenv1) =
  assert (Option.is_none info.sim_pos);  

  let env, hyps, _ = FApi.tc1_eflat tc in
  let ef = tc1_as_equivF tc in
  let fl = ef.ef_fl and fr = ef.ef_fr in

  let spec, inv = info.sim_hint in

  let eqo =
    match info.sim_eqs with Some eqo -> eqo | None ->
      try Mpv2.needed_eq ~rigid:(is_rigid hyps) env (ef_po ef)
      with _ -> tc_error !!tc "cannot infer the set of equalities" in

  let eqo = Mpv2.remove env pv_res pv_res eqo in

  let inv = match inv with
  | Some inv -> inv
  | None -> let ml, mr = ef.ef_ml, ef.ef_mr in
    {ml;mr;inv=f_true}
  in

  let sim = init_sim hyps spec inv in
  let ef' =
    try
      let _, eqi = f_eqobs_in fl fr sim eqo in
      destr_equivF (mk_inv_spec2 env inv (fl, fr, eqi, eqo))
    with EqObsInError -> tc_error !!tc "not able to process" in

  (EcPhlConseq.t_equivF_conseq (ef_pr ef') (ef_po ef') @+ [
    t_trivial;
    t_trivial;
     t_eqobs_inF sim eqo]) tc

(* -------------------------------------------------------------------- *)
let t_eqobs_inF (cm : crushmode option) (info : sim_info) (tc : tcenv1) =
  FApi.t_last (t_eqobs_inF_ info) ((omap pre_eqobs cm |> odfl t_id) tc)

(* -------------------------------------------------------------------- *)
let process_eqobs_inF (cm : crushmode option) (info : psim_info) (tc : tcenv1) =
  if Option.is_some info.psim_pos then
    tc_error !!tc "no positions excepted";

  let env, hyps, _ = FApi.tc1_eflat tc in
  let ef = tc1_as_equivF tc in
  let ml, mr = ef.ef_ml, ef.ef_mr in
  let sim_hint = process_hint ml mr !!tc hyps info.psim_hint in
  let fl = ef.ef_fl and fr = ef.ef_fr in
  let sim_eqs =
    let process pf =
      let _,(mle,mre) = Fun.equivF_memenv ml mr fl fr env in
      let hyps = LDecl.push_active_ts mle mre hyps in
      process_eqs !!tc env {ml; mr; inv=TTC.pf_process_form !!tc hyps tbool pf} 
    in Option.map process info.psim_eqs in
  
  let info = { sim_pos = None; sim_hint; sim_eqs; } in

  t_eqobs_inF cm info tc

(* -------------------------------------------------------------------- *)
let process_eqobs_in (cm : crushmode option) (info : psim_info) (tc : tcenv1) =
  let concl = FApi.tc1_goal tc in
  match concl.f_node with
  | FequivF _ -> process_eqobs_inF cm info tc
  | FequivS _ -> process_eqobs_inS cm info tc
  | _ -> tc_error_noXhl ~kinds:[`Equiv `Any] !!tc

(* -------------------------------------------------------------------- *)
let t_eqobs_in_r (cm : crushmode option) (info : sim_info) (tc : tcenv1) =
  let concl = FApi.tc1_goal tc in
  match concl.f_node with
  | FequivF _ -> t_eqobs_inF cm info tc
  | FequivS _ -> t_eqobs_inS cm info tc
  | _ -> tc_error_noXhl ~kinds:[`Equiv `Any] !!tc

(* -------------------------------------------------------------------- *)
let t_eqobs_in = FApi.t_low2 "eqobs-in" t_eqobs_in_r
