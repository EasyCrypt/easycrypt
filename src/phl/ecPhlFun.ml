(* -------------------------------------------------------------------- *)
open EcUtils
open EcPath
open EcAst
open EcTypes
open EcFol
open EcMemory
open EcModules
open EcEnv
open EcPV
open EcSubst

open EcCoreGoal
open EcLowPhlGoal

module TTC = EcProofTyping

(* FIXME: oracles should ensure they preserve the state of the adversaries
 *
 * Two solutions:
 *   - add the equalities in the pre and post.
 *   - ensure that oracle doesn't write the adversaries states
 *
 * See [ospec] in [equivF_abs_spec / equivF_abs_upto] *)

(* -------------------------------------------------------------------- *)
let check_oracle_use (_pf : proofenv) env adv o =
  let restr = { mr_empty with ur_neg = Sx.empty, Sm.singleton adv } in

  (* This only checks the memory restrictions. *)
  EcTyping.check_mem_restr_fun env o restr

let check_concrete pf env f =
  if NormMp.is_abstract_fun f env then
    tc_error_lazy pf (fun fmt ->
      let ppe = EcPrinting.PPEnv.ofenv env in
      Format.fprintf fmt
        "The function %a is abstract. Provide an invariant to the [proc] tactic"
        (EcPrinting.pp_funname ppe) f)

(* -------------------------------------------------------------------- *)
(* Index parameters of oracles.

   An abstract procedure may call its oracles at any index: a judgment
   on an oracle with index parameters is stated for fresh index
   variables, added to the hypotheses of the subgoal (see [mutate_abs]).

   This is not expressible when the judgment on the oracle is itself
   the hypothesis of an implication (the losslessness hypothesis of
   the abstract procedure): index variables are only quantified in
   prenex position, by a lemma or by the hypotheses of a goal. *)
let oracle_idxvars hyps env (o : xpath) =
  let names = List.map EcIdent.name (Fun.by_xpath o env).f_sig.fs_iparams in
  LDecl.fresh_idxvars hyps names

let tidx (ids : EcIdent.t list) =
  List.map (fun x -> TIVar x) ids

let xfun_of_oracle (ids : EcIdent.t list) (o : xpath) =
  EcAst.xfun ~idx:(tidx ids) o

let check_no_indexed_oracles pf env (os : xpath list) =
  List.iter (fun o ->
    if EcLowPhlGoal.has_iparams env o then
      tc_error_lazy pf (fun fmt ->
        let ppe = EcPrinting.PPEnv.ofenv env in
        Format.fprintf fmt
          "the oracle %a has index parameters: the losslessness of an \
           abstract procedure calling it is not supported (it would \
           quantify over the indices of the oracle under an implication)"
          (EcPrinting.pp_funname ppe) o)) os

(* The subgoals [(ids, f)] of an abstract procedure rule: [ids] are the
   fresh index variables of [f]. *)
let mutate_abs tc vx (sg : (EcIdent.t list * form) list) =
  let hyps = FApi.tc1_hyps tc in
  let sg = List.map (fun (ids, f) -> (LDecl.add_idxvars ids hyps, f)) sg in
  FApi.xmutate1_hyps tc vx sg

(* -------------------------------------------------------------------- *)
(* [forall (O <: ...), islossless O.o => islossless A(O).a[:idx]].  The
   oracles must not have index parameters (see [oracle_idxvars]). *)
let lossless_hyps pf env top sub (idx : tindex list) =
  let clear_to_top = { mr_empty with ur_neg = Sx.empty, Sm.singleton top } in

  let sig_ = EcEnv.NormMp.sig_of_mp env top in
  let bd =
    List.map
      (fun (id, mt) ->
         (id, GTmodty (mt, clear_to_top))
      ) sig_.mis_params
  in
  (* WARN: this implies that the oracle do not have access to top *)
  let args  = List.map (fun (id,_) -> EcPath.mident id) sig_.mis_params in
  let concl =
    f_losslessF (EcAst.xfun ~idx (EcPath.xpath (EcPath.m_apply top args) sub)) in
  let calls =
    let name = sub in
    (EcSymbols.Msym.find name sig_.mis_oinfos) |> OI.allowed
  in
  let penv =
    List.fold_left
      (fun env (id, mt) -> EcEnv.Mod.bind_local id (mt, clear_to_top) env)
      env sig_.mis_params in
  (* The callers check the oracles of the goal first, with a better
     error message: this is a safeguard. *)
  check_no_indexed_oracles pf penv calls;
  let hyps = List.map (fun o -> f_losslessF (EcAst.xfun o)) calls in
    f_forall bd (f_imps hyps concl)

(* -------------------------------------------------------------------- *)
let subst_pre env fs (m : memory) s =
  let fresh ov =
    match ov.ov_name with
    | None   -> assert false;
    | Some v -> { v_name = v; v_type = ov.ov_type }
  in
  let v = List.map (fun v -> f_pvloc (fresh v) m) fs.fs_anames in
  PVM.add env pv_arg m (map_ss_inv ~m f_tuple v).inv s

(* ------------------------------------------------------------------ *)
let t_hoareF_fun_def_r tc =
  let env = FApi.tc1_env tc in
  let hf = tc1_as_hoareF tc in
  let f = NormMp.norm_xf env hf.hf_f in
  check_concrete !!tc env f.xf_path;
  let (memenv, (fsig, fdef), env) = Fun.hoareS hf.hf_m f env in
  let m = EcMemory.memory memenv in
  let fres = odfl {m;inv=f_tt} (omap (ss_inv_of_expr m) fdef.f_ret) in
  let post, epost = POE.destruct (hf_po hf).hsi_inv in
  let post = {m=(hf_po hf).hsi_m;inv=post} in
  let post = map_ss_inv2 (PVM.subst1 env pv_res m) fres  post in
  let pre  = map_ss_inv1 (PVM.subst env (subst_pre env fsig m PVM.empty)) (hf_pr hf) in
  let post = { hsi_m = post.m; hsi_inv = POE.mk post.inv epost; } in
  let concl' = f_hoareS (snd memenv) pre fdef.f_body post in
  FApi.xmutate1 tc `FunDef [concl']

(* ------------------------------------------------------------------ *)
let t_ehoareF_fun_def_r tc =
  let env = FApi.tc1_env tc in
  let hf = tc1_as_ehoareF tc in
  let f = NormMp.norm_xf env hf.ehf_f in
  check_concrete !!tc env f.xf_path;
  let (memenv, (fsig, fdef), env) = Fun.hoareS hf.ehf_m f env in
  let m = EcMemory.memory memenv in
  let fres  = odfl {m;inv=f_tt} (omap (ss_inv_of_expr m) fdef.f_ret) in
  let post  = map_ss_inv2 (PVM.subst1 env pv_res m) fres (ehf_po hf) in
  let pre   = map_ss_inv1 (PVM.subst env (subst_pre env fsig m PVM.empty)) (ehf_pr hf) in
  let concl' = f_eHoareS (snd memenv) pre fdef.f_body post in
  FApi.xmutate1 tc `FunDef [concl']

(* ------------------------------------------------------------------ *)
let t_bdhoareF_fun_def_r tc =
  let env = FApi.tc1_env tc in
  let bhf = tc1_as_bdhoareF tc in
  let f = NormMp.norm_xf env bhf.bhf_f in
  check_concrete !!tc env f.xf_path;
  let (memenv, (fsig, fdef), env) = Fun.hoareS bhf.bhf_m f env in
  let m = EcMemory.memory memenv in
  let fres = odfl {m;inv=f_tt} (omap (ss_inv_of_expr m) fdef.f_ret) in
  let post = map_ss_inv2 (PVM.subst1 env pv_res m) fres (bhf_po bhf) in
  let spre = subst_pre env fsig m PVM.empty in
  let pre = map_ss_inv1 (PVM.subst env spre) (bhf_pr bhf) in
  let bd  = map_ss_inv1 (PVM.subst env spre) (bhf_bd bhf) in
  let concl' = f_bdHoareS (snd memenv) pre fdef.f_body post bhf.bhf_cmp bd in
  FApi.xmutate1 tc `FunDef [concl']

(* ------------------------------------------------------------------ *)
let t_equivF_fun_def_r tc =
  let env = FApi.tc1_env tc in
  let ef = tc1_as_equivF tc in
  let ml, mr = ef.ef_ml, ef.ef_mr in
  let fl = NormMp.norm_xf env ef.ef_fl in
  let fr = NormMp.norm_xf env ef.ef_fr in
  check_concrete !!tc env fl.xf_path; check_concrete !!tc env fr.xf_path;
  let (menvl, eqsl, menvr, eqsr, env) = Fun.equivS ml mr fl fr env in
  let (fsigl, fdefl) = eqsl in
  let (fsigr, fdefr) = eqsr in
  let fresl = odfl {m=ml;inv=f_tt} (omap (ss_inv_of_expr ml) fdefl.f_ret) in
  let fresr = odfl {m=mr;inv=f_tt} (omap (ss_inv_of_expr mr) fdefr.f_ret) in
  let s = PVM.add env pv_res ml fresl.inv PVM.empty in
  let s = PVM.add env pv_res mr fresr.inv s in
  let post = map_ts_inv1 (PVM.subst env s) (ef_po ef) in
  let s = subst_pre env fsigl ml PVM.empty in
  let s = subst_pre env fsigr mr s in
  let pre = map_ts_inv1 (PVM.subst env s) (ef_pr ef) in
  let concl' = f_equivS (snd menvl) (snd menvr) pre fdefl.f_body fdefr.f_body post in
  FApi.xmutate1 tc `FunDef [concl']

(* -------------------------------------------------------------------- *)
let t_hoareF_fun_def   = FApi.t_low0 "hoare-fun-def"   t_hoareF_fun_def_r
let t_ehoareF_fun_def  = FApi.t_low0 "ehoare-fun-def"  t_ehoareF_fun_def_r
let t_bdhoareF_fun_def = FApi.t_low0 "bdhoare-fun-def" t_bdhoareF_fun_def_r
let t_equivF_fun_def   = FApi.t_low0 "equiv-fun-def"   t_equivF_fun_def_r

(* -------------------------------------------------------------------- *)
let t_fun_def_r tc =
  let th  = t_hoareF_fun_def
  and teh = t_ehoareF_fun_def
  and tbh = t_bdhoareF_fun_def
  and te  = t_equivF_fun_def in

  t_hF_or_bhF_or_eF ~th ~teh ~tbh ~te tc

let t_fun_def = FApi.t_low0 "fun-def" t_fun_def_r

(* -------------------------------------------------------------------- *)
module FunAbsLow = struct
  (* The subgoals are pairs [(ids, f)]: [ids] are fresh index variables
     of [f], standing for the indices of the calls to an oracle. *)

  (* ------------------------------------------------------------------ *)
  let hoareF_abs_spec _pf hyps env (f : xfun) inv =
    let (top, _, oi, _) = EcLowPhlGoal.abstract_info_xf env f in
    let fv = PV.fv env inv.m inv.inv in
    PV.check_depend env fv top;
    let ospec o =
      let ids = oracle_idxvars hyps env o in
      (ids, f_hoareF inv (xfun_of_oracle ids o) (POE.lift inv)) in
    let sg = List.map ospec (OI.allowed oi) in
    (inv, inv, sg)

  (* ------------------------------------------------------------------ *)
  let ehoareF_abs_spec _pf hyps env (f : xfun) (inv: ss_inv) =
    let (top, _, oi, _) = EcLowPhlGoal.abstract_info_xf env f in
    let fv = PV.fv env inv.m inv.inv in
    PV.check_depend env fv top;
    let ospec o =
      let ids = oracle_idxvars hyps env o in
      (ids, f_eHoareF inv (xfun_of_oracle ids o) inv) in
    let sg = List.map ospec (OI.allowed oi) in
    (inv, inv, sg)

  (* ------------------------------------------------------------------ *)
  let bdhoareF_abs_spec pf env (f : xfun) inv =
    (* [nf] is [f] with procedure aliases followed: the lossless
       hypothesis must be about the procedure of [top] that is actually
       executed, not about the (possibly differently named) alias. An
       alias has the index parameters of its target: the indices of [f]
       are valid for [nf]. *)
    let (top, nf, oi, _) = EcLowPhlGoal.abstract_info_xf env f in
    let fv = PV.fv env inv.m inv.inv in

    PV.check_depend env fv top;
    check_no_indexed_oracles pf env (OI.allowed oi);
    let ospec o =
      check_oracle_use pf env top o;
      f_bdHoareF inv (EcAst.xfun o) inv FHge {m=inv.m;inv=f_r1} in

    let sg = List.map ospec (OI.allowed oi) in
    let ll = lossless_hyps pf env top nf.x_sub f.xf_idx in
    (inv, inv, List.map (fun f -> ([], f)) (ll :: sg))

  (* ------------------------------------------------------------------ *)
  let equivF_abs_spec pf hyps env (fl : xfun) (fr : xfun) (inv: ts_inv) =
    let (topl, _fl, oil, sigl), (topr, _fr, oir, sigr) =
      EcLowPhlGoal.abstract_info2_xf env fl fr
    in

    let ml, mr = inv.ml, inv.mr in
    let fvl = PV.fv env inv.ml inv.inv in
    let fvr = PV.fv env inv.mr inv.inv in
    PV.check_depend env fvl topl;
    PV.check_depend env fvr topr;
    let eqglob = ts_inv_eqglob topl ml topr mr in

    let ospec o_l o_r =
      let use =
        try
          check_oracle_use pf env topl o_l;
          check_oracle_use pf env topr o_r;
          false
        with _ -> true
      in

      (* The two oracles are called at the same indices. *)
      let ids = oracle_idxvars hyps env o_l in
      if List.compare_lengths ids (Fun.by_xpath o_r env).f_sig.fs_iparams <> 0 then
        tc_error pf "the oracles do not have the same number of index parameters";
      let xo_l = xfun_of_oracle ids o_l in
      let xo_r = xfun_of_oracle ids o_r in

      let fo_l = EcEnv.Fun.by_xfun xo_l env in
      let fo_r = EcEnv.Fun.by_xfun xo_r env in

      let eq_params =
        f_eqparams
          fo_l.f_sig.fs_arg fo_l.f_sig.fs_anames ml
          fo_r.f_sig.fs_arg fo_r.f_sig.fs_anames mr in

      let eq_res =
        f_eqres fo_l.f_sig.fs_ret ml fo_r.f_sig.fs_ret mr in

      let invs = if use then [eqglob; inv] else [inv] in
      let pre  = map_ts_inv (fun invs -> EcFol.f_ands (eq_params :: invs)) invs in
      let post = map_ts_inv (fun invs -> EcFol.f_ands (eq_res :: invs)) invs in
      (ids, f_equivF pre xo_l xo_r post)
    in

    let sg = List.map2 ospec (OI.allowed oil) (OI.allowed oir) in

    let eq_params =
      f_eqparams
        sigl.fs_arg sigl.fs_anames ml
        sigr.fs_arg sigr.fs_anames mr in

    let eq_res = ts_inv_eqres sigl.fs_ret ml sigr.fs_ret mr in
    let lpre   = [eqglob;inv] in
    let pre    = map_ts_inv (fun lpre -> f_ands (eq_params::lpre)) lpre in
    let post   = map_ts_inv f_ands [eq_res; eqglob; inv] in

    (pre, post, sg)
end

(* ------------------------------------------------------------------ *)
let t_hoareF_abs_r inv tc =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let hf = tc1_as_hoareF tc in
  let pre, post, sg = FunAbsLow.hoareF_abs_spec !!tc hyps env hf.hf_f inv in

  let tactic tc = mutate_abs tc `FunAbs sg in
  FApi.t_last tactic (EcPhlConseq.t_hoareF_conseq pre (POE.lift post) tc)

let t_ehoareF_abs_r inv tc =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let hf = tc1_as_ehoareF tc in
  let pre, post, sg = FunAbsLow.ehoareF_abs_spec !!tc hyps env hf.ehf_f inv in

  let tactic tc = mutate_abs tc `FunAbs sg in
  FApi.t_last tactic (EcPhlConseq.t_ehoareF_conseq pre post tc)

(* ------------------------------------------------------------------ *)
let t_bdhoareF_abs_ge_r inv tc =
  let env = FApi.tc1_env tc in
  let bhf = tc1_as_bdhoareF tc in

  match bhf.bhf_cmp with
  | FHge when f_equal (bhf_bd bhf).inv f_r1 ->
      let pre, post, sg =
        FunAbsLow.bdhoareF_abs_spec !!tc env bhf.bhf_f inv
      in
      let tactic tc = mutate_abs tc `FunAbs sg in
      FApi.t_last tactic (EcPhlConseq.t_bdHoareF_conseq pre post tc)

  | _ -> tc_error !!tc "bound must \">= 1%%r\""

let t_bdhoareF_abs_r inv tc =
  let bhf = tc1_as_bdhoareF tc in

  match bhf.bhf_cmp with
  | FHeq when f_equal (bhf_bd bhf).inv f_r1 ->
    let tc = FApi.t_seqsub (EcPhlConseq.t_bdHoareF_conseq_bd FHge (bhf_bd bhf)) [EcLowGoal.t_close EcLowGoal.t_trivial; t_bdhoareF_abs_ge_r inv] tc in
    let pl_goal_count = FApi.tc_count tc - 3 in
    assert (pl_goal_count >= 0);
    FApi.t_lasts (EcPhlConseq.t_bdHoareF_conseq_bd FHeq (bhf_bd bhf) |- FApi.t_first (EcLowGoal.t_close EcLowGoal.t_trivial)) pl_goal_count tc
  | FHge when f_equal (bhf_bd bhf).inv f_r1 ->
      t_bdhoareF_abs_ge_r inv tc
  | _ -> tc_error !!tc "bound must \"= 1%%r\" or \">= 1%%r\""

(* ------------------------------------------------------------------ *)
let t_equivF_abs_r inv tc =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let ef = tc1_as_equivF tc in
  let pre, post, sg =
    FunAbsLow.equivF_abs_spec !!tc hyps env ef.ef_fl ef.ef_fr inv
  in

  let tactic tc = mutate_abs tc `FunAbs sg in
    FApi.t_last tactic (EcPhlConseq.t_equivF_conseq pre post tc)

(* -------------------------------------------------------------------- *)
let t_hoareF_abs   = FApi.t_low1 "hoare-fun-abs"   t_hoareF_abs_r
let t_ehoareF_abs  = FApi.t_low1 "ehoare-fun-abs"  t_ehoareF_abs_r
let t_bdhoareF_abs = FApi.t_low1 "bdhoare-fun-abs" t_bdhoareF_abs_r
let t_equivF_abs   = FApi.t_low1 "equiv-fun-abs"   t_equivF_abs_r

(* -------------------------------------------------------------------- *)
module UpToLow = struct
  (* ------------------------------------------------------------------ *)
  let equivF_abs_upto pf hyps env weakened_pre (fl : xfun) (fr : xfun)
      (bad: ss_inv) (invP: ts_inv) (invQ: ts_inv) =
    let weakened_pre = Option.value ~default:false weakened_pre in

    (* [nfl] is [fl] with procedure aliases followed (see below). *)
    let (topl, nfl, oil, sigl), (topr, _nfr, oir, sigr) =
      EcLowPhlGoal.abstract_info2_xf env fl fr
    in

    let ml, mr = invP.ml, invP.mr in
    let bad = ss_inv_rebind bad invP.mr in
    let bad2 = ss_inv_generalize_left bad invP.ml in
    let allinv = map_ts_inv f_ands [bad2; invP; invQ] in
    let fvl = PV.fv env ml allinv.inv in
    let fvr = PV.fv env mr allinv.inv in

    PV.check_depend env fvl topl;
    PV.check_depend env fvr topr;

    (* FIXME: check there is only global variable *)
    let eqglob = ts_inv_eqglob topl ml topr mr in

    let ospec o_l o_r =
      check_oracle_use pf env topl o_l;
      check_oracle_use pf env topr o_r;

      (* The two oracles are called at the same indices.  The three
         subgoals of a pair of oracles have the same index variables. *)
      let ids = oracle_idxvars hyps env o_l in
      if List.compare_lengths ids (Fun.by_xpath o_r env).f_sig.fs_iparams <> 0 then
        tc_error pf "the oracles do not have the same number of index parameters";
      let xo_l = xfun_of_oracle ids o_l in
      let xo_r = xfun_of_oracle ids o_r in

      let fo_l = EcEnv.Fun.by_xfun xo_l env in
      let fo_r = EcEnv.Fun.by_xfun xo_r env in
      let eq_params =
        ts_inv_eqparams
          fo_l.f_sig.fs_arg fo_l.f_sig.fs_anames ml
          fo_r.f_sig.fs_arg fo_r.f_sig.fs_anames mr in

      let eq_res =
        ts_inv_eqres fo_l.f_sig.fs_ret ml fo_r.f_sig.fs_ret mr in

      let pre   = map_ts_inv EcFol.f_ands [map_ts_inv1 EcFol.f_not bad2; eq_params; invP] in
      let post  = map_ts_inv3 EcFol.f_if_simpl bad2 invQ (map_ts_inv2 f_and eq_res invP) in
      let cond1 = f_equivF pre xo_l xo_r post in
      if not weakened_pre then
        let cond2 =
          let f_r1 = {m=invQ.ml; inv=f_r1} in
          let concl = ts_inv_lower_left1 (fun bq -> (f_bdHoareF bq xo_l bq FHeq f_r1)) invQ in
          f_forall_mems_ss_inv (mr, abstract_mt)
            (map_ss_inv2 f_imp bad concl) in
        let cond3 =
          let f_r1 = {m=invQ.mr; inv=f_r1} in
          let bq = map_ts_inv2 f_and bad2 invQ in
            f_forall_mems_ss_inv (ml, abstract_mt) (ts_inv_lower_right1 (fun bq -> f_bdHoareF bq xo_r bq FHeq f_r1) bq) in

        List.map (fun f -> (ids, f)) [cond1; cond2; cond3]
      else
        let cond2 =
          let concl = ts_inv_lower_left1 (fun bq -> (f_hoareF bq xo_l (POE.lift bq))) invQ in
          f_forall_mems_ss_inv (mr, abstract_mt)
            (map_ss_inv2 f_imp bad concl) in
        let cond3 =
          let bq = map_ts_inv2 f_and bad2 invQ in
            f_forall_mems_ss_inv (ml, abstract_mt) (ts_inv_lower_right1 (fun bq -> f_hoareF bq xo_r (POE.lift bq)) bq) in

        List.map (fun f -> (ids, f)) [cond1; cond2; cond3]
    in

    (* The losslessness hypothesis on the adversary does not support
       oracles with index parameters: report the oracles of the goal,
       not the parameters of the module type of [topl]. *)
    if not weakened_pre then
      check_no_indexed_oracles pf env (OI.allowed oil);

    let sg = List.map2 ospec (OI.allowed oil) (OI.allowed oir) in
    let sg = List.flatten sg in
    let lossless_a = if not weakened_pre then
       [ lossless_hyps pf env topl nfl.x_sub fl.xf_idx ]
    else
      [ f_losslessF fl; f_losslessF fr ]
    in
    let lossless_a = List.map (fun f -> ([], f)) lossless_a in
    let sg = lossless_a @ sg in

    let eq_params =
      ts_inv_eqparams
        sigl.fs_arg sigl.fs_anames ml
        sigr.fs_arg sigr.fs_anames mr in

    let eq_res = ts_inv_eqres sigl.fs_ret ml sigr.fs_ret mr in

    let pre  = [eqglob;invP] in
    let pre  = map_ts_inv3 f_if_simpl bad2 invQ (map_ts_inv f_ands (eq_params::pre)) in
    let post = map_ts_inv3 f_if_simpl bad2 invQ (map_ts_inv f_ands [eq_res;eqglob;invP]) in

    (pre, post, sg)
end

(* -------------------------------------------------------------------- *)
let t_equivF_abs_upto_r weakened_pre bad invP invQ tc =
  let env, hyps, _ = FApi.tc1_eflat tc in
  let ef = tc1_as_equivF tc in
  let pre, post, sg =
    UpToLow.equivF_abs_upto !!tc hyps env weakened_pre ef.ef_fl ef.ef_fr bad invP invQ
  in

  let tactic tc = mutate_abs tc `FunUpto sg in
  FApi.t_last tactic (EcPhlConseq.t_equivF_conseq pre post tc)

let t_equivF_abs_upto = t_equivF_abs_upto_r

(* -------------------------------------------------------------------- *)
module ToCodeLow = struct
  (* ------------------------------------------------------------------ *)
  let to_code env (f : EcAst.xfun) m =
    let fd = Fun.by_xfun f env in
    let me = EcMemory.empty_local ~witharg:false m in

    let args =
      let freshen_arg i ov =
        match ov.ov_name with
        | None   -> { ov with ov_name = Some (Printf.sprintf "arg%d" (i + 1)) }
        | Some _ -> ov
      in List.mapi freshen_arg fd.f_sig.fs_anames
    in

    let (me, args) = EcMemory.bindall_fresh args me in

    let res = { ov_name = Some "r"; ov_type = fd.f_sig.fs_ret; } in

    let me, res = EcMemory.bind_fresh res me in

    let eargs = List.map (fun v -> e_var (pv_loc (oget v.ov_name)) v.ov_type) args in
    let args =
      let var ov = { v_name = oget ov.ov_name; v_type = ov.ov_type } in
      List.map var args
    in

    let icall =
      i_call (Some (LvVar (pv_loc (oget res.ov_name), res.ov_type)), f, eargs)
    in (me, stmt [icall], res, args)

  let add_var env vfrom mfrom v m s =
    PVM.add env vfrom mfrom (f_pvar (pv_loc (oget v.ov_name)) v.ov_type m).inv s

  let add_var_tuple env vfrom mfrom vs m s =
    let vs =
      List.map (fun v -> f_pvar (pv_loc v.v_name) v.v_type m) vs
    in PVM.add env vfrom mfrom (map_ss_inv ~m f_tuple vs).inv s
end

(* -------------------------------------------------------------------- *)
let t_fun_to_code_hoare_r tc =
  let env = FApi.tc1_env tc in
  let hf = tc1_as_hoareF tc in
  let f = hf.hf_f in
  let m = hf.hf_m in
  let (m0, mt), st, r, a = ToCodeLow.to_code env f m in
  assert (EcIdent.id_equal m0 m);
  let spr = ToCodeLow.add_var_tuple env pv_arg m a m PVM.empty in
  let spo = ToCodeLow.add_var env pv_res m r m PVM.empty in
  let pre  = PVM.subst env spr (hf_pr hf).inv in
  let post = POE.map (PVM.subst env spo) (hf_po hf).hsi_inv in
  let concl = f_hoareS mt {m;inv=pre} st {hsi_m=m;hsi_inv=post} in
  FApi.xmutate1 tc `FunToCode [concl]

(* -------------------------------------------------------------------- *)
let t_fun_to_code_ehoare_r tc =
  let env = FApi.tc1_env tc in
  let hf = tc1_as_ehoareF tc in
  let f = hf.ehf_f in
  let m = hf.ehf_m in
  let (m0, mt), st, r, a = ToCodeLow.to_code env f m in
  assert (EcIdent.id_equal m0 m);
  let spr = ToCodeLow.add_var_tuple env pv_arg m a m PVM.empty in
  let spo = ToCodeLow.add_var env pv_res m r m PVM.empty in

  let pre = PVM.subst env spr (ehf_pr hf).inv in
  let post = PVM.subst env spo (ehf_po hf).inv in
  let concl = f_eHoareS mt {m;inv=pre} st {m;inv=post} in

  FApi.xmutate1 tc `FunToCode [concl]

(* -------------------------------------------------------------------- *)
let t_fun_to_code_bdhoare_r tc =
  let env = FApi.tc1_env tc in
  let hf = tc1_as_bdhoareF tc in
  let m = hf.bhf_m in
  let f = hf.bhf_f in
  let (m0, mt), st, r, a = ToCodeLow.to_code env f m in
  assert (EcIdent.id_equal m0 m);
  let spr = ToCodeLow.add_var_tuple env pv_arg m0 a m PVM.empty in
  let spo = ToCodeLow.add_var env pv_res m0 r m PVM.empty in
  let pre  = PVM.subst env spr (bhf_pr hf).inv in
  let post = PVM.subst env spo (bhf_po hf).inv in
  let bd   = PVM.subst env spr (bhf_bd hf).inv in
  let concl = f_bdHoareS mt {m;inv=pre} st {m;inv=post} hf.bhf_cmp {m;inv=bd} in
  FApi.xmutate1 tc `FunToCode [concl]

(* -------------------------------------------------------------------- *)
let t_fun_to_code_equiv_r tc =
  let env = FApi.tc1_env tc in
  let ef = tc1_as_equivF tc in
  let ml, mr = ef.ef_ml, ef.ef_mr in
  let (fl,fr) = ef.ef_fl, ef.ef_fr in
  let (ml0, mlt), sl, rl, al = ToCodeLow.to_code env fl ml in
  assert (EcIdent.id_equal ml0 ml);
  let (mr0, mrt), sr, rr, ar = ToCodeLow.to_code env fr mr in
  assert (EcIdent.id_equal mr0 mr);
  let spr =
    let s = PVM.empty in
    let s = ToCodeLow.add_var_tuple env pv_arg ml al ml s in
    let s = ToCodeLow.add_var_tuple env pv_arg mr ar mr s in
    s in
  let spo =
    let s = PVM.empty in
    let s = ToCodeLow.add_var env pv_res ml rl ml s in
    let s = ToCodeLow.add_var env pv_res mr rr mr s in
    s in
  let pre   = PVM.subst env spr (ef_pr ef).inv in
  let post  = PVM.subst env spo (ef_po ef).inv in
  let concl = f_equivS mlt mrt {ml;mr;inv=pre} sl sr {ml;mr;inv=post} in

  FApi.xmutate1 tc `FunToCode [concl]

let t_fun_to_code_eager_r tc =
  let env = FApi.tc1_env tc in
  let eg = tc1_as_eagerF tc in
  let ml, mr = eg.eg_ml, eg.eg_mr in
  let (fl,fr) = eg.eg_fl, eg.eg_fr in
  let (ml0, mlt), sl, rl, al = ToCodeLow.to_code env fl ml in
  assert (EcIdent.id_equal ml0 ml);
  let (mr0, mrt), sr, rr, ar = ToCodeLow.to_code env fr mr in
  assert (EcIdent.id_equal mr0 mr);
  let spr =
    let s = PVM.empty in
    let s = ToCodeLow.add_var_tuple env pv_arg ml0  al ml s in
    let s = ToCodeLow.add_var_tuple env pv_arg mr0 ar mr s in
    s in
  let spo =
    let s = PVM.empty in
    let s = ToCodeLow.add_var env pv_res ml0  rl ml s in
    let s = ToCodeLow.add_var env pv_res mr0 rr mr s in
    s in
  let pre   = PVM.subst env spr (eg_pr eg).inv in
  let post  = PVM.subst env spo (eg_po eg).inv in
  let concl =
    f_equivS mlt mrt {ml;mr;inv=pre} (s_seq eg.eg_sl sl) (s_seq sr eg.eg_sr) {ml;mr;inv=post} in
  FApi.xmutate1 tc `FunToCode [concl]

(* -------------------------------------------------------------------- *)
let t_fun_to_code_hoare   = FApi.t_low0 "hoare-fun-to-code"   t_fun_to_code_hoare_r
let t_fun_to_code_ehoare  = FApi.t_low0 "ehoare-fun-to-code"  t_fun_to_code_ehoare_r
let t_fun_to_code_bdhoare = FApi.t_low0 "bdhoare-fun-to-code" t_fun_to_code_bdhoare_r
let t_fun_to_code_equiv   = FApi.t_low0 "equiv-fun-to-code"   t_fun_to_code_equiv_r
let t_fun_to_code_eager   = FApi.t_low0 "eager-fun-to-code"   t_fun_to_code_eager_r

(* -------------------------------------------------------------------- *)
let t_fun_to_code_r tc =
  let th  = t_fun_to_code_hoare in
  let teh = t_fun_to_code_ehoare in
  let tbh = t_fun_to_code_bdhoare in
  let te  = t_fun_to_code_equiv in
  let teg = t_fun_to_code_eager in
  t_hF_or_bhF_or_eF ~th ~teh ~tbh ~te ~teg tc

let t_fun_to_code = FApi.t_low0 "fun-to-code" t_fun_to_code_r

(* -------------------------------------------------------------------- *)
let t_fun_r (inv: inv) tc =
  let th tc =
    let inv = match inv with
      | Inv_ss inv -> inv
      | _ -> tc_error !!tc "expected a single sided invariant" in
    let env = FApi.tc1_env tc in
    let h   = destr_hoareF (FApi.tc1_goal tc) in
      if   NormMp.is_abstract_fun h.hf_f.xf_path env
      then t_hoareF_abs inv tc
      else t_hoareF_fun_def tc

  and teh tc =
    let inv = match inv with
      | Inv_ss inv -> inv
      |  _ -> tc_error !!tc "expected a single sided invariant" in
    let env = FApi.tc1_env tc in
    let h   = destr_eHoareF (FApi.tc1_goal tc) in
      if   NormMp.is_abstract_fun h.ehf_f.xf_path env
      then t_ehoareF_abs inv tc
      else t_ehoareF_fun_def tc

  and tbh tc =
    let inv = match inv with
      | Inv_ss inv -> inv
      |  _ -> tc_error !!tc "expected a single sided invariant" in
    let env = FApi.tc1_env tc in
    let h   = destr_bdHoareF (FApi.tc1_goal tc) in
      if   NormMp.is_abstract_fun h.bhf_f.xf_path env
      then t_bdhoareF_abs inv tc
      else t_bdhoareF_fun_def tc

  and te tc =
    let inv = match inv with
      | Inv_ts inv -> inv
      | _ -> tc_error !!tc "expected a two sided invariant" in
    let env = FApi.tc1_env tc in
    let e   = destr_equivF (FApi.tc1_goal tc) in
      if   NormMp.is_abstract_fun e.ef_fl.xf_path env
      then t_equivF_abs inv tc
      else t_equivF_fun_def tc

  in
    t_hF_or_bhF_or_eF ~th ~teh ~tbh ~te tc

let t_fun = FApi.t_low1 "fun" t_fun_r

(* -------------------------------------------------------------------- *)
let process_fun_def tc =
  let t_cont tcenv =
    if FApi.tc_count tcenv = 2 then
      FApi.t_sub [EcLowGoal.t_trivial; EcLowGoal.t_id] tcenv
    else tcenv in
  t_cont (t_fun_def tc)

(* -------------------------------------------------------------------- *)
let process_fun_to_code tc =
  t_fun_to_code_r tc

(* -------------------------------------------------------------------- *)
let process_fun_upto_info info tc =
  let open EcParsetree in
  let hyps = FApi.tc1_hyps tc in
  let ml, mr = (EcIdent.create "&1", EcIdent.create "&2") in
  let env' = LDecl.inv_memenv ml mr hyps in
  let p = TTC.pf_process_form !!tc env' tbool info.fui_pre in
  let q = info.fui_pos |> omap (TTC.pf_process_form !!tc env' tbool) |> odfl f_true in
  let m = EcIdent.create "&hr" in
  let bad =
    let env' = LDecl.push_active_ss (EcMemory.abstract m) hyps in
    TTC.pf_process_form !!tc env' tbool info.fui_bad
  in
  (info.fui_is_ll_variant, { inv = bad; m }, { inv = p; ml; mr }, { inv = q; ml; mr })

(* -------------------------------------------------------------------- *)
let process_fun_upto info g =
  let (weakened_pre, bad, p, q) = process_fun_upto_info info g in
    t_equivF_abs_upto weakened_pre bad p q g

(* -------------------------------------------------------------------- *)
let process_fun_abs inv tc =
  let t_hoare tc =
    let hyps = FApi.tc1_hyps tc in
    let m = EcIdent.create "&hr" in
    let env' = LDecl.inv_memenv1 m hyps in
    let inv  = TTC.pf_process_form !!tc env' tbool inv in
    t_hoareF_abs {inv;m} tc

  and t_ehoare tc =
    let hyps = FApi.tc1_hyps tc in
    let m = EcIdent.create "&hr" in
    let env' = LDecl.inv_memenv1 m hyps in
    let inv  = TTC.pf_process_xreal !!tc env' inv in
    t_ehoareF_abs {inv;m} tc

  and t_bdhoare tc =
    let hyps = FApi.tc1_hyps tc in
    let m = EcIdent.create "&hr" in
    let env' = LDecl.inv_memenv1 m hyps in
    let inv  = TTC.pf_process_form !!tc env' tbool inv in
    t_bdhoareF_abs {inv;m} tc

  and t_equiv tc =
    let hyps = FApi.tc1_hyps tc in
    let ml, mr = EcIdent.create "&1", EcIdent.create "&2" in
    let env' = LDecl.inv_memenv ml mr hyps in
    let inv  = TTC.pf_process_form !!tc env' tbool inv in
    t_equivF_abs {inv;ml;mr} tc

  in
  t_hF_or_bhF_or_eF ~th:t_hoare ~teh:t_ehoare ~tbh:t_bdhoare ~te:t_equiv tc
