(* -------------------------------------------------------------------- *)
open EcUtils
open EcParsetree
open EcFol
open EcModules

open EcCoreGoal
open EcLowGoal
open EcLowPhlGoal
open EcMatching.Position

(* -------------------------------------------------------------------- *)
type ll_strategy =
  | LL_WP
  | LL_RND
  | LL_CALL of bool
  | LL_JUMP
  | LL_COND of ll_strategy list pair

(* -------------------------------------------------------------------- *)
let rec ll_strategy_of_stmt (env : EcEnv.env) (s : stmt) =
  List.rev_map (ll_strategy_of_instr env) s.s_node

and ll_strategy_of_instr (env : EcEnv.env) (i : instr) =
  match i.i_node with
  | Sasgn _ -> LL_WP
  | Srnd  _ -> LL_RND

  | Scall (_, p, _) ->
      let p    = EcEnv.NormMp.norm_xfun env p.xf_path in
      let proc = EcEnv.Fun.by_xpath p env in
      let defn = match proc.f_def with FBdef _ -> true | _ -> false in
      LL_CALL defn

  | Sif (_, s1, s2) ->
      let st1 = ll_strategy_of_stmt env s1 in
      let st2 = ll_strategy_of_stmt env s2 in
      LL_COND (st1, st2)

  | _ -> LL_JUMP

(* -------------------------------------------------------------------- *)
let ll_trivial = EcPhlAuto.t_pl_trivial ~bases:["random"; "lossless"]

(* -------------------------------------------------------------------- *)
let rec apply_ll_strategy (lls : ll_strategy list) tc =
  match lls with
  | [] ->
      t_id tc

  | lls1 :: lls ->
      FApi.t_last (apply_ll_strategy lls) (apply_ll_strategy1 lls1 tc)

and apply_ll_strategy1 (lls : ll_strategy) tc =
  tc |> match lls with

  | LL_WP ->
      EcPhlWp.t_wp (Some (Single (GapBefore (EcMatching.Position.cpos1_last))))

  | LL_RND ->
      let m = EcIdent.create "&hr" in 
         EcPhlRnd.t_bdhoare_rnd PNoRndParams
      @> EcPhlConseq.t_bdHoareS_conseq {m;inv=f_true} {m;inv=f_true}
      @~ FApi.t_on1 (-1) ~ttout:ll_trivial t_id

  | LL_CALL _ ->
      let m = EcIdent.create "&hr" in 
         EcPhlCall.t_bdhoare_call {m;inv=f_true} {m;inv=f_true} None

  | LL_JUMP ->
      let m = EcIdent.create "&hr" in
        ( EcPhlSeq.t_bdhoare_seq
           (GapBefore (EcMatching.Position.cpos1_last))
           ({m;inv=f_true}, {m;inv=f_true},
            {m;inv=f_r1}, {m;inv=f_r1}, {m;inv=f_r0}, {m;inv=f_r1})

        @~ FApi.t_onalli (function
           | 1 -> t_id
           | 2 -> t_id
           | _ -> t_close ll_trivial))

        @~ FApi.t_rotate `Left 1

  | LL_COND (lls1, lls2) ->
    let m = EcIdent.create "&hr" in
      let condtc =
        EcPhlCond.t_bdhoare_cond
        @+ [apply_ll_strategy lls1; apply_ll_strategy lls2]
      in

        ( EcPhlSeq.t_bdhoare_seq
           (GapBefore (EcMatching.Position.cpos1_last)) ({m;inv=f_true}, {m;inv=f_true}, {m;inv=f_r1}, {m;inv=f_r1}, {m;inv=f_r0}, {m;inv=f_r1})

        @~ FApi.t_onalli (function
           | 1 -> t_id
           | 2 -> condtc
           | _ -> t_close ll_trivial))

        @~ FApi.t_rotate `Left 1

(* -------------------------------------------------------------------- *)
let t_lossless1_r tc =
  let env = FApi.tc1_env tc in
  let lls = ll_strategy_of_stmt env (tc1_as_bdhoareS tc).bhs_s in

  let tt =
    (  apply_ll_strategy lls
    @~ FApi.t_onall (FApi.t_try EcPhlSkip.t_skip))
    @~ FApi.t_onall (EcLowGoal.t_crush ~delta:true) in

  let tactic =
    let m = EcIdent.create "&hr" in 
    let f_r1: EcAst.ss_inv = {m; inv = f_r1} in
    (EcPhlConseq.t_bdHoareS_conseq {m;inv=f_true} {m;inv=f_true}
        @~ FApi.t_on1 (-1) ~ttout:ll_trivial
             (EcPhlConseq.t_bdHoareS_conseq_bd FHeq f_r1))
        @~ FApi.t_on1 (-1) ~ttout:ll_trivial
             tt

  in FApi.t_onall ll_trivial (tactic tc)

(* -------------------------------------------------------------------- *)
let t_lossless tc =
  let env = FApi.tc1_env tc in

  let t_single =
    (  FApi.t_try EcPhlFun.t_bdhoareF_fun_def
       @! t_lossless1_r
       @! FApi.t_do `Maybe None
            (FApi.t_seq EcPhlFun.t_bdhoareF_fun_def t_lossless1_r)) in

  let tc_error tc =
    tc_error !!tc "invalid initial goal for `islossless`" in

  match f_node (FApi.tc1_goal tc) with
  | FbdHoareF bdf -> begin
    let p    = EcEnv.NormMp.norm_xf env bdf.bhf_f in
    let proc = EcEnv.Fun.by_xfun p env in
    match proc.f_def with FBdef _ -> () | _ -> tc_error tc
    end;
    t_single tc

  | FbdHoareS _ -> t_single tc

  | FequivS hs ->
    let ml, mr = fst hs.es_ml, fst hs.es_mr in
      ((EcPhlSeq.t_equiv_seq_onesided `Left (EcMatching.Position.codegap1_start) {m=ml;inv=f_true} {m=ml;inv=f_true}) @+
         [ (EcPhlSeq.t_equiv_seq_onesided `Right (EcMatching.Position.codegap1_start) {m=mr;inv=f_true} {m=mr;inv=f_true}) @+
             [ EcPhlSkip.t_skip @! t_trivial ;
               t_single
             ];
           t_single
      ]) tc

  | _ -> tc_error tc
