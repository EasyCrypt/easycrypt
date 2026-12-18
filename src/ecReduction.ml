(* -------------------------------------------------------------------- *)
open EcUtils
open EcIdent
open EcPath
open EcAst
open EcTypes
open EcModules
open EcFol
open EcEnv
open EcSubst

module BI = EcBigInt

(* -------------------------------------------------------------------- *)
exception IncompatibleType of env * (ty * ty)
exception IncompatibleForm of env * (form * form)
exception IncompatibleExpr of env * (expr * expr)

(* -------------------------------------------------------------------- *)
type 'a eqtest  = env -> 'a -> 'a -> bool
type 'a eqntest = env -> ?norm:bool -> 'a -> 'a -> bool
type 'a eqantest = env -> ?alpha:(EcIdent.t * ty) Mid.t -> ?norm:bool -> 'a -> 'a -> bool

module EqTest_base = struct
  (* ------------------------------------------------------------------ *)
  let rec for_targs (env : EcEnv.env) (ta1 : targs) (ta2 : targs) =
    let exception NotEqual in

    try
      if List.compare_lengths ta1.types ta2.types <> 0 then
        raise NotEqual;
      if List.compare_lengths ta1.indices ta2.indices <> 0 then
        raise NotEqual;
      if not (List.all2 tindex_equal ta1.indices ta2.indices) then
        raise NotEqual;
      if not (List.all2 (for_type env) ta1.types ta2.types) then
        raise NotEqual;
      true

    with NotEqual -> false

  and for_type (env : EcEnv.env) (t1 : ty) (t2 : ty) =
    ty_equal t1 t2 || for_type_r env t1 t2

  and for_type_r (env : EcEnv.env) (t1 : ty) (t2 : ty) =
    match t1.ty_node, t2.ty_node with
    | Tunivar uid1, Tunivar uid2 -> EcUid.uid_equal uid1 uid2

    | Tvar i1, Tvar i2 -> i1 = i2

    | Ttuple lt1, Ttuple lt2 ->
          List.length lt1 = List.length lt2
       && List.all2 (for_type env) lt1 lt2

    | Tfun (t1, t2), Tfun (t1', t2') ->
        for_type env t1 t1' && for_type env t2 t2'

    | Tglob m1, Tglob m2 -> EcIdent.id_equal m1 m2

    | Tconstr (p1, ta1), Tconstr (p2, ta2) when EcPath.p_equal p1 p2 ->
        if   for_targs env ta1 ta2
        then true
        else
          if   Ty.defined p1 env
          then for_type env (Ty.unfold p1 ta1 env) (Ty.unfold p2 ta2 env)
          else false

    | Tconstr(p1,lt1), _ when Ty.defined p1 env ->
        for_type env (Ty.unfold p1 lt1 env) t2

    | _, Tconstr(p2,lt2) when Ty.defined p2 env ->
        for_type env t1 (Ty.unfold p2 lt2 env)

    | _, _ -> false

  (* ------------------------------------------------------------------ *)
  let is_unit env ty = for_type env tunit ty
  let is_bool env ty = for_type env tbool ty
  let is_int  env ty = for_type env tint  ty

  (* ------------------------------------------------------------------ *)
  let for_type_exn env t1 t2 =
    if not (for_type env t1 t2) then
      raise (IncompatibleType (env, (t1, t2)))

  (* ------------------------------------------------------------------ *)
  let for_pv env ~norm p1 p2 =
    pv_equal p1 p2 || (norm && (pv_kind p1 = pv_kind p2) &&
      let p1 = NormMp.norm_pvar env p1 in
      let p2 = NormMp.norm_pvar env p2 in
      pv_equal p1 p2)

  (* ------------------------------------------------------------------ *)
  let for_xp env ~norm p1 p2 =
     EcPath.x_equal p1 p2 || (norm &&
       let p1 = NormMp.norm_xfun env p1 in
       let p2 = NormMp.norm_xfun env p2 in
       EcPath.x_equal p1 p2)

  (* ------------------------------------------------------------------ *)
  let for_xf env ~norm (f1 : xfun) (f2 : xfun) =
    for_xp env ~norm f1.xf_path f2.xf_path && xf_idx_equal f1 f2

  (* ------------------------------------------------------------------ *)
  let for_mp env ~norm p1 p2 =
     EcPath.m_equal p1 p2 || (norm &&
       let p1 = NormMp.norm_mpath env p1 in
       let p2 = NormMp.norm_mpath env p2 in
       EcPath.m_equal p1 p2)

  (* ------------------------------------------------------------------ *)
  let for_expr env ~norm =
    let module E = struct exception NotConv end in

    let find alpha id = odfl id (omap fst (Mid.find_opt id alpha)) in

    let noconv (f : expr -> expr -> bool) e1 e2 =
      try f e1 e2 with E.NotConv -> false in

    let check_binding env alpha (id1, ty1) (id2, ty2) =
      if not (for_type env ty1 ty2) then
        raise E.NotConv;
      Mid.add id1 (id2, ty2) alpha in

    let check_bindings env alpha b1 b2 =
      if List.length b1 <> List.length b2 then
        raise E.NotConv;
      List.fold_left2 (check_binding env) alpha b1 b2 in

    let check_lpattern alpha lp1 lp2 =
      match lp1, lp2 with
      | LSymbol (id1, _), LSymbol (id2, ty2) ->
          Mid.add id1 (id2, ty2) alpha

      | LTuple lid1, LTuple lid2 when List.length lid1 = List.length lid2 ->
          List.fold_left2
            (fun alpha (id1, _) (id2, ty2) -> Mid.add id1 (id2, ty2) alpha)
            alpha lid1 lid2

      | _, _ -> raise E.NotConv in

    let rec aux alpha e1 e2 =
      (* If alpha is not empty then the test e_equal can be wrong *)
         (e_equal e1 e2 && Mid.is_empty alpha)
      || aux_r alpha e1 e2

    and aux_r alpha e1 e2 =
      match e1.e_node, e2.e_node with
      | Eint i1, Eint i2 ->
          BI.equal i1 i2

      | Elocal id1, Elocal id2 ->
          EcIdent.id_equal (find alpha id1) id2

      | Evar p1, Evar p2 ->
          for_pv env ~norm p1 p2

      | Eop(o1,ta1), Eop(o2,ta2) ->
          p_equal o1 o2 && for_targs env ta1 ta2

      | Equant(q1,b1,e1), Equant(q2,b2,e2) when eqt_equal q1 q2 ->
          let alpha = check_bindings env alpha b1 b2 in
          aux alpha e1 e2

      | Eapp (f1, args1), Eapp (f2, args2) ->
          aux alpha f1 f2 && List.all2 (aux alpha) args1 args2

      | Elet (p1, f1', g1), Elet (p2, f2', g2) ->
          aux alpha f1' f2'
            && aux (check_lpattern alpha p1 p2) g1 g2

      | Etuple args1, Etuple args2 -> List.all2 (aux alpha) args1 args2

      | Eif (a1,b1,c1), Eif(a2,b2,c2) ->
          aux alpha a1 a2 && aux alpha b1 b2 && aux alpha c1 c2

      | Ematch (e1,es1,ty1), Ematch(e2,es2,ty2) ->
          for_type env ty1 ty2
            && List.all2 (aux alpha) (e1::es1) (e2::es2)

      | Eproj (e1, i1), Eproj (e2, i2) ->
          i1 = i2 && aux alpha e1 e2

      | _, _ -> false

    in fun alpha e1 e2 -> noconv (aux alpha) e1 e2

  (* ------------------------------------------------------------------ *)
  let for_lv env ~norm lv1 lv2 =
    match lv1, lv2 with
    | LvVar(p1, _), LvVar(p2, _) ->
        for_pv env ~norm p1 p2

    | LvTuple p1, LvTuple p2 ->
        List.all2
          (fun (p1, _) (p2, _) -> for_pv env ~norm p1 p2)
          p1 p2

    | _, _ -> false
end

(* -------------------------------------------------------------------- *)
module EqMod_base(Fe : sig
  val for_expr : env -> norm:bool -> (ident * ty) Mid.t -> expr -> expr -> bool
end) = struct
  open EqTest_base
  include Fe

  (* ------------------------------------------------------------------ *)
  let rec for_stmt env alpha ~norm s1 s2 =
       s_equal s1 s2
    || List.all2 (for_instr env alpha ~norm) s1.s_node s2.s_node

  (* ------------------------------------------------------------------ *)
  and for_instr env alpha ~norm i1 i2 =
    i_equal i1 i2 || for_instr_r env alpha ~norm i1 i2

  (* ------------------------------------------------------------------ *)
  and for_instr_r env alpha ~norm i1 i2 =
    match i1.i_node, i2.i_node with
    | Sasgn (lv1, e1), Sasgn (lv2, e2) ->
           for_lv env ~norm lv1 lv2
        && for_expr env alpha ~norm e1 e2

    | Srnd (lv1, e1), Srnd (lv2, e2) ->
           for_lv env ~norm lv1 lv2
        && for_expr env alpha ~norm e1 e2

    | Scall (lv1, f1, e1), Scall (lv2, f2, e2) ->
        oall2 (for_lv env ~norm) lv1 lv2
          && for_xf env ~norm f1 f2
          && List.all2 (for_expr env alpha ~norm) e1 e2

    | Sif (a1, b1, c1), Sif(a2, b2, c2) ->
        for_expr env alpha ~norm a1 a2
          && for_stmt env alpha ~norm b1 b2
          && for_stmt env alpha ~norm c1 c2

    | Swhile(a1,b1), Swhile(a2,b2) ->
           for_expr env alpha ~norm a1 a2
        && for_stmt env alpha ~norm b1 b2

    | Smatch(e1,bs1), Smatch(e2,bs2)
        when List.length bs1 = List.length bs2
      -> begin
        let module E = struct exception NotConv end in

        let check_branch (xs1, s1) (xs2, s2) =
          if List.length xs1 <> List.length xs2 then
            raise E.NotConv;
          let alpha =
            let do1 alpha (id1, ty1) (id2, ty2) =
              if not (for_type env ty1 ty2) then
                raise E.NotConv;
              Mid.add id1 (id2, ty2) alpha in
            List.fold_left2 do1 alpha xs1 xs2
          in for_stmt env alpha ~norm s1 s2 in

        try
             for_expr env alpha ~norm e1 e2
          && List.all2 (check_branch) bs1 bs2
        with E.NotConv -> false
      end

    | Sraise e1, Sraise e2 ->
        for_expr env alpha ~norm e1 e2

    | Sabstract id1, Sabstract id2 ->
        EcIdent.id_equal id1 id2

    | _, _ -> false

  (* -------------------------------------------------------------------- *)
  (* The index parameters of two procedures are identified position by
     position: [iparams_subst ip1 ip2] renames [ip2] to [ip1], if they
     have the same length. *)
  let iparams_subst (ip1 : EcIdent.t list) (ip2 : EcIdent.t list) =
    if List.compare_lengths ip1 ip2 <> 0 then None
    else if List.is_empty ip1 then Some EcSubst.empty
    else Some (EcSubst.add_idxvars EcSubst.empty ip2
                 (List.map (fun x -> TIVar x) ip1))

  let for_funsig env fs1 fs2 =
    fs1.fs_name = fs2.fs_name &&
    match iparams_subst fs1.fs_iparams fs2.fs_iparams with
    | None -> false
    | Some s ->
      let fs2 = EcSubst.subst_funsig s fs2 in
      for_type env fs1.fs_arg fs2.fs_arg &&
      for_type env fs1.fs_ret fs2.fs_ret

  (* -------------------------------------------------------------------- *)
  let add_modules env p1 p2 : EcEnv.env * EcSubst.subst =
    List.fold_left2 (fun (env, s) (id1,_) (id2,mt) ->
      let env = EcEnv.Mod.bind_param id2 mt env in
      env, EcSubst.add_module s id1 (EcPath.mident id2)) (env, EcSubst.empty) p1 p2

  (* ------------------------------------------------------------------ *)
  let rec for_module_type env ~norm (mt1:module_type) (mt2:module_type) =
    if EcPath.p_equal mt1.mt_name mt2.mt_name then
      let p1 = mt1.mt_params in
      let p2 = mt2.mt_params in
      List.for_all2
        (fun (_,mt1) (_,mt2) -> for_module_type env ~norm mt1 mt2) p1 p2 &&
        let env, s = add_modules env p2 p1 in
        let args1 = mt1.mt_args in
        let args2 = List.map (EcSubst.subst_mpath s) mt2.mt_args in
        List.for_all2 (for_mp env ~norm) args1 args2
    else if norm then
      let s1 = EcEnv.ModTy.sig_of_mt env mt1 in
      let s2 = EcEnv.ModTy.sig_of_mt env mt2 in
      for_module_sig env ~norm s1 s2
    else
      false

  (* ------------------------------------------------------------------ *)
  and for_module_sig_body_item env i1 i2 =
    match i1, i2 with
    | Tys_function fs1, Tys_function fs2 ->
        for_funsig env fs1 fs2

  (* ------------------------------------------------------------------ *)
  and for_module_sig_body env b1 b2 =
    List.for_all2 (for_module_sig_body_item env) b1 b2

  (* ------------------------------------------------------------------ *)
  (* Allowed oracle calls are compared as sets, per procedure. *)
  and for_oracle_infos env ~norm ois1 ois2 =
    let allowed oi =
      let calls = OI.allowed oi in
      let calls = if norm then List.map (NormMp.norm_xfun env) calls else calls in
      Sx.of_list calls in
    EcSymbols.Msym.equal
      (fun oi1 oi2 -> Sx.equal (allowed oi1) (allowed oi2)) ois1 ois2

  (* ------------------------------------------------------------------ *)
  and for_module_sig env ~norm ms1 ms2 =
    let p1 = ms1.mis_params in
    let p2 = ms2.mis_params in
    List.for_all2
      (fun (_,mt1) (_,mt2) -> for_module_type env ~norm mt1 mt2) p1 p2 &&
    let env, s = add_modules env p2 p1 in
    let body1 = ms1.mis_body in
    let body2 = EcSubst.subst_modsig_body s ms2.mis_body in
    for_module_sig_body env body1 body2 &&
    let ois1 = ms1.mis_oinfos in
    let ois2 = EcSubst.subst_oracle_infos s ms2.mis_oinfos in
    for_oracle_infos env ~norm ois1 ois2

  (* ------------------------------------------------------------------ *)
  let for_variable env v1 v2 =
    v1.v_name = v2.v_name && for_type env v1.v_type v2.v_type

  (* ------------------------------------------------------------------ *)
  let for_function_def env ~norm fd1 fd2 =
    let cmp_v v1 v2 = compare v1.v_name v2.v_name in
    let locals1 = List.sort cmp_v fd1.f_locals in
    let locals2 = List.sort cmp_v fd2.f_locals in
    List.for_all2 (for_variable env) locals1 locals2 &&
    for_stmt env Mid.empty ~norm fd1.f_body fd2.f_body &&
    oall2 (for_expr env Mid.empty ~norm) fd1.f_ret fd2.f_ret

  (* ------------------------------------------------------------------ *)
  (* FIXME: FBalias FBdef *)
  let for_function_body env ~norm (fb1 : function_body) fb2 =
    match fb1, fb2 with
    | FBdef fd1, FBdef fd2 ->
      for_function_def env ~norm fd1 fd2

    | FBalias xp1, FBalias xp2 ->
       for_xp env ~norm xp1 xp2

    | FBabs restr1, FBabs restr2 ->
       (* Should we use PreOI.equal (for_form env ~norm) *)
       OI.equal restr1 restr2

    | FBabs _, _ | _, FBabs _ -> assert false

    | _, _ -> false


  let for_function env ~norm f1 f2 =
    f1.f_name = f2.f_name &&
    match iparams_subst f1.f_sig.fs_iparams f2.f_sig.fs_iparams with
    | None -> false
    | Some s ->
      let f2 =
        if EcSubst.is_empty s then f2 else
          let f2 = EcSubst.subst_function s f2 in
          { f2 with f_sig = { f2.f_sig with fs_iparams = f1.f_sig.fs_iparams } } in
      for_funsig env f1.f_sig f2.f_sig &&
        for_function_body env ~norm f1.f_def f2.f_def

  (* ------------------------------------------------------------------ *)
  let rec for_module_expr env ~norm ~body me1 me2 =
    me1.me_name = me2.me_name &&
      for_module_sig_body env me1.me_sig_body me2.me_sig_body &&
    List.for_all2
      (fun (_, mt1) (_, mt2) -> for_module_type env ~norm mt1 mt2)
      me1.me_params me2.me_params &&
    let env, s = add_modules env me2.me_params me1.me_params in
    let comps1 = me1.me_comps in
    let comps2 = EcSubst.subst_module_comps s me2.me_comps in

    if not (for_module_comps env ~norm ~body comps1 comps2) then
      false
    else if body then
      let body1 = me1.me_body in
      let body2 = EcSubst.subst_module_body s me2.me_body in
      for_module_body env ~norm ~body body1 body2
    else true

  (* ------------------------------------------------------------------ *)
  and for_module_comps env ~norm ~body mc1 mc2 =
    List.for_all2 (for_module_item env ~norm ~body) mc1 mc2

  (* ------------------------------------------------------------------ *)
  and for_module_item env ~norm ~body i1 i2 =
    match i1, i2 with
    | MI_Module me1, MI_Module me2 ->
      for_module_expr env ~norm ~body me1 me2

    | MI_Variable v1, MI_Variable v2 ->
      for_variable env v1 v2

    | MI_Function f1, MI_Function f2 ->
      for_function env ~norm f1 f2

    | _, _ -> false

  (* ------------------------------------------------------------------ *)
  and for_module_body env ~norm ~body mb1 mb2 =
    match mb1, mb2 with
    | ME_Alias(i1, mp1), ME_Alias(i2, mp2) ->
      i1 = i2 && for_mp env ~norm mp1 mp2

    | ME_Structure {ms_body = mc1}, ME_Structure {ms_body = mc2} ->
      for_module_comps env ~norm ~body mc1 mc2

    | ME_Decl _, _ | _, ME_Decl _ -> assert false
    | _, _ -> false
end


(* -------------------------------------------------------------------- *)
module EqTest_i = struct
  include EqTest_base
  include EqMod_base(EqTest_base)

  (* ------------------------------------------------------------------ *)
  let for_pv    = fun env ?(norm = true) -> for_pv    env ~norm
  let for_xp    = fun env ?(norm = true) -> for_xp    env ~norm
  let for_xf    = fun env ?(norm = true) -> for_xf    env ~norm
  let for_mp    = fun env ?(norm = true) -> for_mp    env ~norm
  let for_instr = fun env ?(norm = true) -> for_instr env Mid.empty ~norm
  let for_stmt  = fun env ?(norm = true) -> for_stmt  env Mid.empty ~norm
  let for_expr  = fun env ?(norm = true) -> for_expr  env Mid.empty ~norm
end

(* -------------------------------------------------------------------- *)
exception NotConv

let ensure b = if b then () else raise NotConv

let check_targs (env : EcEnv.env) (subst : f_subst) (ta1 : targs) (ta2 : targs) =
  ensure (EqTest_base.for_targs env ta1 (targs_subst subst ta2))

let check_ty (env : EcEnv.env) (subst : f_subst) (ty1 : ty) (ty2 : ty) =
  ensure (EqTest_base.for_type env ty1 (ty_subst subst ty2))

let add_local (env, subst) (x1, ty1) (x2, ty2) =
  check_ty env subst ty1 ty2;
  env,
  if id_equal x1 x2 then subst
  else Fsubst.f_bind_rename subst x2 x1 ty1

let check_lpattern env subst lp1 lp2 =
    match lp1, lp2 with
    | LSymbol xt1, LSymbol xt2 -> add_local (env, subst) xt1 xt2
    | LTuple lid1, LTuple lid2 when List.length lid1 = List.length lid2 ->
      List.fold_left2 add_local (env,subst) lid1 lid2
    | _, _ -> raise NotConv

let check_memtype env mt1 mt2 =
  ensure (EcMemory.mt_equal_gen (EqTest_i.for_type env) mt1 mt2)

let check_binding (env, subst) (x1, gty1) (x2, gty2) =
  let gty2 = Fsubst.gty_subst subst gty2 in
  match gty1, gty2 with
  | GTty ty1, GTty ty2 ->
    add_local (env, subst) (x1,ty1) (x2,ty2)

  | GTmodty mty1, GTmodty mty2 ->
    ensure (NormMp.mod_type_equiv env mty1 mty2);
    let env = Mod.bind_local x1 mty1 env in
    let subst =
      if   id_equal x1 x2
      then subst
      else Fsubst.f_bind_absmod subst x2 x1
    in env, subst

  | GTmem me1, GTmem me2  ->
    check_memtype env me1 me2;
    env,
    if id_equal x1 x2 then subst
    else Fsubst.f_bind_mem subst x2 x1
  | _, _ -> raise NotConv

let check_bindings env subst bd1 bd2 =
    List.fold_left2 check_binding (env,subst) bd1 bd2

let check_m_binding subst x1 x2 =
  if id_equal x1 x2 then subst
  else Fsubst.f_bind_mem subst x2 x1

let check_me_binding env subst (x1,mt1) (x2,mt2) =
  check_memtype env mt1 mt2;
  if id_equal x1 x2 then subst
  else Fsubst.f_bind_mem subst x2 x1

let check_me_bindings env =
  List.fold_left2 (check_me_binding env)

let check_e env s e1 e2 =
  let e2 = Fsubst.e_subst s e2 in
  if not (EqTest_i.for_expr env e1 e2) then raise NotConv

let is_alpha_eq_e env e1 e2 =
  try check_e env Fsubst.f_subst_id e1 e2; true with NotConv -> false

(* -------------------------------------------------------------------- *)
let is_alpha_eq ?(subst=Fsubst.f_subst_id) hyps f1 f2 =
  let env = LDecl.toenv hyps in
  let error () = raise NotConv in
  let ensure t = if not t then error () in

  let check_local subst id1 f2 =
    match (Fsubst.f_subst subst f2).f_node with
    | Flocal id2 -> ensure (EcIdent.id_equal id1 id2)
    | _ -> assert false in

  let check_mem subst m1 m2 =
    let m2 = Fsubst.m_subst subst m2 in
    ensure (EcIdent.id_equal m1 m2) in

  let check_pv env subst pv1 pv2 =
    let pv2 = Fsubst.pv_subst subst pv2 in
    ensure (EqTest_i.for_pv env pv1 pv2) in

  let check_mod subst m1 m2 =
    let m2 = EcPath.mget_ident (Fsubst.mp_subst subst (EcPath.mident m2)) in
    ensure (EcIdent.id_equal m1 m2) in

  let check_xp env subst xp1 xp2 =
    let xp2 = Fsubst.xf_subst subst xp2 in
    ensure (EqTest_i.for_xf env xp1 xp2) in

  let check_s env s s1 s2 =
    let s2 = Fsubst.s_subst s s2 in
    ensure (EqTest_i.for_stmt env s1 s2) in

  let rec aux env (subst:f_subst) f1 f2 =
    if Fsubst.is_subst_id subst && f_equal f1 f2 then ()
    else match f1.f_node, f2.f_node with

    | Fquant(q1,bd1,f1'), Fquant(q2,bd2,f2') when
        q1 = q2 && List.length bd1 = List.length bd2 ->

      let env, subst = check_bindings env subst bd1 bd2 in
      aux env subst f1' f2'

    | Fif(a1,b1,c1), Fif(a2,b2,c2) ->
      aux env subst a1 a2; aux env subst b1 b2; aux env subst c1 c2

    | Fmatch(f1,bs1,ty1), Fmatch(f2,bs2,ty2) ->
      if List.length bs1 <> List.length bs2 then
        error ();
      aux env subst f1 f2;
      ensure (EqTest_i.for_type env ty1 ty2);
      List.iter2 (aux env subst) bs1 bs2

    | Flet(p1,f1',g1), Flet(p2,f2',g2) ->
      aux env subst f1' f2';
      let (env,subst) = check_lpattern env subst p1 p2 in
      aux env subst g1 g2

    | Fint i1, Fint i2 when EcBigInt.equal i1 i2 -> ()

    | Flocal id1, Flocal _ -> check_local subst id1 f2

    | Fpvar(p1,m1), Fpvar(p2,m2) ->
      check_mem subst m1 m2;
      check_pv env subst p1 p2

    | Fglob(m1,mem1), Fglob(m2,mem2) ->
      check_mem subst mem1 mem2;
      check_mod subst m1 m2

    | Fop(p1, ta1), Fop(p2, ta2) when EcPath.p_equal p1 p2 ->
      check_targs env subst ta1 ta2

    | Fapp(f1',args1), Fapp(f2',args2) when
        List.length args1 = List.length args2 ->
      aux env subst f1' f2';
      List.iter2 (aux env subst) args1 args2

    | Ftuple args1, Ftuple args2 when List.length args1 = List.length args2 ->
      List.iter2 (aux env subst) args1 args2

    | Fproj(f1,i1), Fproj(f2,i2) when i1 = i2 ->
      aux env subst f1 f2

    | FhoareF hf1, FhoareF hf2 ->
      check_xp env subst hf1.hf_f hf2.hf_f;
      let subst = check_m_binding subst hf1.hf_m hf2.hf_m in
      aux env subst (hf_pr hf1).inv (hf_pr hf2).inv;
      POE.iter2 (aux env subst) (hf_po hf1).hsi_inv (hf_po hf2).hsi_inv

    | FhoareS hs1, FhoareS hs2 ->
      check_s env subst hs1.hs_s hs2.hs_s;
      let subst = check_me_binding env subst hs1.hs_m hs2.hs_m in
      aux env subst (hs_pr hs1).inv (hs_pr hs2).inv;
      POE.iter2 (aux env subst) (hs_po hs1).hsi_inv (hs_po hs2).hsi_inv

    | FeHoareF hf1, FeHoareF hf2 ->
      check_xp env subst hf1.ehf_f hf2.ehf_f;
      aux env subst (ehf_pr hf1).inv (ehf_pr hf2).inv;
      aux env subst (ehf_po hf1).inv (ehf_po hf2).inv;

    | FeHoareS hs1, FeHoareS hs2 ->
      check_s env subst hs1.ehs_s hs2.ehs_s;
      let subst = check_me_binding env subst hs1.ehs_m hs2.ehs_m in
      aux env subst (ehs_pr hs1).inv (ehs_pr hs2).inv;
      aux env subst (ehs_po hs1).inv (ehs_po hs2).inv;

    | FbdHoareF hf1, FbdHoareF hf2 ->
      ensure (hf1.bhf_cmp = hf2.bhf_cmp);
      check_xp env subst hf1.bhf_f hf2.bhf_f;
      aux env subst (bhf_pr hf1).inv (bhf_pr hf2).inv;
      aux env subst (bhf_po hf1).inv (bhf_po hf2).inv;
      aux env subst (bhf_bd hf1).inv (bhf_bd hf2).inv;

    | FbdHoareS hs1, FbdHoareS hs2 ->
      ensure (hs1.bhs_cmp = hs2.bhs_cmp);
      check_s env subst hs1.bhs_s hs2.bhs_s;
      let subst = check_me_binding env subst hs1.bhs_m hs2.bhs_m in
      aux env subst (bhs_pr hs1).inv (bhs_pr hs2).inv;
      aux env subst (bhs_po hs1).inv (bhs_po hs2).inv;
      aux env subst (bhs_bd hs1).inv (bhs_bd hs2).inv

    | FequivF ef1, FequivF ef2 ->
      check_xp env subst ef1.ef_fl ef2.ef_fl;
      check_xp env subst ef1.ef_fr ef2.ef_fr;
      let subst = check_m_binding subst ef1.ef_ml ef2.ef_ml in
      let subst = check_m_binding subst ef1.ef_mr ef2.ef_mr in
      aux env subst (ef_pr ef1).inv (ef_pr ef2).inv;
      aux env subst (ef_po ef1).inv (ef_po ef2).inv

    | FequivS es1, FequivS es2 ->
      check_s env subst es1.es_sl es2.es_sl;
      check_s env subst es1.es_sr es2.es_sr;
      let subst = check_me_binding env subst es1.es_ml es2.es_ml in
      let subst = check_me_binding env subst es1.es_mr es2.es_mr in
      aux env subst (es_pr es1).inv (es_pr es2).inv;
      aux env subst (es_po es1).inv (es_po es2).inv;

    | FeagerF eg1, FeagerF eg2 ->
      check_xp env subst eg1.eg_fl eg2.eg_fl;
      check_xp env subst eg1.eg_fr eg2.eg_fr;
      let subst = check_m_binding subst eg1.eg_ml eg2.eg_ml in
      let subst = check_m_binding subst eg1.eg_mr eg2.eg_mr in
      aux env subst (eg_pr eg1).inv (eg_pr eg2).inv;
      aux env subst (eg_po eg1).inv (eg_po eg2).inv;
      check_s env subst eg1.eg_sl eg2.eg_sl;
      check_s env subst eg1.eg_sr eg2.eg_sr

    | Fpr pr1, Fpr pr2 ->
      check_mem subst pr1.pr_mem pr2.pr_mem;
      check_xp env subst pr1.pr_fun pr2.pr_fun;
      let subst = check_m_binding subst pr1.pr_event.m pr2.pr_event.m in
      aux env subst pr1.pr_args pr2.pr_args;
      aux env subst pr1.pr_event.inv pr2.pr_event.inv

    | _, _ -> error ()

  and test env subst f1 f2 =
    try aux env subst f1 f2; true with
    | NotConv -> false
  in

  test env subst f1 f2

(* -------------------------------------------------------------------- *)
type reduction_info = {
  beta    : bool;
  delta_p : (path  -> deltap); (* reduce operators *)
  delta_h : (ident -> bool);   (* reduce local definitions *)
  zeta    : bool;
  iota    : bool;
  eta     : bool;
  logic   : rlogic_info;
  modpath : bool;
  user    : bool;
  (* Databases selected at the use-site: [None] = no explicit selection
     (fall back to the proof-local context), [Some dbs] = use exactly
     [dbs] (replacing the active set). *)
  user_db : EcSymbols.symbol list option;
  user_local : EcEnv.simplify_context;
  user_hd : EcEnv.SimplifyContext.head_filter option;
}

and deltap      = [Op.redmode | `No]
and rlogic_info = [`Full | `ProductCompat] option

(* -------------------------------------------------------------------- *)
let full_red = {
  beta    = true;
  delta_p = (fun _ -> `IfTransparent);
  delta_h = EcUtils.predT;
  zeta    = true;
  iota    = true;
  eta     = true;
  logic   = Some `Full;
  modpath = true;
  user    = true;
  user_db = None;
  user_local = EcEnv.SimplifyContext.empty;
  user_hd = None;
}

let no_red = {
  beta    = false;
  delta_p = (fun _ -> `No);
  delta_h = EcUtils.pred0;
  zeta    = false;
  iota    = false;
  eta     = false;
  logic   = None;
  modpath = false;
  user    = false;
  user_db = None;
  user_local = EcEnv.SimplifyContext.empty;
  user_hd = None;
}

let beta_red     = { no_red with beta = true; }
let betaiota_red = { no_red with beta = true; iota = true; }

let nodelta =
  { full_red with
      delta_h = EcUtils.pred0;
      delta_p = (fun _ -> `No); }

let delta = { no_red with delta_p = (fun _ -> `IfTransparent); }

let full_compat = { full_red with logic = Some `ProductCompat; }

(* -------------------------------------------------------------------- *)
type not_reducible = NoHead | NeedSubTerm

exception NotRed of not_reducible

let nohead = NotRed NoHead
let needsubterm = NotRed NeedSubTerm

(* -------------------------------------------------------------------- *)
let reduce_local ri hyps x  =
  if   ri.delta_h x
  then try LDecl.unfold x hyps with NotReducible -> raise nohead
  else raise nohead

let reduce_op
  (ri    : reduction_info)
  (env   : EcEnv.env)
  (nargs : int)
  (p     : EcPath.path)
  (ta    : targs)
=
  match ri.delta_p p with
  | `No ->
     raise nohead

  | #Op.redmode as mode ->
     try
       Op.reduce ~mode ~nargs env p ta
     with NotReducible -> raise nohead

let is_record env f =
  match EcFol.destr_app f with
  | { f_node = Fop (p, _) }, _ -> EcEnv.Op.is_record_ctor env p
  | _ -> false

(* -------------------------------------------------------------------- *)
let can_eta x (f, args) =
  match List.rev args with
  | { f_node = Flocal y } :: args ->
      let check v = not (Mid.mem x v.f_fv) in
      id_equal x y && List.for_all check (f :: args)
  | _ -> false

let eta_expand bd f ty =
  let args =
    List.map (fun (x,gty) ->
        match gty with
        | GTty ty -> f_local x ty
        | _      -> assert false) bd in
  (f_app f args ty)

(* -------------------------------------------------------------------- *)
(* Index patterns are matched WITHOUT the unification engine: a
   normalized pattern index is a constant (compared canonically),
   a bare idxvar (bound by assignment on first occurrence, checked
   by canonical equality on repeats), or [b + k] (solved as
   [k := term - b] when the term's canonical constant part is at
   least [b]).  [tindex_of_canonical] puts the constant first, so
   these three shapes are exactly the affine single-variable
   fragment in normal form. *)
type idx_pattern =
  | IPconst
  | IPaffine of EcIdent.t * EcBigInt.zint

let classify_idx_pattern (ti : EcAst.tindex) : idx_pattern option =
  match ti with
  | TIConst _ -> Some IPconst
  | TIVar k -> Some (IPaffine (k, EcBigInt.zero))
  | TIAdd (TIConst b, TIVar k) -> Some (IPaffine (k, b))
  | _ -> None

(* [term - b] over the naturals, on canonical forms: defined iff the
   canonical constant part of [term] is at least [b]. *)
let subtract_const (ti : EcAst.tindex) (b : EcBigInt.zint) =
  if EcBigInt.sign b = 0 then Some (EcAst.tindex_normalize ti) else
  match EcAst.tindex_normalize ti with
  | TIConst c ->
      if EcBigInt.compare c b >= 0
      then Some (EcAst.TIConst (EcBigInt.sub c b))
      else None
  | TIAdd (TIConst c, rest) ->
      if EcBigInt.compare c b >= 0 then
        let c = EcBigInt.sub c b in
        Some (if EcBigInt.sign c = 0 then rest
              else EcAst.TIAdd (TIConst c, rest))
      else None
  | _ -> None

(* -------------------------------------------------------------------- *)
let reduce_user_gen simplify ri env hyps f =
  if not ri.user then raise nohead;

  let p : EcEnv.Reduction.topsym =
    match f.f_node with
    | Fop (p, _)
    | Fapp ({ f_node = Fop (p, _) }, _) -> `Path p
    | Ftuple _   -> `Tuple
    | Fproj (_, i) -> `Proj i
    | _ -> raise nohead in

  (* An explicit use-site head filter wins; otherwise the proof-local
   * default one (set by [hint +[..]] / [hint -[..]]) applies. Resolving
   * the default here, and not only in the [simplify]/[cbv] front-ends,
   * makes every reduction path that threads [user_local] honour it:
   * [/=], [done], [progress], rewriting, conversion checks, ... *)
  let user_hd =
    match ri.user_hd with
    | Some _ as hd -> hd
    | None -> EcEnv.SimplifyContext.default_hd ri.user_local in

  begin match user_hd, p with
  | Some (`Include hs), `Path p when not (EcPath.Sp.mem p hs) -> raise nohead
  | Some (`Exclude hs), `Path p when EcPath.Sp.mem p hs -> raise nohead
  | _ -> ()
  end;

  let get_rules_for_base base =
    let rules =
      EcEnv.Reduction.get_entries ~base p env
      |> List.map snd
    in
    let added =
      EcEnv.SimplifyContext.added ~base ri.user_local
      |> List.filter_map (fun ((_, rule) : EcEnv.Reduction.entry) ->
        let p' : EcEnv.Reduction.topsym =
          match rule.rl_ptn with
          | Rule (`Op (p, _, _), _) -> `Path p
          | Rule (`Tuple, _)  -> `Tuple
          | Rule (`Proj i, _) -> `Proj i
          | Var _ | Int _     -> assert false
        in
        if p' = p then Some rule else None)
    in
    rules @ added
  in

  (* Use-site selection replaces the active set; otherwise fall back to
     the proof-local default databases, then to the active set. *)
  let bases =
    match ri.user_db with
    | Some dbs -> dbs
    | None ->
        match EcEnv.SimplifyContext.default_db ri.user_local with
        | Some dbs -> dbs
        | None -> EcSymbols.Ssym.elements (EcEnv.SimplifyContext.active ri.user_local)
  in

  let rules = List.flatten (List.map get_rules_for_base bases) in
  if rules = [] then raise nohead;

  let module R = EcTheory in

  oget ~exn:needsubterm (List.Exceptionless.find_map (fun rule ->

    try
      let ue    = EcUnify.UniEnv.create None in
      let tvi   = EcUnify.UniEnv.opentvi ue rule.R.rl_tyd None in

      let check_alpha_eq f f' =
        if not (is_alpha_eq hyps f f') then raise NotReducible
      in

      (* for formula varibales *)
      let pv    = ref (Mid.empty : form Mid.t) in
      let check_pv x f =
        match Mid.find_opt x !pv with
        | None    -> pv := Mid.add x f !pv
        | Some f' -> check_alpha_eq f f' in

      (* Index side: matcher-free (see [idx_pattern]).  A binding
         seeds [pv] through [f_of_tindex] so that term-level
         occurrences of the same idxvar are checked consistent by
         [check_pv], in either binding order. *)
      let iv = ref (Mid.empty : EcAst.tindex Mid.t) in
      let match_index (ti : EcAst.tindex) (ptn : EcAst.tindex) =
        match classify_idx_pattern ptn with
        | None -> assert false (* enforced at compilation *)
        | Some IPconst ->
            if not (EcAst.tindex_equal ptn ti) then raise NotReducible
        | Some (IPaffine (k, b)) ->
            match subtract_const ti b with
            | None -> raise NotReducible
            | Some v ->
                match Mid.find_opt k !iv with
                | Some v' ->
                    if not (EcAst.tindex_equal v v') then raise NotReducible
                | None ->
                    iv := Mid.add k v !iv;
                    check_pv k (EcCoreFol.f_of_tindex v) in

      (* Pattern types may mention idxvars bound at DEEPER nodes, so
         their unification is deferred until the walk has built the
         full index binding. *)
      let deferred = ref ([] : (ty list * ty list) list) in

      let rec doit f ptn =
        match destr_app f, ptn with
        | ({ f_node = Fop (p, ta) }, args), R.Rule (`Op (p', ixs', tys'), args')
              when EcPath.p_equal p p' && List.length args = List.length args' ->

          List.iter2 match_index ta.indices ixs';
          deferred := (ta.types, tys') :: !deferred;
          List.iter2 doit args args'

        | ({ f_node = Ftuple args} , []), R.Rule (`Tuple, args')
            when List.length args = List.length args' ->
          List.iter2 doit args args'

        | ({ f_node = Fint i }, []), R.Int j when EcBigInt.equal i j ->
            ()

        | ({ f_node = Fproj (target, i)}, _), R.Rule (`Proj ai, [arg]) when i = ai ->
            doit target arg

        | _, R.Var x ->
          check_pv x f

        | _ -> raise NotReducible in

      doit f rule.R.rl_ptn;

      let ivsubst = Fsubst.f_subst_init ~freshen:false ~idx:!iv () in

      List.iter (fun (tys, tys') ->
        let tys' = List.map (Tvar.subst tvi) tys' in
        let tys' =
          if Mid.is_empty !iv then tys'
          else List.map (EcCoreSubst.ty_subst ivsubst) tys' in
        try  List.iter2 (EcUnify.unify env ue) tys tys'
        with EcUnify.UnificationFailure _ -> raise NotReducible)
        !deferred;

      if not (EcUnify.UniEnv.closed ue) then
        raise NotReducible;

      let subst f =
        let ts = EcUnify.UniEnv.as_subst ue in

        let subst   = ts in
        let subst   =
          Mid.fold (fun x f s -> Fsubst.f_bind_local s x f) !pv subst in
        let f = if Mid.is_empty !iv then f else Fsubst.f_subst ivsubst f in
        Fsubst.f_subst subst (Fsubst.f_subst_tvar ~freshen:true tvi f)
      in

      List.iter (fun cond ->
        if not (f_equal (simplify (subst cond)) f_true) then
          raise NotReducible)
        rule.R.rl_cond;

      Some (subst rule.R.rl_tg)

    with NotReducible -> None)
  rules)

(* -------------------------------------------------------------------- *)
let check_reduced hyps exn f f' =
  if is_alpha_eq hyps f f' then raise exn else f'

(* -------------------------------------------------------------------- *)
let reduce_quant ri _env hyps f =
  match f.f_node with
  | Fquant (Lforall as t, b, f1)
  | Fquant (Lexists as t, b, f1) when ri.logic = Some `Full ->
    let f' = match t with
      | Lforall -> f_forall_simpl b f1
      | Lexists -> f_exists_simpl b f1
      | Llambda -> assert false in
    check_reduced hyps needsubterm f f'
  | _ -> raise nohead

(* -------------------------------------------------------------------- *)
let reduce_logic ri env hyps f p args =
  let pcompat =
    match ri.logic with
    | Some `Full -> true
    | Some `ProductCompat -> false
    | None -> raise nohead
  in

  let f' =
    match op_kind p, args with
    | Some (`Imp), [f1;f2] when pcompat -> f_imp_simpl f1 f2
    | Some (`Iff), [f1;f2] when pcompat -> f_iff_simpl f1 f2

    | Some (`Not)      , [f1]    -> f_not_simpl f1
    | Some (`And `Asym), [f1;f2] -> f_anda_simpl f1 f2
    | Some (`Or  `Asym), [f1;f2] -> f_ora_simpl f1 f2
    | Some (`And `Sym ), [f1;f2] -> f_and_simpl f1 f2
    | Some (`Or  `Sym ), [f1;f2] -> f_or_simpl f1 f2
    | Some (`Int_le   ), [f1;f2] -> f_int_le_simpl f1 f2
    | Some (`Int_lt   ), [f1;f2] -> f_int_lt_simpl f1 f2
    | Some (`Real_le  ), [f1;f2] -> f_real_le_simpl f1 f2
    | Some (`Real_lt  ), [f1;f2] -> f_real_lt_simpl f1 f2
    | Some (`Int_add  ), [f1;f2] -> f_int_add_simpl f1 f2
    | Some (`Int_opp  ), [f]     -> f_int_opp_simpl f
    | Some (`Int_mul  ), [f1;f2] -> f_int_mul_simpl f1 f2
    | Some (`Int_edivz), [f1;f2] -> f_int_edivz_simpl f1 f2
    | Some (`Real_add ), [f1;f2] -> f_real_add_simpl f1 f2
    | Some (`Real_opp ), [f]     -> f_real_opp_simpl f
    | Some (`Real_mul ), [f1;f2] -> f_real_mul_simpl f1 f2
    | Some (`Real_inv ), [f]     -> f_real_inv_simpl f
    | Some (`Eq       ), [f1;f2] ->
      begin
        match fst_map f_node (destr_app f1), fst_map f_node (destr_app f2) with
        (* Ignoring the ctor targs is sound only because datatypes are
           NON-REFINING (same-typed ctor applications have canonically
           equal targs); see the twin case in EcCallbyValue.f_eq_simpl. *)
        | (Fop (p1, _), args1), (Fop (p2, _), args2)
            when EcEnv.Op.is_dtype_ctor env p1
                 && EcEnv.Op.is_dtype_ctor env p2 ->

          let idx p =
            let idx = EcEnv.Op.by_path p env in
            snd (EcDecl.operator_as_ctor idx)
          in
          if   idx p1 <> idx p2
          then f_false
          else f_ands (List.map2 f_eq args1 args2)

        | (Fop (p1, ta1), args1), (Fop (p2, ta2), args2)
            when    EcPath.p_equal p1 p2
                 && EcEnv.Op.is_record_ctor env p1
                 && EcEnv.Op.is_record_ctor env p2
                 && EqTest_i.for_targs env ta1 ta2 ->

            f_ands (List.map2 f_eq args1 args2)

        | (_, []), (_, [])
            when EqTest_i.for_type env f1.f_ty EcTypes.tunit
                 && EqTest_i.for_type env f2.f_ty EcTypes.tunit ->

          f_true

        | _ ->
          if   f_equal f1 f2 || is_alpha_eq hyps f1 f2
          then f_true
          else f_eq_simpl f1 f2
      end

    | _ -> raise nohead
  in
  check_reduced hyps needsubterm f f'

(* -------------------------------------------------------------------- *)
let reduce_delta ri env _hyps f =
  match f.f_node with
  | Fop (p, ta) when ri.delta_p p <> `No ->
      reduce_op ri env 0 p ta

  | Fapp ({ f_node = Fop (p, ta) }, args) when ri.delta_p p <> `No ->
      let op = reduce_op ri env (List.length args) p ta in
      f_app_simpl op args f.f_ty

  | _ -> raise nohead

(* -------------------------------------------------------------------- *)
(* Perform one step of head reduction                                   *)
let reduce_head simplify ri env hyps f =
  match f.f_node with
    (* β-reduction *)
  | Fapp ({ f_node = Fquant (Llambda, _, _)}, _) when ri.beta ->
      f_betared f

    (* ζ-reduction *)
  | Flocal x -> reduce_local ri hyps x

    (* ζ-reduction *)
  | Fapp ({ f_node = Flocal x }, args) ->
      f_app_simpl (reduce_local ri hyps x) args f.f_ty

    (* ζ-reduction *)
  | Flet (LSymbol(x,_), e1, e2) when ri.zeta ->
      if not (Mid.mem x e2.f_fv) then e2 else
      let s = Fsubst.f_bind_local Fsubst.f_subst_id x e1 in
      Fsubst.f_subst s e2

    (* ι-reduction (let-tuple): a binding whose variables do not occur in
       the body is dropped without reducing its value *)
  | Flet (LTuple ids, e1, e2) when ri.iota ->
    if List.for_all (fun (x, _) -> not (Mid.mem x e2.f_fv)) ids then e2 else
    if is_tuple e1 then
      let es = destr_tuple e1 in
      let s =
        List.fold_left2
          (fun s (x,_) e -> Fsubst.f_bind_local s x e)
          Fsubst.f_subst_id ids es
      in
        Fsubst.f_subst s e2
    else raise needsubterm

    (* ι-reduction (let-records) *)
  | Flet (LRecord (_, ids), f1, f2) when ri.iota ->
    if List.for_all (fun (x, _) ->
         match x with None -> true | Some x -> not (Mid.mem x f2.f_fv)) ids
    then f2 else
    if is_record env f1 then
      let args  = snd (EcFol.destr_app f1) in
      let subst =
        List.fold_left2 (fun subst (x, _) e ->
          match x with
          | None   -> subst
          | Some x -> Fsubst.f_bind_local subst x e)
          Fsubst.f_subst_id ids args
      in
        Fsubst.f_subst subst f2
    else raise nohead

    (* ι-reduction (records projection) *)
  | Fapp ({ f_node = Fop (p, _); }, args)
      when ri.iota && EcEnv.Op.is_projection env p -> begin

      try
        reduce_user_gen simplify ri env hyps f
      with NotRed NoHead -> begin
        begin match args with
        | mk :: args ->
          begin match mk.f_node with
          | Fapp ({ f_node = Fop (mkp, _) }, mkargs) ->
            if not (EcEnv.Op.is_record_ctor env mkp) then raise nohead;
            let v = oget (EcEnv.Op.by_path_opt p env) in
            let v = proj3_2 (EcDecl.operator_as_proj v) in
            let v = List.nth mkargs v in
            f_app v args f.f_ty

          | _ -> raise needsubterm
          end
        | _ -> raise nohead
      end
    end
  end

    (* ι-reduction (tuples projection) *)
  | Fproj(f1, i) -> begin
      try
        reduce_user_gen simplify ri env hyps f
      with
      | NotRed NoHead when ri.iota ->
        check_reduced hyps needsubterm f (f_proj_simpl f1 i f.f_ty)
      | NotRed _ as e ->
        raise e
    end

    (* ι-reduction (if-then-else) *)
  | Fif (f1, f2, f3) when ri.iota ->
    check_reduced hyps needsubterm f (f_if_simpl f1 f2 f3)

    (* ι-reduction (if-then-else) *)
  | Fmatch (c, bs, ty) when ri.iota -> begin
      let op, args = destr_app c in

        match op.f_node with
        | Fop (p, _) when EcEnv.Op.is_dtype_ctor env p ->
            let idx = EcEnv.Op.by_path p env in
            let idx = snd (EcDecl.operator_as_ctor idx) in
            let br  = oget (List.nth_opt bs idx) in
            f_app br args ty

        | _ -> raise needsubterm
    end

    (* ι-reduction (match-fix) *)
  | Fapp ({ f_node = Fop (p, tys); }, fargs)
      when ri.iota && EcEnv.Op.is_fix_def env p ->

      let op  = oget (EcEnv.Op.by_path_opt p env) in
      let fix = EcDecl.operator_as_fix op in

      if List.length fargs < snd (fix.EcDecl.opf_struct) then
        raise nohead;

      let fargs, eargs = List.split_at (snd (fix.EcDecl.opf_struct)) fargs in

      let args  = Array.of_list fargs in
      let pargs = List.fold_left (fun (opb, acc) v ->
             let v = args.(v) in
              match fst_map (fun x -> x.f_node) (EcFol.destr_app v) with
              | (Fop (p, _), cargs) when EcEnv.Op.is_dtype_ctor env p -> begin
                  let idx = EcEnv.Op.by_path p env in
                  let idx = snd (EcDecl.operator_as_ctor idx) in
                  match opb with
                  | EcDecl.OPB_Leaf   _  -> assert false
                  | EcDecl.OPB_Branch bs ->
                    ((Parray.get bs idx).EcDecl.opb_sub, cargs :: acc)
                end
              | _ -> raise needsubterm)
            (fix.EcDecl.opf_branches, []) (fst fix.EcDecl.opf_struct)
      in

      let pargs, (bds, body) =
        match pargs with
        | EcDecl.OPB_Leaf (bds, body), cargs -> (List.rev cargs, (bds, body))
        | _ -> assert false
      in

      let subst =
        List.fold_left2
          (fun subst (x, _) fa -> Fsubst.f_bind_local subst x fa)
          Fsubst.f_subst_id fix.EcDecl.opf_args fargs in

      let subst =
        List.fold_left2
          (fun subst bds cargs ->
            List.fold_left2
              (fun subst (x, _) fa -> Fsubst.f_bind_local subst x fa)
              subst bds cargs)
          subst bds pargs in

      let body = EcFol.form_of_expr body in
      let body =
        EcFol.f_subst_tparams ~freshen:true
          op.EcDecl.op_tparams.idxvars op.EcDecl.op_tparams.tyvars
          tys body in

      f_app (Fsubst.f_subst subst body) eargs f.f_ty

    (* μ-reduction *)
  | Fglob (_, _) when ri.modpath -> raise nohead

    (* μ-reduction *)
  | Fpvar (pv, m) when ri.modpath ->
    let f' = f_pvar (NormMp.norm_pvar env pv) f.f_ty m in
    if f_equal f f'.inv then raise nohead else f'.inv

    (* η-reduction *)
  | Fquant (Llambda, [x, GTty _], { f_node = Fapp (fn, args) })
      when ri.eta && can_eta x (fn, args)
    -> f_app fn (List.take (List.length args - 1) args) f.f_ty

  | Fop _ -> begin
    try
      reduce_user_gen simplify ri env hyps f
    with NotRed _ ->
      reduce_delta ri env hyps f
    end

  | Fapp({ f_node = Fop(p,_); }, args) -> begin
      try  reduce_logic ri env hyps f p args
      with NotRed kind1 ->
        try  reduce_user_gen simplify ri env hyps f
        with NotRed kind2 ->
          if kind1 = NoHead && kind2 = NoHead then reduce_delta ri env hyps f
          else raise needsubterm
    end

  | Ftuple _ -> begin
      try
        reduce_user_gen simplify ri env hyps f
      with NotRed _ -> raise needsubterm
    end

  | Fapp _ -> begin
    try
      reduce_user_gen simplify ri env hyps f
    with NotRed _ -> raise needsubterm
  end

  | Fquant((Lforall | Lexists), _, _) ->
    reduce_quant ri env hyps f

  | _ -> raise nohead

let rec eta_norm f =
  match f.f_node with
  | Fquant (Llambda, [x, GTty _], { f_node = Fapp (fn, args) })
      when can_eta x (fn, args)
    -> eta_norm (f_app fn (List.take (List.length args - 1) args) f.f_ty)
  | _ -> f

(* -------------------------------------------------------------------- *)
type reduced =
  | Red of bool * form (* bool true => at least on head reduction has been done *)
  | Norm               (* The term is in weak_head normal from (no reduction under lambda *)
  | Unknown

module RedTbl : sig
  type t

  val init        : unit -> t
  val get         : t -> form -> reduced
  val set_reduced : t -> form -> form -> unit
  val set_sub     : t -> form -> form -> unit
  val set_norm    : t -> form -> unit
end = struct
  type t = reduced Hf.t

  let init () =
    Hf.create 1023

  let rec get redtbl f =
    match Hf.find redtbl f with
    | Red (h1, f1) as r -> begin
        match get redtbl f1 with
        | Red (h2,f2) as r1 ->
          let r1 = if h1 = h2 then r1 else Red (h1 || h2, f2) in
          Hf.replace redtbl f r1; r1
        | Norm | Unknown -> r
      end
    | (Norm | Unknown) as r -> r
    | exception Not_found -> Unknown

  let set_reduced redtbl f f' = Hf.replace redtbl f (Red (true, f'))
  let set_sub     redtbl f f' = Hf.replace redtbl f (Red (false, f'))
  let set_norm    redtbl f    = Hf.replace redtbl f Norm
end

type redtbl = RedTbl.t

(* -------------------------------------------------------------------- *)
type redinfo = {
  ri     : reduction_info;
  redtbl : redtbl;
  hyps   : LDecl.hyps;
}

(* -------------------------------------------------------------------- *)
let init_redinfo ri hyps =
  ({ ri; hyps; redtbl = RedTbl.init (); }, LDecl.toenv hyps)

(* -------------------------------------------------------------------- *)
let rec reduce_head_top (ri:redinfo) env ~onhead f =
  match RedTbl.get ri.redtbl f with
  | Norm    -> raise nohead
  | Red (h,f')  ->
    if h || not onhead then f'
    else reduce_head_top_force ri env onhead f'
  | Unknown -> reduce_head_top_force ri env onhead f

and reduce_head_top_force ri env onhead f =
  match reduce_head (whnf ri env) ri.ri env ri.hyps f with
  | f' ->
    RedTbl.set_reduced ri.redtbl f f'; f'

  | exception (NotRed NoHead) when is_tuple f && not onhead -> begin
      match reduce_head_sub ri env f with
      | f' -> f'
      | exception (NotRed _) -> RedTbl.set_norm ri.redtbl f; raise nohead
    end

  | exception (NotRed NeedSubTerm) -> begin
    match reduce_head_sub ri env f with
    | f ->
      if onhead then reduce_head_top ri env ~onhead f else f
    | exception (NotRed _) ->
      try reduce_delta ri.ri env ri.hyps f
      with NotRed _ -> RedTbl.set_norm ri.redtbl f; raise nohead
  end

and reduce_head_sub ri env f =
  let f' =
    match f.f_node with
    | Fapp({f_node = Fop _} as f1, args) ->
      f_app f1 (reduce_head_args ri env args) f.f_ty

    | Fapp (f1, args) -> begin
        match reduce_head_args ri env (f1::args) with
        | f1::args -> f_app f1 args f.f_ty
        | []       -> assert false
      end

    | Fquant ((Lforall | Lexists) as t, b, f1) ->
      let env = Mod.add_mod_binding b env in
      f_quant t b (reduce_head_top ri env ~onhead:false f1)

    | Flet(lp, f1, f2) ->
      curry (f_let lp) (as_seq2 (reduce_head_args ri env [f1;f2]))

    | Fproj(f1,i) ->
      f_proj (reduce_head_top ri env ~onhead:false f1) i f.f_ty

    | Fif (f1, f2, f3) ->
      curry3 f_if (as_seq3 (reduce_head_args ri env [f1; f2; f3]))

    | Fmatch (c, bs, tys) ->
      let c, bs =
        match reduce_head_args ri env (c :: bs) with
        | [] -> assert false
        | c :: bs -> (c, bs)
      in f_match c bs tys

    | Ftuple args ->
      f_tuple (reduce_head_args ri env args)

    | _ -> assert false

  in RedTbl.set_sub ri.redtbl f f'; f'

and reduce_head_args ri env args =
  match args with
  | [] -> raise nohead
  | a :: args ->
    try  reduce_head_top ri env ~onhead:false a :: args
    with NotRed _ -> a :: reduce_head_args ri env args

(* Performs head reduction when possible *)
and whnf ri env f =
  match reduce_head_top ri env ~onhead:true f with
  | f -> whnf ri env f
  | exception (NotRed _) -> f

(* -------------------------------------------------------------------- *)
let rec simplify ri env f =
  let f = whnf ri env f in
  match f.f_node with
  | FhoareF hf when ri.ri.modpath ->
      let hf_f = EcEnv.NormMp.norm_xf env hf.hf_f in
      f_map (fun ty -> ty) (simplify ri env)
      (f_hoareF (hf_pr hf) hf_f (hf_po hf))

  | FeHoareF hf when ri.ri.modpath ->
      let ehf_f = EcEnv.NormMp.norm_xf env hf.ehf_f in
      f_map (fun ty -> ty) (simplify ri env)
      (f_eHoareF (ehf_pr hf) ehf_f (ehf_po hf))

  | FbdHoareF hf when ri.ri.modpath ->
      let bhf_f = EcEnv.NormMp.norm_xf env hf.bhf_f in
      f_map (fun ty -> ty) (simplify ri env)
      (f_bdHoareF (bhf_pr hf) bhf_f (bhf_po hf) hf.bhf_cmp (bhf_bd hf))

  | FequivF ef when ri.ri.modpath ->
      let ef_fl = EcEnv.NormMp.norm_xf env ef.ef_fl in
      let ef_fr = EcEnv.NormMp.norm_xf env ef.ef_fr in
      f_map (fun ty -> ty) (simplify ri env)
      (f_equivF (ef_pr ef) ef_fl ef_fr (ef_po ef))

  | FeagerF eg when ri.ri.modpath ->
      let eg_fl = EcEnv.NormMp.norm_xf env eg.eg_fl in
      let eg_fr = EcEnv.NormMp.norm_xf env eg.eg_fr in
      f_map (fun ty -> ty) (simplify ri env)
      (f_eagerF (eg_pr eg) eg.eg_sl eg_fl eg_fr eg.eg_sr (eg_po eg))

  | Fpr pr when ri.ri.modpath ->
      let pr_fun = EcEnv.NormMp.norm_xf env pr.pr_fun in
      f_map (fun ty -> ty) (simplify ri env) (f_pr_r { pr with pr_fun })

  | Fquant (q, bd, f) ->
    let env = Mod.add_mod_binding bd env in
    f_quant q bd (simplify ri env f)

  | _ ->
    f_map (fun ty -> ty) (simplify ri env) f

let simplify ri hyps f =
  let ri, env = init_redinfo ri hyps in
  simplify ri env f

(* ----------------------------------------------------------------- *)
(* Checking convertibility                                           *)

let check_memenv env (x1,mt1) (x2,mt2) =
  EcMemory.mem_equal x1 x2 &&
    try check_memtype env mt1 mt2; true with NotConv -> false

(* -------------------------------------------------------------------- *)
type head_sub =
  | Zquant of quantif * bindings (* in reversed order *)
  | Zif
  | Zmatch of EcTypes.ty
  | Zlet   of lpattern
  | Zapp
  | Ztuple
  | Zproj  of int
  | Zhl    of form (* program logic predicates *)

type stk_elem = {
    se_h      : head_sub;
    se_common : form list;
    se_args1  : form list;
    se_args2  : form list;
    se_ty     : ty;
  }

let zpush se_h se_common se_args1 se_args2 se_ty stk =
  { se_h; se_common; se_args1; se_args2; se_ty} :: stk

(* FIXME normalize zquant *)

let zquant q bd ty stk = zpush (Zquant (q, bd)) [] [] [] ty stk
let zif args1 args2 ty stk = zpush Zif [] args1 args2 ty stk
let zmatch bsty args1 args2 ty stk = zpush (Zmatch bsty) [] args1 args2 ty stk
let zlet lp f1 f2 stk = zpush (Zlet lp) [] [f1] [f2] f1.f_ty stk

let zapp args1 args2 ty stk =
  match stk with
  | se::stk when se.se_h = Zapp && se.se_common = [] ->
    zpush Zapp [] (args1 @ se.se_args1) (args2 @ se.se_args2) se.se_ty stk
  | _ -> zpush Zapp [] args1 args2 ty stk

let ztuple args1 args2 ty stk = zpush Ztuple [] args1 args2 ty stk
let zproj i ty stk = zpush (Zproj i) [] [] [] ty stk
let zhl f fs1 fs2 stk = zpush (Zhl f) [] fs1 fs2 f.f_ty stk

let zpoe ({ exnmap = epost } : exnpost) (dpoe : form list) =
  let key = List.map fst (Mop.bindings epost) in
  let poe =
    List.fold_left2
      (fun m a b -> Mop.add a b m)
      Mop.empty key dpoe
  in poe

let zpop ri side f hd =
  let args =
    match side with
    | `Left  -> hd.se_args1
    | `Right -> hd.se_args2 in
  let args = List.rev_append hd.se_common (f::args) in
  match hd.se_h, args with
  | Zquant(Llambda,bd), [f] when ri.ri.eta -> eta_norm (f_lambda bd f)

  | Zquant(q,bd), [f]  -> f_quant q bd f
  | Zif, [f1;f2;f3]    -> f_if f1 f2 f3
  | Zmatch ty, c :: bs -> f_match c bs ty
  | Zlet lp, [f1;f2]   -> f_let lp f1 f2
  | Zapp, f1::args     -> f_app f1 args hd.se_ty
  | Ztuple, args       -> f_tuple args
  | Zproj i, [f1]      -> f_proj f1 i hd.se_ty
  | Zhl {f_node = FhoareF hf}, (pr :: po :: dpoe) ->
    let m = hf.hf_m in
    let poe = zpoe (hf_po hf).hsi_inv dpoe in
    f_hoareF {m;inv=pr} hf.hf_f { hsi_m = m; hsi_inv = POE.mk po poe; }
  | Zhl {f_node = FhoareS hs}, (pr :: po :: dpoe) ->
    let m = fst hs.hs_m in
    let poe = zpoe (hs_po hs).hsi_inv dpoe in
    f_hoareS
      (snd hs.hs_m)
      { m; inv = pr}
      hs.hs_s
      { hsi_m = m ; hsi_inv = POE.mk po poe; }
  | Zhl {f_node = FeHoareF hf}, [pr;po] ->
    let m = hf.ehf_m in
    f_eHoareF {m;inv=pr} hf.ehf_f {m;inv=po}
  | Zhl {f_node = FeHoareS hs}, [pr;po] ->
    let m = fst hs.ehs_m in
    f_eHoareS (snd hs.ehs_m) {m;inv=pr} hs.ehs_s {m;inv=po}
  | Zhl {f_node = FbdHoareF hf}, [pr;po;bd] ->
    let m = hf.bhf_m in
    f_bdHoareF {m;inv=pr} hf.bhf_f {m;inv=po} hf.bhf_cmp {m;inv=bd}
  | Zhl {f_node = FbdHoareS hs}, [pr;po;bd] ->
    let m = fst hs.bhs_m in
    f_bdHoareS (snd hs.bhs_m) {m;inv=pr} hs.bhs_s {m;inv=po} hs.bhs_cmp {m;inv=bd}
  | Zhl {f_node = FequivF ef}, [pr;po] ->
    let (ml, mr) = (ef.ef_ml, ef.ef_mr) in
    f_equivF {ml;mr;inv=pr} ef.ef_fl ef.ef_fr {ml;mr;inv=po}
  | Zhl {f_node = FequivS hs}, [pr;po] ->
    let (ml, mr) = (fst hs.es_ml, fst hs.es_mr) in
    f_equivS (snd hs.es_ml) (snd hs.es_mr) {ml;mr;inv=pr} hs.es_sl hs.es_sr
      {ml;mr;inv=po}
  | Zhl {f_node = FeagerF hs}, [pr;po] ->
    let (ml, mr) = (hs.eg_ml, hs.eg_mr) in
    f_eagerF {ml;mr;inv=pr}  hs.eg_sl hs.eg_fl hs.eg_fr hs.eg_sr {ml;mr;inv=po}
  | Zhl {f_node = Fpr hs}, [a;ev] ->
    f_pr_r {hs with pr_args = a; pr_event = {m=hs.pr_event.m; inv=ev} }
  | _, _ -> assert false

(* -------------------------------------------------------------------- *)
let rec conv ri env f1 f2 stk =
  if f_equal f1 f2 then conv_next ri env f1 stk else
  match f1.f_node, f2.f_node with
  | Fquant (q1, bd1, f1'), Fquant(q2,bd2,f2') ->
    if q1 <> q2 then force_head_sub ri env f1 f2 stk
    else
      let env, bd, f1', f2' =
        check_bindings_conv ri env q1 bd1 bd2 f1' f2'
      in

      if bd = [] then force_head ri env f1 f2 stk
      else
        let x = conv ri env f1' f2' (zquant q1 (List.rev bd) f1.f_ty stk) in
        x

  | Fquant(Llambda, bd, f), _ -> begin
    match stk with
    | se::stk when se.se_h = Zapp && se.se_common = [] && ri.ri.beta ->
      let f1 = f_betared (zpop ri `Left  f1 se) in
      let f2 = zpop ri `Right f2 se in
      conv ri env f1 f2 stk
    | _ ->
      if ri.ri.eta then
        conv ri env f (eta_expand bd f2 f.f_ty) (zquant Llambda bd f1.f_ty stk)
      else force_head ri env f1 f2 stk
    end

  | _, Fquant(Llambda, bd, f) -> begin
    match stk with
    | se::stk when se.se_h = Zapp && se.se_common = [] && ri.ri.beta ->
      let f1 = zpop ri `Left  f1 se in
      let f2 = f_betared (zpop ri `Right f2 se) in
      conv ri env f1 f2 stk
    | _ ->
      if ri.ri.eta then
        conv ri env (eta_expand bd f1 f.f_ty) f (zquant Llambda bd f2.f_ty stk)
      else force_head ri env f1 f2 stk
    end

  | Fif(f11, f12, f13), Fif(f21,f22,f23) ->
    conv ri env f11 f21 (zif [f12;f13] [f22;f23] f1.f_ty stk)

  | Fmatch(c1,bs1,ty1), Fmatch(c2,bs2,ty2) when
          List.length bs1 = List.length bs2
       && EqTest_i.for_type env ty1 ty2
    -> conv ri env c1 c2 (zmatch ty1 bs1 bs2 f1.f_ty stk)

  | Flet(lp1,f11,f12), Flet(lp2,f21,f22) -> begin
    match check_lpattern env Fsubst.f_subst_id lp1 lp2 with
    | env, subst ->
      let f22 = Fsubst.f_subst subst f22 in
      conv ri env f11 f21 (zlet lp1 f12 f22 stk)
    | exception NotConv -> force_head ri env f1 f2 stk
    end

  | Fop(p1, ta1), Fop(p2,ta2)
      when EcPath.p_equal p1 p2 && EqTest_i.for_targs env ta1 ta2 ->
    conv_next ri env f1 stk

  | Fapp(f1', args1), Fapp(f2', args2)
      when EqTest_i.for_type env f1'.f_ty f2'.f_ty
        && List.length args1 = List.length args2 -> begin
    (* So that we do not unfold operators. The heads count as equal
       only at the SAME instantiation: comparing paths alone would
       make [f[:3] x] and [f[:5] x] convertible. *)
    match f1'.f_node, f2'.f_node with
    | Fop(p1, ta1), Fop(p2, ta2)
        when EcPath.p_equal p1 p2 && EqTest_i.for_targs env ta1 ta2 ->
      conv_next ri env f1' (zapp args1 args2 f1.f_ty stk)
    | _, _ ->
      conv ri env f1' f2' (zapp args1 args2 f1.f_ty stk)
    end

  | Ftuple [], Ftuple [] ->
    conv_next ri env f1 stk

  | Ftuple (f1'::args1), Ftuple(f2'::args2)
      when List.length args1 = List.length args2 ->
    conv ri env f1' f2' (ztuple args1 args2 f1.f_ty stk)

  | Fproj(f1', i1), Fproj(f2',i2) when i1 = i2 ->
    conv ri env f1' f2' (zproj i1 f1.f_ty stk)

  | Fpvar(pv1, m1), Fpvar(pv2, m2)
      when EcEnv.NormMp.pv_equal env pv1 pv2 && EcMemory.mem_equal m1 m2 ->
      conv_next ri env f1 stk

  | Fglob (m1, mem1), Fglob (m2, mem2)
      when
        EcIdent.id_equal m1 m2
        && EcMemory.mem_equal mem1 mem2 ->
      conv_next ri env f1 stk

  | FhoareF hf1, FhoareF hf2
      when
        EqTest_i.for_xf env hf1.hf_f hf2.hf_f
        && POE.forall2 (fun _ _ -> true) (hf_po hf1).hsi_inv (hf_po hf2).hsi_inv
    ->
      let pr2 = (ss_inv_rebind (hf_pr hf2) hf1.hf_m).inv in
      let po2 = (hs_inv_rebind (hf_po hf2) hf1.hf_m).hsi_inv in
      let aux { main = post; exnmap = poe; } =
        let poe = List.map snd (Mop.bindings poe) in
        post :: poe
      in
      let lf1 = aux (hf_po hf1).hsi_inv in
      let lf2 = aux po2 in
      let stk = (zhl f1 lf1 lf2 stk) in
      conv ri env (hf_pr hf1).inv pr2 stk

  | FhoareS hs1, FhoareS hs2 when EqTest_i.for_stmt env hs1.hs_s hs2.hs_s ->
    begin match check_me_binding env Fsubst.f_subst_id hs1.hs_m hs2.hs_m with
    | _subst ->
      let pr2 = (ss_inv_rebind (hs_pr hs2) (fst hs1.hs_m)).inv in
      let po2 = (hs_inv_rebind (hs_po hs2) (fst hs1.hs_m)).hsi_inv in
      let aux { main = post; exnmap = poe } =
        let poe = List.map snd (Mop.bindings poe) in
        post :: poe
      in
      let lf1 = aux (hs_po hs1).hsi_inv in
      let lf2 = aux po2 in
      let stk = (zhl f1 lf1 lf2 stk) in
      conv ri env (hs_pr hs1).inv pr2 stk
    | exception NotConv -> force_head ri env f1 f2 stk
    end

  | FeHoareF hf1, FeHoareF hf2 when EqTest_i.for_xf env hf1.ehf_f hf2.ehf_f ->
    let pr2 = (ss_inv_rebind (ehf_pr hf2) hf1.ehf_m).inv in
    let po2 = (ss_inv_rebind (ehf_po hf2) hf1.ehf_m).inv in
    conv ri env (ehf_pr hf1).inv pr2 (zhl f1 [(ehf_po hf1).inv] [po2] stk)

  | FeHoareS hs1, FeHoareS hs2
      when EqTest_i.for_stmt env hs1.ehs_s hs2.ehs_s ->
    begin match check_me_binding env Fsubst.f_subst_id hs1.ehs_m hs2.ehs_m with
    | _subst ->
        let pr2 = (ss_inv_rebind (ehs_pr hs2) (fst hs1.ehs_m)).inv in
        let po2 = (ss_inv_rebind (ehs_po hs2) (fst hs1.ehs_m)).inv in
        conv ri env (ehs_pr hs1).inv pr2 (zhl f1 [(ehs_po hs1).inv] [po2] stk)
    | exception NotConv -> force_head ri env f1 f2 stk
    end

  | FbdHoareF hf1, FbdHoareF hf2
      when EqTest_i.for_xf env hf1.bhf_f hf2.bhf_f && hf1.bhf_cmp = hf2.bhf_cmp  ->
    let pr2 = (ss_inv_rebind (bhf_pr hf2) hf1.bhf_m).inv in
    let po2 = (ss_inv_rebind (bhf_po hf2) hf1.bhf_m).inv in
    let bd2 = (ss_inv_rebind (bhf_bd hf2) hf1.bhf_m).inv in
    conv ri env (bhf_pr hf1).inv pr2
      (zhl f1 [(bhf_po hf1).inv; (bhf_bd hf1).inv] [po2; bd2] stk)

  | FbdHoareS hs1, FbdHoareS hs2
      when EqTest_i.for_stmt env hs1.bhs_s hs2.bhs_s
        && hs1.bhs_cmp = hs2.bhs_cmp ->
    begin match check_me_binding env Fsubst.f_subst_id hs1.bhs_m hs2.bhs_m with
    | _subst ->
      let pr2 = (ss_inv_rebind (bhs_pr hs2) (fst hs1.bhs_m)).inv in
      let po2 = (ss_inv_rebind (bhs_po hs2) (fst hs1.bhs_m)).inv in
      let bd2 = (ss_inv_rebind (bhs_bd hs2) (fst hs1.bhs_m)).inv in
      conv ri env (bhs_pr hs1).inv pr2
        (zhl f1 [(bhs_po hs1).inv; (bhs_bd hs1).inv] [po2; bd2] stk)
    | exception NotConv -> force_head ri env f1 f2 stk
    end

  | FequivF ef1, FequivF ef2
      when EqTest_i.for_xf env ef1.ef_fl ef2.ef_fl
        && EqTest_i.for_xf env ef1.ef_fr ef2.ef_fr ->
    let pr2 = (ts_inv_rebind (ef_pr ef2) ef1.ef_ml ef1.ef_mr).inv in
    let po2 = (ts_inv_rebind (ef_po ef2) ef1.ef_ml ef1.ef_mr).inv in
    conv ri env (ef_pr ef1).inv pr2 (zhl f1 [(ef_po ef1).inv] [po2] stk)

  | FequivS es1, FequivS es2
      when EqTest_i.for_stmt env es1.es_sl es2.es_sl
        && EqTest_i.for_stmt env es1.es_sr es2.es_sr ->
    begin match check_me_bindings env Fsubst.f_subst_id [es1.es_ml; es1.es_mr] [es2.es_ml; es2.es_mr] with
    | _subst ->
      let pr2 = (ts_inv_rebind (es_pr es2) (fst es1.es_ml) (fst es1.es_mr)).inv in
      let po2 = (ts_inv_rebind (es_po es2) (fst es1.es_ml) (fst es1.es_mr)).inv in
      conv ri env (es_pr es1).inv pr2 (zhl f1 [(es_po es1).inv] [po2] stk)
    | exception NotConv -> force_head ri env f1 f2 stk
    end

  | FeagerF eg1, FeagerF eg2 ->
    if    EqTest_i.for_xf env eg1.eg_fl eg2.eg_fl
       && EqTest_i.for_xf env eg1.eg_fr eg2.eg_fr
       && EqTest_i.for_stmt env eg1.eg_sl eg2.eg_sl
       && EqTest_i.for_stmt env eg1.eg_sr eg2.eg_sr then
      let pr2 = (ts_inv_rebind (eg_pr eg2) eg1.eg_ml eg1.eg_mr).inv in
      let po2 = (ts_inv_rebind (eg_po eg2) eg1.eg_ml eg1.eg_mr).inv in
      conv ri env (eg_pr eg1).inv pr2 (zhl f1 [(eg_po eg1).inv] [po2] stk)
    else
      force_head ri env f1 f2 stk

  | Fpr pr1, Fpr pr2 ->
    if EcMemory.mem_equal pr1.pr_mem pr2.pr_mem &&
         EqTest_i.for_xf env pr1.pr_fun pr2.pr_fun then
      let ev2 = (ss_inv_rebind pr2.pr_event pr1.pr_event.m).inv in
      conv ri env pr1.pr_args pr2.pr_args (zhl f1 [pr1.pr_event.inv] [ev2] stk)
    else
      force_head ri env f1 f2 stk

  | _, _ -> force_head ri env f1 f2 stk

and check_bindings_conv (_ri : redinfo) env q bd1 bd2 f1 f2 =
  let rec aux es bd bd1 bd2 =
    match bd1, bd2 with
    | b1::bd1', b2::bd2' ->
      begin match check_binding es b1 b2 with
      | es -> aux es (b1::bd) bd1' bd2'
      | exception NotConv -> es, bd, bd1, bd2
      end
    | _, _ -> es, bd, bd1, bd2 in
  let (env, subst), bd, bd1, bd2 = aux (env, Fsubst.f_subst_id) [] bd1 bd2 in
  env, bd, f_quant q bd1 f1, Fsubst.f_subst subst (f_quant q bd2 f2)

(* -------------------------------------------------------------------- *)
and conv_next ri env f stk =
  match stk with
  | [] -> true
  | hd::stk ->
    match hd.se_args1, hd.se_args2 with
    | [], [] ->
      let f1 = zpop ri `Left f hd in
      conv_next ri env f1 stk
    | f1::args1, f2::args2 ->
      let hd = { hd with se_common = f::hd.se_common;
                         se_args1  = args1;
                         se_args2  = args2; } in
      conv ri env f1 f2 (hd::stk)
    | _, _ -> assert false

and force_head ri env f1 f2 stk =
  (* FIXME add oracle to decide what to do *)
  let reduce_first side f1 f2 stk =
    let f = if side = `Left then f1 else f2 in
    match stk with
    | se::stk when is_op f && se.se_h = Zapp && se.se_common = [] ->
      let f1 = zpop ri `Left  f1 se in
      let f2 = zpop ri `Right f2 se in
      f1, f2, stk
    | _ -> f1, f2, stk in

  let f1', f2', stk' = reduce_first `Left f1 f2 stk in
  match reduce_head_top ri env ~onhead:true f1' with
  | f1' -> conv ri env f1' f2' stk'
  | exception (NotRed _) ->
    let f1', f2', stk' = reduce_first `Right f1 f2 stk in
    match reduce_head_top ri env ~onhead:true f2' with
    | f2' -> conv ri env f1' f2' stk'
    | exception (NotRed _) ->
      force_head_sub ri env f1 f2 stk

and force_head_sub ri env f1 f2 stk =
  match stk with
  | [] -> false
  | hd::stk ->
    let f1 = zpop ri `Left  f1 hd in
    let f2 = zpop ri `Right f2 hd in
    force_head ri env f1 f2 stk

(* -------------------------------------------------------------------- *)
let reduce_user_gen simplify ri env hyps f =
  try reduce_user_gen simplify ri env hyps f
  with NotRed _ -> raise NotReducible

(* -------------------------------------------------------------------- *)
let reduce_logic ri env hyps f = match f.f_node with
  | Fapp({ f_node = Fop(p,_); }, args) -> begin
      try reduce_logic ri env hyps f p args with
      | NotRed _ -> raise NotReducible
    end
  | _ -> raise NotReducible

(* -------------------------------------------------------------------- *)
let is_conv ?(ri = full_red) hyps f1 f2 =
  if f_equal f1 f2 then true
  else
    let ri, env = init_redinfo ri hyps in
    if EqTest_i.for_type env f1.f_ty f2.f_ty then conv ri env f1 f2 []
    else false

let check_conv ?ri hyps f1 f2 =
  if is_conv ?ri hyps f1 f2 then ()
  else raise (IncompatibleForm ((LDecl.toenv hyps), (f1, f2)))

let ss_inv_is_conv ?(ri = full_red) hyps (inv1 : ss_inv) (inv2 : ss_inv) =
  let subst = Fsubst.f_bind_mem Fsubst.f_subst_id inv1.m inv2.m in
  let f1 = Fsubst.f_subst subst inv1.inv in
  let f2 = inv2.inv in
  is_conv ~ri hyps f1 f2

(* -------------------------------------------------------------------- *)
let h_red ri hyps f =
  try
    let ri, env = init_redinfo ri hyps in
    reduce_head_top ri env ~onhead:true f
  with NotRed _ -> raise NotReducible

let h_red_opt ri hyps f =
  try Some (h_red ri hyps f)
  with NotReducible -> None

let rec h_red_until ?(until = fun _ -> false) ri hyps f =
  if until f then f
  else match h_red ri hyps f with
  | f -> h_red_until ~until ri hyps f
  | exception NotReducible -> f

(* -------------------------------------------------------------------- *)
type xconv = [`Eq | `AlphaEq | `Conv]

let xconv (mode : xconv) hyps =
  match mode with
  | `Eq      -> f_equal
  | `AlphaEq -> is_alpha_eq hyps
  | `Conv    -> is_conv hyps


(* -------------------------------------------------------------------- *)
module User = struct
  type options = EcTheory.rule_option

  type error =
    | MissingVarInLhs   of EcIdent.t
    | MissingTyVarInLhs of EcIdent.t
    | MissingIdxVarInLhs of EcIdent.t
    | NotAnEq
    | NotFirstOrder
    | IdxNotAffine
    | RuleDependsOnMemOrModule
    | HeadedByVar

  exception InvalidUserRule of error

  let string_of_error = function
    | MissingVarInLhs x ->
        Printf.sprintf
          "variable `%s' does not occur in the left-hand side"
          (EcIdent.name x)
    | MissingTyVarInLhs a ->
        Printf.sprintf
          "type variable `%s' does not occur in the left-hand side"
          (EcIdent.name a)
    | MissingIdxVarInLhs k ->
        Printf.sprintf
          "index variable `%s' is not bound by an index position of \
           the left-hand side"
          (EcIdent.name k)
    | NotAnEq ->
        "the lemma is not an (in)equation"
    | NotFirstOrder ->
        "the left-hand side is not a first-order pattern"
    | IdxNotAffine ->
        "index arguments in the left-hand side must be a constant, an \
         index variable `k', or `k + b' with `b' a constant"
    | RuleDependsOnMemOrModule ->
        "the lemma depends on a memory or a module"
    | HeadedByVar ->
        "the left-hand side is headed by a variable"

  module R = EcTheory

  type rule = EcEnv.Reduction.rule

  type compile_st =
    { cst_ty_vs : Sid.t; cst_f_vs : Sid.t; cst_ix_vs : Sid.t; }

  let empty_cst : compile_st =
    { cst_ty_vs = Sid.empty; cst_f_vs = Sid.empty; cst_ix_vs = Sid.empty; }

  (* One rewrite rule to be compiled: a conjunct of the axiom body, with
     the binders & conditions it inherits from its ancestors. *)
  type leaf = {
    lf_bds   : (EcIdent.t * ty) list;
    lf_conds : form list;
    lf_lhs   : form;
    lf_rhs   : form;
  }

  let compile ~opts ~prio (env : EcEnv.env) p : rule list =
    let simp =
      if opts.EcTheory.ur_delta then
        let hyps = EcEnv.LDecl.init env { idxvars = []; tyvars = [] } in
        fun f -> odfl f (h_red_opt delta hyps f)
      else fun f -> f in

    let ax = EcEnv.Ax.by_path p env in

    let tybds (bds : bindings) : (EcIdent.t * ty) list =
      let filter = function
        | (x, GTty ty) -> (x, ty)
        | _ -> raise (InvalidUserRule RuleDependsOnMemOrModule)
      in List.map filter bds in

    let mkleaf bds conds lhs rhs : leaf =
      (* A binder that the conjunct does not mention cannot be inferred by
         matching, and needs not be: it is irrelevant to this rule. *)
      let bds =
        let occurs (x, _) =
          List.exists
            (fun f -> Mid.mem x (f_fv f))
            (lhs :: rhs :: conds)
        in List.filter occurs bds

      in { lf_bds = bds; lf_conds = conds; lf_lhs = lhs; lf_rhs = rhs; } in

    let bds, rl = EcFol.decompose_forall (simp ax.ax_spec) in
    let bds = tybds bds in

    let leaves =
      let rec split bds conds (f : form) : leaf list =
        let f = simp f in

        match sform_of_form f with
        | SFquant (Lforall, _, _) ->
            let xs, f = EcFol.decompose_forall f in
            split (bds @ tybds xs) conds f

        | SFimp (c, f) ->
            split bds (c :: conds) f

        | SFand (_, (f1, f2)) ->
            split bds conds f1 @ split bds conds f2

        | SFiff (f1, f2)
        | SFeq  (f1, f2) ->
            [mkleaf bds (List.rev conds) f1 f2]

        | _ when ty_equal tbool (EcEnv.ty_hnorm f.f_ty env) ->
            [mkleaf bds (List.rev conds) f f_true]

        | _ -> raise (InvalidUserRule NotAnEq)

      in
        try split bds [] rl
        with InvalidUserRule NotAnEq
          when opts.EcTheory.ur_eqtrue &&
               ty_equal tbool (EcEnv.ty_hnorm rl.f_ty env)
          -> [mkleaf bds [] rl f_true]
    in

    let compile1 (leaf : leaf) : rule =
      let { lf_bds = bds; lf_conds = conds; lf_lhs = lhs; lf_rhs = rhs; } =
        leaf in

      let rule =
        let rec rule (f : form) : EcTheory.rule_pattern =
          match EcFol.destr_app f with
          | { f_node = Fop (p, ta) }, args ->
              let ixs = List.map EcAst.tindex_normalize ta.indices in
              List.iter (fun ti ->
                if classify_idx_pattern ti = None then
                  raise (InvalidUserRule IdxNotAffine))
                ixs;
              R.Rule (`Op (p, ixs, ta.types), List.map rule args)
          | { f_node = Ftuple args }, [] ->
              R.Rule (`Tuple, List.map rule args)
          | { f_node = Fproj (target, i) }, [] ->
              R.Rule (`Proj i, [rule target])
          | { f_node = Fint i }, [] ->
              R.Int i
          | { f_node = Flocal x }, [] ->
              R.Var x
          | _ -> raise (InvalidUserRule NotFirstOrder)

        in rule lhs in

      let cst =
        let rec doit cst = function
          | R.Var x ->
            { cst with cst_f_vs = Sid.add x cst.cst_f_vs }

          | R.Int _ -> cst

          | R.Rule (op, args) ->
              let ltyvars, lixvars =
                match op with
                | `Op (_, ixs, tys) ->
                  let ltyvars =
                    List.fold_left (
                        let rec doit ltyvars = function
                          | { ty_node = Tvar a } -> Sid.add a ltyvars
                          | _ as ty -> ty_fold doit ltyvars ty in doit)
                      cst.cst_ty_vs tys in
                  let lixvars =
                    List.fold_left (fun acc ti ->
                      match classify_idx_pattern ti with
                      | Some (IPaffine (k, _)) -> Sid.add k acc
                      | _ -> acc)
                      cst.cst_ix_vs ixs in
                  ltyvars, lixvars
                | `Tuple -> cst.cst_ty_vs, cst.cst_ix_vs
                | `Proj _ -> cst.cst_ty_vs, cst.cst_ix_vs in
              let cst = {cst with cst_ty_vs = ltyvars; cst_ix_vs = lixvars } in
              List.fold_left doit cst args

        in doit empty_cst rule in

      let s_bds   = Sid.of_list (List.map fst bds)
      and s_tybds = Sid.of_list ax.ax_tparams.tyvars in

      (* Variables appearing in types and formulas are always, respectively,
       * type and formula variables.
       *)
      let lvars   = cst.cst_f_vs
      and ltyvars = cst.cst_ty_vs in

      (* Sanity check *)
      assert (Sid.disjoint lvars   ltyvars);

      (* We check that the binded variables all appear in the lhs.
         This ensures that, when applying the rule, we can infer how to
         instantiate the axiom by matching with the lhs. *)
      let mvars   = Sid.diff s_bds lvars in
      let mtyvars = Sid.diff s_tybds ltyvars in

      if not (Sid.is_empty mvars) then
        raise (InvalidUserRule (MissingVarInLhs (Sid.choose mvars)));
      if not (Sid.is_empty mtyvars) then
        raise (InvalidUserRule (MissingTyVarInLhs (Sid.choose mtyvars)));

      (* Idxvars must be inferable from LHS index positions: an idxvar
         occurring only as an int term (or only in types) cannot be
         recovered by the matcher-free index matching. *)
      let mixvars =
        Sid.diff (Sid.of_list ax.ax_tparams.idxvars) cst.cst_ix_vs in

      if not (Sid.is_empty mixvars) then
        raise (InvalidUserRule (MissingIdxVarInLhs (Sid.choose mixvars)));

      begin match rule with
      | R.Var _ -> raise (InvalidUserRule (HeadedByVar));
      | _       -> () end;

      R.{ rl_tyd   = ax.ax_tparams;
          rl_vars  = bds;
          rl_cond  = conds;
          rl_ptn   = rule;
          rl_tg    = rhs;
          rl_prio  = prio; }

    in List.map compile1 leaves

end

(* -------------------------------------------------------------------- *)

let ss_inv_alpha_eq hyps (inv1 : ss_inv) (inv2 : ss_inv) =
  let subst = Fsubst.f_bind_mem Fsubst.f_subst_id inv1.m inv2.m in
  is_alpha_eq ~subst hyps inv2.inv inv1.inv

let ts_inv_alpha_eq hyps (inv1 : ts_inv) (inv2 : ts_inv) =
  let subst = Fsubst.f_bind_mem Fsubst.f_subst_id inv1.ml inv2.ml in
  let subst = Fsubst.f_bind_mem subst inv1.mr inv2.mr in
  is_alpha_eq ~subst hyps inv2.inv inv1.inv

let hs_inv_alpha_eq hyps (inv1 : hs_inv) (inv2 : hs_inv) =
  let subst = Fsubst.f_bind_mem Fsubst.f_subst_id inv1.hsi_m inv2.hsi_m in
  POE.forall2 (is_alpha_eq ~subst hyps) inv2.hsi_inv inv1.hsi_inv

module EqTest = struct
  include EqTest_base

  include EqMod_base(struct
    let for_expr env ~norm:_ alpha e1 e2 =
      let dummy_mem = EcIdent.create "&dummy" in
      let convert e =
        let f = (ss_inv_of_expr dummy_mem e).inv in

        if Mid.is_empty alpha then f else

        let subst =
          Mid.fold
            (fun x (y, ty) subst ->
              Fsubst.f_bind_local subst x (f_local y ty))
          alpha Fsubst.f_subst_id

        in Fsubst.f_subst subst f in

      let f1 = convert e1 in
      let f2 = convert e2 in

      is_conv (LDecl.init env { idxvars = []; tyvars = [] }) f1 f2
   end)

  let for_pv    = fun env ?(norm = true) -> for_pv    env ~norm
  let for_lv    = fun env ?(norm = true) -> for_lv    env ~norm
  let for_xp    = fun env ?(norm = true) -> for_xp    env ~norm
  let for_xf    = fun env ?(norm = true) -> for_xf    env ~norm
  let for_mp    = fun env ?(norm = true) -> for_mp    env ~norm
  let for_instr = fun env ?(alpha = Mid.empty) ?(norm = true) -> for_instr env alpha ~norm
  let for_stmt  = fun env ?(alpha = Mid.empty) ?(norm = true) -> for_stmt  env alpha ~norm
  let for_expr  = fun env ?(alpha = Mid.empty) ?(norm = true) -> for_expr  env alpha ~norm

  let for_msig  = fun env ?(norm = true) -> for_module_sig  env ~norm
  let for_mexpr = fun env ?(norm = true) ?(body = true) -> for_module_expr env ~norm ~body
end

(* ----------------------------------------------------------------------------- *)
(* FIXME this is only used in EcTheoryReplay                                     *)
let check_ty env subst ty1 ty2 =
  ensure (EqTest.for_type env ty1 (EcSubst.subst_ty subst ty2))

let add_local (env, subst) (x1, ty1) (x2, ty2) =
  check_ty env subst ty1 ty2;
  env,
  if id_equal x1 x2 then subst
  else EcSubst.rename_flocal subst x2 x1 ty1

let check_binding (env, subst) (x1, gty1) (x2, gty2) =
  let gty2 = EcSubst.subst_gty subst gty2 in
  match gty1, gty2 with
  | GTty ty1, GTty ty2 ->
    add_local (env, subst) (x1,ty1) (x2,ty2)

  | GTmodty p1, GTmodty p2 ->
    ensure (NormMp.mod_type_equiv env p1 p2);
    Mod.bind_local x1 p1 env,
    if id_equal x1 x2 then subst
    else EcSubst.add_module subst x2 (mident x1)

  | GTmem me1, GTmem me2  ->
    check_memtype env me1 me2;
    env,
    if id_equal x1 x2 then subst
    else EcSubst.add_memory subst x2 x1
  | _, _ -> raise NotConv

let check_bindings env subst bd1 bd2 =
    List.fold_left2 check_binding (env,subst) bd1 bd2

let check_bindings exn env s bd1 bd2 =
  try check_bindings env s bd1 bd2
  with NotConv -> raise exn
