(* -------------------------------------------------------------------- *)
open EcUtils
open EcAst
open EcTypes
open EcDecl
open EcCoreFol
open EcModules
open EcTheory

module Sp    = EcPath.Sp
module Sm    = EcPath.Sm
module Sx    = EcPath.Sx
module Mx    = EcPath.Mx
module Mp    = EcPath.Mp
module Mop   = EcPath.Mop
module Mid   = EcIdent.Mid
module Msym  = EcSymbols.Msym

(* -------------------------------------------------------------------- *)
type subst_name_clash = [
  | `Ident of EcIdent.t
]

exception SubstNameClash of subst_name_clash
exception InconsistentSubst

(* -------------------------------------------------------------------- *)
(* A module-definition substitution: references to a source module
   expression are re-rooted onto a destination module.  The source is a
   concrete module expression [P(a1..an).q] (possibly applied, possibly
   a sub-module), recorded as its top-level path [P] (the map key), its
   arguments [sm_args] and its inner path [sm_sub].  A reference
   [`Concrete (P, sub)] applied at [args] is rewritten iff:

     - [sub] lies at or below [sm_sub] (trivially true when [sm_sub] is
       [None]); and
     - [args] is empty (references to program variables carry no
       arguments) or extends [sm_args].

   The remainders (the inner path below [sm_sub], the arguments beyond
   [sm_args]) are transplanted onto the destination.  References that do
   not match (an enclosing module's state, sibling sub-modules, other
   applications) denote state that is not copied along with the source's
   items, and are left untouched.  See [subst_mpath]. *)
type sub_moddef = {
  sm_args : EcPath.mpath list;
  sm_sub  : EcPath.path option;
  sm_dst  : EcPath.mpath;
}

type subst = {
  sb_module   : EcPath.mpath Mid.t;
  sb_path     : EcPath.path Mp.t;
  sb_tyvar    : ty Mid.t;
  (* Index-variable substitution. Populated during the
     Tconstr-with-tydef case of [subst_ty] to bind the source type's
     idxvars to the call-site index arguments. Consulted by
     [subst_tindex] before the [sb_flocal] formula-locals fallback. *)
  sb_idxvar   : tindex Mid.t;
  sb_elocal   : expr option Lazy.t Mid.t;
  sb_flocal   : EcCoreFol.form Mid.t;
  sb_fmem     : EcIdent.t Mid.t;
  (* (idxvars, tyvars, body) — both binder lists may be empty. *)
  sb_tydef    : (EcIdent.t list * EcIdent.t list * ty) Mp.t;
  sb_def      : (EcIdent.t list * [`Op of  expr | `Pred of form]) Mp.t;
  (* The index parameters of the operators of [sb_def], bound to the
     indices of the use site. *)
  sb_defidx   : EcIdent.t list Mp.t;
  sb_moddef   : sub_moddef Mp.t; (* keyed by the source's TOP-LEVEL path *)
  sb_xfext    : xfext;
}

(* Extra leading index arguments of the calls to (and judgments on) the
   procedures that the closing of a section generalizes over its declared
   indices.  A procedure is found from the (substituted) path of the
   call: a concrete procedure by its path with the module arguments
   removed, a procedure of a bound module (functor parameter, quantified
   module) through the module type of the binder. *)
and xfext = {
  xe_proc : tindex list Mx.t;               (* argument-free xpath *)
  xe_mty  : tindex list Msym.t Mp.t;        (* module type, procedure *)
  xe_lmod : tindex list Msym.t Mid.t;       (* bound module, procedure *)
}

let xfext_empty = { xe_proc = Mx.empty; xe_mty = Mp.empty; xe_lmod = Mid.empty; }

let xfext_is_empty (xe : xfext) =
     Mx.is_empty xe.xe_proc
  && Mp.is_empty xe.xe_mty
  && Mid.is_empty xe.xe_lmod

(* -------------------------------------------------------------------- *)
let empty : subst = {
  sb_module   = Mid.empty;
  sb_path     = Mp.empty;
  sb_tyvar    = Mid.empty;
  sb_idxvar   = Mid.empty;
  sb_elocal   = Mid.empty;
  sb_flocal   = Mid.empty;
  sb_fmem     = Mid.empty;
  sb_tydef    = Mp.empty;
  sb_def      = Mp.empty;
  sb_defidx   = Mp.empty;
  sb_moddef   = Mp.empty;
  sb_xfext    = xfext_empty;
}

let is_empty s =
  Mid.is_empty s.sb_module
  && Mp.is_empty s.sb_path
  && Mid.is_empty s.sb_tyvar
  && Mid.is_empty s.sb_idxvar
  && Mid.is_empty s.sb_elocal
  && Mid.is_empty s.sb_flocal
  && Mid.is_empty s.sb_fmem
  && Mp.is_empty s.sb_tydef
  && Mp.is_empty s.sb_def
  && Mp.is_empty s.sb_moddef
  && xfext_is_empty s.sb_xfext


(* -------------------------------------------------------------------- *)
let rec _subst_path (s : EcPath.path Mp.t) (p : EcPath.path) =
  match Mp.find_opt p s with
  | None -> begin
     match p.p_node with
     | Psymbol _ -> p
     | Pqname(q, x) -> EcPath.pqname (_subst_path s q) x
    end
  | Some q -> q

let subst_path (s : subst) (p : EcPath.path) = _subst_path s.sb_path p

(* -------------------------------------------------------------------- *)
(* Try to match a reference [`Concrete (p, sub)] at (substituted)
   arguments [args] against a module-definition entry for [p].  On a
   match, return the rewritten mpath; otherwise return [None] and let
   the caller fall through to the ordinary path substitution. *)
let _moddef_apply (md : sub_moddef) (args : EcPath.mpath list)
                  (sub : EcPath.path option) : EcPath.mpath option =
  (* Sub component: the reference must lie at or below the source's
     inner path; the remainder survives below the destination. *)
  let sub_rem =
    match md.sm_sub with
    | None -> Some sub
    | Some q ->
      match sub with
      | None -> None
      | Some sp ->
        omap
          (List.fold_left (fun acc x -> Some (EcPath.pqoname acc x)) None)
          (EcPath.remprefix ~prefix:q ~path:sp)
  in

  (* Args component: program-variable references carry no arguments;
     other self-references are applied at the source's arguments,
     possibly further applied.  The excess arguments survive after the
     destination's own.  ([sm_args] is compared as recorded: the callers
     build single-purpose substitutions, so the reference's arguments
     cannot have been rewritten by other entries.) *)
  let args_rem =
    if List.is_empty args then
      Some []
    else if List.length args < List.length md.sm_args then
      None
    else
      let pre, rest = List.takedrop (List.length md.sm_args) args in
      if List.for_all2 EcPath.m_equal pre md.sm_args then Some rest else None
  in

  match sub_rem, args_rem with
  | Some sub_rem, Some args_rem ->
    let (d_p, d_sub, d_args) =
      match md.sm_dst with
      | { m_top = `Concrete (d_p, d_sub); m_args = d_args } ->
        (d_p, d_sub, d_args)
      | _ -> assert false in
    let cat_sub =
      match d_sub with
      | None       -> sub_rem
      | Some d_sub -> Some (EcPath.poappend d_sub sub_rem) in
    Some (EcPath.mpath_crt d_p (d_args @ args_rem) cat_sub)

  | _, _ -> None

let subst_mpath (s : subst) (mp : EcPath.mpath) =
  let rec doit s (mp : EcPath.mpath) =
      let args = List.map (doit s) mp.m_args in
      match mp.m_top with
      | `Concrete (p, sub) -> begin
        let rewritten =
          obind
            (fun md -> _moddef_apply md args sub)
            (Mp.find_opt p s.sb_moddef)
        in
        match rewritten with
        | Some mp -> mp
        | None ->
          let p = _subst_path s.sb_path p in
          EcPath.mpath_crt p args sub
      end

      | `Local id ->
         match Mid.find_opt id s.sb_module with
         | None -> EcPath.mpath_abs id args
         | Some mp -> EcPath.m_apply mp args
  in

  doit s mp

(* -------------------------------------------------------------------- *)
let subst_xpath (s : subst) (xp : EcPath.xpath) =
  EcPath.xpath (subst_mpath s xp.x_top) xp.x_sub

(* -------------------------------------------------------------------- *)
let subst_mem (s : subst) (m : EcIdent.t) =
  Mid.find_def m m s.sb_fmem

(* -------------------------------------------------------------------- *)
let get_opdef (s : subst) (p : EcPath.path) =
  match Mp.find_opt p s.sb_def with
  | Some (ids, `Op f) -> Some (ids, f) | _ -> None

(* -------------------------------------------------------------------- *)
let has_opdef (s : subst) (p : EcPath.path) =
  Option.is_some (get_opdef s p)

(* -------------------------------------------------------------------- *)
let get_def (s : subst) (p : EcPath.path) =
  match Mp.find_opt p s.sb_def with
  | Some (ids, body) ->
     let body =
       match body with
       | `Op   e -> form_of_expr e
       | `Pred f -> f in
     Some (ids, body)

  | None -> None

(* -------------------------------------------------------------------- *)
let has_def (s : subst) (p : EcPath.path) =
  Mp.mem p s.sb_def

(* -------------------------------------------------------------------- *)
let add_tyvar (s : subst) (x : EcIdent.t) (ty : ty) =
  (* FIXME: check name clash *)
  let merger = function
    | None   -> Some ty
    | Some _ -> raise (SubstNameClash (`Ident x))
  in
  { s with sb_tyvar = Mid.change merger x s.sb_tyvar }

(* -------------------------------------------------------------------- *)
let add_tyvars (s : subst) (xs : EcIdent.t list) (tys : ty list) =
  List.fold_left2 add_tyvar s xs tys

(* -------------------------------------------------------------------- *)
let rec subst_tindex (s : subst) (ti : tindex) : tindex =
  match ti with
  | TIVar id -> begin
      (* sb_idxvar (cloning instantiation) wins over the formula
         locals fallback. *)
      match Mid.find_opt id s.sb_idxvar with
      | Some ti' -> ti'
      | None ->
      match Mid.find_opt id s.sb_flocal with
      | None -> ti
      | Some f ->
          match EcCoreFol.tindex_of_form f with
          | Some ti' -> ti'
          | None ->
              failwith
                (Printf.sprintf
                   "subst_tindex: index variable %s is bound to a \
                    formula not expressible as a tindex"
                   (EcIdent.name id))
    end
  | TIUnivar _ -> ti
  | TIConst _ -> ti
  | TIAdd (l, r) ->
      let l' = subst_tindex s l in
      let r' = subst_tindex s r in
      if l == l' && r == r' then ti else TIAdd (l', r')
  | TIMul (l, r) ->
      let l' = subst_tindex s l in
      let r' = subst_tindex s r in
      if l == l' && r == r' then ti else TIMul (l', r')

(* -------------------------------------------------------------------- *)
let xfext_key (xp : EcPath.xpath) =
  match xp.x_top.m_top with
  | `Concrete (p, sub) -> Some (EcPath.xpath (EcPath.mpath_crt p [] sub) xp.x_sub)
  | `Local _ -> None

(* The extra index arguments of a (substituted) procedure path. *)
let xfext_proc (s : subst) (xp : EcPath.xpath) : tindex list =
  let xe = s.sb_xfext in
  if xfext_is_empty xe then [] else
  match xp.x_top.m_top with
  | `Concrete _ ->
    odfl [] (Mx.find_opt (oget (xfext_key xp)) xe.xe_proc)
  | `Local id ->
    Mid.find_opt id xe.xe_lmod
    |> obind (Msym.find_opt xp.x_sub)
    |> odfl []

let add_xfext_proc (s : subst) (xp : EcPath.xpath) (idx : tindex list) =
  if List.is_empty idx then s else
  let key = oget (xfext_key xp) in
  { s with sb_xfext =
      { s.sb_xfext with xe_proc = Mx.add key idx s.sb_xfext.xe_proc } }

let add_xfext_modtype (s : subst) (p : EcPath.path) (idx : tindex list Msym.t) =
  if Msym.is_empty idx then s else
  { s with sb_xfext =
      { s.sb_xfext with xe_mty = Mp.add p idx s.sb_xfext.xe_mty } }

(* [x] is bound to a module of type [mty] (after substitution). *)
let bind_xfext_local (s : subst) (x : EcIdent.t) (mty : module_type) =
  match Mp.find_opt mty.mt_name s.sb_xfext.xe_mty with
  | None -> s
  | Some idx ->
    { s with sb_xfext =
        { s.sb_xfext with xe_lmod = Mid.add x idx s.sb_xfext.xe_lmod } }

(* -------------------------------------------------------------------- *)
let subst_xfun (s : subst) (xf : xfun) : xfun =
  let xf_path = subst_xpath s xf.xf_path in
  let xf_idx  = List.map (subst_tindex s) xf.xf_idx in
  { xf_path; xf_idx = xfext_proc s xf_path @ xf_idx; }

(* -------------------------------------------------------------------- *)
let rec subst_ty (s : subst) (ty : ty) =
  match ty.ty_node with
  | Tglob mp ->
     tglob (EcPath.mget_ident (subst_mpath s (EcPath.mident mp)))

  | Tunivar _ ->
     ty                         (* FIXME *)

  | Tvar a ->
     Mid.find_def ty a s.sb_tyvar

  | Ttuple tys ->
     ttuple (List.map (subst_ty s) tys)

  | Tconstr (p, ta) -> begin
      let ta = subst_targs s ta in

      match Mp.find_opt p s.sb_tydef with
      | None ->
         tconstr_r (subst_path s p) ta

      | Some (idxs, args, body) ->
         (* Bind the source type's idxvars/tyvars to the call-site
            index/type arguments, then substitute through the body. *)
         let s = List.fold_left2 add_tyvar empty args ta.types in
         let s =
           List.fold_left2
             (fun s id ti -> { s with sb_idxvar = Mid.add id ti s.sb_idxvar })
             s idxs ta.indices in
         subst_ty s body
    end

  | Tfun (t1, t2) ->
     tfun (subst_ty s t1) (subst_ty s t2)

(* -------------------------------------------------------------------- *)
and subst_targs (s : subst) (ta : targs) : targs =
  let types = List.map (subst_ty s) ta.types in
  let indices = List.map (subst_tindex s) ta.indices in
  { types; indices; }

(* -------------------------------------------------------------------- *)
let add_module (s : subst) (x : EcIdent.t) (m : EcPath.mpath) =
  let merger = function
    | None   -> Some m
    | Some _ -> raise (SubstNameClash (`Ident x))
  in
    { s with sb_module = Mid.change merger x s.sb_module }

let add_elocal (s : subst) (x : EcIdent.t) (e : expr) =
  { s with sb_elocal = Mid.add x (Lazy.from_val (Some e)) s.sb_elocal }

let add_elocals (s : subst) (xs : EcIdent.t list) (es : expr list) =
  List.fold_left2 add_elocal s xs es

let fresh_elocal (s : subst) ((x, ty) : EcIdent.t * ty) =
  let xfresh = EcIdent.fresh x in
  let ty = subst_ty s ty in
  let s = add_elocal s x (e_local xfresh ty) in
  (s, (xfresh, ty))

let fresh_elocals (s : subst) (locals : (EcIdent.t * ty) list) =
  List.fold_left_map fresh_elocal s locals

let fresh_elocal_opt (s : subst) ((x, ty) : EcIdent.t option * ty) =
  match x with
  | None -> (s, (None, subst_ty s ty))
  | Some x ->
     let s, (x, ty) = fresh_elocal s (x, ty) in (s, (Some x, ty))

let fresh_elocals_opt (s : subst) (locals : (EcIdent.t option * ty) list) =
  List.fold_left_map fresh_elocal_opt s locals

(* Expression-level binding converted on demand (see
   [EcCoreSubst.f_bind_local]); [None] when not translatable. *)
let add_flocal (s : subst) (x : EcIdent.t) (f : EcCoreFol.form) =
  let e = lazy (
    try  Some (EcCoreFol.expr_of_form f)
    with EcCoreFol.CannotTranslate -> None) in
  { s with sb_flocal = Mid.add x f s.sb_flocal;
           sb_elocal = Mid.add x e s.sb_elocal; }

let add_flocals (s : subst) (xs : EcIdent.t list) (fs : EcCoreFol.form list) =
  List.fold_left2 add_flocal s xs fs

let fresh_flocal (s : subst) ((x, ty) : EcIdent.t * ty) =
  let xfresh = EcIdent.fresh x in
  let ty = subst_ty s ty in
  let s = add_flocal s x (EcCoreFol.f_local xfresh ty) in
  (s, (xfresh, ty))

let fresh_flocals (s : subst) (locals : (EcIdent.t * ty) list) =
  List.fold_left_map fresh_flocal s locals

let fresh_flocal_opt (s : subst) ((x, ty) : EcIdent.t option * ty) =
  match x with
  | None -> (s, (None, subst_ty s ty))
  | Some x ->
     let s, (x, ty) = fresh_flocal s (x, ty) in (s, (Some x, ty))

let fresh_flocals_opt (s : subst) (locals : (EcIdent.t option * ty) list) =
  List.fold_left_map fresh_flocal_opt s locals

let rename_flocal (s : subst) xfrom xto ty =
  let xf = EcCoreFol.f_local xto ty in
  let xe = EcTypes.e_local xto ty in
  let s  = add_flocal s xfrom xf in
  { s with sb_elocal = Mid.add xfrom (Lazy.from_val (Some xe)) s.sb_elocal }

let add_memory (s : subst) (m : EcIdent.t) (target : EcIdent.t) =
  { s with sb_fmem = Mid.add m target s.sb_fmem }

let fresh_memory (s : subst) (m : EcIdent.t) =
  let mfresh = EcIdent.fresh m in
  (add_memory s m mfresh, mfresh)

let fresh_memtype (s : subst) ((m, mt) : EcMemory.memenv) =
  let mt = EcMemory.mt_subst (subst_ty s) mt in
  let s, mfresh = fresh_memory s m in
  (s, (mfresh, mt))

let subst_memtype (s : subst) ((m, mt) : EcMemory.memenv) =
  let mt = EcMemory.mt_subst (subst_ty s) mt in
  (s, (m, mt))

let add_path (s : subst) ~src ~dst =
  assert (Mp.find_opt src s.sb_path = None);
  { s with sb_path = Mp.add src dst s.sb_path }

let add_tydef (s : subst) p ((idxs, ids, ty) : EcIdent.t list * EcIdent.t list * ty) =
  assert (Mp.find_opt p s.sb_tydef = None);
  { s with sb_tydef = Mp.add p (idxs, ids, ty) s.sb_tydef }

let add_defidx (s : subst) p (idxs : EcIdent.t list) =
  if List.is_empty idxs then s else
  { s with sb_defidx = Mp.add p idxs s.sb_defidx }

let add_opdef ?(idxs = []) (s : subst) p (ids, f) =
  assert (Mp.find_opt p s.sb_def = None);
  let s = add_defidx s p idxs in
  { s with sb_def = Mp.add p (ids, (`Op f)) s.sb_def }

let add_pddef ?(idxs = []) (s : subst) p (ids, f) =
  assert (Mp.find_opt p s.sb_def = None);
  let s = add_defidx s p idxs in
  { s with sb_def = Mp.add p (ids, `Pred f) s.sb_def }

(* [src] is a concrete module expression (possibly applied, possibly a
   sub-module); references to it (and to its sub-modules) get re-rooted
   onto [dst].  See the [sub_moddef] documentation above. *)
let add_moddef (s : subst) ~(src : EcPath.mpath) ~(dst : EcPath.mpath) =
  let (p, sub) =
    match src.m_top with
    | `Concrete (p, sub) -> (p, sub)
    | `Local _ -> assert false in
  assert (Mp.find_opt p s.sb_moddef = None);
  assert (EcPath.is_concrete dst);
  { s with sb_moddef =
      Mp.add p { sm_args = src.m_args; sm_sub = sub; sm_dst = dst; }
        s.sb_moddef }


(* -------------------------------------------------------------------- *)
(* Bind the index variable [x] to the index [ti], in index positions and
   as an integer term (an index variable is also a local of type int).
   The integer binding is skipped when [ti] still has unification
   variables: it then has no integer counterpart. *)
let add_idxvar (s : subst) (x : EcIdent.t) (ti : tindex) : subst =
  let s = { s with sb_idxvar = Mid.add x ti s.sb_idxvar } in
  match EcCoreFol.f_of_tindex_opt ti with
  | None   -> s
  | Some f -> add_flocal s x f

let add_idxvars (s : subst) (xs : EcIdent.t list) (tis : tindex list) : subst =
  List.fold_left2 add_idxvar s xs tis

(* Bind the index parameters of the operator [p] of [sb_def] to the
   indices [ta] of a use site.  A use site without indices is a
   recursive call in the body of a recursive operator, at the indices of
   the definition: they are left in place.  Any other use site gives all
   the index parameters (leaving some of them unbound would leave them
   free in the result). *)
let defidx_subst (s : subst) (p : EcPath.path) (ta : targs) (s' : subst) =
  match Mp.find_opt p s.sb_defidx with
  | Some _ when List.is_empty ta.indices -> s'
  | Some idxs ->
    assert (List.compare_lengths idxs ta.indices = 0);
    List.fold_left2 add_idxvar s' idxs ta.indices
  | None -> s'

(* -------------------------------------------------------------------- *)
let subst_flocal (s : subst) (f : form) =
  match f.f_node with
  | Flocal id -> begin
      match Mid.find id s.sb_flocal with
      | f -> f
      | exception Not_found -> f
      end
  | _ -> assert false

(* -------------------------------------------------------------------- *)
let subst_progvar (s : subst) (pv : prog_var) =
  match pv with
  | PVloc _ -> pv
  | PVglob xp -> pv_glob (subst_xpath s xp)

(* -------------------------------------------------------------------- *)
let subst_expr_lpattern (s : subst) (lp : lpattern) =
  match lp with
  | LSymbol x ->
     let s, x = fresh_elocal s x in
     (s, LSymbol x)

  | LTuple xs ->
      let (s, xs) = fresh_elocals s xs in
      (s, LTuple xs)

  | LRecord (p, xs) ->
      let (s, xs) = fresh_elocals_opt s xs in
      (s, LRecord (subst_path s p, xs))

(* -------------------------------------------------------------------- *)
let rec subst_expr (s : subst) (e : expr) =
  match e.e_node with
  | Elocal id -> begin
      match obind Lazy.force (Mid.find_opt id s.sb_elocal) with
      | Some aout -> aout
      | None -> e_local id (subst_ty s e.e_ty)
    end

  | Evar pv ->
     e_var (subst_progvar s pv) (subst_ty s e.e_ty)

  | Eapp ({ e_node = Eop (p, ta) }, args) when has_opdef s p ->
      let ta   = subst_targs s ta in
      let ty   = subst_ty  s e.e_ty in
      let body = oget (get_opdef s p) in
      let args = List.map (subst_expr s) args in
      subst_eop (defidx_subst s p ta empty) ty ta args body

  | Eop (p, ta) when has_opdef s p ->
      let ta   = subst_targs s ta in
      let ty   = subst_ty  s e.e_ty in
      let body = oget (get_opdef s p) in
      subst_eop (defidx_subst s p ta empty) ty ta [] body

  | Eop (p, ta) ->
      let p  = subst_path s p in
      let ta = subst_targs s ta in
      let ty = subst_ty s e.e_ty in
      e_op_r p ta ty

  | Elet (lp, e1, e2) ->
      let e1 = subst_expr s e1 in
      let s, lp = subst_expr_lpattern s lp in
      let e2 = subst_expr s e2 in
      e_let lp e1 e2

  | Equant (q, b, e1) ->
      let s, b = fresh_elocals s b in
      let e1 = subst_expr s e1 in
      e_quantif q b e1

  | _ -> e_map (subst_ty s) (subst_expr s) e

(* -------------------------------------------------------------------- *)
and subst_eop
  (s0  : subst)
  (ety : ty)
  (ta : targs)
  (args : expr list)
  ((tyids, e) : EcIdent.t list * expr)
=
  let s = add_tyvars s0 tyids ta.types in

  let (s, args, e) =
    match e.e_node with
    | Equant (`ELambda, largs, lbody) when args <> [] ->
        let largs1, largs2 = List.takedrop (List.length args  ) largs in
        let  args1,  args2 = List.takedrop (List.length largs1)  args in
        (add_elocals s (List.fst largs1) args1, args2, e_lam largs2 lbody)

    | _ -> (s, args, e)
  in

  e_app (subst_expr s e) args ety

(* -------------------------------------------------------------------- *)
let subst_lv (s : subst) (lv : lvalue) =
  let for1 (pv, ty) = (subst_progvar s pv, subst_ty s ty) in

  match lv with
  | LvVar pvty ->
     LvVar (for1 pvty)

  | LvTuple pvtys ->
     LvTuple (List.map for1 pvtys)

(* -------------------------------------------------------------------- *)
let rec subst_stmt (s : subst) (st : stmt) : stmt =
  stmt (List.map (subst_instr s) st.s_node)

(* -------------------------------------------------------------------- *)
and subst_instr (s : subst) (i : instr) : instr =
  match i.i_node with
  | Sasgn (lv, e) ->
     i_asgn (subst_lv s lv, subst_expr s e)

  | Srnd (lv, e) ->
     i_rnd (subst_lv s lv, subst_expr s e)

  | Scall (lv, p, args) ->
     let lv = omap (subst_lv s) lv in
     let p = subst_xfun s p in
     let args = List.map (subst_expr s) args in
     i_call (lv, p, args)

  | Sif (e, s1, s2) ->
     let e = subst_expr s e in
     let s1 = subst_stmt s s1 in
     let s2 = subst_stmt s s2 in
     i_if (e, s1, s2)

  | Swhile (e, body) ->
     let e = subst_expr s e in
     let body = subst_stmt s body in
     i_while (e, body)

  | Smatch (e, bs) ->
     let subst_branch (ids, body) =
       let s, ids = fresh_elocals s ids in
       (ids, subst_stmt s body) in

     let e = subst_expr s e in
     let bs = List.map subst_branch bs in

     i_match (e, bs)

  | Sraise e -> i_raise (subst_expr s e)

  | Sabstract _ ->
     i

(* -------------------------------------------------------------------- *)
let subst_ovariable (s : subst) (x : ovariable) =
  { x with ov_type = subst_ty s x.ov_type; }

let subst_variable (s : subst) (x : variable) =
  { x with v_type = subst_ty s x.v_type; }

(* -------------------------------------------------------------------- *)
let subst_fun_uses (s : subst) (u : uses) =
  let x_subst = subst_xpath s in
  let calls  = List.map x_subst u.us_calls
  and reads  = Sx.fold (fun p m -> Sx.add (x_subst p) m) u.us_reads Sx.empty
  and writes = Sx.fold (fun p m -> Sx.add (x_subst p) m) u.us_writes Sx.empty in
  EcModules.mk_uses calls reads writes

(* -------------------------------------------------------------------- *)
let subst_funsig (s : subst) (funsig : funsig) =
  let fs_arg = subst_ty s funsig.fs_arg in
  let fs_ret = subst_ty s funsig.fs_ret in
  let fs_anm = List.map (subst_ovariable s) funsig.fs_anames in

  { fs_name   = funsig.fs_name;
    fs_iparams= funsig.fs_iparams;
    fs_arg    = fs_arg;
    fs_anames = fs_anm;
    fs_ret    = fs_ret; }

(* -------------------------------------------------------------------- *)
let subst_form_lpattern (s : subst) (lp : lpattern) =
  match lp with
  | LSymbol x ->
     let s, x = fresh_flocal s x in
     (s, LSymbol x)

  | LTuple xs ->
      let (s, xs) = fresh_flocals s xs in
      (s, LTuple xs)

  | LRecord (p, xs) ->
      let (s, xs) = fresh_flocals_opt s xs in
      (s, LRecord (subst_path s p, xs))

(* -------------------------------------------------------------------- *)
let rec subst_form (s : subst) (f : form) =
  match f.f_node with
  | Fquant (q, b, f1) ->
      let s, b = fresh_glocals s b in
      let e1 = subst_form s f1 in
      f_quant q b e1

  | Fmatch (f, bs, ty) ->
     let f = subst_form s f in
     let bs = List.map (subst_form s) bs in
     let ty = subst_ty s ty in
     f_match f bs ty

  | Flet (lp, f, body) ->
      let f = subst_form s f in
      let s, lp = subst_form_lpattern s lp in
      let body = subst_form s body in
      f_let lp f body

  | Flocal x -> begin
      match Mid.find x s.sb_flocal with
      | aout -> aout
      | exception Not_found -> f_local x (subst_ty s f.f_ty)
    end

  | Fpvar (pv, m) ->
     let pv = subst_progvar s pv in
     let ty = subst_ty s f.f_ty in
     let m = subst_mem s m in
     (f_pvar pv ty m).inv

  | Fglob (mp, m) ->
     let mp = EcPath.mget_ident (subst_mpath s (EcPath.mident mp)) in
     let m = subst_mem s m in
     (f_glob mp m).inv

  | Fapp ({ f_node = Fop (p, ta) }, args) when has_def s p ->
      let ta   = subst_targs s ta in
      let ty   = subst_ty  s f.f_ty in
      let body = oget (get_def s p) in
      let args = List.map (subst_form s) args in
      subst_fop (defidx_subst s p ta empty) ty ta args body

  | Fop (p, ta) when has_def s p ->
      let ta   = subst_targs s ta in
      let ty   = subst_ty  s f.f_ty in
      let body = oget (get_def s p) in
      subst_fop (defidx_subst s p ta empty) ty ta [] body

  | Fop (p, ta) ->
      let p   = subst_path s p in
      let ta  = subst_targs s ta in
      let ty  = subst_ty s f.f_ty in
      f_op_r p ta ty

  | FhoareF hf ->
     let hf_f  = subst_xfun s hf.hf_f in
     let s = add_memory s hf.hf_m hf.hf_m in
     let hf_pr = map_ss_inv1 (subst_form s) (hf_pr hf) in
     let hf_po = subst_hs_inv s (hf_po hf) in
     f_hoareF hf_pr hf_f hf_po

  | FhoareS hs ->
     let hs_s = subst_stmt s hs.hs_s in
     let s, (_,mt) = subst_memtype s hs.hs_m in
     let hs_pr = map_ss_inv1 (subst_form s) (hs_pr hs) in
     let hs_po = subst_hs_inv s (hs_po hs) in
     f_hoareS mt hs_pr hs_s hs_po

  | FbdHoareF bhf ->
     let bhf_f  = subst_xfun s bhf.bhf_f in
     let s = add_memory s bhf.bhf_m bhf.bhf_m in
     let bhf_pr = map_ss_inv1 (subst_form s) (bhf_pr bhf) in
     let bhf_po = map_ss_inv1 (subst_form s) (bhf_po bhf) in
     let bhf_bd = map_ss_inv1 (subst_form s) (bhf_bd bhf) in
     f_bdHoareF bhf_pr bhf_f bhf_po bhf.bhf_cmp bhf_bd

  | FbdHoareS bhs ->
     let bhs_s = subst_stmt s bhs.bhs_s in
     let s, (_,mt) = subst_memtype s bhs.bhs_m in
     let bhs_pr = map_ss_inv1 (subst_form s) (bhs_pr bhs) in
     let bhs_po = map_ss_inv1 (subst_form s) (bhs_po bhs) in
     let bhs_bd = map_ss_inv1 (subst_form s) (bhs_bd bhs) in
     f_bdHoareS mt bhs_pr bhs_s bhs_po bhs.bhs_cmp bhs_bd

   | FeHoareF ehf ->
     let ehf_f  = subst_xfun s ehf.ehf_f in
     let s = add_memory s ehf.ehf_m ehf.ehf_m in
     let ehf_pr = map_ss_inv1 (subst_form s) (ehf_pr ehf) in
     let ehf_po = map_ss_inv1 (subst_form s) (ehf_po ehf) in
     f_eHoareF ehf_pr ehf_f ehf_po

  | FeHoareS ehs ->
     let ehs_s = subst_stmt s ehs.ehs_s in
     let s, (_,mt) = subst_memtype s ehs.ehs_m in
     let ehs_pr = map_ss_inv1 (subst_form s) (ehs_pr ehs) in
     let ehs_po = map_ss_inv1 (subst_form s) (ehs_po ehs) in
     f_eHoareS mt ehs_pr ehs_s ehs_po

  | FequivF ef ->
     let ef_fl = subst_xfun s ef.ef_fl in
     let ef_fr = subst_xfun s ef.ef_fr in
     let s = add_memory s ef.ef_ml ef.ef_ml in
     let s = add_memory s ef.ef_mr ef.ef_mr in
     let ef_pr = map_ts_inv1 (subst_form s) (ef_pr ef) in
     let ef_po = map_ts_inv1 (subst_form s) (ef_po ef) in
     f_equivF ef_pr ef_fl ef_fr ef_po

  | FequivS es ->
     let es_sl = subst_stmt s es.es_sl in
     let es_sr = subst_stmt s es.es_sr in
     let s, (_,mtl) = subst_memtype s es.es_ml in
     let s, (_,mtr) = subst_memtype s es.es_mr in
     let es_pr = map_ts_inv1 (subst_form s) (es_pr es) in
     let es_po = map_ts_inv1 (subst_form s) (es_po es) in
     f_equivS mtl mtr es_pr es_sl es_sr es_po

  | FeagerF eg ->
     let eg_sl = subst_stmt s eg.eg_sl in
     let eg_sr = subst_stmt s eg.eg_sr in
     let eg_fl = subst_xfun s eg.eg_fl in
     let eg_fr = subst_xfun s eg.eg_fr in
     let s = add_memory s eg.eg_ml eg.eg_ml in
     let s = add_memory s eg.eg_mr eg.eg_mr in
     let eg_pr = map_ts_inv1 (subst_form s) (eg_pr eg) in
     let eg_po = map_ts_inv1 (subst_form s) (eg_po eg) in
     f_eagerF eg_pr eg_sl eg_fl eg_fr eg_sr eg_po

  | Fpr { pr_mem; pr_fun; pr_args; pr_event } ->
     let pr_mem = subst_mem s pr_mem in
     let pr_fun = subst_xfun s pr_fun in
     let pr_args = subst_form s pr_args in
     let s = add_memory s pr_event.m pr_event.m in
     let pr_event = map_ss_inv1 (subst_form s) pr_event in
     f_pr pr_mem pr_fun pr_args pr_event

  | Fif _ | Fint _ | Ftuple _ | Fproj _ | Fapp _ ->
     f_map (subst_ty s) (subst_form s) f

(* -------------------------------------------------------------------- *)
and subst_fop
  (s0  : subst)
  (fty : ty)
  (ta : targs)
  (args : form list)
  ((tyids, f) : EcIdent.t list * form)
=
  let s = add_tyvars s0 tyids ta.types in

  let (s, args, f) =
    match f.f_node with
    | Fquant (Llambda, largs, lbody) when args <> [] ->
        let largs1, largs2 = List.takedrop (List.length args  ) largs in
        let  args1,  args2 = List.takedrop (List.length largs1)  args in
        (add_flocals s (List.fst largs1) args1, args2, f_lambda largs2 lbody)

    | _ -> (s, args, f)
  in

  f_app (subst_form s f) args fty

(* -------------------------------------------------------------------- *)
and subst_oracle_info (s : subst) (oi : OI.t) =
  OI.mk (List.map (subst_xpath s) (PreOI.allowed oi))

(* -------------------------------------------------------------------- *)
and subst_oracle_infos (s : subst) (ois : oracle_infos) =
  EcSymbols.Msym.map (fun oi -> subst_oracle_info s oi) ois

    (* -------------------------------------------------------------------- *)
and subst_mod_restr (s : subst) (mr : mod_restr) =
  let subst_ (xs, ms) = Sx.map (subst_xpath s) xs, Sm.map (subst_mpath s) ms in
  ur_app subst_ mr

(* -------------------------------------------------------------------- *)
and subst_modsig_body_item (s : subst) (item : module_sig_body_item) =
  match item with
  | Tys_function funsig -> Tys_function (subst_funsig s funsig)

(* -------------------------------------------------------------------- *)
and subst_modsig_body (s : subst) (sbody : module_sig_body) =
  List.map (subst_modsig_body_item s) sbody

(* -------------------------------------------------------------------- *)
and subst_modsig ?params (s : subst) (comps : module_sig) =
  let sbody, newparams =
    match params with
    | None -> begin
        match comps.mis_params with
        | [] -> (s, [])
        | _  ->
            List.map_fold
              (fun (s : subst) (a, aty) ->
                let a'   = EcIdent.fresh a in
                let decl = (a', subst_modtype s aty) in
                add_module s a (EcPath.mident a'), decl)
              s comps.mis_params
    end

  | Some params ->
      List.map_fold
        (fun (s : subst) ((a, aty), a') ->
            let decl = (a', subst_modtype s aty) in
            add_module s a (EcPath.mident a'), decl)
          s (List.combine comps.mis_params params)
  in

  let comps =
    { mis_params = newparams;
      mis_body   = subst_modsig_body sbody comps.mis_body;
      mis_oinfos = subst_oracle_infos sbody comps.mis_oinfos; }
  in
    (sbody, comps)

(* -------------------------------------------------------------------- *)
and subst_modtype (s : subst) (modty : module_type) =
  let mt_name =
    ofdfl
      (fun () -> subst_path s modty.mt_name)
      (Mp.find_opt modty.mt_name s.sb_path) in

  { mt_params = List.map (snd_map (subst_modtype s)) modty.mt_params;
    mt_name   = mt_name;
    mt_args   = List.map (subst_mpath s) modty.mt_args; }


(* -------------------------------------------------------------------- *)
and subst_mty_mr (s : subst) ((mty, mr) : mty_mr) =
  subst_modtype s mty, subst_mod_restr s mr

(* -------------------------------------------------------------------- *)
and subst_gty (s : subst) (ty : gty) =
  match ty with
  | GTty ty ->
     GTty (subst_ty s ty)

  | GTmodty mty ->
     GTmodty (subst_mty_mr s mty)

  | GTmem m ->
     GTmem (EcMemory.mt_subst (subst_ty s) m)

(* -------------------------------------------------------------------- *)
and fresh_glocal (s : subst) ((x, ty) : EcIdent.t * gty) =
  let xfresh = EcIdent.fresh x in
  let gty = subst_gty s ty in
  match gty with
  | GTty ty ->
     let s = add_flocal s x (f_local xfresh ty) in
     s, (xfresh, gty)
  | GTmem _ ->
     s, (x, gty)
  | GTmodty (mty, _) ->
     let s = add_module s x (EcPath.mident xfresh) in
     let s = bind_xfext_local s xfresh mty in
     s, (xfresh, gty)

(* -------------------------------------------------------------------- *)
and fresh_glocals (s : subst) (locals : (EcIdent.t * gty) list) : subst * _ =
  List.fold_left_map fresh_glocal s locals

(* -------------------------------------------------------------------- *)
and subst_top_modsig (s : subst) (ms : top_module_sig) =
  { tms_sig  = snd (subst_modsig s ms.tms_sig);
    tms_loca = ms.tms_loca; }

(* -------------------------------------------------------------------- *)
and subst_function_def (s : subst) (def : function_def) =
  { f_locals = List.map (subst_variable s) def.f_locals;
    f_body   = subst_stmt s def.f_body;
    f_ret    = omap (subst_expr s) def.f_ret;
    f_uses   = subst_fun_uses s def.f_uses; }

(* -------------------------------------------------------------------- *)
and subst_function (s : subst) (f : function_) =
  let sig' = subst_funsig s f.f_sig in
  let def' =
    match f.f_def with
    | FBdef def -> FBdef (subst_function_def s def)
    | FBalias f -> FBalias (subst_xpath s f)
    | FBabs oi  -> FBabs (subst_oracle_info s oi) in
  { f_name = f.f_name;
    f_sig  = sig';
    f_def  = def' }

(* -------------------------------------------------------------------- *)
and subst_module_item (s : subst) (item : module_item) =
  match item with
  | MI_Module m ->
      let m' = subst_module s m in
      MI_Module m'

  | MI_Variable x ->
      let x' = subst_variable s x in
      MI_Variable x'

  | MI_Function f ->
      let f' = subst_function s f in
      MI_Function f'

(* -------------------------------------------------------------------- *)
and subst_module_items (s : subst) (items : module_item list) =
  List.map (subst_module_item s) items

(* -------------------------------------------------------------------- *)
and subst_module_struct (s : subst) (bstruct : module_structure) =
    { ms_body   = subst_module_items s bstruct.ms_body; }

(* -------------------------------------------------------------------- *)
and subst_module_body (s : subst) (body : module_body) =
  match body with
  | ME_Alias (arity,m) ->
      ME_Alias (arity, subst_mpath s m)

  | ME_Structure bstruct ->
      ME_Structure (subst_module_struct s bstruct)

  | ME_Decl p -> ME_Decl (subst_mty_mr s p)

(* -------------------------------------------------------------------- *)
and subst_module_comps (s : subst) (comps : module_comps) =
  (subst_module_items s comps : module_comps)

(* -------------------------------------------------------------------- *)
and subst_module (s : subst) (m : module_expr) =
  let sbody, me_params = match m.me_params with
    | [] -> (s, [])
    | _  ->
        List.map_fold
          (fun (s : subst) (a, aty) ->
            let a'   = EcIdent.fresh a in
            let decl = (a', subst_modtype s aty) in
            let s = bind_xfext_local s a' (snd decl) in
            add_module s a (EcPath.mident a'), decl)
        s m.me_params in

  if is_empty sbody then m else

  let me_body = subst_module_body sbody m.me_body in
  let me_comps = subst_module_comps sbody m.me_comps in
  let me_sig_body = subst_modsig_body sbody m.me_sig_body in
  let me_oinfos = subst_oracle_infos sbody m.me_oinfos in
  { me_name = m.me_name; me_params; me_body; me_comps; me_sig_body; me_oinfos; }

(* -------------------------------------------------------------------- *)
and subst_hs_inv (s : subst) (inv : hs_inv) =
  let s = add_memory s inv.hsi_m inv.hsi_m in
  let main = subst_form s inv.hsi_inv.main in
  let exnmap =
    Mop.fold (fun p f m ->
      let p = omap (subst_path s) p in
      let f = subst_form s f in
      Mop.add p f m
    ) inv.hsi_inv.exnmap Mop.empty in
  { hsi_inv = { main; exnmap }; hsi_m = inv.hsi_m }

(* -------------------------------------------------------------------- *)
let subst_modsig ?params (s : subst) (comps : module_sig) =
  snd (subst_modsig ?params s comps)

(* -------------------------------------------------------------------- *)
let subst_top_module (s : subst) (m : top_module_expr) =
  { tme_expr = subst_module s m.tme_expr;
    tme_loca = m.tme_loca; }

(* -------------------------------------------------------------------- *)
let fresh_tparam (s : subst) (x : EcIdent.t) =
  let newx = EcIdent.fresh x in
  let s    = add_tyvar s x (tvar newx) in
  (s, newx)

(* -------------------------------------------------------------------- *)
let fresh_idxparam (s : subst) (x : EcIdent.t) =
  let newx = EcIdent.fresh x in
  (* both namespaces: tindex positions AND int-typed formula-local
     occurrences (renaming only one dangles the other) *)
  let s = { s with
    sb_idxvar = Mid.add x (TIVar newx) s.sb_idxvar;
    sb_flocal =
      Mid.add x (EcCoreFol.f_local newx EcTypes.tint) s.sb_flocal; } in
  (s, newx)

(* -------------------------------------------------------------------- *)
let fresh_tparams (s : subst) (tparams : ty_params) =
  let s, idxvars = List.fold_left_map fresh_idxparam s tparams.idxvars in
  let s, tyvars  = List.fold_left_map fresh_tparam   s tparams.tyvars  in
  (s, { idxvars; tyvars })

(* -------------------------------------------------------------------- *)
let subst_genty (s : subst) (tparams, ty) =
  let s, tparams = fresh_tparams s tparams in
  let ty = subst_ty s ty in
  (tparams, ty)

(* -------------------------------------------------------------------- *)
let subst_tydecl_body (s : subst) (tyd : ty_body) =
  match tyd with
  | Abstract ->
      Abstract

  | Concrete ty ->
      Concrete (subst_ty s ty)

  | Datatype dtype ->
      let dtype =
        { tydt_ctors   = List.map (snd_map (List.map (subst_ty s))) dtype.tydt_ctors;
          tydt_schelim = subst_form s dtype.tydt_schelim;
          tydt_schcase = subst_form s dtype.tydt_schcase; }
      in Datatype dtype

  | Record (scheme, fields) ->
      Record (subst_form s scheme, List.map (snd_map (subst_ty s)) fields)

(* -------------------------------------------------------------------- *)
let subst_tydecl (s : subst) (tyd : tydecl) =
  let s, tparams = fresh_tparams s tyd.tyd_params in
  let body = subst_tydecl_body s tyd.tyd_type in
  let subtype =
    Option.map
      (fun (carrier, pred) -> (subst_ty s carrier, subst_form s pred))
      tyd.tyd_subtype in

  { tyd_params   = tparams;
    tyd_type     = body;
    tyd_loca     = tyd.tyd_loca;
    tyd_clinline = tyd.tyd_clinline;
    tyd_subtype  = subtype; }

(* -------------------------------------------------------------------- *)
let rec subst_op_kind (s : subst) (kind : operator_kind) =
  match kind with
  | OB_oper (Some body) ->
      OB_oper (Some (subst_op_body s body))

  | OB_pred (Some body) ->
      OB_pred (Some (subst_pr_body s body))

  | OB_nott nott ->
     OB_nott (subst_notation s nott)

  | OB_oper None | OB_pred None -> kind

and subst_notation (s : subst) (nott : notation) =
  let s, xs = fresh_elocals s nott.ont_args in
  { ont_args  = xs;
    ont_resty = subst_ty s nott.ont_resty;
    ont_body  = subst_expr s nott.ont_body;
    ont_ponly = nott.ont_ponly; }

and subst_op_body (s : subst) (bd : opbody) =
  match bd with
  | OP_Plain body ->
      OP_Plain (subst_form s body)

  | OP_Constr (p, i)  -> OP_Constr (subst_path s p, i)
  | OP_Record p       -> OP_Record (subst_path s p)
  | OP_Proj (p, i, j) -> OP_Proj (subst_path s p, i, j)

  | OP_Fix opfix ->
      let (es, args) = fresh_elocals s opfix.opf_args in

      OP_Fix { opf_recp     = subst_path s opfix.opf_recp;
               opf_args     = args;
               opf_resty    = subst_ty s opfix.opf_resty;
               opf_struct   = opfix.opf_struct;
               opf_branches = subst_branches es opfix.opf_branches; }
  | OP_Exn tys -> OP_Exn (List.map (subst_ty s) tys)
  | OP_TC -> OP_TC

and subst_branches (s : subst) = function
  | OPB_Leaf (locals, e) ->
      let (s, locals) = List.map_fold fresh_elocals s locals in
      OPB_Leaf (locals, subst_expr s e)

  | OPB_Branch bs ->
      let for1 b =
        let (ctorp, ctori) = b.opb_ctor in
          { opb_ctor = (subst_path s ctorp, ctori);
            opb_sub  = subst_branches s b.opb_sub; }
      in
        OPB_Branch (Parray.map for1 bs)

and subst_pr_body (s : subst) (bd : prbody) =
  match bd with
  | PR_Plain body ->
      PR_Plain (subst_form s body)

  | PR_Ind ind ->
      let args    = List.map (snd_map gtty) ind.pri_args in
      let s, args = fresh_glocals s args in
      let args    = List.map (snd_map gty_as_ty) args in
      let ctors   =
        let for1 ctor =
          let s, bds = fresh_glocals s ctor.prc_bds in
          let spec   = List.map (subst_form s) ctor.prc_spec in
          { ctor with prc_bds = bds; prc_spec = spec; }
        in List.map for1 ind.pri_ctors

      in PR_Ind { pri_args = args; pri_ctors = ctors; }

(* -------------------------------------------------------------------- *)
let subst_op (s : subst) (op : operator) =
  let s, tparams = fresh_tparams s op.op_tparams in
  let opty = subst_ty s op.op_ty in
  let kind = subst_op_kind s op.op_kind in

  { op_tparams  = tparams       ;
    op_ty       = opty          ;
    op_kind     = kind          ;
    op_loca     = op.op_loca    ;
    op_opaque   = op.op_opaque  ;
    op_clinline = op.op_clinline;
    op_unfold   = op.op_unfold  ; }

(* -------------------------------------------------------------------- *)
let subst_ax (s : subst) (ax : axiom) =
  let s, tparams = fresh_tparams s ax.ax_tparams in
  let spec   = subst_form s ax.ax_spec in

  { ax_tparams = tparams;
    ax_spec    = spec;
    ax_kind    = ax.ax_kind;
    ax_loca    = ax.ax_loca;
    ax_smt     = ax.ax_smt; }

(* -------------------------------------------------------------------- *)
let fresh_scparam (s : subst) ((x, ty) : EcIdent.t * ty) =
  let newx = EcIdent.fresh x in
  let ty = subst_ty s ty in
  let s = add_elocal s x (e_local newx ty) in
  let s = add_flocal s x (f_local newx ty) in
  (s, (newx, ty))

(* -------------------------------------------------------------------- *)
let fresh_scparams (s : subst) (xtys : (EcIdent.t * ty) list) =
  List.fold_left_map fresh_scparam s xtys

(* -------------------------------------------------------------------- *)
let subst_ring (s : subst) cr =
  EcDecl.ring_map (subst_path s) (subst_ty s) (subst_tindex s) cr

(* -------------------------------------------------------------------- *)
let subst_field (s : subst) cr =
  EcDecl.field_map (subst_path s) (subst_ty s) (subst_tindex s) cr

(* -------------------------------------------------------------------- *)
let subst_instance (s : subst) tci =
  match tci with
  | `Ring    cr -> `Ring  (subst_ring  s cr)
  | `Field   cr -> `Field (subst_field s cr)
  | `General p  -> `General (subst_path s p)

(* -------------------------------------------------------------------- *)
let subst_tc (s : subst) tc =
  let tc_prt = omap (subst_path s) tc.tc_prt in
  let tc_ops = List.map (snd_map (subst_ty s)) tc.tc_ops in
  let tc_axs = List.map (snd_map (subst_form s)) tc.tc_axs in
    { tc_prt; tc_ops; tc_axs; tc_loca = tc.tc_loca }

(* -------------------------------------------------------------------- *)
let subst_binding_size ?(red: (form -> int option) option) (s: subst) (bsize: binding_size) = 
  let fsize = subst_form s (fst bsize) in
  let csize = match red with
  | Some red when Option.is_none (snd bsize) -> red fsize
  | _ -> (snd bsize) 
  in (fsize, csize)

let subst_bv_opkind ?(red: (form -> int option) option) (s: subst) (opk: bv_opkind) = 
  let ssize = subst_binding_size ?red s in
  match opk with
  | `Extend (s1, s2, sgn) -> `Extend (ssize s1, ssize s2, sgn) 
  | `Rem (s, sgn) -> `Rem (ssize s, sgn)  
  | `Div (s, sgn) -> `Div (ssize s, sgn) 
  | `Add (s) -> `Add (ssize s) 
  | `Lt (s, sgn) -> `Lt (ssize s, sgn) 
  | `Shl (s) -> `Shl (ssize s) 
  | `Shls (s1, s2) -> `Shls (ssize s1, ssize s2) 
  | `ASliceSet ((s1, s2), s3) -> `ASliceSet ((ssize s1, ssize s2), ssize s3) 
  | `And s -> `And (ssize s) 
  | `Extract (s1, s2, aligned) -> `Extract (ssize s1, ssize s2, aligned) 
  | `Map (s1, s2, s3) -> `Map (ssize s1, ssize s2, ssize s3) 
  | `AInit (s1, s2) -> `AInit (ssize s1, ssize s2)
  | `PAInit s -> `PAInit (ssize s)
  | `Sub s -> `Sub (ssize s) 
  | `Get s -> `Get (ssize s) 
  | `Ror s -> `Ror (ssize s) 
  | `Le (s, sgn) -> `Le (ssize s, sgn) 
  | `Concat (s1, s2, s3) -> `Concat (ssize s1, ssize s2, ssize s3) 
  | `Truncate (s1, s2) -> `Truncate (ssize s1, ssize s2) 
  | `Not (s) -> `Not (ssize s) 
  | `Opp (s) -> `Opp (ssize s) 
  | `Or (s) -> `Or (ssize s) 
  | `Init (s) -> `Init (ssize s) 
  | `Insert (s1, s2) -> `Insert (ssize s1, ssize s2) 
  | `Xor (s) -> `Xor (ssize s) 
  | `Shr (s, sgn) -> `Shr (ssize s, sgn) 
  | `Shrs (s1, s2, sgn) -> `Shrs (ssize s1, ssize s2, sgn) 
  | `Mul (s) -> `Mul (ssize s) 
  | `Rol (s) -> `Rol (ssize s) 
  | `A2B ((s1, s2), s3) -> `A2B ((ssize s1, ssize s2), ssize s3) 
  | `ASliceGet ((s1, s2), s3) -> `ASliceGet ((ssize s1, ssize s2), ssize s3) 
  | `B2A (s1, (s2, s3)) -> `B2A (ssize s1, (ssize s2, ssize s3)) 

(* -------------------------------------------------------------------- *)
let subst_crb_theory1_kind (s : subst) (kind : crb_theory1_kind) =
  match kind with
  | CRBT_Type p ->
    assert (not (Mp.mem p s.sb_tydef));
    CRBT_Type (subst_path s p)
  | CRBT_Op (tparams, body) ->
    let s, tparams = fresh_tparams s tparams in
    let body = subst_expr s body in
    CRBT_Op (tparams, body)
  | CRBT_Lemma p ->
    CRBT_Lemma (subst_path s p)

(* -------------------------------------------------------------------- *)
let subst_crb_theory1 (s : subst) (crbth1 : crb_theory1) =
  { kind = subst_crb_theory1_kind s crbth1.kind
  ; name = crbth1.name }

(* -------------------------------------------------------------------- *)
let subst_crb_theory (s : subst) (crbth : crb_theory) =
  List.map (subst_crb_theory1 s) crbth

(* -------------------------------------------------------------------- *)
let subst_crbinding ?(red: (form -> int option) option) (s : subst) (crb : crbinding) =
  match crb with
  | CRB_Bitstring bs ->
    assert (not (Mp.mem bs.type_ s.sb_tydef));
    assert (not (Mp.mem bs.from_ s.sb_def));
    assert (not (Mp.mem bs.to_ s.sb_def));
    assert (not (Mp.mem bs.touint s.sb_def));
    assert (not (Mp.mem bs.tosint s.sb_def));
    assert (not (Mp.mem bs.ofint s.sb_def));
    CRB_Bitstring {
      type_  = subst_path s bs.type_;
      from_  = subst_path s bs.from_;
      to_    = subst_path s bs.to_;
      touint  = subst_path s bs.touint;
      tosint  = subst_path s bs.tosint;
      ofint  = subst_path s bs.ofint;
      size   = subst_binding_size ?red s bs.size;
      theory = subst_crb_theory s bs.theory; }

  | CRB_Array ba ->
    assert (not (Mp.mem ba.type_ s.sb_tydef));
    assert (not (Mp.mem ba.get s.sb_def));
    assert (not (Mp.mem ba.set s.sb_def));
    assert (not (Mp.mem ba.tolist s.sb_def));
    assert (not (Mp.mem ba.oflist s.sb_def));
    CRB_Array {
      type_  = subst_path s ba.type_;
      get    = subst_path s ba.get;
      set    = subst_path s ba.set;
      tolist = subst_path s ba.tolist;
      oflist = subst_path s ba.oflist;
      size   = subst_binding_size ?red s ba.size;
      theory = subst_crb_theory s ba.theory }

  | CRB_BvOperator op ->
    assert (List.for_all (fun ty -> not (Mp.mem ty s.sb_tydef)) op.types);
    assert (not (Mp.mem op.operator s.sb_def));
    CRB_BvOperator {
      kind     = subst_bv_opkind ?red s op.kind;
      types    = List.map (subst_path s) op.types;
      operator = subst_path s op.operator; }

  | CRB_Circuit cr ->
      assert (not (Mp.mem cr.operator s.sb_def));
      CRB_Circuit {
        name     = cr.name;
        circuit  = cr.circuit;
        operator = subst_path s cr.operator; }
  

(* -------------------------------------------------------------------- *)
let subst_exception (s : subst) (ex : exception_) =
  { exn_loca = ex.exn_loca;
    exn_dom = List.map (subst_ty s) ex.exn_dom }

(* -------------------------------------------------------------------- *)
(* SUBSTITUTION OVER THEORIES *)
let rec subst_theory_item_r (s : subst) (item : theory_item_r) =
  match item with
  | Th_type (x, tydecl) ->
      Th_type (x, subst_tydecl s tydecl)

  | Th_operator (x, op) ->
      Th_operator (x, subst_op s op)

  | Th_axiom (x, ax) ->
      Th_axiom (x, subst_ax s ax)

  | Th_modtype (x, tymod) ->
      Th_modtype (x, subst_top_modsig s tymod)

  | Th_module m ->
      Th_module (subst_top_module s m)

  | Th_theory (x, th) ->
      Th_theory (x, subst_ctheory s th)

  | Th_export (p, lc) ->
      Th_export (subst_path s p, lc)

  | Th_instance (ty, tci, lc) ->
      Th_instance (subst_genty s ty, subst_instance s tci, lc)

  | Th_baserw _ ->
      item

  | Th_addrw (b, ls, lc) ->
      Th_addrw (subst_path s b, List.map (subst_path s) ls, lc)

  | Th_reduction ({ red_rules } as red) ->
      let red_rules =
        List.map (fun (p, opts, _) -> (subst_path s p, opts, [])) red_rules
      in Th_reduction { red with red_rules }

  | Th_auto ({ axioms } as auto_rl) ->
      Th_auto { auto_rl with axioms =
        List.map (fst_map (subst_path s)) axioms }

  | Th_crbinding (bd, lc) ->
      Th_crbinding (subst_crbinding s bd, lc)

  | Th_alias (name, target) ->
      Th_alias (name, subst_path s target)

(* -------------------------------------------------------------------- *)
and subst_theory (s : subst) (items : theory) =
  List.map (subst_theory_item s) items

(* -------------------------------------------------------------------- *)
and subst_theory_item (s : subst) (item : theory_item) =
  { ti_item   = subst_theory_item_r s item.ti_item;
    ti_import = item.ti_import; }

(* -------------------------------------------------------------------- *)
and subst_ctheory (s : subst) (cth : ctheory) =
  { cth_items  = subst_theory s cth.cth_items;
    cth_loca   = cth.cth_loca;
    cth_mode   = cth.cth_mode;
    cth_source = omap (subst_theory_source s) cth.cth_source; }

(* -------------------------------------------------------------------- *)
and subst_theory_source (s : subst) (ths : thsource) =
  { ths_base = subst_path s ths.ths_base; }

let subst_ss_inv (s : subst) (inv : ss_inv) =
  let s = add_memory s inv.m inv.m in
  { inv = subst_form s inv.inv; m = inv.m; }

let subst_ts_inv (s : subst) (inv : ts_inv) =
  let s = add_memory s inv.ml inv.ml in
  let s = add_memory s inv.mr inv.mr in
  { inv = subst_form s inv.inv; ml = inv.ml; mr = inv.mr; }

let subst_inv (s : subst) (inv : inv) =
  match inv with
  | Inv_ss inv -> Inv_ss (subst_ss_inv s inv)
  | Inv_ts inv -> Inv_ts (subst_ts_inv s inv)
  | Inv_hs inv -> Inv_hs (subst_hs_inv s inv)

(* -------------------------------------------------------------------- *)
let init_tparams (params : (EcIdent.t * ty) list) : subst =
  List.fold_left (fun s (x, ty) -> add_tyvar s x ty) empty params

(* -------------------------------------------------------------------- *)
let open_oper ?(indices : tindex list = []) op tys =
  let s = List.combine op.op_tparams.tyvars tys in
  let s = init_tparams s in
  (* Empty [indices] leaves the operator's idxvars in place (the
     index-free callers' historical behaviour). *)
  let s =
    if List.is_empty indices then s else
      List.fold_left2
        (fun s x ti -> { s with sb_idxvar = Mid.add x ti s.sb_idxvar })
        s op.op_tparams.idxvars indices
  in
  (subst_ty s op.op_ty, subst_op_kind s op.op_kind)

let open_tydecl tyd tys =
  let s = List.combine tyd.tyd_params.tyvars tys in
  let s = init_tparams s in
  subst_tydecl_body s tyd.tyd_type

(* -------------------------------------------------------------------- *)
let freshen_type (tparams, ty) =
  let s, tparams = fresh_tparams empty tparams in
  (tparams, subst_ty s ty)

(* -------------------------------------------------------------------- *)
let ss_inv_rebind ({inv;m}: ss_inv) (m': memory) : ss_inv =
  if m' = m then
    { inv; m }
  else
    let inv = subst_form (add_memory empty m m') inv in
    { inv; m = m' }

let ss_inv_generalize_as_left ({inv;m}: ss_inv) (ml: memory) (mr: memory) : ts_inv =
  if ml = m then
    { inv; ml; mr }
  else
    let s = add_memory empty m ml in
    let inv = subst_form s inv in
    { inv; ml; mr }

let ss_inv_generalize_as_right ({inv;m}: ss_inv) (ml: memory) (mr: memory) : ts_inv =
  if mr = m then
    { inv; ml; mr }
  else
    let s = add_memory empty m mr in
    let inv = subst_form s inv in
    { inv; ml; mr }

let f_forall_mems_ss_inv menv inv =
  f_forall_mems [menv] (ss_inv_rebind inv (fst menv)).inv

let f_exists_mems_ss_inv menv inv =
  f_exists_mems [menv] (ss_inv_rebind inv (fst menv)).inv

let ts_inv_rebind_left ({inv;ml;mr}: ts_inv) (m: memory) : ts_inv =
  if ml = m then
    { inv; ml; mr }
  else
    let s = add_memory empty ml m in
    let inv = subst_form s inv in
    { inv; ml = m; mr }

let ts_inv_rebind_right ({inv;ml;mr}: ts_inv) (m: memory) : ts_inv =
  if mr = m then
    { inv; ml; mr }
  else
    let s = add_memory empty mr m in
    let inv = subst_form s inv in
    { inv; ml; mr = m }

let ts_inv_rebind ({inv;ml;mr}: ts_inv) (ml': memory) (mr': memory) : ts_inv =
  match ml' = ml, mr' = mr with
  | true, true -> { inv; ml; mr }
  | false, true -> assert (mr <> ml'); ts_inv_rebind_left {inv;ml;mr} ml'
  | true, false -> assert (ml <> mr'); ts_inv_rebind_right {inv;ml;mr} mr'
  | false, false -> begin
    let s = add_memory empty ml ml' in
    let s = add_memory s mr mr' in
    let inv = subst_form s inv in
    { inv; ml = ml'; mr = mr' }
  end

let f_forall_mems_ts_inv menvl menvr inv =
  f_forall_mems [menvl; menvr] (ts_inv_rebind inv (fst menvl) (fst menvr)).inv

let f_exists_mems_ts_inv menvl menvr inv =
  f_exists_mems [menvl; menvr] (ts_inv_rebind inv (fst menvl) (fst menvr)).inv

let ss_inv_forall_ml_ts_inv menvl inv =
  let inv' = f_forall_mems [menvl] (ts_inv_rebind_left inv (fst menvl)).inv in
  { inv=inv'; m=inv.mr}

let ss_inv_forall_mr_ts_inv menvr inv =
  let inv' = f_forall_mems [menvr] (ts_inv_rebind_right inv (fst menvr)).inv in
  { inv=inv'; m=inv.ml }

let ss_inv_exists_ml_ts_inv menvl inv =
  let inv' = f_exists_mems [menvl] (ts_inv_rebind_left inv (fst menvl)).inv in
  { inv=inv'; m=inv.mr}

let ss_inv_exists_mr_ts_inv menvr inv =
  let inv' = f_exists_mems [menvr] (ts_inv_rebind_right inv (fst menvr)).inv in
  { inv=inv'; m=inv.ml }

(* -------------------------------------------------------------------- *)
let hs_inv_rebind ({hsi_inv;hsi_m}: hs_inv) (m': memory) : hs_inv =
  if m' = hsi_m then
    { hsi_inv; hsi_m }
  else
    let hsi_inv = POE.map (subst_form (add_memory empty hsi_m m')) hsi_inv in
    { hsi_inv; hsi_m = m' }

(* -------------------------------------------------------------------- *)
let inv_rebind (inv : inv) (ms : memory list) : inv =
  match inv, ms with
  | Inv_ss ss, [m] -> Inv_ss (ss_inv_rebind ss m)
  | Inv_ts ts, [ml; mr] -> Inv_ts (ts_inv_rebind ts ml mr)
  | Inv_hs hs, [m] -> Inv_hs (hs_inv_rebind hs m)
  | _, _ -> assert false
