(* -------------------------------------------------------------------- *)
open EcIdent
open EcPath
open EcAst
open EcModules
open EcTypes
open EcTheory
open EcDecl
open EcCoreFol

(* -------------------------------------------------------------------- *)
type subst_name_clash = [
  | `Ident of EcIdent.t
]

exception SubstNameClash of subst_name_clash
exception InconsistentSubst

(* -------------------------------------------------------------------- *)
type subst

val empty : subst
val is_empty : subst -> bool

(* -------------------------------------------------------------------- *)
val add_module   : subst -> EcIdent.t -> mpath -> subst
val add_path     : subst -> src:path -> dst:path -> subst
val add_tydef    : subst -> path -> (EcIdent.t list * EcIdent.t list * ty) -> subst
(* [idxs]: the index parameters of the operator, bound to the indices of
   the use sites. *)
val add_opdef    : ?idxs:EcIdent.t list -> subst -> path -> (EcIdent.t list * expr) -> subst
val add_pddef    : ?idxs:EcIdent.t list -> subst -> path -> (EcIdent.t list * form) -> subst
(* Re-root references to the concrete module expression [src] (possibly
   applied, possibly a sub-module) onto [dst].  References to an
   enclosing module's state, to sibling sub-modules, and to other
   applications of the same functor are left untouched. *)
val add_moddef   : subst -> src:mpath -> dst:mpath -> subst
val add_memory   : subst -> EcIdent.t -> EcIdent.t -> subst

(* Extra leading index arguments of the calls to some procedures (see
   the closing of sections): [add_xfext_proc s xp idx] for the concrete
   procedure [xp] (its module arguments are ignored),
   [add_xfext_modtype s p idx] for the procedures of the module type [p],
   that apply to the modules bound with this type. *)
val add_xfext_proc    : subst -> xpath -> tindex list -> subst
val add_xfext_modtype : subst -> path -> tindex list EcSymbols.Msym.t -> subst
val xfext_proc        : subst -> xpath -> tindex list
val bind_xfext_local  : subst -> EcIdent.t -> module_type -> subst

val add_flocal : subst -> EcIdent.t -> form -> subst
val add_idxvar  : subst -> EcIdent.t -> tindex -> subst
val add_idxvars : subst -> EcIdent.t list -> tindex list -> subst
val add_elocals : subst -> EcIdent.t list -> expr list -> subst
val rename_flocal : subst -> EcIdent.t -> EcIdent.t -> ty -> subst

(* -------------------------------------------------------------------- *)
val fresh_tparams : subst -> ty_params -> subst * ty_params
val freshen_type  : (ty_params * ty) -> (ty_params * ty)

(* -------------------------------------------------------------------- *)
val subst_theory    : subst -> theory -> theory
val subst_ax        : subst -> axiom -> axiom
val subst_op        : subst -> operator -> operator
val subst_op_body   : subst -> opbody -> opbody
val subst_tydecl    : subst -> tydecl -> tydecl
val subst_theory    : subst -> theory -> theory
val subst_branches  : subst -> opbranches -> opbranches
val subst_exception : subst -> exception_ -> exception_

(* -------------------------------------------------------------------- *)
val subst_path         : subst -> path  -> path
val subst_mpath        : subst -> mpath -> mpath
val subst_xpath        : subst -> xpath -> xpath
val subst_xfun         : subst -> xfun -> xfun
val subst_funsig       : subst -> funsig -> funsig
val subst_function     : subst -> function_ -> function_
val subst_module       : subst -> module_expr -> module_expr
val subst_top_module   : subst -> top_module_expr -> top_module_expr
val subst_module_comps : subst -> module_comps -> module_comps
val subst_module_body  : subst -> module_body -> module_body
val subst_modtype      : subst -> module_type -> module_type
val subst_modsig       : ?params:(ident list) -> subst -> module_sig -> module_sig
val subst_top_modsig   : subst -> top_module_sig -> top_module_sig
val subst_modsig_body  : subst -> module_sig_body -> module_sig_body
val subst_mod_restr    : subst -> mod_restr -> mod_restr
val subst_oracle_infos : subst -> oracle_infos -> oracle_infos

(* -------------------------------------------------------------------- *)
val subst_gty   : subst -> gty -> gty
val subst_genty : subst -> (ty_params * ty) -> (ty_params * ty)
val subst_ty     : subst -> ty     -> ty
val subst_tindex : subst -> tindex -> tindex
val subst_form   : subst -> form   -> form
val subst_expr  : subst -> expr -> expr
val subst_stmt  : subst -> stmt -> stmt

val subst_progvar : subst -> prog_var -> prog_var
val subst_mem : subst -> EcIdent.t -> EcIdent.t
val subst_flocal : subst -> form -> form
val subst_ss_inv : subst -> ss_inv -> ss_inv
val subst_ts_inv : subst -> ts_inv -> ts_inv
val subst_inv : subst -> inv -> inv

(* -------------------------------------------------------------------- *)
val subst_crbinding : ?red:(form -> int option) -> subst -> crbinding -> crbinding
val subst_bv_opkind : ?red:(form -> int option) -> subst -> bv_opkind -> bv_opkind
val subst_binding_size : ?red:(form -> int option) -> subst -> binding_size -> binding_size

(* -------------------------------------------------------------------- *)
val open_oper : ?indices:EcAst.tindex list -> operator -> ty list -> ty * operator_kind
val open_tydecl : tydecl -> ty list -> ty_body

(* -------------------------------------------------------------------- *)
val ss_inv_rebind : ss_inv -> memory -> ss_inv
val ss_inv_generalize_as_left : ss_inv -> memory -> memory -> ts_inv
val ss_inv_generalize_as_right : ss_inv -> memory -> memory -> ts_inv

val f_forall_mems_ss_inv : memenv -> ss_inv -> form
val f_exists_mems_ss_inv : memenv -> ss_inv -> form

val ts_inv_rebind : ts_inv -> memory -> memory -> ts_inv
val ts_inv_rebind_left : ts_inv -> memory -> ts_inv
val ts_inv_rebind_right : ts_inv -> memory -> ts_inv

val f_forall_mems_ts_inv : memenv -> memenv -> ts_inv -> form
val f_exists_mems_ts_inv : memenv -> memenv -> ts_inv -> form

val ss_inv_forall_ml_ts_inv : memenv -> ts_inv -> ss_inv
val ss_inv_forall_mr_ts_inv : memenv -> ts_inv -> ss_inv

val ss_inv_exists_ml_ts_inv : memenv -> ts_inv -> ss_inv
val ss_inv_exists_mr_ts_inv : memenv -> ts_inv -> ss_inv

(* -------------------------------------------------------------------- *)
val hs_inv_rebind : hs_inv -> memory -> hs_inv

(* -------------------------------------------------------------------- *)
val inv_rebind : inv -> memory list -> inv
