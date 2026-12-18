(* -------------------------------------------------------------------- *)
open EcPath
open EcSymbols
open EcAst
open EcTypes
open EcMemory
open EcDecl
open EcCoreFol
open EcCoreSubst
open EcModules
open EcTheory

(* -------------------------------------------------------------------- *)
type 'a suspension = {
  sp_target : 'a;
  sp_params : int * (EcIdent.t * module_type) list;
}

(* -------------------------------------------------------------------- *)
type crb_tyrev_binding = [
  | `Bitstring of crb_bitstring
  | `Array     of crb_array
]

type crb_bitstring_operator = crb_bitstring * [`From | `To | `OfInt | `ToUInt | `ToSInt ]

type crb_array_operator = crb_array * [`Get | `Set | `ToList | `OfList]

type crb_oprev_binding = [
  | `Bitstring  of crb_bitstring_operator
  | `Array      of crb_array_operator
  | `BvOperator of crb_bvoperator
  | `Circuit    of crb_circuit
]

(* -------------------------------------------------------------------- *)
type env

type scope = [
  | `Theory
  | `Module of EcPath.mpath
  | `Fun    of EcPath.xpath
]

val initial : EcGState.gstate -> env
val root    : env -> EcPath.path
val mroot   : env -> EcPath.mpath
val xroot   : env -> EcPath.xpath option
val astop   : env -> env
val scope   : env -> scope

(* -------------------------------------------------------------------- *)
val gstate : env -> EcGState.gstate
val copy   : env -> env

(* -------------------------------------------------------------------- *)
(* Section-declared indices (natural-number parameters). *)
val declared_indices     : env -> EcIdent.t list
val lookup_declared_index : symbol -> env -> EcIdent.t option
val push_declared_index  : EcIdent.t -> env -> env

(* -------------------------------------------------------------------- *)
val notify :
     ?immediate:bool -> env -> EcGState.loglevel
  -> ('a, Format.formatter, unit, unit) format4 -> 'a

(* -------------------------------------------------------------------- *)
type lookup_error = [
  | `XPath   of xpath
  | `MPath   of mpath
  | `Path    of path
  | `QSymbol of qsymbol
  | `AbsStmt of EcIdent.t
]

val pp_lookup_failure : Format.formatter -> lookup_error -> unit

exception LookupFailure of lookup_error
exception DuplicatedBinding of symbol

(* -------------------------------------------------------------------- *)
exception NotReducible

(* -------------------------------------------------------------------- *)
type meerror =
| UnknownMemory of [`Symbol of symbol | `Memory of memory]

exception MEError of meerror

module Memory : sig
  val all           : env -> memenv list
  val set_active_ss : memory -> env -> env
  val get_active_ss : env -> memory option
  val set_active_ts : memory -> memory -> env -> env
  val get_active_ts : env -> (memory * memory) option

  val byid          : memory -> env -> memenv option
  val lookup        : symbol -> env -> memenv option
  val current_ss    : env -> memenv option
  val current_ts    : env -> (memenv * memenv) option
  val push          : memenv -> env -> env
  val push_all      : memenv list -> env -> env
  val push_active_ss: memenv -> env -> env
  val push_active_ts: memenv -> memenv -> env -> env
end

(* -------------------------------------------------------------------- *)
module Fun : sig
  type t = function_

  val by_xpath    : xpath -> env -> t
  val by_xpath_opt: xpath -> env -> t option
  val lookup      : qsymbol -> env -> xpath * t

  (* The procedure, with its index parameters instantiated. *)
  val instantiate : EcAst.tindex list -> t -> t
  val by_xfun     : EcAst.xfun -> env -> t
  val by_xfun_opt : EcAst.xfun -> env -> t option
  val lookup_opt  : qsymbol -> env -> (xpath * t) option
  val lookup_path : qsymbol -> env -> xpath

  val sp_lookup      : qsymbol -> env -> xpath * t suspension
  val sp_lookup_opt  : qsymbol -> env -> (xpath * t suspension) option

  val enter : symbol -> env -> env
  val add   : xpath -> env -> env

  (* ------------------------------------------------------------------ *)
  val prF_memenv : memory -> EcAst.xfun -> env -> memenv

  val prF : memory -> EcAst.xfun -> env -> env

  val hoareF_memenv : memory -> EcAst.xfun -> env -> memenv * memenv

  val hoareF : memory -> EcAst.xfun -> env -> env * env

  val hoareS : memory -> EcAst.xfun -> env -> memenv * (funsig * function_def) * env

  val actmem_body :  memory -> function_ -> (funsig * function_def) * memenv
  val actmem_post :  memory -> function_ -> memenv

  val inv_memenv : memory -> memory -> env -> env

  val inv_memenv1 : memory -> env -> env

  val equivF_memenv : memory -> memory -> EcAst.xfun -> EcAst.xfun -> env ->
    (memenv * memenv) * (memenv * memenv)

  val equivF : memory -> memory -> EcAst.xfun -> EcAst.xfun -> env -> env * env

  val equivS : memory -> memory -> EcAst.xfun -> EcAst.xfun -> env ->
    memenv * (funsig * function_def) * memenv * (funsig * function_def) * env
end

(* -------------------------------------------------------------------- *)
module Var : sig
  type t = EcTypes.ty

  val by_xpath     : xpath -> env -> t
  val by_xpath_opt : xpath -> env -> t option

  (* Lookup restricted to given kind of variables *)
  val lookup_locals    : symbol -> env -> (EcIdent.t * EcTypes.ty) list
  val lookup_local     : symbol -> env -> (EcIdent.t * EcTypes.ty)
  val lookup_local_opt : symbol -> env -> (EcIdent.t * EcTypes.ty) option

  val lookup_progvar     : ?side:memory -> qsymbol -> env ->
    ([`Proj of EcTypes.prog_var * proj_arg | `Var of EcTypes.prog_var ] *
     EcTypes.ty)
  val lookup_progvar_opt : ?side:memory -> qsymbol -> env ->
    ([`Proj of EcTypes.prog_var * proj_arg | `Var of EcTypes.prog_var ] *
     EcTypes.ty) option

  exception DuplicatedLocalBinding of EcIdent.t

  (* Locals binding *)
  val bind_local  : ?uniq:bool -> EcIdent.t -> EcTypes.ty -> env -> env
  val bind_locals : ?uniq:bool -> (EcIdent.t * EcTypes.ty) list -> env -> env

  (* Program variables binding *)
  val bind_pvglob    : symbol -> EcTypes.ty -> env -> env
  val bindall_pvglob : (EcSymbols.symbol * EcTypes.ty) list -> env -> env

end
(* -------------------------------------------------------------------- *)
module Exception : sig
  type t = exception_

  val by_path     : path -> env -> t
  val by_path_opt : path -> env -> t option
  val lookup      : qsymbol -> env -> path * t
  val lookup_opt  : qsymbol -> env -> (path * t) option
  val lookup_path : qsymbol -> env -> path
end

(* -------------------------------------------------------------------- *)
module Ax : sig
  type t = axiom

  val by_path     : path -> env -> t
  val by_path_opt : path -> env -> t option
  val lookup      : qsymbol -> env -> path * t
  val lookup_opt  : qsymbol -> env -> (path * t) option
  val lookup_path : qsymbol -> env -> path

  val add  : path -> env -> env
  val bind : ?import:bool -> symbol -> t -> env -> env

  val iter : ?name:qsymbol -> (path -> t -> unit) -> env -> unit
  val all  : ?check:(path -> t -> bool) -> ?name:qsymbol -> env -> (path * t) list

  val instantiate :
    ?idxs:EcAst.tindex list -> path -> EcTypes.ty list -> env -> form
end

(* -------------------------------------------------------------------- *)
module Mod : sig
  type t   = top_module_expr
  type lkt = module_expr * locality option
  type spt = mpath * module_expr suspension * locality option

  val by_mpath    : mpath -> env -> lkt
  val by_mpath_opt: mpath -> env -> lkt option
  val lookup      : qsymbol -> env -> mpath * lkt
  val lookup_opt  : qsymbol -> env -> (mpath * lkt) option
  val lookup_path : qsymbol -> env -> mpath

  val sp_lookup     : qsymbol -> env -> spt
  val sp_lookup_opt : qsymbol -> env -> spt option

  val bind  : ?import:bool -> symbol -> t -> env -> env
  val enter : symbol -> (EcIdent.t * module_type) list -> env -> env

  val bind_local    : EcIdent.t -> mty_mr -> env -> env
  val bind_locals   : (EcIdent.t * mty_mr) list -> env -> env
  val bind_param    : EcIdent.t -> module_type -> env -> env
  val bind_params   : (EcIdent.t * module_type) list -> env -> env
  val declare_local : EcIdent.t -> mty_mr -> env -> env
  val is_declared   : EcIdent.t -> env -> bool

  val import_vars : env -> mpath -> env

  (* Only bind module, ie no memory and no local variable *)
  val add_mod_binding : bindings -> env -> env

  val add : mpath -> env -> env
end

(* -------------------------------------------------------------------- *)
module ModTy : sig
  type t = top_module_sig

  val by_path     : path -> env -> top_module_sig
  val by_path_opt : path -> env -> top_module_sig option
  val lookup      : qsymbol -> env -> path * top_module_sig
  val lookup_opt  : qsymbol -> env -> (path * top_module_sig) option
  val lookup_path : qsymbol -> env -> path

  val modtype : path -> env -> module_type

  val add  : path -> env -> env
  val bind : ?import:bool -> symbol -> t -> env -> env

  val sig_of_mt : env -> module_type -> module_sig
end

(* -------------------------------------------------------------------- *)
type use = {
  us_pv : ty EcPath.Mx.t;
  us_gl : EcIdent.Sid.t;
}

val use_empty : use
val use_union : use -> use -> use

module NormMp : sig
  val norm_mpath    : env -> mpath -> mpath
  val norm_xfun     : env -> xpath -> xpath
  val norm_xf       : env -> EcAst.xfun -> EcAst.xfun
  val norm_pvar     : env -> EcTypes.prog_var -> EcTypes.prog_var
  val mod_use       : env -> mpath -> use
  val fun_use       : env -> xpath -> use
  val restr_use     : env -> mod_restr -> use use_restr
  val get_restr_use : env -> mpath -> use use_restr

  val sig_of_mp     : env -> mpath -> module_sig

  (* Return [true] if [x] is forbidden in [restr]. *)
  val use_mem_xp    : xpath -> use use_restr -> bool
  val use_mem_gl    : mpath -> use use_restr -> bool

  val flatten_use : use -> EcIdent.t list * (xpath * ty) list

  val norm_glob     : env -> EcMemory.memory -> mpath -> ss_inv
  val norm_tglob    : env -> mpath -> EcTypes.ty

  val is_abstract_fun : xpath -> env -> bool
  val x_equal         : env -> xpath -> xpath -> bool
  val pv_equal        : env -> EcTypes.prog_var -> EcTypes.prog_var -> bool

  val mod_type_equiv : env -> mty_mr -> mty_mr -> bool
end

(* -------------------------------------------------------------------- *)
module Theory : sig
  type t    = ctheory
  type mode = [`All | thmode]

  type compiled

  type compiled_theory = private {
    name     : symbol;
    ctheory  : t;
    compiled : compiled;
  }

  val by_path     : ?mode:mode -> path -> env -> t
  val by_path_opt : ?mode:mode -> path -> env -> t option
  val lookup      : ?mode:mode -> qsymbol -> env -> path * t
  val lookup_opt  : ?mode:mode -> qsymbol -> env -> (path * t) option
  val lookup_path : ?mode:mode -> qsymbol -> env -> path

  val env_of_theory : path -> env -> env

  val add  : path -> env -> env
  val bind : ?import:bool -> compiled_theory -> env -> env

 (* FIXME: section ? ctheory -> theory *)
  val require : compiled_theory -> env -> env
  val import  : path -> env -> env
  val export  : path -> is_local -> env -> env

  val enter : symbol -> env -> env

  val close :
       ?clears:(path list)
    -> ?pempty:[`Full | `ClearOnly | `No]
    -> EcTypes.is_local
    -> EcTheory.thmode
    -> env -> compiled_theory option

  val alias : ?import:bool -> symbol -> path -> env -> env
  val aliases : env -> path Mp.t
end

(* -------------------------------------------------------------------- *)
module Op : sig
  type t = operator

  type redmode = [`Force | `IfTransparent | `IfApplied]

  val by_path     : path -> env -> t
  val by_path_opt : path -> env -> t option
  val lookup      : qsymbol -> env -> path * t
  val lookup_opt  : qsymbol -> env -> (path * t) option
  val lookup_path : qsymbol -> env -> path

  val add  : path -> env -> env
  val bind : ?import:bool -> symbol -> operator -> env -> env

  val reducible : ?mode:redmode -> ?nargs:int -> env -> path -> bool
  val reduce    : ?mode:redmode -> ?nargs:int -> env -> path -> targs -> form

  val is_projection  : env -> path -> bool
  val is_record_ctor : env -> path -> bool
  val is_dtype_ctor  : ?nargs:int -> env -> path -> bool
  val is_fix_def     : env -> path -> bool
  val is_abbrev      : env -> path -> bool
  val is_prind       : env -> path -> bool

  val scheme_of_prind :
    env -> [`Ind | `Case] -> EcPath.path -> (path * int) option

  type notation = ty_params * EcDecl.notation

  val get_notations : head:path option -> env -> (path * notation) list

  val iter : ?name:qsymbol -> (path -> t -> unit) -> env -> unit
  val all  : ?check:(path -> t -> bool) -> ?name:qsymbol -> env -> (path * t) list
end

(* -------------------------------------------------------------------- *)
module Ty : sig
  type t = EcDecl.tydecl

  val by_path     : path -> env -> t
  val by_path_opt : path -> env -> t option
  val lookup      : ?unique:bool -> qsymbol -> env -> path * t
  val lookup_opt  : ?unique:bool -> qsymbol -> env -> (path * t) option
  val lookup_path : ?unique:bool -> qsymbol -> env -> path

  val add  : path -> env -> env
  val bind : ?import:bool -> symbol -> t -> env -> env

  val defined : path -> env -> bool
  val unfold  : path -> targs -> env -> EcTypes.ty
  val hnorm   : EcTypes.ty -> env -> EcTypes.ty
  val decompose_fun : EcTypes.ty -> env -> EcTypes.dom * EcTypes.ty

  val get_top_decl :
    EcTypes.ty -> env -> (path * EcDecl.tydecl * EcTypes.ty list) option


  val scheme_of_ty :
    [`Ind | `Case] -> EcTypes.ty -> env -> (path * EcAst.targs) option

  val signature : env -> ty -> ty list * ty

  val iter : ?name:qsymbol -> (path -> t -> unit) -> env -> unit
  val all  : ?check:(path -> t -> bool) -> ?name:qsymbol -> env -> (path * t) list
end

val ty_hnorm : ty -> env -> ty

(* -------------------------------------------------------------------- *)
module Algebra : sig
  val add_ring  : ty -> EcDecl.ring -> is_local -> env -> env
  val add_field : ty -> EcDecl.field -> is_local -> env -> env
end

(* -------------------------------------------------------------------- *)
module TypeClass : sig
  type t = typeclass

  val add   : path -> env -> env
  val graph : env -> EcTypeClass.graph

  val by_path     : path -> env -> t
  val by_path_opt : path -> env -> t option
  val lookup      : qsymbol -> env -> path * t
  val lookup_opt  : qsymbol -> env -> (path * t) option
  val lookup_path : qsymbol -> env -> path

  val add_instance  : ?import:bool -> (ty_params * ty) -> tcinstance -> is_local -> env -> env
  val get_instances : env -> ((ty_params * ty) * tcinstance) list
end

(* -------------------------------------------------------------------- *)
module BaseRw : sig
  val by_path     : path -> env -> Sp.t
  val lookup      : qsymbol -> env -> path * Sp.t
  val lookup_opt  : qsymbol -> env -> (path * Sp.t) option
  val lookup_path : qsymbol -> env -> path
  val is_base     : qsymbol -> env -> bool

  val add   : ?import:bool -> symbol -> is_local -> env -> env
  val addto : ?import:bool -> path -> path list -> is_local -> env -> env

  val all : env -> (path * Sp.t) list
end

(* -------------------------------------------------------------------- *)
module Reduction : sig
  type entry = path * EcTheory.rule
  type rule   = EcTheory.rule
  type topsym = [ `Path of path | `Tuple | `Proj of int]
  (* A reduction database is identified by a flat, global name (not a
     theory-qualified path), hence a [symbol] rather than a [path]. *)
  type base = symbol

  (* Name of the default database (the empty name). *)
  val dname : symbol
  val all : env -> (base * (topsym * rule list) list) list
  val add1 : ?base:symbol -> path * rule_option * rule list -> env -> env
  val add  : ?import:bool -> reduction_rule -> env -> env
  val get  : ?base:symbol -> topsym -> env -> rule list
  val get_entries : ?base:symbol -> topsym -> env -> entry list
  val getx : symbol -> env -> (topsym * rule list) list

  (* [hint simplify disable / enable]: switch the rules of the given
     lemmas off / back on in a database, for the rest of the enclosing
     theory / section of the current file. Not a theory item, so never
     exported to requiring files, and independent from [add], which only
     feeds the database. [has_rules] tells whether a database holds rules
     compiled from a lemma, [is_disabled] whether they are switched off. *)
  val disable : ?base:symbol -> path list -> env -> env
  val enable  : ?base:symbol -> path list -> env -> env
  val has_rules   : ?base:symbol -> path -> env -> bool
  val is_disabled : ?base:symbol -> path -> env -> bool
end

(* Proof-local simplify context; defined in [EcSimplifyContext] and
   re-exported here. *)
type simplify_context = EcSimplifyContext.simplify_context

module SimplifyContext = EcSimplifyContext

(* -------------------------------------------------------------------- *)
module Auto : sig
  type base0 = path * [`Rigid | `Default]

  val dname  : symbol
  val add1   : ?import:bool -> level:int -> ?base:symbol -> base0 -> is_local -> env -> env
  val add    : ?import:bool -> level:int -> ?base:symbol -> base0 list -> is_local -> env -> env
  val get    : ?base:symbol -> env -> base0 list
  val getall : symbol list -> env -> base0 list
  val getx   : symbol -> env -> (int * base0 list) list
  val all    : env -> base0 list
end

(* -------------------------------------------------------------------- *)
module AbsStmt : sig
  type t = EcModules.abs_uses

  val byid : EcIdent.t -> env -> t
end

(* -------------------------------------------------------------------- *)
type ebinding = [
  | `Variable  of EcTypes.ty
  | `Function  of function_
  | `Module    of module_expr
  | `ModType   of module_sig
]

val bind1   : symbol * ebinding -> env -> env
val bindall : (symbol * ebinding) list -> env -> env

(* -------------------------------------------------------------------- *)
open EcBaseLogic

module LDecl : sig
  type error =
  | InvalidKind     of EcIdent.t * [`Variable | `Hypothesis]
  | CannotClear     of EcIdent.t * EcIdent.t
  | NameClash       of [`Ident of EcIdent.t | `Symbol of symbol]
  | LookupError     of [`Ident of EcIdent.t | `Symbol of symbol]

  exception LdeclError of error

  type hyps

  val init    : env -> ?locals:EcBaseLogic.l_local list -> ty_params -> hyps
  val tohyps  : hyps -> EcBaseLogic.hyps
  val toenv   : hyps -> env
  val baseenv : hyps -> env

  val ld_subst  : f_subst -> local_kind -> local_kind
  val add_local : EcIdent.t -> local_kind -> hyps -> hyps

  val by_name : symbol    -> hyps -> l_local
  val by_id   : EcIdent.t -> hyps -> local_kind

  val has_name : symbol    -> hyps -> bool
  val has_id   : EcIdent.t -> hyps -> bool

  val as_var : l_local -> EcIdent.t * ty
  val as_hyp : l_local -> EcIdent.t * form

  val hyp_by_name : symbol    -> hyps -> EcIdent.t * form
  val hyp_exists  : symbol    -> hyps -> bool
  val hyp_by_id   : EcIdent.t -> hyps -> form

  val var_by_name : symbol    -> hyps -> EcIdent.t * ty
  val var_exists  : symbol    -> hyps -> bool
  val var_by_id   : EcIdent.t -> hyps -> ty

  val local_hyps  : EcIdent.t -> hyps -> hyps

  val hyp_convert :
       EcIdent.t
    -> (hyps Lazy.t -> form -> form)
    -> hyps
    -> hyps option

  val can_unfold : EcIdent.t -> hyps -> bool
  val unfold     : EcIdent.t -> hyps -> form

  val fresh_id  : hyps -> symbol -> EcIdent.t
  val fresh_ids : hyps -> symbol list -> EcIdent.t list

  val clear : ?leniant:bool -> EcIdent.Sid.t -> hyps -> hyps

  val fresh_idxvars : hyps -> symbol list -> EcIdent.t list
  val add_idxvars   : EcIdent.t list -> hyps -> hyps

  val push_all        : memenv list -> hyps -> hyps
  val push_active_all : memenv list -> hyps -> hyps
  val push_active_ss  : memenv -> hyps -> hyps
  val push_active_ts  : memenv -> memenv -> hyps -> hyps

  val hoareF : memory -> EcAst.xfun -> hyps -> hyps * hyps
  val equivF : memory -> memory -> EcAst.xfun -> EcAst.xfun -> hyps -> hyps * hyps

  val inv_memenv  : memory -> memory -> hyps -> hyps
  val inv_memenv1 : memory -> hyps -> hyps
end

(* -------------------------------------------------------------------- *)
module Circuit : sig  
  val bind_bitstring  : ?import:bool -> is_local -> crb_bitstring -> env -> env
  val bind_array      : ?import:bool -> is_local -> crb_array -> env -> env
  val bind_bvoperator : ?import:bool -> is_local -> crb_bvoperator -> env -> env
  val bind_circuit    : ?import:bool -> is_local -> crb_circuit -> env -> env
  val bind_crbinding  : ?import:bool -> is_local -> crbinding -> env -> env

  val lookup_bitstring           : env -> ty      -> crb_bitstring option
  val lookup_bitstring_path      : env -> path    -> crb_bitstring option
  val lookup_bitstring_size      : env -> ty      -> int option
  val lookup_bitstring_size_path : env -> path    -> int option

  val lookup_bvoperator_path     : env -> path    -> crb_bvoperator option
  val lookup_bvoperator          : env -> qsymbol -> crb_bvoperator option

  val lookup_array      : env -> ty -> crb_array option
  val lookup_array_path : env -> path -> crb_array option
  val lookup_array_size : env -> ty -> int option

  val lookup_array_and_bitstring : env -> ty -> (crb_array * crb_bitstring) option

  val lookup_circuit             : env -> qsymbol -> Lospecs.Ast.adef option
  val lookup_circuit_path        : env -> path    -> Lospecs.Ast.adef option

  val reverse_type     : env -> path -> crb_tyrev_binding list
  val reverse_operator : env -> path -> crb_oprev_binding list

  val reverse_bitstring_operator : env -> path -> crb_bitstring_operator option
  val reverse_array_operator : env -> path -> crb_array_operator option
  val reverse_bvoperator : env -> path -> crb_bvoperator option
  val reverse_circuit : env -> path -> crb_circuit option

  val get_specification_by_name : filename:string -> symbol -> Lospecs.Ast.adef option
end 

val pp_debug_form : (env -> form -> unit) ref
