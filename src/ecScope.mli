(* -------------------------------------------------------------------- *)
open EcSymbols
open EcLocation
open EcParsetree

(* -------------------------------------------------------------------- *)
exception HiScopeError of EcLocation.t option * string

val hierror : ?loc:EcLocation.t -> ('a, Format.formatter, unit, 'b) format4 -> 'a

(* -------------------------------------------------------------------- *)
exception ImportError of EcLocation.t option * symbol * exn

(* -------------------------------------------------------------------- *)
exception TopError of EcLocation.t * exn

val toperror_of_exn : ?gloc:EcLocation.t -> exn -> exn

(* -------------------------------------------------------------------- *)
type required_info = {
  rqd_name      : symbol;
  rqd_namespace : EcLoader.namespace option;
  rqd_kind      : EcLoader.kind;
  rqd_digest    : Digest.t;
  rqd_direct    : bool;
}

type required = required_info list

(* An elaborated theory, as [Theory.loaded] hands it back and
   [Theory.seed_loaded] takes it: opaque here, and only ever moved from
   one scope to another. *)
type thloaded

type scope

type proof_uc = {
  puc_active : (proof_auc * proof_ctxt option) option;
  puc_cont   : proof_ctxt list * (EcSection.scenv option);
  puc_init   : EcSection.scenv;
}

and proof_auc = {
  puc_name    : symbol option;
  puc_started : bool;
  puc_jdg     : proof_state;
  puc_flags   : pucflags;
  puc_crt     : EcDecl.axiom;
  puc_bullets : EcBullets.stack option;
    (* [None] when bullets are decoration only (legacy mode).
       [Some stack] when [+strict_bullets] was active at proof
       open; see [EcBullets] for the stack semantics. *)
}

and proof_ctxt =
  (symbol option * EcDecl.axiom) * EcPath.path * EcSection.scenv

and proof_state =
  PSNoCheck | PSCheck of EcCoreGoal.proof

and pucflags = {
  puc_smt   : bool;
  puc_local : bool;
}

type docentity =
  | ItemDoc   of string list * docitem
  | SubDoc    of (string list * docitem) * docentity list

and docitem =
  mode * itemkind * string * string list (* dec/reg, kind, name, src *)

and itemkind = [`Type | `Operator | `Axiom | `Lemma | `ModuleType | `Module | `Theory]

and mode = [`Abstract | `Specific]

(* -------------------------------------------------------------------- *)
val notify : scope -> EcGState.loglevel -> ('a, Format.formatter, unit, unit) format4 -> 'a

(* -------------------------------------------------------------------- *)
val get_gdocstrings : scope -> string list
val get_ldocentities : scope -> docentity list


(* -------------------------------------------------------------------- *)
val empty  : EcGState.gstate -> scope
val gstate : scope -> EcGState.gstate
val freeze : scope -> scope
val path   : scope -> EcPath.path
val name   : scope -> symbol * EcTheory.thmode
val env    : scope -> EcEnv.env
val attop  : scope -> bool
val goal   : scope -> proof_auc option
val xgoal  : scope -> proof_uc option
val set_xgoal : scope -> proof_uc -> scope

(* Creates a scope that is identical to the supplied one except
 * that the environment and required theories are reset to the ones
 * from the prelude. *)
val for_loading : scope -> scope

type topmode = [`InProof | `InActiveProof | `InTop]

val check_state : topmode -> string -> scope -> unit

(* -------------------------------------------------------------------- *)
val dump_why3 : scope -> string -> unit

(* -------------------------------------------------------------------- *)
exception UnknownFlag of string

module Options : sig
  val set : scope -> string -> bool -> scope
  val get : scope -> string -> bool

  val set_implicits : scope -> bool -> scope
  val get_implicits : scope -> bool
end

(* -------------------------------------------------------------------- *)
module Op : sig
  val add : ?src:string -> scope -> poperator located -> EcDecl.operator * string list * scope

  val add_opsem : ?src:string -> scope -> pprocop located -> scope
end

(* -------------------------------------------------------------------- *)
module Exception : sig
  val add : scope -> pexception_decl located -> EcDecl.exception_ * scope
end

(* -------------------------------------------------------------------- *)
module Pred : sig
  val add : ?src:string -> scope -> ppredicate located -> EcDecl.operator * scope
end

(* -------------------------------------------------------------------- *)
module Ax : sig
  type proofmode = [`WeakCheck | `Check | `Report]

  val add     : ?src:string -> ?strict:bool -> scope -> proofmode -> paxiom located -> symbol option * scope
  val save    : ?src:string -> scope -> string option * scope
  val admit   : ?src:string -> scope -> string option * scope
  val abort   : ?src:string -> scope -> scope
  val realize : ?strict:bool -> scope -> proofmode -> prealize located -> symbol option * scope
end

(* -------------------------------------------------------------------- *)
module Ty : sig
  val add : ?src:string -> scope -> ptydecl located -> scope

  val add_subtype : scope -> psubtype located -> scope
  val add_instance : scope -> Ax.proofmode -> ptycinstance located -> scope
end

(* -------------------------------------------------------------------- *)
module Mod : sig
  val add : ?src:string ->scope -> pmodule_def_or_decl -> scope
  val declare : scope -> pmodule_decl -> scope
  val import : scope -> pmsymbol located -> scope
end

(* -------------------------------------------------------------------- *)
module ModType : sig
  val add : ?src:string -> scope -> pinterface -> scope
end

(* -------------------------------------------------------------------- *)
module Theory : sig
  open EcTheory

  exception TopScope

  (* [update_with_required dst src] updates [dst] with the required
   * theories of [src] *)
  val update_with_required : dst:scope -> src:scope -> scope

  (* [enter scope mode name] start a theory in scope [scope] with
   * name [name] and mode (abstract/concrete) [mode]. *)
  val enter : ?src:string -> scope -> thmode -> symbol -> EcTypes.is_local -> scope

  (* [exit scope] close and finalize the top-most theory and returns
   * its name. Raises [TopScope] if [scope] has not super scope. *)
  val exit :
       ?import:bool
    -> ?pempty:[`ClearOnly | `Full | `Alias | `No]
    -> ?clears:(pqsymbol option) list
    -> ?source:EcPath.path
    -> scope -> symbol * scope

  (* [import scope name] find and import theory [name] in scope
   * [scope]. Raise [LookupFailure] if theory [name] cannot be
   * found. *)
  val import : scope -> qsymbol -> scope

  (* [export scope name] marks the theory [name] to by exported
   *  by current theory in scope [scope]. Raise [LookupFailure] if
   *  theory [theory] cannot be found. *)
  val export : scope -> qsymbol -> scope

  (* [require scope name loader] requires theory [name] using
   * loader [loader] in scope [scope]. [loader] is called on
   * the initial scope and is in charge of processing the required
   * theory. *)
  val require : scope -> (required_info * thmode) -> (scope -> scope) -> scope

  (* [loaded scope ri] is the elaborated theory [ri] names, in its
     namespace, that this scope has already read, with the theories
     reading it required, or [None].
     [seed_loaded scope entries] puts such entries into a scope, so that
     a [require] naming one of them takes the loaded path and never runs
     its loader.

     They exist for a front-end that rebuilds the scope in order to
     reload a file: the table [require] consults is part of the scope,
     so without them every reload re-reads every required theory, which
     is the bulk of what a reload costs. Nothing here looks at the file
     system: a caller that seeds a theory the sources no longer describe
     gets a session built on the stale one, so validating the entries
     against disk before seeding them is the caller's job. *)
  val loaded      : scope -> required_info -> (thloaded * required) option
  val seed_loaded :
    scope -> (required_info * (thloaded * required)) list -> scope

  (* start/finish adding a new top-level required theory, not using loader
   *
   * [require_start] enters the theory, with the given required info and
   * theory mode, starting from the initial scope. The theory is entered
   * under the root of its namespace (see [EcCoreLib.p_sys]).
   *
   * [require_finish old new_ ri] exits the top-level theory of [new_],
   * resulting in a new scope, new', and a new loaded theory, th, and then
   * forms a loaded theory map from the map of new', adding the binding of
   * ri.rqd_name -> th
   *   if old is supplied, it requires ri in the result of replacing
       the loaded theories of old with the updated map
   *   otherwise, it requires ri in the result of replacing the
       the loaded theories of new' with the updated map *)
  val require_start  : scope -> required_info -> thmode -> scope
  val require_finish : ?old:scope option -> new_:scope -> required_info -> scope

  val add_clears : (pqsymbol option) list -> scope -> scope

  val required : scope -> required

  (* [alias scope (name, thname)] create a theory alias [name] to
   * [thname] *)
  val alias : scope -> psymbol * pqsymbol list -> scope
end

(* -------------------------------------------------------------------- *)
module Section : sig
  val enter : scope -> psymbol option -> scope
  val exit  : scope -> psymbol option-> scope
end

(* -------------------------------------------------------------------- *)
module Tactics : sig
  open EcCoreGoal

  type prinfos = proofenv * (handle * handle list)
  type proofmode = Ax.proofmode

  val process :
       ?src:string
    -> ?bullet:bullet EcLocation.located
    -> scope -> proofmode -> ptactic list -> prinfos option * scope
  val proof   : ?src:string -> scope -> scope
end

(* -------------------------------------------------------------------- *)
module Prover : sig
 type smt_options = {
    po_timeout    : int option;
    po_cpufactor  : int option;
    po_nprovers   : int option;
    po_provers    : string list option * (include_exclude * string) list;
    po_quorum     : int option;
    po_verbose    : int option;
    pl_all        : bool option;
    pl_max        : int option;
    pl_wanted     : EcProvers.hints option;
    pl_unwanted   : EcProvers.hints option;
    pl_dumpin     : string located option;
    pl_selected   : bool option;
    gn_debug      : bool option;
  }

  val empty_options : smt_options

  val process     : scope -> pprover_infos -> scope

  val set_default : scope -> smt_options -> scope
  val full_check  : scope -> scope
  val check_proof : scope -> bool -> scope

  (* Whether lemma proofs are checked in this scope. [`Off] makes every
     lemma an axiom: [Ax.add] starts it in [PSNoCheck], its proof script
     is not even typed, and [qed] binds the statement as it stands. This
     is the mode a [require]d file is read in ([`Forced] is the [-check-
     all] override that survives that switch). Unlike [check_proof],
     which is a toggle that ignores [`Forced], these two read and write
     the mode as it is, so a caller can turn checking off for a while
     and then restore exactly what was in force. *)
  type check_mode = [`Off | `On | `Forced]

  val get_check_mode : scope -> check_mode
  val set_check_mode : scope -> check_mode -> scope

  val pprover_infos_to_prover_infos :
       EcEnv.env
    -> EcProvers.prover_infos
    -> pprover_infos
    -> EcProvers.prover_infos
end

(* -------------------------------------------------------------------- *)
module Notations : sig
  val add : scope -> pnotation located -> scope
  val add_abbrev : scope -> pabbrev located -> scope
end

(* -------------------------------------------------------------------- *)
module Auto : sig
  val add_rw   : scope -> local:EcTypes.is_local -> base:pqsymbol -> pqsymbol list -> scope
  val add_hint : scope -> phint -> scope
end

(*-------------------------------------------------------------------- *)
module Reduction : sig
  val add_reduction : scope -> puserred -> scope
end

(* -------------------------------------------------------------------- *)
module Circuit : sig 
  val add_bitstring  : scope -> EcTypes.is_local -> pbind_bitstring -> scope
  val add_array      : scope -> EcTypes.is_local -> pbind_array -> scope
  val add_bvoperator : scope -> EcTypes.is_local -> pbind_bvoperator -> scope
  val add_circuits   : scope -> EcTypes.is_local -> pbind_circuit -> scope
end

(* -------------------------------------------------------------------- *)
module Cloning : sig
  val clone : scope -> Ax.proofmode -> theory_cloning -> scope
end

(* -------------------------------------------------------------------- *)
module Search : sig
  val search : scope -> pformula list -> unit
  val locate : scope -> pqsymbol -> unit
end

(* -------------------------------------------------------------------- *)
module DocComment : sig
  val add : scope -> [`Global | `Item] * string -> scope
end
