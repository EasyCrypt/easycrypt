(* -------------------------------------------------------------------- *)
open EcParsetree
open EcModules
open EcCoreGoal
open EcAst

(* -------------------------------------------------------------------- *)
(* FIXME: MOVE THIS! *)
val check_concrete : proofenv -> EcEnv.env -> EcPath.xpath -> unit

val subst_pre :
     EcEnv.env -> funsig -> memory
  -> EcPV.PVM.subst
  -> EcPV.PVM.subst

(* -------------------------------------------------------------------- *)
val process_fun_def       : FApi.backward
val process_fun_abs       : pformula -> FApi.backward
val process_fun_upto_info : fun_upto_info -> tcenv1 -> bool option * ss_inv * ts_inv * ts_inv
val process_fun_upto      : fun_upto_info -> FApi.backward
val process_fun_to_code   : FApi.backward

(* -------------------------------------------------------------------- *)
(* [mutate_abs tc vx sg]: the subgoals [(ids, f)] of an abstract
   procedure rule, [f] in the hypotheses of [tc] extended with the fresh
   index variables [ids]. *)
val mutate_abs :
  tcenv1 -> 'a -> (EcIdent.t list * EcAst.form) list -> tcenv

(* -------------------------------------------------------------------- *)
module FunAbsLow : sig
  (* The subgoals come with the fresh index variables they quantify:
     an abstract procedure may call its oracles at any index. *)
  val hoareF_abs_spec :
       proofenv -> EcEnv.LDecl.hyps -> EcEnv.env -> xfun -> ss_inv
    -> ss_inv * ss_inv * (EcIdent.t list * form) list

  val bdhoareF_abs_spec :
       proofenv -> EcEnv.env -> xfun -> ss_inv
    -> ss_inv * ss_inv * (EcIdent.t list * form) list

  val equivF_abs_spec :
       proofenv -> EcEnv.LDecl.hyps -> EcEnv.env -> xfun -> xfun -> ts_inv
    -> ts_inv * ts_inv * (EcIdent.t list * form) list
end

(* -------------------------------------------------------------------- *)
val t_hoareF_abs   : ss_inv -> FApi.backward
val t_bdhoareF_abs : ss_inv -> FApi.backward
val t_equivF_abs   : ts_inv -> FApi.backward

(* -------------------------------------------------------------------- *)
val t_hoareF_fun_def   : FApi.backward
val t_bdhoareF_fun_def : FApi.backward
val t_equivF_fun_def   : FApi.backward

(* -------------------------------------------------------------------- *)
val t_equivF_abs_upto : bool option -> ss_inv -> ts_inv -> ts_inv -> FApi.backward

(* -------------------------------------------------------------------- *)
val t_fun : inv -> FApi.backward
