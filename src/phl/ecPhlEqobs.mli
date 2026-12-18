(* -------------------------------------------------------------------- *)
open EcUtils
open EcPath
open EcParsetree
open EcAst
open EcMatching.Position
open EcCoreGoal.FApi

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

val empty_sim_info : sim_info

(* -------------------------------------------------------------------- *)
val t_eqobs_in : crushmode option -> sim_info -> backward
val process_eqobs_in : crushmode option -> psim_info -> backward
