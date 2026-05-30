(* -------------------------------------------------------------------- *)
open EcLib
open EcUtils
open EcOptions

module EP = EcParsetree
module T  = EcTerminal

(* -------------------------------------------------------------------- *)
(* OCaml runtime version as (major, minor), parsed from [Sys.ocaml_version]. *)
let ocaml_version : int * int =
  try Scanf.sscanf Sys.ocaml_version "%d.%d" (fun a b -> (a, b))
  with _ -> (0, 0)

(* EasyCrypt hash-conses its AST and leans heavily on zarith/GMP custom blocks.
   On OCaml 5.x the default [custom_major_ratio] paces the major GC far too
   aggressively over that external memory (OCaml issue #14533, pronounced on
   5.5), which costs a large amount of CPU for no memory benefit. Relaxing the
   ratio restores 4.14-class performance. *)
let tune_gc () =
  if fst ocaml_version >= 5 then
    Gc.set { (Gc.get ()) with Gc.custom_major_ratio = 250 }

(* OCaml 5.0-5.3's minor GC over-promotes values reachable from ephemeron /
   weak-table keys (OCaml issue #13643), causing severe memory blowup with
   EasyCrypt's weak-table hash-consing. Fixed in OCaml 5.4. *)
let warn_ocaml_version (terminal : T.terminal) =
  match ocaml_version with
  | (5, minor) when minor <= 3 ->
      T.notice ~immediate:true `Warning
        (Printf.sprintf
           "running on OCaml %s: OCaml 5.0-5.3 have a garbage-collector \
            regression (OCaml issue #13643) that can cause severe memory blowup \
            in EasyCrypt; please upgrade to OCaml >= 5.4"
           Sys.ocaml_version)
        terminal
  | _ -> ()

(* -------------------------------------------------------------------- *)
let copyright =
  let sentences =
    List.flatten
      [EcVersion.copyright;
       String.split_lines EcVersion.License.engine;
       ["Standard Library (theories/**/*.ec): "];
       List.map (Printf.sprintf "\t%s")
         (String.split_lines EcVersion.License.stdlib);
       [""; Format.sprintf "GIT hash: %s" EcVersion.hash] ]
  in
  String.concat "\n"
    (List.map
       (fun s -> Printf.sprintf ">> %s" s)
       sentences)

(* -------------------------------------------------------------------- *)
let psep = match Sys.os_type with "Win32" -> ";" | _ -> ":"

(* -------------------------------------------------------------------- *)
let confname    = "easycrypt.conf"
let projname    = "easycrypt.project"
let why3dflconf = Filename.concat XDG.home "why3.conf"

(* -------------------------------------------------------------------- *)
type pconfig = {
  pc_why3     : string option;
  pc_ini      : string list;
  pc_loadpath : (EcLoader.namespace option * string) list;
}

let print_config config =
  let (module Sites) = EcRelocate.sites in

  (* Print git-hash *)
  Format.eprintf "git-hash: %s@\n%!" EcVersion.hash;

  (* Print load path *)
  begin
    let string_of_namespace = function
      | None            -> "<none>"
      | Some `System    -> "<system>"
      | Some (`Named x) -> x in
    Format.eprintf "load-path:@\n%!";
    List.iter
      (fun (nm, dir) ->
         Format.eprintf "  %s@@%s@\n%!" (string_of_namespace nm) dir)
      (EcCommands.loadpath ());
  end;

  (* Print why3 configuration file location *)
  Format.eprintf "why3 configuration file@\n%!";
  begin match config.pc_why3 with
  | None   -> Format.eprintf "  <why3 default>@\n%!"
  | Some f -> Format.eprintf "  %s@\n%!" f end;

  (* Print EC configuration file location *)
  Format.eprintf "EasyCrypt system configuration directory@\n%!";
  Format.eprintf "  %s@\n%!" Sites.config;

  Format.eprintf "EasyCrypt configuration file@\n%!";
  begin match config.pc_ini with
  | []    -> Format.eprintf "  <none>@\n%!"
  | names ->
      List.iter
        (fun name -> Format.eprintf "  %s@\n%!" name)
        names
  end;

  (* Print list of known provers *)
  begin
    let string_of_prover (prover : EcProvers.prover) =
      let fullname =
        Format.asprintf "%s%t@%s"
          prover.pr_name
          (fun fmt ->
            if not (String.is_empty prover.pr_alt) then
              Format.fprintf fmt "[%s]" prover.pr_alt)
          (EcProvers.Version.to_string prover.pr_version)
      in

      match prover.EcProvers.pr_evicted with
      | None -> fullname
      | Some (cause, overridden) ->
          let cause =
            match cause with
            | `Inconsistent -> "inconsistent"
          in
            Printf.sprintf
              "%s [evicted:%s/overridden=%b]"
              fullname cause overridden
    in

    let provers = EcProvers.known ~evicted:true in

    Format.eprintf "known provers: %s@\n%!"
      (String.concat ", " (List.map string_of_prover provers))
  end;

  (* Command path *)
  Format.eprintf "Commands PATH: %s@\n%!" Sites.commands;

  (* Print system PATH *)
  Format.eprintf "System PATH:@\n%!";
  List.iter
    (fun x -> Format.eprintf "  %s@\n%!" x)
    (EcRegexp.split0 (`S (EcRegexp.quote psep))
      (try Sys.getenv "PATH" with Not_found -> ""))

(* -------------------------------------------------------------------- *)
let main () =
  (* On OCaml 5.x, relax the major-GC pacing over zarith/GMP custom blocks
     (see [tune_gc]). *)
  tune_gc ();

  (* When started from Emacs28 on Apple M1, the set of blocks signals *
   * disallows Why3 server to detect external provers completion      *)
  let _ : int list = Unix.sigprocmask Unix.SIG_SETMASK [] in

  let (module Sites) = EcRelocate.sites in

  (* Parse command line arguments *)
  let conffiles, options =
    let sysfile =
      let xdgini =
        XDG.Config.file
          ~exists:true ~mode:`All ~appname:EcVersion.app
          confname in
      let localini =
        Option.bind
          EcRelocate.sourceroot
          (fun src ->
            let conffile = List.fold_left Filename.concat src ["etc"; confname] in
            if Sys.file_exists conffile then Some conffile else None) in
      List.Exceptionless.hd (Option.to_list localini @ xdgini) in

    let partfiles =
      if Sys.file_exists Sites.config then
        Sys.readdir Sites.config
        |> Array.to_seq
        |> Seq.filter (fun name -> String.lowercase_ascii (Filename.extension name) = ".conf")
        |> Seq.map (Filename.concat Sites.config)
        |> Seq.filter (fun p -> Sys.file_exists p && not (Sys.is_directory p))
        |> List.of_seq
        |> List.sort String.compare
      else [] in

    let conffiles = List.ocons sysfile partfiles in

    let projfile (path : string option) =
      let rec find (path : string) : string option =
        let projfile = Filename.concat path projname in
        if Sys.file_exists projfile then
          Some projfile
        else
          if Filename.dirname path = path then
            None
          else
            find (Filename.dirname path)
      in

      let root =
        match path with
        | Some path ->
           Filename.dirname path
        | None ->
           Unix.getcwd () in

      let root =
        if   Filename.is_relative root
        then Filename.concat (Unix.getcwd ()) root
        else root in

      find root in

    let read_ini_file ini =
      try  Some (EcOptions.read_ini_file ini)
      with
      | Sys_error _ -> None
      | EcOptions.InvalidIniFile (lineno, file) ->
          Format.eprintf "%s:%l: cannot read INI file@." file lineno;
          exit 1
    in

    let getini (path : string option) =
      let inisys =
        List.filter_map
          (fun conffile ->
            Option.map
              (fun ini -> { inic_ini = ini; inic_root = None; })
              (read_ini_file conffile))
          conffiles
      in

      let iniproj =
        Option.bind (projfile path) (fun conffile ->
          Option.map
            (fun ini -> {
               inic_ini  = ini;
               inic_root = Some (Filename.dirname conffile);
            })
            (read_ini_file conffile)
        )
      in

      List.ocons iniproj inisys in

    (conffiles, EcOptions.parse_cmdline ~ini:getini Sys.argv) in

  (* Execution of eager commands *)
  begin
    match options.o_command with
    | `Runtest input -> begin
        let root =
          match EcRelocate.sourceroot with
          | Some root ->
              List.fold_left Filename.concat root ["scripts"; "testing"]
          | None ->
              Sites.commands in
        let cmd  = Filename.concat root "runtest" in

        let ecargs =
          let maxjobs =
            input.runo_provers.prvo_maxjobs
            |> omap (fun i -> ["-max-provers"; string_of_int i])
            |> odfl [] in

          let timeout =
            input.runo_provers.prvo_timeout
            |> omap (fun i -> ["-timeout"; string_of_int i])
            |> odfl [] in

          let cpufactor =
            input.runo_provers.prvo_cpufactor
            |> omap (fun i -> ["-cpu-factor"; string_of_int i])
            |> odfl [] in

          let ppwidth =
            input.runo_provers.prvo_ppwidth
            |> omap (fun i -> ["-pp-width"; string_of_int i])
            |> odfl [] in

          let provers =
            odfl [] input.runo_provers.prvo_provers
            |> List.map (fun prover -> ["-p"; prover])
            |> List.flatten in

          let quorum =
            input.runo_provers.prvo_quorum
            |> omap (fun i -> ["-quorum"; string_of_int i])
            |> odfl [] in

          let pragmas =
            input.runo_provers.prvo_pragmas
            |> List.map (fun pragmas -> ["-pragmas"; pragmas])
            |> List.flatten  in

          let checkall =
            if input.runo_provers.prvo_checkall then
              ["-check-all"]
            else [] in

          let profile =
            if input.runo_provers.prvo_profile then
              ["-profile"]
            else [] in

          let why3srv =
            input.runo_provers.prvo_why3server
            |> omap (fun server -> ["-server"; server])
            |> odfl [] in

          let why3 =
            options.o_options.o_why3
            |> omap (fun why3 -> ["-why3"; why3])
            |> odfl [] in

          let reloc =
            if options.o_options.o_reloc then
              ["-reloc"]
            else [] in

          let noevict =
            options.o_options.o_ovrevict
            |> List.map (fun p -> ["-no-evict"; p])
            |> List.flatten in

          let boot =
            if options.o_options.o_loader.ldro_boot then
              ["-boot"]
            else [] in

          let idirs =
            options.o_options.o_loader.ldro_idirs
            |> List.map (fun (pfx, name, rec_) ->
                 let pfx = odfl "" (omap (fun pfx -> pfx ^ ":") pfx) in
                 let opt = if rec_ then "-R" else "-I" in
                 [opt; pfx ^ name])
            |> List.flatten in


          List.flatten [
            maxjobs; timeout; cpufactor; ppwidth;
            provers; quorum ; pragmas  ; checkall;
            profile; why3srv  ; why3    ;
            reloc  ; noevict; boot     ; idirs   ;
          ]
        in

        let args =
            [
              "runtest";
              Format.sprintf "--bin=%s" Sys.executable_name;
            ]
          @ Option.to_list (
              Option.map
                (Format.sprintf "--report=%s")
                input.runo_report
            )
          @ Option.to_list (
              Option.map
                (Format.sprintf "--jobs=%d")
                input.runo_jobs
            )
          @ List.map
              (Format.sprintf "--bin-args=%s")
              (ecargs @ input.runo_rawargs)
          @ [input.runo_input]
          @ input.runo_scenarios
        in
        Format.eprintf "Executing: %s@." (String.concat " " (cmd :: args));
        Unix.execv cmd (Array.of_list args)
      end

    | _ -> ()
  end;

  (* chrdir_$PATH if in reloc mode (FIXME / HACK) *)
  let relocdir =
    match options.o_options.o_reloc with
    | true when Option.is_none EcRelocate.sourceroot ->
        let pwd = Sys.getcwd () in
        Sys.chdir (
          List.fold_left Filename.concat
            (List.hd Sites.theories)
            (List.init 3 (fun _ -> ".."))
        ); Some pwd

    | true ->
        Format.eprintf "cannot relocate a local installation@.";
        exit 1

    | false ->
        None
  in

  (* Initialize why3 engine *)
  let cp_why3conf ~exists ~mode : string option =
    match options.o_options.o_why3 with
    | None ->
        let confs =
          XDG.Config.file
            ~exists ~mode ~appname:EcVersion.app "why3.conf"
        in List.nth_opt confs 0

    | Some _ as aout -> aout in

  let why3conf = cp_why3conf ~exists:true ~mode:`All
  and ovrevict = options.o_options.o_ovrevict in

  if options.o_command <> `Why3Config then begin
    try
      EcProvers.initialize ~ovrevict ?why3conf ()
    with e ->
      Format.eprintf
        "cannot initialize Why3 engine: %a@."
        EcPException.exn_printer e;
      exit 1
  end;

  (* Initialize load path *)
  let ldropts = options.o_options.o_loader in

  begin
    List.iter (fun theory ->
      EcCommands.addidir ~namespace:`System (Filename.concat theory "prelude");
      if not ldropts.ldro_boot then
        EcCommands.addidir ~namespace:`System ~recursive:true theory
    ) Sites.theories;
    List.iter (fun (onm, name, isrec) ->
        EcCommands.addidir
          ?namespace:(omap (fun nm -> `Named nm) onm)
          ~recursive:isrec name)
      ldropts.ldro_idirs;
  end;

  (* Initialize printer *)
  EcCorePrinting.Registry.register (module EcPrinting);

  (* Register user messages printers *)
  begin let open EcUserMessages in register () end;

  (* -------------------------------------------------------------------- *)
  (* LLM interactive mode                                                  *)
  (* -------------------------------------------------------------------- *)

  let llm_guide_path () =
    let (module Sites) = EcRelocate.sites in
    match EcRelocate.sourceroot with
    | Some root ->
      Filename.concat (Filename.concat root "doc/llm") "CLAUDE.md"
    | None ->
      Filename.concat Sites.doc "llm-guide.md"
  in

  let print_llm_guide () =
    let path = llm_guide_path () in
    try
      let ic = open_in path in
      begin try while true do
        print_char (input_char ic)
      done with End_of_file -> () end;
      close_in ic
    with Sys_error e ->
      Printf.eprintf "cannot read LLM guide: %s\n%!" e
  in

  let run_llm_repl (llmopts : llm_option) =
    if llmopts.llmo_help then begin
      print_llm_guide ();
      exit 0
    end;

    let prvopts = llmopts.llmo_provers in
    (* Initialize PRNG *)
    Random.self_init ();

    (* Connect to external Why3 server if requested *)
    prvopts.prvo_why3server |> oiter (fun server ->
      try
        Why3.Prove_client.connect_external server
      with Why3.Prove_client.ConnectionError e ->
        Format.eprintf
          "cannot connect to Why3 server `%s': %s" server e;
        exit 1);

    (* Add current directory to load path *)
    (match relocdir with
     | None     -> EcCommands.addidir Filename.current_dir_name
     | Some pwd -> EcCommands.addidir pwd);

    (* Proof engine configuration *)
    let checkmode = {
      EcCommands.cm_checkall  = prvopts.prvo_checkall;
      EcCommands.cm_timeout   = odfl 3 prvopts.prvo_timeout;
      EcCommands.cm_cpufactor = odfl 1 prvopts.prvo_cpufactor;
      EcCommands.cm_nprovers  = odfl 4 prvopts.prvo_maxjobs;
      EcCommands.cm_provers   = prvopts.prvo_provers;
      EcCommands.cm_quorum    = prvopts.prvo_quorum;
      EcCommands.cm_profile   = prvopts.prvo_profile;
    } in

    (* Notice buffer: collects messages during command processing *)
    let notices = Buffer.create 256 in

    let notifier (_ : EcGState.loglevel) (lazy msg) =
      Buffer.add_string notices msg;
      Buffer.add_char notices '\n'
    in

    let initialized = ref false in

    let do_initialize () =
      EcCommands.initialize
        ~restart:!initialized ~undo:true
        ~boot:ldropts.ldro_boot ~checkmode ~checkproof:true;
      initialized := true;
      (try
         List.iter EcCommands.apply_pragma prvopts.prvo_pragmas
       with EcCommands.InvalidPragma x ->
         EcScope.hierror "invalid pragma: `%s'\n%!" x);
      EcCommands.addnotifier notifier;
      oiter (fun ppwidth ->
        let gs = EcEnv.gstate (EcScope.env (EcCommands.current ())) in
        EcGState.setvalue "PP:width" (`Int ppwidth) gs)
        prvopts.prvo_ppwidth
    in

    (* Error formatting *)
    let format_error ?(src="") e =
      let base = match e with
        | EcScope.TopError (loc, e) ->
          let msg = String.strip (EcPException.tostring e) in
          if loc = EcLocation._dummy then msg
          else Format.asprintf "%s: %s" (EcLocation.tostring loc) msg
        | e ->
          String.strip (EcPException.tostring e)
      in
      if src = "" then base
      else Printf.sprintf "%s\nsource: %s" base src
    in

    (* Output helpers *)
    let goals_to_string ?(all=false) () =
      let buf = Buffer.create 256 in
      let fmt = Format.formatter_of_buffer buf in
      EcCommands.pp_current_goal_or_noproof ~all fmt;
      Format.pp_print_flush fmt ();
      Buffer.contents buf
    in

    (* Render the focus-tree of open subgoals. [all=false] gives a
       one-line digest per goal (conclusion truncated); [all=true]
       gives the full goal body for each. *)
    let tree_to_string ?(all=false) () =
      let entries = EcCommands.pp_tree ~all () in
      match entries with
      | [] -> "No active proof.\n"
      | _ ->
        let buf = Buffer.create 256 in
        let one_line s =
          let s =
            match String.index_opt s '\n' with
            | None -> s
            | Some k -> String.sub s 0 k
          in
          let limit = 80 in
          if String.length s > limit
          then String.sub s 0 (limit - 1) ^ "…"
          else s
        in
        List.iter (fun (i, focused, text) ->
          let marker = if focused then " <- focused" else "" in
          if all then
            Buffer.add_string buf
              (Printf.sprintf "[%d]%s\n%s\n" i marker text)
          else
            Buffer.add_string buf
              (Printf.sprintf "[%d] %s%s\n" i (one_line text) marker)
        ) entries;
        Buffer.contents buf
    in

    let quiet = ref false in

    let checkpoints : (string, int) Hashtbl.t = Hashtbl.create 16 in

    (* Transcript of REPL-typed phrases that succeeded. Each entry is
       (uuid_before, src, parent, opens_at_entry), where:
       - [parent] is the handle that was focused right before the
         phrase ran ([None] iff outside a proof);
       - [opens_at_entry] is the full open-handle list at entry time
         (focused-first), used by COMMIT to seed the sibling map for
         continuations whose first phrase already starts inside a
         frame opened by the LOAD prefix.
       Trimmed by UNDO/REVERT; cleared on LOAD/Restart. *)
    let transcript :
      (int * string * EcCoreGoal.handle option
        * EcCoreGoal.handle list) list ref = ref [] in

    (* The bullet stack of the active proof at the moment REPL input
       took over. Captured the first time [disable_repl_bullets]
       actually clears a non-empty stack; subsequent (idempotent)
       calls return [None] and leave this snapshot unchanged. Used by
       [COMMIT] to pick bullet characters that don't collide with
       tokens already in scope from the LOAD prefix. Cleared on
       LOAD/Restart along with the transcript. *)
    let prior_bullets : EcBullets.stack option ref = ref None in

    let transcript_trim target =
      transcript :=
        List.filter
          (fun (uuid_before, _, _, _) -> uuid_before < target)
          !transcript
    in

    (* Render the recorded transcript as a +strict_bullets-friendly
       proof body. The algorithm reads the proof DAG via
       [EcCommands.children_of]/[parent_of] (backed by [pr_parent],
       which records the parent handle of every child at
       [FApi.newgoal] time). Strategy:
       - For each phrase, walk the subtree rooted at its parent
         handle, finding every multi-child split, and register each
         such child in [sibling_depth] at the corresponding depth.
         Single-child links are continuations and don't bump depth.
       - To decide whether a phrase needs a bullet, walk upward via
         [parent_of] from its recorded parent until hitting a
         registered sibling ancestor; if found, emit the bullet for
         that depth and consume the registration.
       Bullet tokens are chosen per depth, skipping any token
       already in the LOAD prefix's [puc_bullets] stack (snapshotted
       at the moment REPL input took over) so we never collide. *)
    (* Token order matches PR 1017's lexer: -, +, *, --, ++, **,
       ---, +++, *** ... *)
    let token_at_index i =
      let chars = [| "-"; "+"; "*" |] in
      let rep = i / 3 + 1 in
      let chr = chars.(i mod 3) in
      String.concat "" (List.init rep (fun _ -> chr))
    in

    let commit_proof_text () =
      let entries = List.rev !transcript in
      let buf = Buffer.create 1024 in
      let emit_indent depth =
        for _ = 1 to depth do Buffer.add_string buf "  " done
      in
      let module Hmap =
        Map.Make (struct
          type t = EcCoreGoal.handle
          let compare = compare
        end)
      in
      let sibling_depth : int Hmap.t ref = ref Hmap.empty in
      let current_depth = ref 0 in
      (* Pick a bullet token for each depth, skipping tokens already
         in scope from the LOAD prefix's bullet stack (so we never
         collide with frames the prefix opened). State is per-COMMIT
         so each invocation starts from a clean slate. *)
      let in_use_tokens =
        match !prior_bullets with
        | None -> []
        | Some stack ->
          List.map (fun (f : EcBullets.frame) -> f.bf_token) stack
      in
      let depth_cache : (int, string) Hashtbl.t = Hashtbl.create 8 in
      let next_tok_idx = ref 0 in
      let assigned_tokens = ref [] in
      let bullet_for_depth d =
        match Hashtbl.find_opt depth_cache d with
        | Some t -> t
        | None ->
          let rec pick () =
            let t = token_at_index !next_tok_idx in
            incr next_tok_idx;
            if List.mem t in_use_tokens || List.mem t !assigned_tokens
            then pick ()
            else t
          in
          let t = pick () in
          assigned_tokens := t :: !assigned_tokens;
          Hashtbl.add depth_cache d t;
          t
      in
      (* Seed: if the first recorded phrase entered a state with
         multiple open goals, the LOAD prefix opened a frame whose
         siblings are still pending. Register all of them as depth-1
         pending siblings so the first phrase's parent gets a bullet. *)
      (match entries with
       | (_, _, Some _, (_ :: _ :: _ as opens)) :: _ ->
         List.iter
           (fun h -> sibling_depth := Hmap.add h 1 !sibling_depth)
           opens
       | _ -> ());
      List.iter (fun (_uuid, src, parent_opt, _opens) ->
        match parent_opt with
        | None ->
          Buffer.add_string buf src;
          Buffer.add_char buf '\n'
        | Some parent ->
          (* Walk upward through pr_parent until we find a registered
             sibling ancestor, or run out. If found, emit a bullet at
             that depth and consume the registration. *)
          let rec find_ancestor h =
            match Hmap.find_opt h !sibling_depth with
            | Some d -> Some (h, d)
            | None ->
              match EcCommands.parent_of h with
              | Some p -> find_ancestor p
              | None -> None
          in
          (match find_ancestor parent with
           | Some (h, d) ->
             emit_indent (d - 1);
             Buffer.add_string buf (bullet_for_depth d);
             Buffer.add_char buf ' ';
             current_depth := d;
             sibling_depth := Hmap.remove h !sibling_depth
           | None ->
             emit_indent !current_depth);
          Buffer.add_string buf src;
          Buffer.add_char buf '\n';
          (* A phrase can chain multiple sub-validations internally
             (e.g. [move=> hp hq; split.] is VIntros -> VApply(split)
             on a single recorded phrase). Walk single-child
             validations until we hit a real split (>=2 children) or
             an open leaf. *)
          (* Walk the entire subtree rooted at [parent], finding every
             multi-child node, and register its children at the
             corresponding nesting depth. A compound phrase like
             [split; split.] can produce nested splits within a single
             phrase; both levels of children need to be registered.
             Single-child links don't bump the depth (continuations);
             multi-child links do. *)
          let rec walk h d =
            match EcCommands.children_of h with
            | [c] -> walk c d
            | (_ :: _ :: _) as cs ->
              List.iter
                (fun c ->
                  sibling_depth :=
                    Hmap.add c d !sibling_depth;
                  walk c (d + 1))
                cs
            | [] -> ()
          in
          walk parent (!current_depth + 1)
      ) entries;
      Buffer.contents buf
    in

    let reply_ok ?(tag="") body =
      let n = Buffer.contents notices in
      Printf.printf "OK [uuid:%d]%s\n" (EcCommands.uuid ()) tag;
      if n <> "" then print_string n;
      if body <> "" then begin
        print_string body;
        let len = String.length body in
        if len > 0 && body.[len - 1] <> '\n' then
          print_char '\n'
      end;
      Printf.printf "<END>\n%!";
      Buffer.clear notices
    in

    let focus_tag () =
      match EcCommands.pp_tree () with
      | _ :: _ :: _ as entries ->
        Printf.sprintf " [focus: 1/%d]" (List.length entries)
      | _ -> ""
    in

    let reply_ok_goals ?(all=false) () =
      let tag = focus_tag () in
      if !quiet then reply_ok ~tag ""
      else reply_ok ~tag (goals_to_string ~all ())
    in

    let reply_error msg =
      let goals = goals_to_string () in
      Printf.printf "ERROR [uuid:%d]\n%s\n" (EcCommands.uuid ()) msg;
      if goals <> "" then begin
        print_string goals;
        let len = String.length goals in
        if len > 0 && goals.[len - 1] <> '\n' then
          print_char '\n'
      end;
      Printf.printf "<END>\n%!";
      Buffer.clear notices
    in

    (* Process a single EasyCrypt command, respecting gl_fail. When
       [~record:true], capture the parent handle (the focused goal
       before the phrase ran) and append a transcript entry on
       success. COMMIT will use [EcCommands.children_of] on each
       parent to walk the proof DAG and recover bullet structure. *)
    let process_action ?(record=false) ~src (p : EP.global) =
      let loc = p.EP.gl_action.EcLocation.pl_loc in
      let pre_uuid = EcCommands.uuid () in
      let opens_pre =
        if record then EcCommands.open_handles () else []
      in
      let parent =
        match opens_pre with h :: _ -> Some h | [] -> None
      in
      let succeeded = ref false in
      begin try
        ignore (EcCommands.process ~src p.EP.gl_action : float option);
        succeeded := true
      with
      | EcCommands.Restart -> raise EcCommands.Restart
      | _ when p.EP.gl_fail -> ()
      | e -> raise (EcScope.toperror_of_exn ~gloc:loc e)
      end;
      if !succeeded && p.EP.gl_fail then
        raise (EcScope.toperror_of_exn ~gloc:loc
          (EcScope.HiScopeError (None,
            "this command is expected to fail")));
      if record && !succeeded && not p.EP.gl_fail then
        transcript := (pre_uuid, src, parent, opens_pre) :: !transcript
    in

    (* Process EasyCrypt input from a string (one parsed program) *)
    let process_ec_input input =
      Buffer.clear notices;
      (* On the first REPL phrase of each proof, capture the bullet
         stack that the LOAD prefix left so COMMIT can avoid token
         collisions with it. Subsequent calls return [None] and don't
         clobber the snapshot. *)
      (match EcCommands.disable_repl_bullets () with
       | None -> ()
       | Some _ as snapshot -> prior_bullets := snapshot);
      let reader = EcIo.from_string input in
      let last_src = ref "" in
      begin try
        let (src, prog) = EcIo.xparse reader in
        let src = String.strip src in
        last_src := src;
        begin match EcLocation.unloc prog with
        | EP.P_Prog (commands, _) ->
          List.iter (process_action ~record:true ~src) commands;
          reply_ok_goals ()
        | EP.P_Undo i ->
          EcCommands.undo i;
          transcript_trim i;
          reply_ok_goals ()
        | EP.P_Exit ->
          EcIo.finalize reader; exit 0
        | EP.P_DocComment doc ->
          EcCommands.doc_comment doc;
          reply_ok ""
        end
      with
      | EcCommands.Restart ->
        do_initialize ();
        transcript := [];
        prior_bullets := None;
        reply_ok "Session restarted"
      | e ->
        reply_error (format_error ~src:!last_src e)
      end;
      EcIo.finalize reader
    in

    (* Handle LOAD "file.ec" [LINE[:COL]] *)
    let handle_load args =
      Buffer.clear notices;
      let args = String.strip args in
      let last_src = ref "" in
      let trace_prefix = ref "" in
      let exception Trace_failed of exn in

      try
        (* Parse quoted or unquoted filename *)
        let filename, rest =
          if String.length args > 0 && args.[0] = '"' then
            let close =
              try String.index_from args 1 '"'
              with Not_found ->
                failwith "LOAD: unterminated filename"
            in
            let fn = String.sub args 1 (close - 1) in
            let rest = String.strip (
              String.sub args (close + 1)
                (String.length args - close - 1)) in
            (fn, rest)
          else
            match String.split_on_char ' ' args with
            | [] -> failwith "LOAD: missing filename"
            | [f] -> (f, "")
            | f :: rest -> (f, String.concat " " rest)
        in

        (* Parse optional LINE[:COL] and flags (-nosmt, -trace) *)
        let upto, nosmt, trace =
          let words =
            String.split_on_char ' ' rest
              |> List.filter (fun s -> s <> "")
          in
          let nosmt = List.mem "-nosmt" words in
          let trace = List.mem "-trace" words in
          let words =
            List.filter
              (fun s -> s <> "-nosmt" && s <> "-trace")
              words
          in
          let upto = match words with
            | [] -> None
            | [w] ->
              begin match String.split_on_char ':' w with
              | [line] ->
                Some (int_of_string line, None)
              | [line; col] ->
                Some (int_of_string line, Some (int_of_string col))
              | _ -> failwith "LOAD: invalid LINE[:COL] format"
              end
            | _ -> failwith "LOAD: unexpected arguments"
          in
          (upto, nosmt, trace)
        in

        (* Validate file extension *)
        begin try
          ignore (EcLoader.getkind
            (Filename.extension filename) : EcLoader.kind)
        with EcLoader.BadExtension ext ->
          failwith (Format.sprintf
            "unknown file extension: %s" ext)
        end;

        (* Reset proof engine and process file *)
        do_initialize ();
        Hashtbl.clear checkpoints;
        transcript := [];
        prior_bullets := None;
        EcCommands.addidir (Filename.dirname filename);

        let reader = EcIo.from_file filename in

        let past_upto (loc : EcLocation.t) =
          match upto with
          | None -> false
          | Some (line, col) ->
            let (el, ec) = loc.loc_end in
            el > line || (el = line && match col with
              | None -> false
              | Some c -> ec > c)
        in

        let last_loc = ref None in

        (* For -trace: lazy whole-file bytes, used to slice the exact
           source text of a sentence by byte offsets. *)
        let input_bytes = lazy (
          let ic = open_in_bin filename in
          let n  = in_channel_length ic in
          let b  = Bytes.create n in
          really_input ic b 0 n;
          close_in ic;
          Bytes.unsafe_to_string b)
        in
        let sentence_source (loc : EcLocation.t) =
          let s = Lazy.force input_bytes in
          let lo = max 0 loc.EcLocation.loc_bchar in
          let hi = min (String.length s) loc.EcLocation.loc_echar in
          if hi <= lo then "" else String.sub s lo (hi - lo)
        in

        (* For -trace: defer execution of the last sentence within the
           prefix so we can capture goals before and after it. *)
        let pending : (string * EP.global) option ref = ref None in
        let flush_pending () =
          match !pending with
          | None -> ()
          | Some (src, p) ->
            last_src := src;
            process_action ~src p;
            last_loc := Some p.EP.gl_action.EcLocation.pl_loc;
            pending := None
        in
        let step src p =
          let loc = p.EP.gl_action.EcLocation.pl_loc in
          if past_upto loc then raise Exit;
          if trace then begin
            flush_pending ();
            pending := Some (src, p)
          end else begin
            last_src := src;
            process_action ~src p;
            last_loc := Some loc
          end
        in

        (* In -nosmt mode, admit all SMT calls during prefix loading *)
        if nosmt then EcCommands.pragma_check `WeakCheck;

        begin try while true do
          let (src, prog) = EcIo.xparse reader in
          let src = String.strip src in
          match EcLocation.unloc prog with
          | EP.P_Prog (commands, locterm) ->
            List.iter (step src) commands;
            if locterm then raise Exit
          | EP.P_Undo i ->
            last_src := src;
            EcCommands.undo i
          | EP.P_Exit ->
            raise Exit
          | EP.P_DocComment doc ->
            last_src := src;
            EcCommands.doc_comment doc
        done with
        | Exit | End_of_file -> ()
        | e ->
          EcIo.finalize reader;
          if nosmt then EcCommands.pragma_check `Check;
          raise e
        end;

        EcIo.finalize reader;

        (* Restore full SMT checking for interactive tactics *)
        if nosmt then EcCommands.pragma_check `Check;

        (* If -trace is set, the last in-prefix sentence is still
           pending. Run it with goal capture before and after, and
           build the BEFORE/TACTIC/AFTER/SUMMARY response body. *)
        let body =
          if not trace then
            goals_to_string ()
          else
            let pre_state =
              match !pending with
              | None                            -> `Nothing
              | Some _ when not (EcCommands.in_proof ()) -> `NotInProof
              | Some (src, p)                   -> `Ready (src, p)
            in
            match pre_state with
            | `Nothing    -> failwith "trace: nothing to trace"
            | `NotInProof ->
              failwith
                "trace: target sentence is not in a proof context"
            | `Ready (src, p) ->
              let loc = p.EP.gl_action.EcLocation.pl_loc in
              let (sl, sc) = loc.EcLocation.loc_start in
              let (el, ec) = loc.EcLocation.loc_end in
              let before_goals = EcCommands.pp_all_goals () in
              let n1 = List.length before_goals in
              let buf = Buffer.create 1024 in
              let fmt = Format.formatter_of_buffer buf in
              Format.fprintf fmt
                "=== BEFORE: line %d (col %d) ===@\n" sl sc;
              EcCommands.pp_current_goal_or_noproof ~all:false fmt;
              Format.fprintf fmt
                "@\n=== TACTIC (lines %d:%d - %d:%d) ===@\n%s@\n@\n"
                sl sc el ec (sentence_source loc);
              last_src := src;
              begin
                try
                  process_action ~src p;
                  last_loc := Some loc;
                  pending := None;
                  let after_goals = EcCommands.pp_all_goals () in
                  let n2 = List.length after_goals in
                  Format.fprintf fmt
                    "=== AFTER: line %d (col %d) ===@\n" sl sc;
                  let before_set =
                    List.fold_left
                      (fun s g -> EcMaps.Sstr.add g s)
                      EcMaps.Sstr.empty before_goals
                  in
                  (* The new focused goal always counts as "modified"
                     (its focus status changed even if its text matches
                     an old sibling); the rest are printed only if
                     they didn't appear in BEFORE. *)
                  let to_print =
                    match after_goals with
                    | []          -> []
                    | head :: tl ->
                      head ::
                      List.filter
                        (fun g -> not (EcMaps.Sstr.mem g before_set))
                        tl
                  in
                  begin match to_print with
                  | [] -> Format.fprintf fmt "(no open goals)@\n"
                  | _  ->
                    List.iteri (fun i g ->
                      if i > 0 then Format.fprintf fmt "@\n";
                      Format.fprintf fmt "%s@\n" g)
                      to_print
                  end;
                  Format.fprintf fmt
                    "@\n=== SUMMARY ===@\nopen goals: %d -> %d@\n" n1 n2;
                  Format.pp_print_flush fmt ();
                  Buffer.contents buf
                with e ->
                  Format.fprintf fmt
                    "=== AFTER: line %d (col %d) ===@\n<sentence failed>@\n"
                    sl sc;
                  Format.pp_print_flush fmt ();
                  trace_prefix := Buffer.contents buf;
                  raise (Trace_failed e)
              end
        in

        let tag =
          let loaded =
            match !last_loc with
            | None -> ""
            | Some loc ->
              let (el, _) = loc.EcLocation.loc_end in
              Printf.sprintf " [loaded:%s:%d]" filename el
          in
          loaded ^ focus_tag ()
        in
        reply_ok ~tag body

      with
      | EcCommands.Restart ->
        do_initialize ();
        Hashtbl.clear checkpoints;
        transcript := [];
        prior_bullets := None;
        reply_ok "Session restarted"
      | Trace_failed e ->
        let msg = format_error ~src:!last_src e in
        reply_error (!trace_prefix ^ msg)
      | Failure s ->
        reply_error s
      | e ->
        reply_error (format_error ~src:!last_src e)
    in

    (* Initialize proof engine *)
    do_initialize ();

    (* Signal ready *)
    Printf.printf "READY [uuid:%d]\n<END>\n%!"
      (EcCommands.uuid ());

    (* Main REPL loop *)
    let multi_buf = Buffer.create 256 in
    let in_multi = ref false in

    begin try while true do
      let line = input_line stdin in
      let line = String.strip line in

      (* Multi-line input: <BEGIN> starts, <DONE> flushes *)
      if line = "<BEGIN>" then begin
        Buffer.clear multi_buf;
        in_multi := true
      end
      else if line = "<DONE>" && !in_multi then begin
        let input = Buffer.contents multi_buf in
        Buffer.clear multi_buf;
        in_multi := false;
        if input <> "" then process_ec_input input
      end
      else if !in_multi then begin
        if Buffer.length multi_buf > 0 then
          Buffer.add_char multi_buf ' ';
        Buffer.add_string multi_buf line
      end

      else if line = "" then
        ()
      else if line = "QUIT" then
        exit 0
      else if line = "HELP" then begin
        Buffer.clear notices;
        let buf = Buffer.create 4096 in
        let path = llm_guide_path () in
        begin try
          let ic = open_in path in
          begin try while true do
            Buffer.add_char buf (input_char ic)
          done with End_of_file -> () end;
          close_in ic;
          reply_ok (Buffer.contents buf)
        with Sys_error e ->
          reply_error (Printf.sprintf "cannot read guide: %s" e)
        end
      end
      else if line = "UNDO" then begin
        Buffer.clear notices;
        let uuid = EcCommands.uuid () in
        if uuid > 0 then begin
          EcCommands.undo (uuid - 1);
          transcript_trim (uuid - 1);
          reply_ok_goals ()
        end else
          reply_error "nothing to undo"
      end
      else if line = "GOALS ALL" then begin
        Buffer.clear notices;
        reply_ok (goals_to_string ~all:true ())
      end
      else if line = "GOALS" then begin
        Buffer.clear notices;
        reply_ok (goals_to_string ())
      end
      else if line = "TREE ALL" then begin
        Buffer.clear notices;
        reply_ok (tree_to_string ~all:true ())
      end
      else if line = "TREE" then begin
        Buffer.clear notices;
        reply_ok (tree_to_string ())
      end
      else if line = "COMMIT" then begin
        Buffer.clear notices;
        reply_ok (commit_proof_text ())
      end
      else if String.starts_with line "FOCUS " || line = "NEXT" then begin
        Buffer.clear notices;
        let request =
          if line = "NEXT" then `Next
          else
            let arg = String.strip (
              String.sub line 6 (String.length line - 6)) in
            try `At (int_of_string arg)
            with Failure _ -> `Bad arg
        in
        match request with
        | `Bad arg ->
          reply_error (Printf.sprintf "FOCUS: not an integer: %s" arg)
        | _ ->
          let entries = EcCommands.pp_tree () in
          let n = List.length entries in
          let target =
            match request with
            | `Next -> if n <= 1 then 1 else 2
            | `At k -> k
            | `Bad _ -> 1
          in
          begin match EcCommands.focus_goal target with
          | Ok _ -> reply_ok_goals ()
          | Error msg -> reply_error msg
          end
      end
      else if String.starts_with line "CHECKPOINT " then begin
        Buffer.clear notices;
        let name = String.strip (
          String.sub line 11 (String.length line - 11)) in
        if name = "" then
          reply_error "CHECKPOINT: missing name"
        else begin
          Hashtbl.replace checkpoints name (EcCommands.uuid ());
          reply_ok (Printf.sprintf
            "checkpoint '%s' set at uuid %d" name (EcCommands.uuid ()))
        end
      end
      else if String.starts_with line "REVERT " then begin
        Buffer.clear notices;
        let n = String.strip (
          String.sub line 7 (String.length line - 7)) in
        let target =
          try Some (int_of_string n)
          with Failure _ -> Hashtbl.find_opt checkpoints n
        in
        begin match target with
        | None ->
          reply_error (Printf.sprintf
            "REVERT: '%s' is not a valid uuid or checkpoint name" n)
        | Some target ->
          let uuid = EcCommands.uuid () in
          if target < 0 || target > uuid then
            reply_error (Printf.sprintf
              "REVERT: uuid %d out of range [0, %d]" target uuid)
          else begin
            EcCommands.undo target;
            transcript_trim target;
            reply_ok_goals ()
          end
        end
      end
      else if line = "QUIET ON" then begin
        Buffer.clear notices;
        quiet := true;
        reply_ok ""
      end
      else if line = "QUIET OFF" then begin
        Buffer.clear notices;
        quiet := false;
        reply_ok ""
      end
      else if String.starts_with line "SEARCH " then begin
        let query = String.strip (
          String.sub line 7 (String.length line - 7)) in
        let query =
          if String.ends_with query "."
          then String.sub query 0 (String.length query - 1)
          else query
        in
        process_ec_input (Printf.sprintf "search %s." query)
      end
      else if String.starts_with line "LOAD " then
        handle_load (String.sub line 5 (String.length line - 5))
      else
        (* Treat as EasyCrypt input *)
        process_ec_input line
    done with
    | End_of_file -> ()
    end;

    exit 0
  in

  (* Initialize I/O + interaction module *)
  let module State = struct
    type t = {
      (*---*) prvopts     : prv_options;
      (*---*) input       : string option;
      (*---*) terminal    : T.terminal lazy_t;
      (*---*) interactive : bool;
      (*---*) eco         : bool;
      (*---*) gccompact   : int option;
      (*---*) docgen      : bool;
      (*---*) outdirp     : string option;
      (*---*) upto        : (int * int option) option;
      mutable trace       : trace1 list option;
    }

    and trace1 =
      { position : int
      ; goals    : string list option
      ; messages : (EcGState.loglevel * string) list }

    module Trace = struct
      let trace0 : trace1 =
        { position = 0; goals = None; messages = []; }

      let push1_message (trace1 : trace1) (msg, lvl) : trace1 =
        { trace1 with messages = (msg, lvl) :: trace1.messages }

      let push_message (trace : trace1 list) msg =
        match trace with
        | [] ->
          [push1_message trace0 msg] 
        | trace1 :: trace ->
          push1_message trace1 msg :: trace
    end
  end in

  let state : State.t =
    match options.o_command with
    | `Config ->
        let config = {
          pc_why3     = why3conf;
          pc_ini      = conffiles;
          pc_loadpath = EcCommands.loadpath ();
        } in

        print_config config; exit 0

    | `Why3Config -> begin
        let conf = cp_why3conf ~exists:false ~mode:`User in

        conf |> Option.iter (fun conf ->
          EcUtils.makedirs (Filename.dirname conf));

        let () =
          let ulnk = conf |> odfl why3dflconf in
          try Unix.unlink ulnk with Unix.Unix_error _ -> ()
        in

        let pid =
          let args = ["why3"; "config"; "detect"] in
          let args = args @ (conf |> omap (fun x -> ["-C"; x])|> odfl []) in

          Printf.eprintf "Executing: %s\n%!" (String.concat " " args);
          Unix.create_process "why3" (Array.of_list args)
            Unix.stdin Unix.stdout Unix.stderr
        in

        let code =
          match snd (Unix.waitpid [] pid) with
          | WSIGNALED _ -> 127
          | WEXITED   e -> e
          | WSTOPPED  _ -> assert false in exit code
      end

    | `Cli cliopts -> begin
        let terminal =
          if   cliopts.clio_emacs
          then lazy (T.from_emacs ())
          else lazy (T.from_tty ())

        in

        { prvopts     = cliopts.clio_provers
        ; input       = None
        ; terminal    = terminal
        ; interactive = true
        ; eco         = false
        ; gccompact   = None
        ; docgen      = false
        ; outdirp     = None
        ; upto        = None
        ; trace       = None }

    end

    | `Compile cmpopts -> begin
        let name = cmpopts.cmpo_input in

        begin try
          let ext = Filename.extension name in
          ignore (EcLoader.getkind ext : EcLoader.kind)
        with EcLoader.BadExtension ext ->
          Format.eprintf "do not know what to do with %s@." ext;
          exit 1
        end;


        let gcstats  = cmpopts.cmpo_gcstats in
        let progress = if cmpopts.cmpo_script then `Script else `Human in
        let terminal =
          lazy (T.from_channel ~name ~gcstats ~progress (open_in name))
        in

        let trace0 =
          if cmpopts.cmpo_trace then
            Some [State.{ position = 0; goals = None; messages = [] }]
          else None in

        { prvopts     = cmpopts.cmpo_provers
        ; input       = Some name
        ; terminal    = terminal
        ; interactive = false
        ; eco         = cmpopts.cmpo_noeco
        ; gccompact   = cmpopts.cmpo_compact
        ; docgen      = false
        ; outdirp     = None
        ; upto        = None
        ; trace       = trace0 }

      end

    | `Llm llmopts ->
        run_llm_repl llmopts

    | `Runtest _ ->
        (* Eagerly executed *)
        assert false

    | `DocGen docopts -> begin
        let name = docopts.doco_input in

        begin try
          let ext = Filename.extension name in
          ignore (EcLoader.getkind ext : EcLoader.kind)
        with EcLoader.BadExtension ext ->
          Format.eprintf "do not know what to do with %s@." ext;
          exit 1
        end;

        let prvoff =  {
          prvo_maxjobs = None;
          prvo_timeout = None;
          prvo_cpufactor = None;
          prvo_provers = None;
          prvo_quorum = None;
          prvo_pragmas = [];
          prvo_ppwidth = None;
          prvo_checkall = false;
          prvo_profile = false;
          prvo_why3server = None; }
        in

        let terminal =
          lazy (T.from_channel ~name (open_in name))
        in

        { prvopts     = prvoff
        ; input       = Some name
        ; terminal    = terminal
        ; interactive = false
        ; eco         = true
        ; gccompact   = None
        ; docgen      = true
        ; outdirp     = docopts.doco_outdirp
        ; upto        = None
        ; trace       = None }
      end

  in

  (match state.input with
   | Some input ->
      EcCommands.addidir (Filename.dirname input);
      EcCommands.set_current_path (Filename.dirname input)
   | None ->
      let current_path =
        match relocdir with
        | None     -> Filename.current_dir_name
        | Some pwd -> pwd
      in
        EcCommands.addidir current_path;
        EcCommands.set_current_path current_path);

  (* Check if the .eco is up-to-date and exit if so *)
  (if not state.docgen && state.upto = None then
    oiter
      (fun input -> if EcCommands.check_eco input then exit 0)
      state.input);

  let finalize_input input scope =
    match input with
    | Some input ->
        let nameo = EcEco.get_eco_filename input in
        let kind  =
          try  EcLoader.getkind (Filename.extension input)
          with EcLoader.BadExtension _ -> assert false in

        assert (nameo <> input);

        let eco =
          let mktrace (trace : State.trace1 list) : EcEco.ecotrace =
            let mktrace1 (trace1 : State.trace1) : int * EcEco.ecotrace1 =
              let goals = Option.value ~default:[] trace1.goals in
              let messages =
                let for1 (lvl, msg) =
                  Format.sprintf "%s: %s"
                    (EcGState.string_of_loglevel lvl)
                    msg in
                String.concat "\n" (List.rev_map for1 trace1.messages) in
              (trace1.position, EcEco.{ goals; messages; })
            in List.rev_map mktrace1 trace in 

          EcEco.{
            eco_root    = EcEco.{
              eco_digest  = Digest.file input;
              eco_kind    = kind;
            };
            eco_depends = EcEco.Mdep.of_list (
              List.map
                (fun (x : EcScope.required_info) ->
                   let ecr = EcEco.{
                     eco_digest = x.rqd_digest;
                     eco_kind   = x.rqd_kind;
                   } in ((x.rqd_namespace, x.rqd_name), (ecr, x.rqd_direct)))
                (EcScope.Theory.required scope));
            eco_trace = Option.map mktrace state.trace;
        } in

        let out = open_out nameo in

        EcUtils.try_finally
          (fun () ->
             Format.fprintf
               (Format.formatter_of_out_channel out) "%a@."
               EcEco.pp eco)
          (fun () -> close_out out)

    | None -> ()
  in

  (* [-tstats]: one line per command, with its location and its time,
   * then its CPU time, the memory it allocated (in MB), the size and
   * the peak size of the major heap after it (in MB), and the number of
   * major collections during it. [tstats ()] starts the measure of a
   * command, the function it returns records it. *)
  let tstats : unit -> EcLocation.t -> float option -> unit =
    match options.o_command with
    | `Compile { cmpo_tstats = Some out } ->
        let channel = Format.formatter_of_out_channel (open_out out) in
        let sample () = (Sys.time (), Gc.quick_stat ()) in
        let mb (words : float) =
          words *. float_of_int (Sys.word_size / 8) /. (1024. *. 1024.) in
        let alloc (gc : Gc.stat) =
          gc.Gc.minor_words +. gc.Gc.major_words -. gc.Gc.promoted_words in

        fun () ->
          let (cpu0, gc0) = sample () in
          fun loc tdelta ->
            let (cpu1, gc1) = sample () in
            tdelta |> oiter (fun tdelta ->
              Format.fprintf channel
                "%s %f cpu=%f alloc=%.3f heap=%.1f top=%.1f gc=%d\n%!"
                (EcLocation.tostring_raw ~with_fname:false loc) tdelta
                (cpu1 -. cpu0)
                (mb (alloc gc1 -. alloc gc0))
                (mb (float_of_int gc1.Gc.heap_words))
                (mb (float_of_int gc1.Gc.top_heap_words))
                (gc1.Gc.major_collections - gc0.Gc.major_collections))

    | _ -> fun () _ _ -> () in

  (* Instantiate terminal *)
  let lazy terminal = state.terminal in

  (* Initialize PRNG *)
  Random.self_init ();

  (* Connect to external Why3 server if requested *)
  state.prvopts.prvo_why3server |> oiter (fun server ->
    try
      Why3.Prove_client.connect_external server
    with Why3.Prove_client.ConnectionError e ->
      Format.eprintf "cannot connect to Why3 server `%s': %s" server e;
      exit 1);

  (* Display Copyright *)
  if T.interactive terminal then
    T.notice ~immediate:true `Warning copyright terminal;

  (* Warn about GC-regressed OCaml versions (5.0-5.3) *)
  warn_ocaml_version terminal;

  (* Check if a location is past the -upto point *)
  let past_upto (loc : EcLocation.t) =
    match state.upto with
    | None -> false
    | Some (line, col) ->
        let (sl, sc) = loc.loc_start in
        sl > line || (sl = line && match col with
          | None -> true
          | Some c -> sc >= c) in

  try
    if T.interactive terminal then Sys.catch_break true;

    (* Interaction loop *)
    let first = ref `Init in
    let cmdcounter = ref 0 in

    while true do
      let terminate = ref false in

      try
        begin match !first with
        | `Init | `Restart ->
            let restart = (!first = `Restart) in

            (* Initialize global scope *)
            let checkmode = {
              EcCommands.cm_checkall  = state.prvopts.prvo_checkall;
              EcCommands.cm_timeout   = odfl 3 (state.prvopts.prvo_timeout);
              EcCommands.cm_cpufactor = odfl 1 (state.prvopts.prvo_cpufactor);
              EcCommands.cm_nprovers  = odfl 4 (state.prvopts.prvo_maxjobs);
              EcCommands.cm_provers   = state.prvopts.prvo_provers;
              EcCommands.cm_quorum    = state.prvopts.prvo_quorum;
              EcCommands.cm_profile   = state.prvopts.prvo_profile;
            } in

            let checkproof = not state.docgen in

            EcCommands.initialize ~restart
              ~undo:state.interactive
              ~boot:ldropts.ldro_boot
              ~checkmode
              ~checkproof;
            (try
               List.iter EcCommands.apply_pragma_option state.prvopts.prvo_pragmas
             with EcCommands.InvalidPragma x ->
               EcScope.hierror "invalid pragma: `%s'\n%!" x);

            let notifier (lvl : EcGState.loglevel) (lazy msg) =
              state.trace <- state.trace |> Option.map (fun trace ->
                State.Trace.push_message trace (lvl, msg)
              );
              T.notice ~immediate:true lvl msg terminal;
            in

            EcCommands.addnotifier notifier;
            oiter (fun ppwidth ->
              let gs = EcEnv.gstate (EcScope.env (EcCommands.current ())) in
              EcGState.setvalue "PP:width" (`Int ppwidth) gs)
              state.prvopts.prvo_ppwidth;
            first := `Loop

        | `Loop -> ()
        end;

        oiter (T.setwidth terminal)
          (let gs = EcEnv.gstate (EcScope.env (EcCommands.current ())) in
           match EcGState.getvalue "PP:width" gs with
           | Some (`Int i) -> Some i | _ -> None);

        begin
          match snd_map EcLocation.unloc (T.next terminal) with
          | (src, EP.P_Prog (commands, locterm)) ->
              let src = String.strip src in
              terminate := locterm;
              List.iter
                (fun p ->
                   let loc = p.EP.gl_action.EcLocation.pl_loc in

                   (* -upto: if this command starts past the target, print goals and exit *)
                   if past_upto loc then begin
                     T.finalize terminal;
                     EcCommands.pp_current_goal_or_noproof ~all:true Format.std_formatter;
                     exit 0
                   end;

                   let timed = p.EP.gl_debug = Some `Timed in
                   let break = p.EP.gl_debug = Some `Break in
                   let ignore_fail = ref false in
                   let tstats = tstats () in

                     state.trace <- state.trace |> Option.map (fun trace ->
                      { State.Trace.trace0 with position = loc.loc_echar } :: trace
                     );

                     try
                       let tdelta = EcCommands.process ~src ~timed ~break p.EP.gl_action in

                       state.trace <- state.trace |> Option.map (fun trace ->
                        match trace with
                        | [] -> assert false
                        | trace1 :: trace ->
                          assert (Option.is_none trace1.State.goals);
                          let goals = EcCommands.pp_all_goals () in
                          let goals = if List.is_empty goals then None else Some goals in
                          let trace1 = { trace1 with goals } in
                          trace1 :: trace
                       );

                       if p.EP.gl_fail then begin
                         ignore_fail := true;
                         raise (EcScope.HiScopeError (None, "this command is expected to fail"))
                       end;
                       tstats loc tdelta
                     with
                     | EcCommands.Restart ->
                         raise EcCommands.Restart
                     | e -> begin
                       if !ignore_fail || not p.EP.gl_fail then begin
                         if Printexc.backtrace_status () then begin
                           if not (T.interactive terminal) then
                             Printf.fprintf stderr "%t\n%!" Printexc.print_backtrace
                         end;
                         raise (EcScope.toperror_of_exn ~gloc:loc e)
                       end;
                       p.EP.gl_expect |> oiter (fun expected ->
                         let actual =
                           Format.asprintf "%a" EcPException.exn_printer e in
                         if String.trim actual <> String.trim (EcLocation.unloc expected) then
                           EcScope.hierror ~loc:(EcLocation.loc expected)
                             "expect fail: error message mismatch@\n\
                              --- expected ---@\n\
                              %s@\n\
                              --- actual ---@\n\
                              %s"
                             (EcLocation.unloc expected) actual);
                       if T.interactive terminal then begin
                        let error =
                          Format.asprintf
                            "The following error has been ignored:@.@.@%a"
                            EcPException.exn_printer e in
                         T.notice ~immediate:true `Info error terminal
                       end
                   end)
                commands

          | _, EP.P_DocComment doc ->
             EcCommands.doc_comment doc

          | _, EP.P_Undo i ->
              EcCommands.undo i
          | _, EP.P_Exit ->
              terminate := true
        end;

        T.finish `ST_Ok terminal;

        state.gccompact |> Option.iter (fun i ->
          incr cmdcounter;
          if i = !cmdcounter then begin
            cmdcounter := 0;
            Gc.compact ()
          end
        );

        if !terminate then begin
            T.finalize terminal;
            if not state.eco then
              finalize_input state.input (EcCommands.current ());
            if state.docgen then
              EcDoc.generate_html ?outdirp:state.outdirp state.input (EcCommands.current ());
            exit 0
          end;
      with
      | EcCommands.Restart ->
          first := `Restart

      | e -> begin
          T.finish
            (`ST_Failure (EcScope.toperror_of_exn e))
            terminal;
          if (!first = `Init) || not (T.interactive terminal) then
            exit 1
        end
    done
  with e ->
    (try T.finalize terminal with _ -> ());
    raise e

(* -------------------------------------------------------------------- *)
let () = main ()
