(* -------------------------------------------------------------------- *)
open EcMaps

module Json = Yojson

(* -------------------------------------------------------------------- *)
module Version = struct
  let current : int = 5
end

(* -------------------------------------------------------------------- *)
type digest = Digest.t

type ecoroot = {
  eco_kind   : EcLoader.kind;
  eco_digest : digest;
}

type ecorange = int

type ecotrace1 = { goals: string list; messages: string; }

type ecotrace = (ecorange * ecotrace1) list

module Mdep = EcMaps.Map.Make(struct
  type t = EcLoader.namespace option * string
  let compare = Stdlib.compare
end)

type eco = {
  eco_root    : ecoroot;
  eco_depends : ecodepend Mdep.t;
  eco_trace   : ecotrace option;
}

and ecodepend =
  ecoroot * bool

(* -------------------------------------------------------------------- *)
exception InvalidEco

(* -------------------------------------------------------------------- *)
let flag_of_json (data : Json.t) : bool =
  match data with
  | `Bool b -> b
  | _ -> raise InvalidEco

let flag_to_json (flag : bool) : Json.t =
  `Bool flag

(* -------------------------------------------------------------------- *)
let int_of_json (data : Json.t) : int =
  match data with
  | `Int i -> i
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let string_of_json (data : Json.t) : string =
  match data with
  | `String s -> s
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let list_of_json (tx : Json.t -> 'a) (data : Json.t) : 'a list =
  match data with
  | `List data -> List.map tx data
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let kind_to_json (k : EcLoader.kind) =
  match k with
  | `Ec  -> `String "ec"
  | `EcA -> `String "eca"

let kind_of_json (data : Json.t) =
  match data with
  | `String "ec"  -> `Ec
  | `String "eca" -> `EcA
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let digest_of_json (data : Json.t) : Digest.t =
  match data with
  | `String x -> begin
      try  Digest.from_hex x
      with Invalid_argument _ -> raise InvalidEco
    end
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let digest_to_json (data : Digest.t) : Json.t =
  `String (Digest.to_hex data)

(* -------------------------------------------------------------------- *)
let namespace_to_json (nm : EcLoader.namespace option) : Json.t =
  match nm with
  | None            -> `Null
  | Some `System    -> `Assoc [("system", `Bool true)]
  | Some (`Named x) -> `Assoc [("named" , `String x)]

let namespace_of_json (data : Json.t) : EcLoader.namespace option =
  match data with
  | `Null -> None
  | `Assoc [("system", `Bool true)] -> Some `System
  | `Assoc [("named" , `String x)]  -> Some (`Named x)
  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let ecoroot_to_map (ecor : ecoroot) : (string * Json.t) list =
  [ "kind"  , kind_to_json ecor.eco_kind     ;
    "digest", digest_to_json ecor.eco_digest ]

let ecoroot_of_map (data : Json.t Mstr.t) : ecoroot =
  let eco_kind   = kind_of_json (Mstr.find_exn InvalidEco "kind" data) in
  let eco_digest = digest_of_json (Mstr.find_exn InvalidEco "digest" data) in
  { eco_kind; eco_digest; }

(* -------------------------------------------------------------------- *)
let ecoroot_to_json (ecor : ecoroot) : Json.t =
  `Assoc (ecoroot_to_map ecor)

let ecoroot_of_json (data : Json.t) : ecoroot =
  match data with
  | `Assoc data ->
      ecoroot_of_map (Mstr.of_list data)

  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let trace_to_json (trace : ecotrace option) : Json.t =
  match trace with
  | None ->
    `Null

  | Some trace ->
    let for1 ((position, { goals; messages; })) =
      `Assoc [
        ("position", `Int position);
        ("goals"   , `List (List.map (fun goal -> `String goal) goals));
        ("messages", `String messages);
      ]
    in `List (List.map for1 trace)

let trace_of_json (data : Json.t) : ecotrace option =
  match data with
  | `Null ->
    None

  | `List data ->
    let for1 (data : Json.t) =
      match data with
      | `Assoc data ->
        let data = Mstr.of_list data in
        let position = Mstr.find_exn InvalidEco "position" data |> int_of_json in
        let goals = Mstr.find_exn InvalidEco "goals" data |> list_of_json string_of_json in
        let messages = Mstr.find_exn InvalidEco "messages" data |> string_of_json in
        (position, { goals; messages; })
      | _ ->
        raise InvalidEco

    in Some (List.map for1 data)

  | _ ->
    raise InvalidEco

(* -------------------------------------------------------------------- *)
let ecodepend_to_json ((ecor, direct) : ecodepend) : Json.t =
  `Assoc ([ "direct", flag_to_json direct] @ (ecoroot_to_map ecor))

let ecodepend_of_json (data : Json.t) : ecodepend =
  match data with
  | `Assoc data ->
      let data   = Mstr.of_list data in
      let ecor   = ecoroot_of_map data in
      let direct = flag_of_json (Mstr.find_exn InvalidEco "direct" data) in
      (ecor, direct)

  | _ ->
      raise InvalidEco

(* -------------------------------------------------------------------- *)
let depends_to_json (depends : ecodepend Mdep.t) : Json.t =
  let for1 ((nm, name), depend) =
    `Assoc [
      ("namespace", namespace_to_json nm);
      ("name"     , `String name);
      ("depend"   , ecodepend_to_json depend);
    ]
  in `List (List.map for1 (Mdep.bindings depends))

let depends_of_json (data : Json.t) : ecodepend Mdep.t =
  let for1 (data : Json.t) =
    match data with
    | `Assoc data ->
        let data   = Mstr.of_list data in
        let nm     = namespace_of_json (Mstr.find_exn InvalidEco "namespace" data) in
        let name   = string_of_json (Mstr.find_exn InvalidEco "name" data) in
        let depend = ecodepend_of_json (Mstr.find_exn InvalidEco "depend" data) in
        ((nm, name), depend)
    | _ -> raise InvalidEco
  in Mdep.of_list (list_of_json for1 data)

(* -------------------------------------------------------------------- *)
let to_json (eco : eco) : Json.t =

  `Assoc
    [ "version", `Int Version.current;
      "echash" , `String EcVersion.hash;
      "root"   , ecoroot_to_json eco.eco_root;
      "trace"  , trace_to_json eco.eco_trace;
      "depends", depends_to_json eco.eco_depends ]

(* -------------------------------------------------------------------- *)
let of_json (data : Json.t) : eco =
  match data with
  | `Assoc data ->
      let data    = Mstr.of_list data in
      let version = Mstr.find_exn InvalidEco "version" data in
      let echash  = Mstr.find_exn InvalidEco "echash" data in

      if version <> `Int Version.current then
        raise InvalidEco;

      if echash <> `String EcVersion.hash then
        raise InvalidEco;

      let eco_root    = ecoroot_of_json (Mstr.find_exn InvalidEco "root" data) in
      let eco_depends = depends_of_json (Mstr.find_exn InvalidEco "depends" data) in
      let eco_trace   = trace_of_json   (Mstr.find_exn InvalidEco "trace" data) in

      { eco_root; eco_depends; eco_trace; }

  | _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let pp (fmt : Format.formatter) (eco : eco) =
  Json.pretty_print fmt (to_json eco)

let of_file (filename : string) : eco =
  try  of_json ((Json.Basic.from_file filename :> Json.t))
  with Json.Json_error _ -> raise InvalidEco

(* -------------------------------------------------------------------- *)
let get_eco_filename filename =
  Filename.remove_extension filename ^ ".eco"

(* ---------------------------------------------------------------------- *)
type loader = EcLoader.namespace option -> string ->
  (EcLoader.namespace option * string * EcLoader.kind) option

let check_eco loader filename =
  let module E = struct exception BadEco end in

  let check_digest filename ecor =
    let ext = Filename.extension filename in

    if EcLoader.getkind ext <> ecor.eco_kind then
      raise E.BadEco;
    if Digest.file filename <> ecor.eco_digest then
      raise E.BadEco
  in

  try
    (try
      ignore (EcLoader.getkind (Filename.extension filename))
    with EcLoader.BadExtension _ -> raise E.BadEco);

    let nameo = Filename.remove_extension filename ^ ".eco" in

    if filename = nameo then
      raise E.BadEco;

    if not (Sys.file_exists nameo) then
      raise E.BadEco;

    let eco =
      try
        of_file nameo
      with InvalidEco -> begin
        (try Unix.unlink nameo with Unix.Unix_error _ -> ());
        raise E.BadEco
      end
    in

    check_digest filename eco.eco_root;

    let doit (nm, name) (d, _) =
      match loader nm name with
      | Some (nm', filename, _) when nm' = nm ->
          check_digest filename d
      | _ ->
          raise E.BadEco

    in Mdep.iter doit eco.eco_depends; true

  with E.BadEco -> false
