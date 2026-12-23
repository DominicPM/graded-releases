(** Solved counts, PAR-2 and cactus data over benchmark records. *)
module Json = Graded_wire.Json

let text key record = match Json.member_opt key record with Some (Json.String value) -> Some value | _ -> None
let seconds record = match Json.member_opt "seconds" record with
  | Some (Json.Number value) -> float_of_string value
  | _ -> 0.

let decisive = function Some ("sat" | "unsat") -> true | _ -> false

module Key = struct
  type t = string option * string
  let compare = compare
end

module Table = Map.Make (Key)

type statuses = string list Table.t

let no_statuses = Table.empty

let read_statuses path =
  In_channel.with_open_bin path In_channel.input_lines
  |> List.filter (fun line -> String.trim line <> "")
  |> List.fold_left (fun table line ->
      let row = Json.parse line in
      let answers = List.filter_map (fun (_, answer) -> match answer with
          | Json.String ("sat" | "unsat" as answer) -> Some answer
          | _ -> None) (Json.as_object (Json.member "answers" row)) in
      Table.add (text "logic" row, Json.as_string (Json.member "instance" row))
        (List.sort_uniq String.compare answers) table) Table.empty

(* The status a record's answer is judged by: the one its script declares,
   failing that the one every reference solver that decided the instance
   gave, in the record itself or in [statuses]; none when they differ. *)
let status statuses record =
  match text "expected" record with
  | Some ("sat" | "unsat") as expected -> expected
  | Some _ | None ->
      let own = match Json.member_opt "reference" record with
        | Some reference -> (match text "answer" reference with
            | Some ("sat" | "unsat" as answer) -> [answer]
            | Some _ | None -> [])
        | None -> [] in
      let recorded = match text "instance" record with
        | Some instance -> Option.value ~default:[] (Table.find_opt (text "logic" record, instance) statuses)
        | None -> [] in
      match List.sort_uniq String.compare (own @ recorded) with
      | [answer] -> Some answer
      | _ -> None

(* A replay of the answer's refutation that its deadline stopped before the
   kernel finished: [timeout], or, in a record written before that field
   existed, a refusal for ["timeout"], which only a cancelled replay gave. *)
let unfinished record = match Json.member_opt "replay" record with
  | Some replay ->
      Json.member_opt "timeout" replay = Some (Json.Bool true)
      || (Json.member_opt "accepted" replay = Some (Json.Bool false)
          && Json.member_opt "error" replay = Some (Json.String "timeout"))
  | None -> false

(* A replay of the answer's refutation that the kernel refused. *)
let refused record = match Json.member_opt "replay" record with
  | Some replay -> Json.member_opt "accepted" replay = Some (Json.Bool false) && not (unfinished record)
  | None -> false

let wrong ?(statuses = no_statuses) record =
  let answer = text "answer" record in
  (match answer with Some ("invalid-model" | "wrong-model" | "invalid-refutation") -> true | _ -> false)
  || refused record
  || decisive answer && (match status statuses record with None -> false | status -> status <> answer)

(* The verdict of the check of a sat answer's model, when there was one. *)
let model record = match text "answer" record with
  | Some "sat" -> text "model_check" record
  | _ -> None

(* An unsat answer whose independent check did not finish within its bound, or
   did not run since the two exports were generated for different equations. *)
let unaudited record = text "answer" record = Some "unsat"
  && (match text "independent" record with Some ("timeout" | "stale") -> true | Some _ | None -> false)

let solved ?(statuses = no_statuses) record =
  decisive (text "answer" record) && not (wrong ~statuses record)
  && (match model record with None | Some "passed" -> true | Some _ -> false)
  && not (unaudited record) && not (unfinished record)

(* A sat answer that is not wrong and whose model the check left [verdict]. *)
let unverified verdict ?(statuses = no_statuses) record =
  model record = Some verdict && not (wrong ~statuses record)

(* A process that a wall-clock backstop killed before its processor-time
   limit decided it ({!Bench_pool.limit}): its run measured nothing. *)
let undecided record = text "limit" record = Some "wall-backstop"

let number value = Json.Number (Printf.sprintf "%.6g" value)

(* The statistics of one solver's records. *)
let statistics ?statuses ~timeout records =
  let count = List.length records in
  let solved = solved ?statuses in
  let counted holds = Json.integer (List.length (List.filter holds records)) in
  let solved_times = List.filter solved records |> List.map seconds |> List.sort Float.compare in
  let par2 = List.fold_left (fun total record ->
      total +. (if solved record then seconds record else 2. *. timeout)) 0. records in
  ["instances", Json.integer count;
   "solved", Json.integer (List.length solved_times);
   "wrong", counted (wrong ?statuses);
   "sat_unchecked", counted (unverified "unchecked" ?statuses);
   "sat_partial", counted (unverified "partial" ?statuses);
   "unsat_unverified", counted (fun record -> unaudited record && not (wrong ?statuses record));
   "unsat_unreplayed", counted (fun record -> unfinished record && not (wrong ?statuses record));
   "undecided", counted undecided;
   "par2", number (if count = 0 then 0. else par2 /. float_of_int count);
   "cactus", Json.Array (List.map number solved_times)]

let reference_view record = match Json.member_opt "reference" record with
  | Some (Json.Object fields) ->
      let expected = match Json.member_opt "expected" record with Some value -> ["expected", value] | None -> [] in
      Some (Json.Object (expected @ List.filter (fun (key, _) -> key <> "expected") fields))
  | _ -> None

let group records =
  List.fold_left (fun families record ->
      let family = Option.value ~default:"files" (text "family" record) in
      if List.mem_assoc family families then
        List.map (fun (name, members) -> name, if name = family then record :: members else members) families
      else families @ [family, [record]]) [] records
  |> List.map (fun (family, members) -> family, List.rev members)

let block ?statuses ~timeout records =
  let references = List.filter_map reference_view records in
  let reference = match references with
    | [] -> []
    | first :: _ ->
        let solver = Option.value ~default:"reference" (text "solver" first) in
        ["reference", Json.Object (("solver", Json.String solver) :: statistics ~timeout references)] in
  statistics ?statuses ~timeout records @ reference

let summary ?statuses ~label ~timeout records =
  Json.Object [
    "label", Json.String label;
    "timeout", number timeout;
    "families", Json.Array (List.map (fun (family, members) ->
        Json.Object (("family", Json.String family) :: block ?statuses ~timeout members)) (group records));
    "total", Json.Object (block ?statuses ~timeout records)]

let print_table summary =
  let field key json = match Json.member_opt key json with
    | Some (Json.Number value) -> value
    | Some (Json.String value) -> value
    | _ -> "-" in
  let row name json =
    let reference = match Json.member_opt "reference" json with
      | Some reference -> Printf.sprintf "%6s %8s" (field "solved" reference) (field "par2" reference)
      | None -> "" in
    Printf.printf "%-14s %6s %6s %6s %9s %9s %10s %10s %10s   %s\n" name (field "instances" json)
      (field "solved" json) (field "wrong" json) (field "sat_unchecked" json) (field "sat_partial" json)
      (field "unsat_unverified" json) (field "unsat_unreplayed" json) (field "par2" json) reference in
  Printf.printf "%-14s %6s %6s %6s %9s %9s %10s %10s %10s   %s\n" "family" "count" "solved" "wrong"
    "unchecked" "partial" "unverified" "unreplayed" "PAR-2" "reference solved PAR-2";
  List.iter (fun family -> row (field "family" family) family) (Json.as_array (Json.member "families" summary));
  row "total" (Json.member "total" summary);
  match field "undecided" (Json.member "total" summary) with
  | "-" | "0" -> ()
  | count -> Printf.printf "%s instances reached the wall-clock backstop before their processor-time limit: rerun them\n" count
