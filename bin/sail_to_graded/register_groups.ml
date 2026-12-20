type group = { name : string; documentation : string; parent : group option }

type rule = { pattern : string; group : group option; row : string }

type t = { groups : group list; rules : rule list; theories : (string * (string * bool)) list }

let groups table = table.groups

let theory_path table ~record group =
  match List.assoc_opt group table.theories with
  | Some (path, records_only) when record || not records_only -> Some path
  | _ -> None

let path group =
  let rec collect group suffix =
    match group.parent with
    | None -> group :: suffix
    | Some parent -> collect parent (group :: suffix) in
  collect group []

(* Whether [pattern] matches [name], where [*] in the pattern matches any
   sequence of characters. *)
let matches pattern name =
  let pattern_length = String.length pattern and name_length = String.length name in
  let rec go p n =
    if p = pattern_length then n = name_length
    else if pattern.[p] = '*' then go (p + 1) n || (n < name_length && go p (n + 1))
    else n < name_length && pattern.[p] = name.[n] && go (p + 1) (n + 1) in
  go 0 0

let snake_case name =
  name <> ""
  && (match name.[0] with 'a' .. 'z' -> true | _ -> false)
  && String.for_all (function 'a' .. 'z' | '0' .. '9' | '_' -> true | _ -> false) name

let theory_name name =
  let component name =
    name <> "" && name.[0] >= 'A' && name.[0] <= 'Z'
    && String.for_all (function 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' -> true | _ -> false) name in
  List.for_all component (String.split_on_char '.' name)

let parse ~file lines =
  let fail number message = failwith (Printf.sprintf "%s:%d: %s" file number message) in
  let find_group number groups name =
    match List.find_opt (fun group -> group.name = name) groups with
    | Some group -> group
    | None -> fail number ("the group " ^ name ^ " is not declared before its use") in
  let add_group number groups name documentation parent =
    if not (snake_case name) then fail number ("the group name " ^ name ^ " is not lower_snake_case");
    if name = "root" then fail number "root is reserved for direct state fields";
    if documentation = "" then fail number ("the group " ^ name ^ " has no documentation");
    if List.exists (fun group -> group.name = name) groups then
      fail number ("the group " ^ name ^ " is declared twice");
    { name; documentation; parent } :: groups in
  let rec rows number groups rules theories = function
    | [] -> { groups = List.rev groups; rules = List.rev rules; theories }
    | line :: lines when line = "" || line.[0] = '#' -> rows (number + 1) groups rules theories lines
    | line :: lines ->
        let row = Printf.sprintf "%s:%d" file number in
        (match String.split_on_char '\t' line with
         | [ "group"; name; documentation ] ->
             rows (number + 1) (add_group number groups name documentation None) rules theories lines
         | [ "subgroup"; parent; name; documentation ] ->
             let parent = find_group number groups parent in
             rows (number + 1) (add_group number groups name documentation (Some parent)) rules theories lines
         | [ ("theory" | "record_theory") as kind; group; name ] ->
             ignore (find_group number groups group);
             if not (theory_name name) then fail number ("invalid theory path " ^ name);
             if List.mem_assoc group theories then fail number ("the group " ^ group ^ " has two theory paths");
             if List.exists (fun (_, (path, _)) -> path = name) theories then fail number ("the theory path " ^ name ^ " is declared twice");
             rows (number + 1) groups rules ((group, (name, kind = "record_theory")) :: theories) lines
         | [ "registers"; pattern; name ] ->
             if pattern = "" then fail number "a rule has an empty pattern";
             let group = if name = "root" then None else Some (find_group number groups name) in
             if List.exists (fun rule -> rule.pattern = pattern) rules then
               fail number ("the pattern " ^ pattern ^ " has an earlier rule");
             rows (number + 1) groups ({ pattern; group; row } :: rules) theories lines
         | _ ->
             fail number "expected group NAME DOCUMENTATION, subgroup PARENT NAME DOCUMENTATION, theory GROUP PATH, record_theory GROUP PATH, or registers PATTERN GROUP, separated by tabs") in
  rows 1 [] [] [] lines

let load path =
  let channel = open_in path in
  let lines = Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read lines =
      match input_line channel with
      | line -> read (line :: lines)
      | exception End_of_file -> List.rev lines in
    read []) in
  parse ~file:path lines

let assign table registers =
  let used_rules = Hashtbl.create 64 and used_groups = Hashtbl.create 16 in
  let unmatched = ref [] in
  let assigned = List.filter_map (fun register ->
    match List.find_opt (fun rule -> matches rule.pattern register) table.rules with
    | Some rule ->
        Hashtbl.replace used_rules rule.pattern ();
        Option.iter (fun group ->
            List.iter (fun owner -> Hashtbl.replace used_groups owner.name ()) (path group)) rule.group;
        Some (register, rule.group)
    | None -> unmatched := register :: !unmatched; None) registers in
  let problems =
    List.map (fun register -> "the register " ^ register ^ " matches no rule") (List.rev !unmatched)
    @ List.filter_map (fun rule ->
        if Hashtbl.mem used_rules rule.pattern then None
        else Some (rule.row ^ ": the pattern " ^ rule.pattern ^ " is the first match of no register"))
        table.rules
    @ List.filter_map (fun group ->
        if Hashtbl.mem used_groups group.name then None
        else Some ("the group " ^ group.name ^ " has no register"))
        table.groups in
  if problems <> [] then
    failwith ("the table of register groups does not divide the model's registers:\n  "
              ^ String.concat "\n  " problems);
  assigned
