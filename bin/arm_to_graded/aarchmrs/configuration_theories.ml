open Feature_table
module C = Feature_constraints

let last_component prefix =
  match String.rindex_opt prefix '.' with
  | Some i -> String.sub prefix (i + 1) (String.length prefix - i - 1)
  | None -> prefix

let version_number name =
  try Scanf.sscanf name "v%dAp%d%!" (fun major minor -> Some (major, minor)) with Scanf.Scan_failure _ | End_of_file | Failure _ -> None

let technology_number name =
  try Scanf.sscanf name "vFATAp%d%!" (fun n -> Some n) with Scanf.Scan_failure _ | End_of_file | Failure _ -> None

(* How the documentation names a version: Armv8.2 (`v8Ap2`). *)
let version_title name =
  match version_number name, technology_number name with
  | Some (major, minor), _ -> Printf.sprintf "Armv%d.%d (`%s`)" major minor name
  | None, Some _ -> Printf.sprintf "the Future Architecture Technology version `%s`" name
  | None, None -> Printf.sprintf "`%s`" name

let is_version row = version_number row.arm <> None || technology_number row.arm <> None

let accessor row = "implements_" ^ row.graded

let record_type group = group ^ "_features"

(* The version whose group a version-named group is. *)
let group_version rows group = List.find_opt (fun row -> is_version row && row.graded = group) rows

let group_summary rows group =
  match group with
  | "versions" -> "The architecture versions that an implementation conforms to."
  | "unversioned" -> "The features that require no particular architecture version."
  | _ -> (
      match group_version rows group with
      | Some version -> Printf.sprintf "The features that %s permits and no earlier version does." (version_title version.arm)
      | None -> Printf.sprintf "The features of the group %s." group)

let feature_summary ~release row =
  if is_version row then Printf.sprintf "Whether the implementation conforms to %s." (version_title row.arm)
  else
    let described =
      match row.description with
      | Some phrase -> Printf.sprintf "Whether `%s` is implemented: %s." row.arm phrase
      | None -> Printf.sprintf "Whether `%s` is implemented." row.arm
    in
    if row.source = "Sail 9.4" then
      described ^ Printf.sprintf " Features.json %s no longer lists it; the Sail Armv9.4-A model does." release
    else described

(* Wrap documentation text at 76 columns after the given indentation. *)
let doc ~indent text =
  let width = 76 - String.length indent in
  let words = String.split_on_char ' ' text in
  let lines, current =
    List.fold_left
      (fun (lines, current) word ->
        if current = "" then (lines, word)
        else if String.length current + 1 + String.length word > width then (current :: lines, word)
        else (lines, current ^ " " ^ word))
      ([], "") words
  in
  let lines = List.rev (if current = "" then lines else current :: lines) in
  String.concat "" (List.map (fun line -> indent ^ "/// " ^ line ^ "\n") lines)

let paragraphs ~indent texts = String.concat (indent ^ "///\n") (List.map (doc ~indent) texts)

let rows_of rows group = List.filter (fun row -> row.group = group) rows

let record ~release rows group =
  let members = rows_of rows group in
  let count = List.length members in
  let fields =
    List.mapi
      (fun i row -> doc ~indent:"  " (feature_summary ~release row) ^ Printf.sprintf "  %s : bool%s\n" row.graded (if i < count - 1 then "," else ""))
      members
  in
  doc ~indent:"" (group_summary rows group) ^ Printf.sprintf "structure %s =\n" (record_type group) ^ String.concat "" fields

let utf8_length text =
  let n = ref 0 in
  String.iter (fun c -> if Char.code c land 0xC0 <> 0x80 then incr n) text;
  !n

let features_theory ~prefix ~release rows =
  let groups = Feature_table.groups rows in
  let header =
    paragraphs ~indent:""
      [ "The architecture features and versions of an Arm implementation.";
        "An implementation is described by the features it implements, such as `FEAT_LSE` and `FEAT_SVE`, and the \
         architecture versions it conforms to, from Armv8.0 to Armv9.8 and the Future Architecture Technology \
         versions. The record [`features`] holds one Boolean for each, read through its accessor, such as \
         [`implements_lse`] or [`implements_armv8p1`]. The features are those of Arm's machine-readable \
         architecture, release " ^ release ^ ", together with those that the Sail Armv9.4-A model declares and \
         that release no longer lists.";
        "The features are grouped by the earliest architecture version that permits them: when Features.json \
         states `FEAT_X ==> vNApM`, implementing the feature requires that version, and the feature is in its \
         group. The group is not the version that makes a feature mandatory. `FEAT_LSE` is permitted from \
         Armv8.0 and mandatory from Armv8.1, so it is in the Armv8.0 group, and `FEAT_BF16` is in the Armv8.2 \
         group. Mandatory features and every other dependency are constraints of [`theory@" ^ prefix
        ^ ".Constraints`]. Each group is a record of its own in `Fields`; the accessors read the features from \
           them.";
        "This theory is generated from Features.json and the feature table of the Arm model by \
         bin/arm_to_graded/aarchmrs." ]
  in
  let records = String.concat "\n" (List.map (record ~release rows) groups) in
  let top_fields =
    List.mapi
      (fun i group ->
        doc ~indent:"  " (group_summary rows group)
        ^ Printf.sprintf "  %s : Fields.%s%s\n" (record_type group) (record_type group) (if i < List.length groups - 1 then "," else ""))
      groups
  in
  let accessors =
    List.map
      (fun row ->
        doc ~indent:"" (feature_summary ~release row)
        ^
        let equation = Printf.sprintf "%s features =" (accessor row) in
        let body = Printf.sprintf "Fields.%s (%s features)" row.graded (record_type row.group) in
        let separator = if 2 + utf8_length equation + 1 + utf8_length body <= 100 then " " else "\n    " in
        Printf.sprintf "def %s : features → bool where\n  %s%s%s\n" (accessor row) equation separator body)
      rows
  in
  String.concat ""
    [ header; Printf.sprintf "theory %s.Features where\n\nopen import Data.Boolean.Basic\n\n" prefix;
      "namespace Fields where\n\n"; records; "\nend\n\n";
      doc ~indent:"" "The features and architecture versions of an implementation, one Boolean each, grouped by the earliest version that permits them.";
      "structure features =\n"; String.concat "" top_fields; "\n";
      String.concat "\n" accessors ]

let find_row rows name =
  match List.find_opt (fun row -> row.arm = name) rows with
  | Some row -> row
  | None -> failwith (Printf.sprintf "the feature %s is not in the feature table" name)

(* Feature expressions as Graded propositions. A chain of conjunctions or
   disjunctions is one parenthesised group, since both connectives are
   associative; every other connective is parenthesised. A group that would
   pass 100 columns is broken after its connectives, one operand to a line. *)
let rec operands symbol e =
  match symbol, e with
  | "∧", C.And (l, r) | "∨", C.Or (l, r) -> operands symbol l @ operands symbol r
  | _ -> [ e ]

let shape = function
  | C.And _ as e -> Some ("∧", operands "∧" e)
  | C.Or _ as e -> Some ("∨", operands "∨" e)
  | C.Implies (l, r) -> Some ("⇒", [ l; r ])
  | C.Equivalent (l, r) -> Some ("⇔", [ l; r ])
  | C.Feature _ | C.Constant _ | C.Not _ -> None

let rec flat rows e =
  match e, shape e with
  | C.Feature name, _ -> Printf.sprintf "%s features = True" (accessor (find_row rows name))
  | C.Constant true, _ -> "⊤"
  | C.Constant false, _ -> "⊥"
  | C.Not (C.Feature name), _ -> Printf.sprintf "%s features = False" (accessor (find_row rows name))
  | C.Not operand, _ -> "¬" ^ flat rows operand
  | _, Some (symbol, parts) -> "(" ^ String.concat (" " ^ symbol ^ " ") (List.map (flat rows) parts) ^ ")"
  | _, None -> assert false

(* [reserve] is the width of the text that follows the expression on its last
   line: closing parentheses and a connective. *)
let rec laid rows ~column ~reserve e =
  let text = flat rows e in
  if column + utf8_length text + reserve <= 100 then text
  else
    match e, shape e with
    | C.Not operand, _ -> "¬" ^ laid rows ~column:(column + 1) ~reserve operand
    | _, Some (symbol, parts) ->
        let inner = column + 1 in
        let last = List.length parts - 1 in
        let part i e = laid rows ~column:inner ~reserve:(if i = last then reserve + 1 else 2) e in
        "(" ^ String.concat (" " ^ symbol ^ "\n" ^ String.make inner ' ') (List.mapi part parts) ^ ")"
    | _, None -> text

let laid_list rows ~column expressions =
  let last = List.length expressions - 1 in
  List.mapi (fun i e -> laid rows ~column ~reserve:(if last = 0 then 0 else if i = last then 1 else 2) e) expressions

(* The constraints on features and versions: those that mention nothing else,
   and what each constraint that also compares fields implies of them. *)
let feature_expressions constraints = List.filter_map (function
    | C.Features e -> Some e | C.Implementation {consequence; _} -> consequence) constraints

let field_constraints constraints = List.filter (function C.Features _ -> false | C.Implementation _ -> true) constraints

let counts (file : C.file) =
  let all = List.concat_map (fun (p : C.parameter) -> p.constraints) file.parameters @ file.global in
  let seen = Hashtbl.create 2048 in
  let features =
    List.fold_left (fun n e -> if Hashtbl.mem seen e then n else (Hashtbl.replace seen e (); n + 1)) 0 (feature_expressions all)
  in
  (features, List.length (field_constraints all))

let conjunction rows ~column expressions =
  let indent = String.make column ' ' in
  let items = laid_list rows ~column expressions in
  match items with
  | [] -> "⊤"
  | [ only ] -> only
  | _ -> "(" ^ String.concat (" ∧\n" ^ indent) items ^ ")"

let predicate_name group = Printf.sprintf "valid_%s" (record_type group)

let constraints_theory ~prefix rows (file : C.file) =
  let seen = Hashtbl.create 2048 in
  let fresh e = if Hashtbl.mem seen e then false else (Hashtbl.replace seen e (); true) in
  let by_group = Hashtbl.create 32 in
  List.iter
    (fun (p : C.parameter) ->
      let row = find_row rows p.name in
      let mine = List.filter fresh (feature_expressions p.constraints) in
      let earlier = Option.value ~default:[] (Hashtbl.find_opt by_group row.group) in
      Hashtbl.replace by_group row.group (earlier @ mine))
    file.parameters;
  let global = List.filter fresh (feature_expressions file.global) in
  let groups = List.filter (fun group -> Hashtbl.mem by_group group && Hashtbl.find by_group group <> []) (Feature_table.groups rows) in
  let predicate group =
    let subject =
      match group with
      | "versions" -> "the architecture versions"
      | "unversioned" -> "the features that require no particular version"
      | _ -> (
          match group_version rows group with
          | Some version -> Printf.sprintf "the features that %s permits and no earlier version does" (version_title version.arm)
          | None -> "the features of the group " ^ group)
    in
    let name = predicate_name group in
    doc ~indent:"" (Printf.sprintf "The constraints that Features.json states for %s." subject)
    ^ Printf.sprintf "def %s : features → prop where\n  %s features =\n    %s\n" name name
        (conjunction rows ~column:5 (Hashtbl.find by_group group))
  in
  let header =
    paragraphs ~indent:""
      [ "The constraints that every Arm implementation satisfies among its features and architecture versions.";
        "Arm's Features.json, release " ^ file.release ^ ", states for every feature and version the dependencies \
         of an implementation: implementing a feature may require an architecture version or other features, and \
         a version may make a feature mandatory or exclude it. [`valid_features`] is the conjunction of every such \
         constraint that mentions features and versions alone, as Features.json states it. The constraints \
         that also compare fields of ID registers describe the implementation rather than its features; what \
         each implies of features and versions alone, whatever the fields are, is part of [`valid_features`] \
         too. The \
         constraints are grouped by the feature that states them, each distinct constraint once. A feature that \
         the Sail model declares and Features.json no longer lists is constrained only where another feature's \
         constraint mentions it.";
        "This theory is generated from Features.json and the feature table of the Arm model by \
         bin/arm_to_graded/aarchmrs." ]
  in
  let parts = List.map (fun group -> Printf.sprintf "%s features" (predicate_name group)) groups in
  let global_parts =
    let after = List.length parts in
    let last = after + List.length global - 1 in
    List.mapi (fun i e -> laid rows ~column:5 ~reserve:(if last = 0 then 0 else if i + after = last then 1 else 2) e) global
  in
  let body =
    match parts @ global_parts with
    | [] -> "⊤"
    | [ only ] -> only
    | all -> "(" ^ String.concat " ∧\n     " all ^ ")"
  in
  String.concat ""
    [ header; Printf.sprintf "theory %s.Constraints where\n\nopen import Data.Boolean.Basic\nopen import %s.Features\n\n" prefix prefix;
      String.concat "\n" (List.map predicate groups); "\n";
      doc ~indent:"" "The feature constraints of Features.json: a combination of features and versions that an Arm implementation can have.";
      Printf.sprintf "def valid_features : features → prop where\n  valid_features features =\n    %s\n" body ]

let umbrella_theory ~prefix =
  let last = last_component prefix in
  String.concat ""
    [ "/// The configuration of an Arm implementation: its features and\n";
      "/// architecture versions, and the constraints among them.\n";
      Printf.sprintf "///\n/// - [`theory@%s.Constraints`]: the constraints of Features.json.\n" prefix;
      Printf.sprintf "/// - [`theory@%s.Features`]: the features and versions.\n" prefix;
      Printf.sprintf "theory %s.%s where\n\n" prefix last;
      Printf.sprintf "import %s.Constraints public\nimport %s.Features public\n" prefix prefix ]
