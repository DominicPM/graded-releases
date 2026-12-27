let identifier name = `Assoc ["_type", `String "AST.Identifier"; "value", `String name]
let boolean value = `Assoc ["_type", `String "AST.Bool"; "value", `Bool value]
let integer value = `Assoc ["_type", `String "AST.Integer"; "value", `Int value]
let binary op left right =
  `Assoc ["_type", `String "AST.BinaryOp"; "op", `String op; "left", left; "right", right]
let field =
  `Assoc ["_type", `String "Types.Field";
    "value", `Assoc ["name", `String "ID_REGISTER"; "field", `String "Flag"]]

let load constraint_ =
  let source = `Assoc [
    "_meta", `Assoc ["version", `Assoc ["ref", `String "test"]];
    "parameters", `List [];
    "constraints", `List [constraint_]] in
  let path = Filename.temp_file "graded-feature-constraint" ".json" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    Yojson.Safe.to_file path source;
    Feature_constraints.load ~known:(fun name -> name = "FEAT_A" || name = "FEAT_B") path)

(* A consequence over many features that always holds is recognised without
   trying each of its 2^48 assignments. *)
let wide_consequence () =
  let features = List.init 48 (fun index -> identifier (Printf.sprintf "FEAT_%d" index)) in
  let all = List.fold_left (binary "&&") (List.hd features) (List.tl features) in
  let field = binary ">=" field (integer 1) in
  let source = `Assoc [
    "_meta", `Assoc ["version", `Assoc ["ref", `String "test"]];
    "parameters", `List [];
    "constraints", `List [binary "==>" all (binary "&&" (List.hd features) field)]] in
  let path = Filename.temp_file "graded-feature-constraint" ".json" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    Yojson.Safe.to_file path source;
    match (Feature_constraints.load ~known:(String.starts_with ~prefix:"FEAT_") path).global with
    | [Implementation {consequence = None; _}] -> ()
    | _ -> failwith "a valid consequence over many features was kept")

let reject constraint_ =
  match load constraint_ with
  | exception Failure message when String.starts_with ~prefix:"Features.json:" message -> ()
  | exception exn -> raise exn
  | _ -> failwith "an invalid feature constraint was accepted"

let () =
  let a = identifier "FEAT_A" and b = identifier "FEAT_B" in
  (match (load (binary "==>" a b)).Feature_constraints.global with
   | [Features (Implies (Feature "FEAT_A", Feature "FEAT_B"))] -> ()
   | _ -> failwith "the feature implication was not retained");
  let comparison = binary ">=" field (integer 1) in
  (match (load (binary "==>" a comparison)).Feature_constraints.global with
   | [Implementation {consequence = None; _}] -> ()
   | _ -> failwith "the field comparison was not retained, or a constraint on features alone was found in it");
  (match (load (binary "==>" a (binary "&&" b comparison))).Feature_constraints.global with
   | [Implementation {consequence = Some (Implies (Feature "FEAT_A", Feature "FEAT_B")); _}] -> ()
   | _ -> failwith "the consequence for features alone of a mixed constraint was not kept");
  (match (load (binary "==>" (binary "||" a comparison) b)).Feature_constraints.global with
   | [Implementation {consequence = Some (Implies (Feature "FEAT_A", Feature "FEAT_B")); _}] -> ()
   | _ -> failwith "an operand that a field comparison weakens was not weakened soundly");
  (match (load (binary "==>" (binary "&&" a comparison) b)).Feature_constraints.global with
   | [Implementation {consequence = None; _}] -> ()
   | _ -> failwith "a premise that a field comparison strengthens was dropped unsoundly");
  (match (load (binary "<=>" a comparison)).Feature_constraints.global with
   | [Implementation {consequence = None; _}] -> ()
   | _ -> failwith "an equivalence with a field comparison implies nothing of features");
  wide_consequence ();
  let path = `Assoc ["_type", `String "AST.DotAtom";
    "values", `List [identifier "DEVICE"; identifier "REGISTER"; identifier "FIELD"]] in
  let unsigned = `Assoc ["_type", `String "AST.Function"; "name", `String "UInt";
    "parameters", `List []; "arguments", `List [path]] in
  (match (load (binary ">=" unsigned (integer 1))).Feature_constraints.global with
   | [Implementation _] -> ()
   | _ -> failwith "the named field path was not retained");
  reject (identifier "FEAT_MISSING");
  reject (binary "&&" comparison (identifier "FEAT_MISSING"));
  reject (binary "XOR" a b);
  reject (binary "&&" comparison (binary "XOR" a b));
  reject (binary ">=" a (integer 1));
  reject (binary "&&" comparison (integer 1));
  reject (`Assoc ["_type", `String "AST.UnaryOp"; "op", `String "~"; "expr", boolean true]);
  reject (`Assoc ["_type", `String "Types.Field"; "value", `Assoc ["name", `String "R"]]);
  reject (`Assoc ["_type", `String "AST.Mystery"]);
  if Array.length Sys.argv = 3 then begin
    let rows = Feature_table.load Sys.argv.(2) in
    let known name = List.exists (fun (row : Feature_table.row) -> row.arm = name) rows in
    let file = Feature_constraints.load ~known Sys.argv.(1) in
    let constraints = List.concat_map (fun (p : Feature_constraints.parameter) -> p.constraints) file.parameters @ file.global in
    Printf.printf "validated %d parameters and %d nontrivial constraints\n" (List.length file.parameters) (List.length constraints)
  end else if Array.length Sys.argv <> 1 then failwith "expected an optional Features.json and feature table"
