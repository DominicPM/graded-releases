(* The command line of the Menhir-to-Graded generator. *)

let usage =
  "menhir_to_graded --cmly FILE --token-table FILE --type-table FILE [--nonterminal-table FILE] --library FILE... \
   --output-directory DIR --theory-prefix PATH --source PHRASE"

(* A directory and its parents, made where missing. One made meanwhile by
   another process is as good; a file in the way is refused. *)
let rec make_directory directory =
  if not (Sys.file_exists directory) then (
    make_directory (Filename.dirname directory);
    try Sys.mkdir directory 0o755 with Sys_error _ when Sys.file_exists directory -> ());
  if not (Sys.is_directory directory) then failwith (directory ^ " is not a directory")

let () =
  let cmly = ref "" and token_table = ref "" and type_table = ref "" and libraries = ref [] in
  let nonterminal_table = ref "" and output = ref "" and prefix = ref "" and source = ref "" in
  Arg.parse
    [
      ("--cmly", Arg.Set_string cmly, "FILE the .cmly file Menhir wrote for the grammar");
      ("--token-table", Arg.Set_string token_table, "FILE the token table");
      ("--type-table", Arg.Set_string type_table, "FILE the type table");
      ("--nonterminal-table", Arg.Set_string nonterminal_table, "FILE the nonterminal table, if any");
      ("--library", Arg.String (fun file -> libraries := !libraries @ [ file ]), "FILE a library table (repeatable)");
      ("--output-directory", Arg.Set_string output, "DIR where the theories are written");
      ("--theory-prefix", Arg.Set_string prefix, "PATH the theory path, such as Language.OCaml.Source");
      ("--source", Arg.Set_string source, "PHRASE the grammar, as the documentation names it");
    ]
    (fun extra -> raise (Arg.Bad ("unexpected argument " ^ extra)))
    usage;
  if List.exists (fun r -> !r = "") [ cmly; token_table; type_table; output; prefix; source ] || !libraries = [] then (
    prerr_endline usage;
    exit 2);
  (* The theories replace their predecessors together, or not at all. *)
  let staged = Staged_output.create () in
  try
    Fun.protect ~finally:(fun () -> Staged_output.abandon staged) @@ fun () ->
    let model = Model.read !cmly in
    let terminals = Terminals.make model (Token_table.load !token_table) in
    let library = Library.load !libraries in
    let payloads =
      List.filter_map
        (fun (t : Terminals.terminal) -> if t.token then Option.map (fun p -> (t.row.token, p)) t.payload else None)
        terminals
    in
    let arguments, owners = Payload_types.arguments (Payload_types.load !type_table) payloads in
    let table = if !nonterminal_table = "" then [] else Naming.load !nonterminal_table in
    let nonterminals = Naming.nonterminals model ~token:(Terminals.constructor_of_name terminals) ~table in
    let codes = Codes.make model terminals in
    let provenance = { Theory_text.prefix = !prefix; source = !source } in
    let theories =
      [
        ("Tokens.grd", Tokens_theory.theory terminals ~arguments ~owners provenance);
        ("Grammar.grd", Grammar_theory.theory library model terminals codes ~nonterminals ~arguments provenance);
        ("Decoding.grd", Grammar_theory.decoding_theory library terminals codes ~nonterminals provenance);
      ]
      @ Automaton_theory.theories library model terminals codes ~nonterminals provenance
    in
    List.iter (fun (file, text) ->
        let path = Filename.concat !output file in
        make_directory (Filename.dirname path);
        Staged_output.write staged path text) theories;
    Staged_output.commit staged;
    Printf.printf "%d terminals; %d nonterminals; %d productions; %d states; %d theories of %d bytes\n"
      (List.length terminals) (Array.length model.nonterminals) (Array.length model.productions)
      (Array.length model.states) (List.length theories)
      (List.fold_left (fun total (_, text) -> total + String.length text) 0 theories)
  with Failure message | Sys_error message ->
    prerr_endline ("menhir_to_graded: " ^ message);
    exit 1
