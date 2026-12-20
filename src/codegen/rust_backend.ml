[@@@warning "+4"]

type settings = {forbid_clones : bool}
let defaults = {forbid_clones = false}
let settings options =
  (* Any other option is refused. *)
  let problems = List.filter_map (fun (name, value) -> match[@warning "-4"] name, value with
      | "forbid_clones", Graded_wire.Json.Bool _ -> None
      | "forbid_clones", _ -> Some (Problem.make Problem.Option "the Rust option forbid_clones takes a Boolean")
      | name, _ -> Some (Problem.make Problem.Option ("unknown Rust option " ^ name))) options in
  if problems <> [] then Error problems
  else Ok {forbid_clones = List.mem ("forbid_clones", Graded_wire.Json.Bool true) options}
let camel name = String.split_on_char '_' (Layout.snake_case name) |> List.map String.capitalize_ascii |> String.concat ""
let reserved = ["as"; "async"; "await"; "break"; "const"; "continue"; "crate"; "dyn"; "else";
  "enum"; "extern"; "false"; "fn"; "for"; "gen"; "if"; "impl"; "in"; "let"; "loop";
  "match"; "mod"; "move"; "mut"; "pub"; "ref"; "return"; "self"; "Self"; "static";
  "struct"; "super"; "trait"; "true"; "type"; "unsafe"; "use"; "where"; "while";
  "abstract"; "become"; "box"; "do"; "final"; "macro"; "override"; "priv"; "try";
  "typeof"; "unsized"; "virtual"; "yield"]
let identifier text = text <> "" && text <> "_" &&
  (match text.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' -> true | _ -> false) &&
  String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) text
let policy = {Layout.default_name = (fun source ->
    let name = Layout.snake_case (Layout.basename source) in
    (* A kernel type shape: only a function type's own head is read. *)
    if (match[@warning "-4"] Graded.Kernel.type_of source with
        | Graded.Kernel.Type_application (symbol, _, _) -> not (Graded.Kernel.symbol_equal symbol Graded.Syntax.function_symbol)
        | _ -> true)
    then String.uppercase_ascii name else name);
  constant_name = (fun source -> String.uppercase_ascii (Layout.snake_case (Layout.basename source)));
  identifier; module_identifier = identifier; module_name = Layout.snake_case; reserved; crate_visibility = true;
  file = (fun path -> String.ends_with ~suffix:".rs" path)}
let default_file = "lib.rs"
let documentation_destination destination = {Doc_ir.name = Layout.qualified ~separator:"::" destination; uri = None}
(* Each library crate [lib<name>.rlib] of a directory, as the crate [name],
   the first directory naming it taking precedence, and every directory
   searched for the crates those depend on. *)
let crates includes =
  let libraries directory =
    Sys.readdir directory |> Array.to_list |> List.sort String.compare |> List.filter_map (fun file ->
        if String.starts_with ~prefix:"lib" file && Filename.check_suffix file ".rlib" then
          Some (Filename.chop_suffix (String.sub file 3 (String.length file - 3)) ".rlib", Filename.concat directory file)
        else None) in
  let named = List.fold_left (fun named directory ->
      List.fold_left (fun named (crate, path) -> if List.mem_assoc crate named then named else (crate, path) :: named)
        named (libraries directory)) [] includes in
  List.concat_map (fun directory -> ["-L"; "dependency=" ^ directory]) includes
  @ List.concat_map (fun (crate, path) -> ["--extern"; crate ^ "=" ^ path]) (List.rev named)
let runtime_directories ~sdk:_ =
  (* The Rust runtime is a Cargo crate, which the SDK does not build. *)
  []
let build _ ~directory ~includes ~edition artifacts =
  match crates includes with
  | exception Sys_error message -> Error [Problem.make Problem.Build ("cannot read an include directory: " ^ message)]
  | crates -> match edition with
  | Some "2024" ->
      Ok (List.filter (fun artifact -> artifact.Native.role = Native.Source) artifacts |> List.mapi (fun index (artifact : Native.artifact) ->
          {Native.description = "Rust compilation of " ^ artifact.path;
           (* Generated code compiles without warnings, so a warning is a
              failed validation. An item the crate does not use (dead_code)
              is the profile's choice of visibility, not a defect of the
              generated code. *)
           arguments = ["--edition=2024"; "--crate-type=lib"; "--emit=metadata"; "-D"; "warnings"; "-A"; "dead_code";
             "--crate-name"; "graded_unit_" ^ string_of_int index] @ crates @ [
             "--out-dir"; Filename.concat directory ".graded-build"; Filename.concat directory artifact.path]}))
  | _ -> Error [Problem.make Problem.Edition "this Rust generator requires its edition-2024 compatibility profile"]
