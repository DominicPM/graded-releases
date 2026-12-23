[@@@warning "+4"]

type settings = {step : string list option; step_inline : bool; forbid_clones : bool; term_codec : bool;
                 equation_table : bool; persistent_arrays : bool; linear_roots : string list}
let defaults = {step = None; step_inline = false; forbid_clones = false; term_codec = false;
                equation_table = false; persistent_arrays = false; linear_roots = []}
let reserved = ["and"; "as"; "asr"; "assert"; "begin"; "class"; "constraint"; "do"; "done"; "downto";
  "else"; "end"; "exception"; "external"; "false"; "for"; "fun"; "function"; "functor";
  "if"; "in"; "include"; "inherit"; "initializer"; "land"; "lazy"; "let"; "lor"; "lsl"; "lsr"; "lxor"; "match"; "method";
  "mod"; "module"; "mutable"; "new"; "nonrec"; "object"; "of"; "open"; "or"; "private";
  "rec"; "sig"; "struct"; "then"; "to"; "true"; "try"; "type"; "val"; "virtual";
  "when"; "while"; "with"; "effect"; "perform"; "continue"; "Stdlib"]
let stdlib_values = ["fst"; "snd"; "not"; "string_of_int"]
let identifier text = text <> "" && text <> "_" &&
  (match text.[0] with 'a' .. 'z' | '_' -> true | _ -> false) &&
  String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) text
let module_identifier text = text <> "" &&
  (match text.[0] with 'A' .. 'Z' -> true | _ -> false) &&
  String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) text
let settings options =
  let step = ref None and step_inline = ref None and forbid_clones = ref None and term_codec = ref None
  and equation_table = ref None and arrays = ref None and linear_roots = ref None in
  let problems = List.filter_map (fun (name, value) ->
      let refuse message = Some (Problem.make Problem.Option message) in
      (* Any other option is refused. *)
      match[@warning "-4"] name, value with
      | "forbid_clones", Graded_wire.Json.Bool forbid when !forbid_clones = None -> forbid_clones := Some forbid; None
      | "forbid_clones", _ -> refuse "the OCaml option forbid_clones takes one Boolean"
      | "linear_roots", Graded_wire.Json.Array roots when !linear_roots = None ->
          let names = List.filter_map (function Graded_wire.Json.String name when name <> "" -> Some name
                                            | _ -> None) roots in
          if names = [] || List.length (List.sort_uniq String.compare names) <> List.length roots then
            refuse "linear_roots needs distinct, nonempty source names"
          else (linear_roots := Some names; None)
      | "linear_roots", _ -> refuse "linear_roots takes one list of source names"
      | "term_codec", Graded_wire.Json.Bool codec when !term_codec = None -> term_codec := Some codec; None
      | "term_codec", _ -> refuse "the OCaml option term_codec takes one Boolean"
      | "equation_table", Graded_wire.Json.Bool table when !equation_table = None -> equation_table := Some table; None
      | "equation_table", _ -> refuse "the OCaml option equation_table takes one Boolean"
      | "arrays", Graded_wire.Json.String "persistent" when !arrays = None -> arrays := Some (); None
      | "arrays", _ -> refuse "the OCaml option arrays takes one representation, \"persistent\""
      | "step", Graded_wire.Json.Array components when !step = None ->
          let path = List.filter_map (function Graded_wire.Json.String name -> Some name | _ -> None) components in
          (match List.rev path with
           | value :: (_ :: _ as modules)
             when List.length path = List.length components && identifier value && not (List.mem value reserved)
                  && List.for_all module_identifier modules -> step := Some path; None
           | _ -> refuse "the OCaml option step takes an absolute value path, for example [\"Control\", \"step\"]")
      | "step", _ -> refuse "the OCaml option step takes one absolute value path"
      | "step_inline", Graded_wire.Json.String contract when !step_inline = None && contract = Ocaml_step.contract ->
          step_inline := Some true; None
      | "step_inline", _ ->
          refuse ("the OCaml option step_inline takes the name of the step's contract, \"" ^ Ocaml_step.contract ^ "\"")
      | name, _ -> refuse ("unknown OCaml option " ^ name)) options in
  let problems = problems @ (if Option.is_some !arrays && Option.is_some !linear_roots then
      [Problem.make Problem.Option "linear_roots requires array ownership analysis"]
    else []) @ (if Option.is_some !step_inline && Option.is_none !step then
      [Problem.make Problem.Option "the OCaml option step_inline needs the option step, whose module keeps the contract"]
    else []) @ (if Option.is_some !arrays && !forbid_clones = Some true then
      [Problem.make Problem.Option
         "the OCaml options arrays = \"persistent\" and forbid_clones exclude each other: no persistent array is copied to be updated"]
    else []) @ (if !term_codec = Some true && !equation_table = Some true then
      [Problem.make Problem.Option
         "the OCaml options term_codec and equation_table exclude each other: the codecs already record the table"]
    else []) in
  if problems = [] then Ok {step = !step; step_inline = Option.is_some !step_inline;
                            forbid_clones = Option.value ~default:false !forbid_clones;
                            term_codec = Option.value ~default:false !term_codec;
                            equation_table = Option.value ~default:false !equation_table;
                            persistent_arrays = Option.is_some !arrays;
                            linear_roots = Option.value ~default:[] !linear_roots}
  else Error problems
let policy = {Layout.default_name = (fun source -> Layout.snake_case (Layout.basename source));
  constant_name = (fun source -> Layout.snake_case (Layout.basename source));
  identifier; module_identifier; module_name = String.capitalize_ascii; reserved; crate_visibility = false;
  file = (fun path -> String.ends_with ~suffix:".ml" path &&
    let name = String.capitalize_ascii (Filename.remove_extension (Filename.basename path)) in
    module_identifier name && not (List.mem name reserved))}
let default_file = "graded.ml"
let documentation_destination (destination : Layout.destination) =
  let unit = String.capitalize_ascii (Filename.remove_extension (Filename.basename destination.file)) in
  {Doc_ir.name = unit ^ "." ^ Layout.qualified ~separator:"." destination; uri = None}
let runtime_directories ~sdk = [Filename.concat sdk "sdk"]
let build _ ~directory ~includes ~edition artifacts =
  if Option.is_some edition then Error [Problem.make Problem.Edition "OCaml does not accept a Rust-style edition selection"] else
  let interfaces = List.filter (fun artifact -> artifact.Native.role = Native.Interface) artifacts in
  let sources = List.filter (fun artifact -> artifact.Native.role = Native.Source) artifacts in
  let command extension artifact =
    let unit = Filename.remove_extension (Filename.basename artifact.Native.path) in
    let output = Filename.concat directory (".graded-build/" ^ unit ^ extension) in
    {Native.description = "OCaml compilation of " ^ artifact.path;
     arguments = ["-I"; Filename.concat directory ".graded-build"] @ List.concat_map (fun searched -> ["-I"; searched]) includes
                 (* Generated code compiles without the warnings the
                    repository's own OCaml is built with, so such a warning
                    is a failed validation. A value the interface does not
                    export (warning 32) is the profile's choice of
                    visibility, not a defect of the generated code. *)
                 @ ["-w"; "+a-4-9-32-40-41-42-44-45"; "-warn-error"; "+a"; "-c"; "-o"; output; Filename.concat directory artifact.path]} in
  let units = List.map (fun artifact -> String.lowercase_ascii (Filename.remove_extension (Filename.basename artifact.Native.path))) sources in
  if List.length units <> List.length (List.sort_uniq String.compare units) then
    Error [Problem.make Problem.BuildUnits "independent OCaml units must have distinct module basenames"]
  else Ok (List.map (command ".cmi") interfaces @ List.map (command ".cmo") sources)
