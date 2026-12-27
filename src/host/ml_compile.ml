(** The generated driver registers typed remote proof methods. Returned values
    remain service references and pass through host-side proof finalisation. *)
open Graded

module Names = Map.Make (String)

type module_ = { name : Ident.t; interface : Source.range; implementation : Source.range; visible : Ident.t list; scope : Namespace.t }

type binding = { name : Ident.t; module_name : Ident.t; value : string; origin : Source.range }

type command = Module of module_ | Method of binding

type quotation = { id : int; stage : int; module_name : Ident.t; syntax : Ocaml_fragment.quotation }

type config = { compiler : string; includes : string list; archives : string list; dllpaths : string list }

type artifact = {
  directory : string;
  executable : string;
  warnings : Diagnostic.t list;
  quotations : quotation list;
  mutable closed : bool;
}

let program artifact =
  if artifact.closed then invalid_arg "compiled OCaml artifact is closed";
  artifact.executable

let warnings artifact = artifact.warnings

let quotations artifact = artifact.quotations

let close artifact =
  if not artifact.closed then (
    artifact.closed <- true;
    (try Sys.readdir artifact.directory |> Array.iter (fun name ->
         try Sys.remove (Filename.concat artifact.directory name) with Sys_error _ -> ()) with Sys_error _ -> ());
    try Unix.rmdir artifact.directory with Unix.Unix_error _ -> ())

(* The compiler that built the SDK, which its build records beside it;
   failing that, whatever ocamlc PATH offers. Only the SDK's own compiler
   can compile against its interfaces, and a machine often has another: a
   package manager's, or another switch's. *)
let recorded_compiler directory =
  let recorded = Filename.concat (Filename.concat directory "sdk") "ocamlc.path" in
  match In_channel.with_open_bin recorded In_channel.input_all with
  | contents when String.trim contents <> "" -> String.trim contents
  | _ | exception Sys_error _ -> "ocamlc"

let development ?compiler ~directory () =
  let at = Filename.concat directory in
  let compiler = match compiler with Some program -> program | None -> recorded_compiler directory in
  {compiler;
   includes = ["+unix"; at "sdk"; at "core/.graded_core.objs/byte"; at "trusted/.graded_trusted.objs/byte"; at ".graded.objs/byte";
               at "wire/.graded_wire.objs/byte"; at "worker/.graded_worker.objs/byte"];
   (* The archives of the alias [sdk] in src/sdk/dune, in link order. *)
   archives = ["unix.cma"; at "sdk/cmarkit.cma"; at "sdk/zarith.cma";
               at "sdk/graded_solver_control.cma"; at "sdk/graded_exact.cma"; at "sdk/graded_lp.cma"; at "sdk/graded_solvers.cma";
               at "core/graded_core.cma"; at "wire/graded_wire.cma"; at "trusted/graded_trusted.cma";
               at "graded.cma"; at "worker/graded_worker.cma"];
   dllpaths = [at "sdk"]}

type namespace = Leaf of int | Branch of namespace Names.t

let insert tree components index =
  let rec add tree = function
    | [] -> if Names.is_empty tree then Leaf index else Refusal.refuse "an OCaml module cannot also be a namespace"
    | name :: rest ->
        let children = match Names.find_opt name tree with
          | Some (Leaf previous) when rest = [] && previous = index -> Names.empty
          | None -> Names.empty
          | Some (Branch children) -> children
          | Some (Leaf _) -> Refusal.refuse ("duplicate or enclosing OCaml module " ^ name) in
        Branch (Names.add name (add children rest) tree) in
  match add tree components with Branch tree -> tree | Leaf _ -> assert false

let aliases builder tree =
  let rec contents tree = Names.iter (fun name node ->
      match node with
      | Leaf index -> Ml_source.generated builder (Printf.sprintf "module %s = Graded_generated_%d\n" name index)
      | Branch children ->
          Ml_source.generated builder ("module " ^ name ^ " = struct\n");
          contents children;
          Ml_source.generated builder "end\n") tree in
  contents tree

let validate_module (module_ : module_) =
  ignore (Ident.namespace module_.name);
  if List.exists (String.starts_with ~prefix:"Graded_generated_") (Ident.components module_.name) then
    Refusal.refuse "OCaml module names beginning Graded_generated_ are reserved for generated bindings"

exception Rejected of Diagnostic.t
exception Poll_failed of exn * Printexc.raw_backtrace

let fragments ~poll range = match Ocaml_fragment.fragments ~poll range with
  | Ok fragments -> fragments | Error diagnostic -> raise (Rejected diagnostic)

(** The driver's connection, registry and generated modules are lexically in
    scope of every user module, so user text may not spell any identifier with
    the reserved prefix, in either capitalisation. *)
let reserved ~poll (range : Source.range) =
  let text = Source.text range.source in
  let identifier = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true | _ -> false in
  let suffix = "raded_generated_" in
  let rec scan offset =
    if offset land 1023 = 0 then poll ();
    if offset + 1 + String.length suffix <= range.stop then (
      if (text.[offset] = 'g' || text.[offset] = 'G')
         && String.sub text (offset + 1) (String.length suffix) = suffix
         && (offset = 0 || not (identifier text.[offset - 1])) then (
        let stop = ref offset in
        while !stop < range.stop && identifier text.[!stop] do incr stop done;
        raise (Rejected (Diagnostic.error ~code:Diagnostic.Extension_reserved ~phase:Diagnostic.Extension
            (Source.range range.source offset !stop)
            "identifiers beginning graded_generated_ or Graded_generated_ are reserved for the generated driver")));
      scan (offset + 1)) in
  scan range.start

let checked_fragments ~poll range =
  let fragments = fragments ~poll range in
  List.iter (function Ocaml_fragment.Text range -> reserved ~poll range | Quotation _ -> ()) fragments;
  fragments

let origin = function
  | Module module_ -> Source.range module_.interface.source module_.interface.start module_.implementation.stop
  | Method binding -> binding.origin

let source ~poll filename commands =
  let builder = Ml_source.create () in
  Ml_source.generated builder "module Graded_generated_worker = Graded_worker\nmodule Graded_generated_core = Graded\n\nlet () =\nlet graded_generated_connection = Graded_generated_worker.Connection.stdio () in\nlet graded_generated_registry = Graded_generated_worker.Extension.create () in\nFun.protect ~finally:(fun () -> Graded_generated_worker.Connection.close graded_generated_connection) (fun () ->\ntry\n";
  let modules = ref [] and names = ref [] in
  let quotations = ref [] and next_quote = ref 0 in
  let generate stage command =
    poll ();
    if stage >= 1280 then Refusal.refuse "embedded OCaml command limit exceeded";
    Ml_source.generated builder (Printf.sprintf
        "Graded_generated_worker.Extension.checkpoint ~stage:%d graded_generated_connection graded_generated_registry;\n" stage);
    match command with
    | Module module_ ->
        if List.length !modules >= 256 then Refusal.refuse "embedded OCaml module limit exceeded";
        validate_module module_;
        if List.mem_assoc module_.name !modules then Refusal.refuse ("duplicate OCaml module " ^ Ident.to_string module_.name);
        let tree = List.fold_left (fun tree name ->
            let index = match List.assoc_opt name !modules with
              | Some index -> index
              | None -> Refusal.refuse ("OCaml module is not yet available: " ^ Ident.to_string name) in
            insert tree (Ident.components name) index) Names.empty module_.visible in
        let exists key = List.exists (fun name -> Ident.to_string name = key) module_.visible in
        let tree = List.fold_left (fun tree name ->
            let short = Namespace.shorten module_.scope ~exists name in
            if short = name then tree
            else insert tree (Ident.components short) (List.assoc name !modules)) tree module_.visible in
        let rec suffix prefix path = match prefix, path with
          | [], rest -> Some rest
          | x :: xs, y :: ys when x = y -> suffix xs ys
          | _ -> None in
        let tree = List.fold_left (fun tree (alias, target) ->
            List.fold_left (fun tree name ->
                match suffix (Ident.components target) (Ident.components name) with
                | None -> tree
                | Some rest -> insert tree (alias :: rest) (List.assoc name !modules)) tree module_.visible)
            tree (Namespace.aliases module_.scope) in
        modules := (module_.name, stage) :: !modules;
        Ml_source.generated builder (Printf.sprintf "let module Graded_generated_scope_%d = struct\n" stage);
        aliases builder tree;
        Ml_source.generated builder "end in\n";
        let interface = checked_fragments ~poll module_.interface in
        List.iter (function
            | Ocaml_fragment.Text _ -> ()
            | Quotation quote -> raise (Rejected (Diagnostic.error ~code:Diagnostic.Extension_antiquotation ~phase:Diagnostic.Extension quote.range
                "logical antiquotations are expressions and belong in an implementation"))) interface;
        let implementation = checked_fragments ~poll module_.implementation |> List.map (function
            | Ocaml_fragment.Text range -> `Text range
            | Quotation syntax ->
                let id = !next_quote in
                incr next_quote;
                let quote = {id; stage; module_name = module_.name; syntax} in
                quotations := quote :: !quotations;
                `Quotation quote) in
        (* Module-level errors, such as a signature mismatch, locate the block.
           Each module is local to the driver, so an export the driver never
           uses is not the author's concern: its warning is off in the
           interface, and stays on for unexported values. *)
        let block = origin command in
        Ml_source.expansion builder ~origin:block (Printf.sprintf "let module Graded_generated_%d : sig\n[@@@warning \"-32\"]\nopen Graded_generated_worker\nopen Graded_generated_scope_%d\n" stage stage);
        Ml_source.fragment builder module_.interface;
        Ml_source.expansion builder ~origin:block (Printf.sprintf "\nend = struct\nopen Graded_generated_worker\nopen Graded_generated_scope_%d\n" stage);
        List.iter (function
            | `Text _ -> ()
            | `Quotation quote ->
                let function_ = match quote.syntax.kind with
                  | Ocaml_fragment.Term -> "quote_term" | Type -> "quote_type"
                  | Theorem -> "quote_theorem" | Theorems -> "quote_theorems" in
                Ml_source.expansion builder ~origin:quote.syntax.range (Printf.sprintf
                    "let graded_generated_quote_%d = Graded_generated_worker.Extension.%s graded_generated_connection %d\n"
                    quote.id function_ quote.id)) implementation;
        List.iter (function
            | `Text range -> Ml_source.fragment builder range
            | `Quotation quote -> Ml_source.expansion builder ~origin:quote.syntax.range
                (Printf.sprintf "((fun () -> graded_generated_quote_%d) ())" quote.id)) implementation;
        Ml_source.expansion builder ~origin:block "\nend in\n\n"
    | Method binding ->
        if List.length !names >= 1024 then Refusal.refuse "embedded proof method limit exceeded";
        let name = Ident.to_string binding.name in
        if List.mem name !names then Refusal.refuse ("duplicate proof method " ^ name);
        names := name :: !names;
        let index = match List.assoc_opt binding.module_name !modules with
          | Some index -> index
          | None -> Refusal.refuse ("unknown OCaml module " ^ Ident.to_string binding.module_name) in
        ignore (Ident.make [binding.value]);
        Ml_source.expansion builder ~origin:binding.origin (Printf.sprintf
            "Graded_generated_worker.Extension.register graded_generated_registry (Graded_generated_core.Ident.of_string %S) Graded_generated_%d.%s;\n"
            name index binding.value) in
  (* Each failure belongs to the command whose generation raised it. *)
  List.iteri (fun stage command ->
      try generate stage command with Refusal.Refused {reason = message; _} ->
        raise (Rejected (Diagnostic.error ~code:Diagnostic.Extension_compile ~phase:Diagnostic.Extension (origin command) message)))
    commands;
  Ml_source.generated builder "Graded_generated_worker.Extension.serve graded_generated_connection graded_generated_registry\nwith\n| Graded_generated_worker.Extension.Stopped -> ()\n| graded_generated_error -> Graded_generated_worker.Extension.initialiser_failed graded_generated_connection graded_generated_registry graded_generated_error)\n";
  Ml_source.finish builder ~uri:filename, List.rev !quotations

(** The compiler speaks of the generated module [Graded_generated_N] where the
    author wrote the ML block that stage [N] declares, and of a method's
    registration where the author wrote [method name = Module.value]. A value
    the block's signature does not export is unbound there, and is reported
    at the registration in the author's terms; any other mention of a
    generated module is renamed to the block it stands for. *)
let explain commands (diagnostic : Diagnostic.t) =
  let modules = List.concat (List.mapi (fun stage -> function
      | Module module_ -> [stage, module_.name] | Method _ -> []) commands) in
  let identifier = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true | _ -> false in
  let text = diagnostic.message in
  (* Whether [word] occurs in the message, not followed by more identifier. *)
  let mentions word =
    let length = String.length word in
    let rec from offset =
      offset + length <= String.length text
      && ((String.sub text offset length = word
           && (offset + length = String.length text || not (identifier text.[offset + length])))
          || from (offset + 1)) in
    from 0 in
  let unexported = List.find_map (function
      | Method binding ->
          List.find_map (fun (stage, name) ->
              if Ident.to_string name = Ident.to_string binding.module_name
                 && (let value = Printf.sprintf "Graded_generated_%d.%s" stage binding.value in
                     (* OCaml 5.2 quotes the identifier; later compilers do not. *)
                     mentions ("Unbound value " ^ value) || mentions (Printf.sprintf "Unbound value \"%s\"" value))
              then Some (binding, name) else None) modules
      | Module _ -> None) commands in
  match unexported with
  | Some (binding, module_name) ->
      Diagnostic.error ~code:Diagnostic.Extension_compile ~phase:Diagnostic.Extension binding.origin
        (Printf.sprintf "method %s: the signature of ML block %s does not export %s"
           (Ident.to_string binding.name) (Ident.to_string module_name) binding.value)
  | None ->
      let prefix = "Graded_generated_" in
      let buffer = Buffer.create (String.length text) in
      let rec copy offset =
        if offset < String.length text then
          if offset + String.length prefix <= String.length text
             && String.sub text offset (String.length prefix) = prefix then (
            let stop = ref (offset + String.length prefix) in
            while !stop < String.length text && text.[!stop] >= '0' && text.[!stop] <= '9' do incr stop done;
            let digits = String.sub text (offset + String.length prefix) (!stop - offset - String.length prefix) in
            match int_of_string_opt digits with
            | Some stage when List.mem_assoc stage modules
                             && not (!stop < String.length text && identifier text.[!stop]) ->
                Buffer.add_string buffer (Ident.to_string (List.assoc stage modules)); copy !stop
            | _ -> Buffer.add_string buffer prefix; copy (offset + String.length prefix))
          else (Buffer.add_char buffer text.[offset]; copy (offset + 1)) in
      copy 0;
      {diagnostic with message = Buffer.contents buffer}

let compile ?cancelled ~deadline config commands =
  let fallback = match commands with
    | Module module_ :: _ -> module_.implementation
    | Method binding :: _ -> binding.origin
    | [] -> invalid_arg "compilation requires an OCaml source command" in
  let failure message = Error (Diagnostic.error ~code:Diagnostic.Extension_compile ~phase:Diagnostic.Extension fallback message) in
  let poll () =
    let interrupted = try Option.fold ~none:false ~some:(fun cancelled -> cancelled ()) cancelled
      with error -> raise (Poll_failed (error, Printexc.get_raw_backtrace ())) in
    if interrupted then raise Process_run.Cancelled;
    if Deadline.expired deadline then raise (Process_run.Error "OCaml compilation timed out") in
  (* An executable installed apart from its build finds no SDK beside it,
     which the compiler would report only as an unbound module. *)
  try
  poll ();
  match List.find_opt (fun archive -> not (Filename.is_implicit archive) && not (Sys.file_exists archive)) config.archives with
  | Some missing ->
      failure (Printf.sprintf "the embedded-OCaml SDK is missing: %s does not exist. Embedded OCaml is compiled against \
                               the src build directory of a Graded build, which --ml-sdk names, such as \
                               --ml-sdk _build/default/src" missing)
  | None ->
  match Filename.temp_dir ~perms:0o700 "graded-ml-" "" with
  | exception Sys_error message -> failure ("the OCaml compilation directory cannot be created: " ^ message)
  | directory ->
  let executable = Filename.concat directory "worker" in
  let artifact = {directory; executable; warnings = []; quotations = []; closed = false} in
  let retain = ref false in
  Fun.protect ~finally:(fun () -> if not !retain then close artifact) (fun () ->
      try
        let filename = Filename.concat directory "worker.ml" in
        let source, quotations = source ~poll filename commands in
        poll ();
        let channel = open_out_bin filename in
        Fun.protect ~finally:(fun () -> close_out_noerr channel) (fun () -> output_string channel (Ml_source.text source));
        let arguments = ["-color"; "never"; "-error-style"; "short"; "-w"; "+a-4-9-40-41-42-44-45-70"]
            @ List.concat_map (fun path -> ["-I"; path]) config.includes
            @ List.concat_map (fun path -> ["-dllpath"; path]) config.dllpaths
            @ config.archives @ [filename; "-o"; executable] in
        let result = Process_run.run ?cancelled ~limit:(Process_run.elapsed deadline) ~description:"OCaml compilation" ~program:config.compiler ~arguments () in
        match result.status with
        | Unix.WEXITED 0 -> retain := true; Ok {artifact with warnings = Ml_source.warnings source result.output; quotations}
        | _ -> Error (explain commands (Ml_source.diagnostic source ~fallback result.output))
      with
      | Rejected diagnostic -> Error diagnostic
      | Refusal.Refused {reason = message; _} | Invalid_argument message | Sys_error message | Process_run.Error message -> failure message
      | Unix.Unix_error (error, _, path) ->
          failure (Printf.sprintf "OCaml compilation failed%s: %s" (if path = "" then "" else " for " ^ path)
                     (String.uncapitalize_ascii (Unix.error_message error))))

  with
  | Process_run.Error message -> failure message
  | Poll_failed (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
