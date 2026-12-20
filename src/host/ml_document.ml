(** Planning is purely syntactic. Logical objects are resolved only when their
    source command is reached during checking. *)
open Graded

module Names = Map.Make (String)

module Owners = Stdlib.Set.Make (String)

type stage = { command : Theory_syntax.command; compiled : Ml_compile.command }

type plan = {
  stages : stage list;
  visibility : Owners.t Names.t;
  methods : (Ident.t * string) list;
}

exception Rejected of Diagnostic.t

let reject range message =
  raise (Rejected (Diagnostic.error ~code:Diagnostic.Extension_declaration ~phase:Diagnostic.Extension range message))

exception Unfollowable

(** Failures while resolving an OCaml module or method are its own errors. *)
let declaring range action =
  try action () with Failure message | Kernel.Refused message | Refusal.Refused message -> reject range message

(** Failures in other scope commands belong to the checker. *)
let following action =
  try action () with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> raise Unfollowable

let plan base documents =
  let visibility = ref Names.empty and exported = ref Names.empty and stages = ref [] in
  let modules = ref [] and methods = ref [] and locales = ref [] in
  List.iter (fun (document : Theory_syntax.t) ->
      let owner = Theory_name.to_string document.name in
      (* A theory sees what its imports export: each import itself and,
         along its public imports, what those export, as for every other
         declaration (see {!Theory.import}). *)
      let exports name = match Names.find_opt (Theory_name.to_string name) !exported with
        | Some owners -> owners | None -> Owners.singleton (Theory_name.to_string name) in
      let ancestors = List.fold_left (fun ancestors ({path = name; _} : Theory_syntax.import) ->
          Owners.union ancestors (exports name)) (Owners.singleton owner) document.imports in
      exported := Names.add owner (List.fold_left (fun owners ({path = name; public; _} : Theory_syntax.import) ->
          if public then Owners.union owners (exports name) else owners) (Owners.singleton owner) document.imports) !exported;
      visibility := Names.add owner ancestors !visibility;
      let theory = ref (Theory.import ~name:document.name base []) in
      (* A scope command the planner cannot follow fails in the checker with
         its own diagnostic, before any later command of this document runs;
         planning of the document stops there. *)
      try List.iter (fun (command : Theory_syntax.command) ->
          let scope = Theory.scope !theory in
          let visible = List.filter_map (fun (name, owner) ->
              if Owners.mem owner ancestors then Some name else None) !modules in
          let emit compiled = stages := {command; compiled} :: !stages in
          match command.node with
          | Import {path; alias; opened; public} -> following (fun () ->
              theory := fst (Theory.apply !theory (Command.Import {path; alias; opened; public})))
          | Scope directive -> following (fun () -> theory := fst (Theory.apply !theory directive))
          | ML block -> declaring command.range @@ fun () ->
              let name = Namespace.qualify scope block.name in
              if List.mem_assoc name !modules then reject command.range ("duplicate OCaml module " ^ Ident.to_string name);
              emit (Ml_compile.Module {name; interface = block.interface; implementation = block.implementation; visible; scope});
              modules := (name, owner) :: !modules
          | Method binding -> declaring command.range @@ fun () ->
              let name = Namespace.qualify scope binding.name in
              if List.mem_assoc name !methods then reject command.range ("duplicate proof method " ^ Ident.to_string name);
              let components = Ident.components binding.implementation in
              let value = List.hd (List.rev components) in
              let module_name = Ident.make (List.rev (List.tl (List.rev components))) in
              let exists key = List.exists (fun name -> Ident.to_string name = key) visible in
              let module_name = match Namespace.resolve_namespace scope ~exists module_name with
                | Some name -> name
                | None -> reject command.range ("unknown OCaml module " ^ Ident.to_string module_name) in
              emit (Ml_compile.Method {name; module_name; value; origin = command.range});
              methods := (name, owner) :: !methods
          | Locale locale -> following @@ fun () ->
              let canonical = Namespace.qualify scope locale.name in
              locales := (canonical, owner) :: !locales;
              let scope = match Ident.components locale.name with
                | [short] -> Namespace.alias short canonical scope | _ -> scope in
              theory := Theory.with_scope !theory scope;
              if locale.opening then (
                theory := fst (Theory.apply !theory (Command.Namespace locale.name));
                theory := Theory.with_scope !theory (Namespace.enter canonical Namespace.empty))
          | Context name -> following @@ fun () ->
              let exists key = List.exists (fun (name, owner) -> Owners.mem owner ancestors && Ident.to_string name = key) !locales in
              let canonical = match Namespace.resolve scope ~exists name with
                | Some name -> name
                | None -> fst (Theory.locale base name) in
              theory := fst (Theory.apply !theory (Command.Namespace name));
              theory := Theory.with_scope !theory (Namespace.enter canonical Namespace.empty)
          | Interpretation interpretation -> following @@ fun () ->
              (match Ident.components interpretation.prefix with
               | [short] -> theory := Theory.with_scope !theory (Namespace.alias short (Namespace.qualify scope interpretation.prefix) scope)
               | _ -> ())
          | Declaration _ | Bundle _ | Notepad _ | Lemma _ | Lemmas _ | Specification _ | Instance _ | Quotient _ | Proved_deriving _ | Recursive_function _ | Corecursive_function _
          | Macro _ | Heading _ -> ()
        ) document.commands
      with Unfollowable -> ()) documents;
  {stages = List.rev !stages; visibility = !visibility; methods = !methods}

type runtime = {
  plan : plan;
  service : Kernel_service.t;
  worker : Extension_worker.t;
  artifact : Ml_compile.artifact;
  quotations : Ml_compile.quotation list array;
  resolved : (int, Kernel_request.reference list) Hashtbl.t;
  cancelled : unit -> bool;
  timeout : float;
  mutable remaining : stage list;
  mutable stage : int;
}

let deadline runtime = Deadline.after runtime.timeout

let close runtime =
  Fun.protect ~finally:(fun () -> Ml_compile.close runtime.artifact)
    (fun () -> Extension_worker.close runtime.worker)

let declaration runtime theory (command : Theory_syntax.command) =
  try
    Kernel_service.rebase runtime.service theory;
    match runtime.remaining with
    | stage :: rest when stage.command == command ->
        if Extension_worker.stage runtime.worker <> Some runtime.stage then
          reject command.range "worker source stage does not match the document";
        List.iter (fun (quote : Ml_compile.quotation) ->
            let value = match Ml_antiquotation.resolve ~cancelled:runtime.cancelled ~service:runtime.service ~theory quote.syntax with
              | Ok value -> value | Error diagnostic -> raise (Rejected diagnostic) in
            Hashtbl.add runtime.resolved quote.id (Ml_antiquotation.references value)) runtime.quotations.(runtime.stage);
        Extension_worker.advance ~cancelled:runtime.cancelled ~deadline:(deadline runtime) runtime.worker;
        runtime.remaining <- rest;
        runtime.stage <- runtime.stage + 1;
        (* The compiler's warnings are the command's own when they lie in it. *)
        let warnings = List.filter (fun (warning : Diagnostic.t) ->
            warning.primary.source == command.range.source
            && command.range.start <= warning.primary.start && warning.primary.stop <= command.range.stop)
            (Ml_compile.warnings runtime.artifact) in
        Ok (Kernel_service.theory runtime.service, warnings)
    | _ -> reject command.range "OCaml command does not match the compiled source sequence"
  with
  | Rejected diagnostic -> Error diagnostic
  | Extension_worker.Error message | Worker_process.Error message ->
      Error (Diagnostic.error ~code:Diagnostic.Extension_execution ~phase:Diagnostic.Extension command.range message)

let methods runtime theory =
  Kernel_service.rebase runtime.service theory;
  let owners = match Names.find_opt (Theory_name.to_string (Theory.name theory)) runtime.plan.visibility with
    | Some owners -> owners | None -> Owners.empty in
  Extension_worker.methods runtime.worker |> List.filter_map (fun name ->
      let visible = match List.assoc_opt name runtime.plan.methods with
        | Some owner -> Owners.mem owner owners | None -> false in
      if not visible then None
      else Some (name, fun arguments ->
          fun goal ->
            let theorem =
              try Extension_worker.prove ~cancelled:runtime.cancelled ~deadline:(deadline runtime) ~arguments runtime.worker name goal
              with
              | Extension_worker.Method_failed message -> failwith message
              | Extension_worker.Error message | Worker_process.Error message | Failure message | Kernel.Refused message | Refusal.Refused message ->
                  raise (Proof_method.Extension_error message) in
            Tactics.accept_as ("method " ^ Ident.to_string name) theorem goal))

let start ~timeout ~cancelled base plan artifact =
  let service = Kernel_service.create base in
  let resolved = Hashtbl.create 16 in
  let quotations = Array.make (List.length plan.stages) [] in
  List.iter (fun (quote : Ml_compile.quotation) ->
      quotations.(quote.stage) <- quote :: quotations.(quote.stage)) (Ml_compile.quotations artifact);
  Array.iteri (fun index quotes -> quotations.(index) <- List.rev quotes) quotations;
  let resolve id = match Hashtbl.find_opt resolved id with
    | Some values -> Ok values | None -> Error "antiquotation is not available at this source stage" in
  let worker = Extension_worker.start ~cancelled ~quotations:resolve ~deadline:(Deadline.after timeout) ~service
      ~program:(Ml_compile.program artifact) ~arguments:[] () in
  {plan; service; worker; artifact; quotations; resolved; cancelled; timeout; remaining = plan.stages; stage = 0}

let start_backend ?(timeout = 30.) config control base ancestors document =
  let documents = List.map (fun (checked : Theory_document.checked) -> checked.document) ancestors @ [document] in
  if not (Float.is_finite timeout) || timeout <= 0. then invalid_arg "extension timeout must be positive and finite";
  (* Cancellation raises [Search_control.Cancelled] from inside compilation
     and the worker, so it never surfaces as their own cancellation. *)
  let cancelled () = Search_control.poll control; false in
  let local_stages = List.exists (fun (command : Theory_syntax.command) ->
      match command.node with ML _ | Method _ -> true | _ -> false) document.commands in
  (* Reusable ancestor snapshots contain no source extension stages. Avoid
     rescanning their command streams for every native theory in a wide load. *)
  if not local_stages && List.for_all (fun (checked : Theory_document.checked) -> checked.reusable) ancestors then Ok None
  else try
    let plan = plan base documents in
    match plan.stages with
    | [] -> Ok None
    | first :: _ ->
        let artifact = match Ml_compile.compile ~cancelled ~deadline:(Deadline.after timeout) config
            (List.map (fun stage -> stage.compiled) plan.stages) with
          | Ok artifact -> artifact
          | Error diagnostic -> raise (Rejected diagnostic) in
        let retained = ref false in
        Fun.protect ~finally:(fun () -> if not !retained then Ml_compile.close artifact) (fun () ->
            let runtime =
              try start ~timeout ~cancelled base plan artifact
              with Extension_worker.Error message | Worker_process.Error message ->
                raise (Rejected (Diagnostic.error ~code:Diagnostic.Extension_start ~phase:Diagnostic.Extension first.command.range message)) in
            let ready = ref false in
            Fun.protect ~finally:(fun () -> if not !ready then Extension_worker.close runtime.worker) (fun () ->
                (* Only an ancestor that runs OCaml declares into the host; one
                   that runs none may have released its results
                   ({!Theory_document.without_results}). *)
                List.iter (fun (checked : Theory_document.checked) ->
                    let before = ref checked.initial in
                    List.iter2 (fun (command : Theory_syntax.command) (result : Theory_document.result) ->
                        Search_control.poll control;
                        (match command.node with
                         | ML _ | Method _ ->
                             (match declaration runtime !before command with
                              | Ok _ -> () | Error diagnostic -> raise (Rejected diagnostic))
                         | _ -> ());
                        before := result.theory) checked.document.commands checked.results)
                  (List.filter Theory_document.has_embedded_ocaml ancestors);
                ready := true);
            retained := true;
            Ok (Some Theory_document.{declaration = declaration runtime; methods = methods runtime; close = (fun () -> close runtime)}))
  with Rejected diagnostic -> Error diagnostic

let backend ?timeout config = Theory_document.backend ~native:true (start_backend ?timeout config)
