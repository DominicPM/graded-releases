[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

let check ~control (program : Functional_program.t) definitions ownership roots =
  if roots <> [] then begin
    let analysis = match ownership with
      | None -> refuse Problem.Option "linear_roots requires a program with native arrays"
      | Some analysis -> analysis in
    let selected = List.map (fun name ->
        match List.filter (fun root -> Symbol_reference.name root = name) program.roots with
        | [root] when List.exists (fun (definition : Functional_program.definition) ->
            term_equal definition.code.source root) definitions ->
            if not (Functional_ownership.closed_data analysis (type_of root)) then
              refuse Problem.OwnershipClone (name ^ " must take and return closed data without callbacks");
            if Functional_ownership.entries analysis root <> [] then
              refuse Problem.OwnershipClone (name ^ " consumes an array supplied by its caller");
            root
        | _ -> refuse Problem.Option (name ^ " must name a single generated function root")) roots in
    (* An instance runs the generic body at its own types. Check both the
       instantiated calls and those retained by the generic body. *)
    let edges = List.fold_left (fun edges (definition : Functional_program.definition) ->
        Terms.add definition.code.source definition.code.globals edges) Terms.empty program.order in
    let edges = List.fold_left (fun edges (instance, generic) ->
        Terms.add instance (generic :: Option.value ~default:[] (Terms.find_opt instance edges)) edges)
        edges (Functional_program.shared_instances ~control program) in
    let rec visit seen root =
      Search_control.step control;
      if Terms.mem root seen then seen else
      List.fold_left visit (Terms.add root () seen) (Option.value ~default:[] (Terms.find_opt root edges)) in
    let reachable = List.fold_left visit Terms.empty selected in
    (* A partially applied update retains its operands between calls. The
       linear backend copies the captured array on each invocation. *)
    let rec check_updates name (expression : Functional_ir.expression) =
      Search_control.step control;
      (match[@warning "-4"] expression.node with
       | Operation (operation, operands) ->
           Option.iter (fun array ->
               match Array_operation.kind array with
               | Update | Push when List.length operands < Array_operation.arity array ->
                   refuse Problem.OwnershipClone (name ^ " partially applies an array update")
               | Index | Length | Update | Push | Make | Fold -> ()) (Functional_operation.array operation)
       | _ -> ());
      List.iter (check_updates name) (Functional_ir.children expression) in
    List.iter (fun (definition : Functional_program.definition) ->
        if Terms.mem definition.code.source reachable then
          check_updates (Symbol_reference.name definition.code.source) definition.code.body) program.order;
    List.iter (fun (copy : Functional_ownership.copy) ->
        if Terms.mem copy.constant reachable then
          refuse Problem.OwnershipClone ("linear_roots reaches " ^ Functional_ownership.text copy))
      (Functional_ownership.copies analysis)
  end

let scoped = function
  | ["Persistent_array"; ("make" | "of_list" | "fold" as item)] ->
      Some (Ocaml_array.path Ocaml_array.Persistent ("scoped_" ^ item))
  | _ -> None

let thread ~control ~qualified ~roots definitions =
  if Names.is_empty roots then definitions, Names.empty else
  let name (definition : definition) = qualified definition.destination in
  (* References within the same module can print without a qualifier. *)
  let globals = List.fold_left (fun names (definition : definition) ->
      Names.add definition.destination.name names)
      Names.empty definitions in
  (* Restrict the extra parameter to paths from a selected entry to an
     operation whose implementation depends on the calling convention. *)
  let callers = Hashtbl.create 64 and callees = Hashtbl.create 64 and sites = ref Names.empty in
  List.iter (fun (definition : definition) ->
      let caller = name definition in
      let rec scan value =
        Search_control.step control;
        (match[@warning "-4"] value with
         | Global callee ->
             Hashtbl.add callers callee caller;
             Hashtbl.add callees caller callee
         | External_call (path, _) | External_value path when Option.is_some (scoped path) ->
             sites := Names.add caller !sites
         | _ -> ());
        ignore (map_children scan value);
        value in
      ignore (scan definition.body)) definitions;
  let closure edges start =
    let rec visit value seen =
      if Names.mem value seen then seen else
      List.fold_left (fun found next -> visit next found) (Names.add value seen) (Hashtbl.find_all edges value) in
    Names.fold visit start Names.empty in
  let affected = Names.inter (closure callees roots) (closure callers !sites) in
  let transform (definition : definition) =
    let enabled = Names.mem (name definition) affected in
    if Names.mem (name definition) roots then begin
      let rec arity = function Arrow (_, rest) -> 1 + arity rest | Variable _ | Named _ | External_type _ | Unsigned _ -> 0 in
      if List.length definition.parameters <> arity definition.signature then
        refuse Problem.OwnershipClone (name definition ^ " returns a closure")
    end;
    let parameter = if not enabled then "" else
      let taken = Names.of_list (definition.parameters @ binders definition.body) in
      let rec fresh i =
        let candidate = Layout.numbered "linear_call" i in
        if Names.mem candidate taken || Names.mem candidate globals then fresh (i + 1) else candidate in
      fresh 0 in
    let mode = if enabled then Local parameter else Construct (Boolean_literal false, []) in
    let rec rewrite value =
      Search_control.step control;
      match value with
      | Global callee when Names.mem callee affected -> Apply (value, mode)
      | External_call (path, arguments) when enabled ->
          let arguments = List.map rewrite arguments in
          (match scoped path with
           | Some operation -> External_call (operation, mode :: arguments)
           | None -> External_call (path, arguments))
      | External_value path when enabled ->
          (match scoped path with Some operation -> External_call (operation, [mode]) | None -> value)
      | Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
      | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
      | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _ -> map_children rewrite value in
    let body = rewrite definition.body in
    if not enabled then {definition with body} else begin
      if definition.parameters = [] then
        refuse Problem.OwnershipClone ("linear_roots reaches a shared constant " ^ name definition);
      {definition with body; parameters = parameter :: definition.parameters;
                       signature = Arrow (External_type ["Stdlib"; "Bool"; "t"], definition.signature)}
    end in
  List.map transform definitions, affected
