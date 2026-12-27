(** Execution does not install global contexts. Failed commands retain their
    input snapshot, and failed proofs never add entries to the fact table. *)
exception Rejected of Diagnostic.t

[@@@warning "+4"]

(* Elaborate named locale type arguments in the caller's type namespace. *)
let locale_types theory ~on_occurrences ~cancelled bindings =
  List.map (fun (parameter, range) ->
      match Parser.parse_type_range ~on_occurrences ~cancelled (Theory.syntax theory)
          ~scope:(Theory.scope theory) range with
      | Ok ty -> parameter, ty
      | Error diagnostic -> raise (Rejected diagnostic)) bindings

(* Proof observations retain executable local states unnecessary for final
   facts. Native lemmas can recover them by replaying the source command;
   packages preserve their actual already prepared lexical theory and goal,
   including private nominal field definitions, and replay only the proof. *)
type observations =
  | Observed of Proof_check.snapshot list
  | Obligation of {language : Theory.t; goal : Tactics.goal; observations : observations}
  | Deferred of {
      key : int;  (** This proof's place in {!Replays}. *)
      replay : Search_control.t -> Proof_check.snapshot list;
      lock : Mutex.t;  (** Held by the one replay of this proof under way. *)
    }

let retained_replays = 32

(* Replayed observations live here, not in the deferred proof: a checked
   entry is shared by every importer and outlives many editor generations, and
   observations hold a proof's executable local states, so keeping every
   replay in its entry would pin them for as long as the theory is cached.
   Only the [retained_replays] proofs asked about most recently keep theirs;
   any other is replayed again when next asked. An entry of a proof nobody
   holds any longer is dropped in its turn. *)
module Replays = struct
  let lock = Mutex.create ()
  let table : (int, Proof_check.snapshot list * int ref) Hashtbl.t = Hashtbl.create retained_replays
  let clock = ref 0
  let keys = Atomic.make 0

  let fresh () = Atomic.fetch_and_add keys 1

  let find key = Mutex.protect lock (fun () ->
      match Hashtbl.find_opt table key with
      | Some (snapshots, used) -> incr clock; used := !clock; Some snapshots
      | None -> None)

  let mem key = Mutex.protect lock (fun () -> Hashtbl.mem table key)

  let add key snapshots = Mutex.protect lock (fun () ->
      if not (Hashtbl.mem table key) && Hashtbl.length table >= retained_replays then (
        let oldest = Hashtbl.fold (fun key (_, used) oldest -> match oldest with
            | Some (_, earliest) when earliest <= !used -> oldest
            | _ -> Some (key, !used)) table None in
        Option.iter (fun (key, _) -> Hashtbl.remove table key) oldest);
      incr clock;
      Hashtbl.replace table key (snapshots, ref !clock))
end

(* Two reports of one occurrence: the same names, types and notation,
   compared by their structure, and the same written source and redundancy
   check, which a report carries along rather than describes, compared
   physically. A kind may hold kernel terms, in a notation's captures,
   which polymorphic equality and hashing do not compare by structure. *)
let same_kind (left : Parser.occurrence_kind) (right : Parser.occurrence_kind) =
  match left, right with
  | Variable left, Variable right ->
      Bool.equal left.implicit right.implicit && Option.equal String.equal left.resembles right.resembles
      && Option.equal (fun (left : Parse_types.inferred_type) (right : Parse_types.inferred_type) ->
          Kernel.type_equal left.ty right.ty && List.equal Kernel.type_equal left.flexible right.flexible)
        left.inferred right.inferred
  | Constant left, Constant right | Type_constructor left, Type_constructor right
  | Notation left, Notation right | Fact left, Fact right -> String.equal left right
  | Type_alias (name, arguments), Type_alias (name', arguments') ->
      String.equal name name' && Option.equal (List.equal Kernel.type_equal) arguments arguments'
  | Type_variable left, Type_variable right -> Option.equal String.equal left right
  | Application (name, written), Application (name', written') -> String.equal name name' && written == written'
  | Qualified (name, qualified), Qualified (name', qualified') -> String.equal name name' && qualified == qualified'
  | Lambda written, Lambda written' -> written == written'
  | Notated (notation, written), Notated (notation', written') -> Mixfix.equal notation notation' && written == written'
  | Parentheses check, Parentheses check' -> check == check'
  | ( Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _
    | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ ), _ -> false

(* A checked entry keeps every occurrence its commands read, for as long
   as the theory is cached, and the same names recur throughout a library:
   each kind made of names alone, and each variable without an inferred
   type, is kept once, process-wide, for as long as an occurrence holds it. *)
module Kinds = struct
  module Table = Weak.Make (struct
      type t = Parser.occurrence_kind
      let equal = ( = )
      let hash = Hashtbl.hash
    end)

  let lock = Mutex.create ()
  let table = Table.create 4096

  let shareable : Parser.occurrence_kind -> bool = function
    | Constant _ | Type_constructor _ | Type_variable _ | Notation _ | Fact _
    | Variable {inferred = None; _} -> true
    | Variable {inferred = Some _; _} | Type_alias _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> false

  let share (occurrences : Parser.occurrence list) =
    Mutex.protect lock (fun () -> List.map (fun (occurrence : Parser.occurrence) ->
        if shareable occurrence.kind then
          let kind = Table.merge table occurrence.kind in
          if kind == occurrence.kind then occurrence else {occurrence with kind}
        else occurrence) occurrences)
end

let observed_snapshots snapshots = Observed snapshots

let no_observations = Observed []

let rec snapshots ?control = function
  | Obligation saved -> snapshots ?control saved.observations
  | Observed snapshots -> Option.iter Search_control.poll control; snapshots
  | Deferred deferred ->
      let control = Search_control.resolve control in
      let locked () = match Replays.find deferred.key with
        | Some snapshots -> snapshots
        | None ->
            (* Tactic justifications may save their control. Share its scalar
               counters, but sever every request callback on leaving replay. *)
            let live = ref (Some control) in
            let cancelled () = match !live with
              | None -> false | Some request -> Search_control.poll request; false in
            let trace = if Search_control.has_trace control then Some (fun (event : Search_control.event) ->
                match !live with None -> () | Some request -> Search_control.forward_trace request event)
              else None in
            let replay_control = Search_control.worker control ~cancelled ~trace in
            let snapshots = match deferred.replay replay_control with
              | snapshots -> live := None; snapshots
              | exception error -> live := None; raise error in
            Search_control.poll control;
            (* An interrupted replay keeps nothing and remains retryable. *)
            Replays.add deferred.key snapshots;
            snapshots in
      let rec acquire () =
        Search_control.poll control;
        match Replays.find deferred.key with
        | Some snapshots -> snapshots
        | None ->
            if Mutex.try_lock deferred.lock then
              (* No callback or cleanup closure is allocated after acquisition.
                 Release ownership before capturing an exception backtrace. *)
              (match locked () with
               | snapshots -> Mutex.unlock deferred.lock; snapshots
               | exception error ->
                   Mutex.unlock deferred.lock;
                   let backtrace = Printexc.get_raw_backtrace () in
                   Printexc.raise_with_backtrace error backtrace)
            else (
              let rec await () =
                Search_control.poll control;
                if Replays.mem deferred.key then ()
                else if Mutex.try_lock deferred.lock then
                  (* Leave the idle boundary with no owned lock: nursery
                     restoration can allocate or fail before retrying. *)
                  Mutex.unlock deferred.lock
                else (Unix.sleepf 0.001; await ()) in
              Domain_budget.idle await;
              acquire ()) in
      acquire ()

let rec pending = function
  | Obligation saved -> pending saved.observations
  | Observed _ -> false
  | Deferred deferred -> not (Replays.mem deferred.key)

let defer replay = Deferred {key = Replays.fresh (); replay; lock = Mutex.create ()}

(* One source command has one explicit proof. Save its exact already prepared
   obligation, never the package that introduced its nominal declarations.
   The recipe saves immutable obligation inputs, not checking callbacks. *)
let obligation_observations language goal body =
  let replay control =
    let failed = ref None in
    match Search_control.observe control (fun () ->
        Proof_check.prove ~control ~on_failure:(fun trace -> failed := Some trace) language goal body) with
    | Ok proof -> proof.Proof_check.snapshots
    | Error diagnostic when diagnostic.Diagnostic.exhausted -> raise (Diagnostic.Rejected diagnostic)
    | Error diagnostic -> (match !failed with
        | Some trace -> trace | None -> raise (Diagnostic.Rejected diagnostic)) in
  Obligation {language; goal; observations = defer replay}

let package_proof (command : Theory_syntax.command) = match command.node with
  | Interpretation declaration -> Some declaration.proof
  | Recursive_function declaration -> Some declaration.proof
  | Corecursive_function declaration -> Some declaration.proof
  | Specification declaration -> Some declaration.proof
  | Instance declaration -> Some declaration.proof
  | Quotient declaration -> Some declaration.proof
  | Proved_deriving declaration -> Some declaration.proof
  | Declaration _ | Scope _ | Import _ | Lemma _ | Notepad _ | Lemmas _ | Locale _ | Context _ | Bundle _
  | ML _ | Method _ | Macro _ | Heading _ -> None

type timing = { seconds : float; calls : Proof_method.timed_calls; methods : string list }

type provenance = Ran | Kept | Theorem_kept | Installed

type result = {
  theory : Theory.t;
  source_checked : bool;
  theorem : Kernel.thm option;
  proof : observations;
  occurrences : Parser.occurrence list;
  declared : Documentation.entity list;
  documented : (Documentation.entity list * Documentation.t) list;
  allowed : (Documentation.entity * Pragma.t) list;
  locales : Documentation.entity list;
  warnings : Diagnostic.t list;
  timing : timing option;
  provenance : provenance;
}

type proved_obligation = {
  command : Theory_syntax.command;
  ordinal : int;
  language : Theory.t;
  goal : Tactics.goal;
  source_proof : Proof_text.t;
  certificate : Kernel.thm;
  proof_occurrences : Parser.occurrence list;
  proof_methods : string list;
  proof_seconds : float;
  source_checked : bool;
}

type stored_proof = {
  stored_theorem : Kernel.thm;
  stored_occurrences : Parser.occurrence list;
  stored_methods : string list;
  stored_seconds : float;
}

type image = {
  image_theorem : Theory_syntax.command -> int -> Kernel.signature -> stored_proof option;
  image_outcome : Theory_syntax.command -> int -> bool -> unit;
}

type host = {
  declaration : Theory.t -> Theory_syntax.command -> (Theory.t * Diagnostic.t list, Diagnostic.t) Stdlib.result;
  methods : Theory.t -> Proof_method.extension list;
  close : unit -> unit;
}
(** A host supplies isolated source declarations and untrusted proof tactics.
    The document checker still owns lemma elaboration and proof finalisation. *)

(* What a command declared receives the documentation before it, and a
   documented member its own. A fact an interpretation carried along is the
   source's, and keeps the source's documentation. References are resolved
   once the theory's commands have all been checked ({!resolve}), so for now
   none has a target. *)
let attach ?(members = []) before (command : Theory_syntax.command) (result : result) =
  let allowed = List.concat_map (fun (member : Parser.member) ->
      Option.to_list (Option.map (fun pragma -> member.entity, pragma) (Pragma.allows Missing_documentation member.pragmas))) members in
  let members = List.filter_map (fun (member : Parser.member) ->
      Option.map (fun block -> member.entity, block) member.documentation) members in
  let written = Theory.declared_since before result.theory
    |> List.filter (fun entity -> not (Theory.transported result.theory entity)) in
  (* What the declaration documents itself, as a datatype its eliminator,
     keeps that documentation. *)
  let generated entity = Option.is_some (Theory.documentation result.theory entity)
                         && Option.is_none (Theory.documentation before entity) in
  let unresolved block =
    (match Documentation.diagram_errors block with error :: _ -> raise (Rejected error) | [] -> ());
    fst (Documentation.analyse block ~resolve:(fun _ _ -> [])) in
  let declared (entity : Documentation.entity) block =
    if not (List.exists (fun other -> Documentation.compare_entity entity other = 0) written) then
      raise (Rejected (Diagnostic.error ~code:Diagnostic.Documentation_member ~phase:Diagnostic.Declaration (Documentation.span block)
                         ("This documentation names the " ^ Documentation.kind_name entity.kind ^ " "
                          ^ Ident.to_string entity.name ^ ", which the declaration does not declare."))) in
  try
    let members = List.map (fun (entity, block) -> declared entity block; [entity], unresolved block) members in
    let own = List.concat_map fst members in
    (* A heading documents itself; any other command what it declares. *)
    let[@warning "-4"] leading = match command.documentation, command.node with
      | None, _ -> []
      | Some block, Heading _ -> [[], unresolved block]
      | Some block, _ ->
          if written = [] then
            raise (Rejected (Diagnostic.error ~code:Diagnostic.Documentation_unattached ~phase:Diagnostic.Declaration (Documentation.span block)
                               "This documentation comment documents nothing: the command after it declares nothing."));
          [List.filter (fun entity -> not (generated entity)
                                      && not (List.exists (fun other -> Documentation.compare_entity entity other = 0) own)) written,
           unresolved block] in
    let documented = members @ leading in
    (* Only a lemma has a role; any other command is named by its first word. *)
    let[@warning "-4"] keyword = match command.node with
      | Lemma lemma -> Theory_syntax.role_name lemma.role
      | _ ->
          let text = Source.slice command.range in
          let stop = ref 0 in
          while !stop < String.length text && not (List.mem text.[!stop] [' '; '\t'; '\n'; '\r']) do incr stop done;
          String.sub text 0 !stop in
    let theory = List.fold_left (fun theory entity -> Theory.declared_by theory entity keyword) result.theory written in
    let theory = List.fold_left (fun theory (entities, documentation) ->
        List.fold_left (fun theory entity -> Theory.document theory entity documentation) theory entities)
        theory documented in
    (* What the locale a [context] command reopens is, where it was read. *)
    (* Only entering a context reveals a locale. *)
    let[@warning "-4"] locales = match command.node with
      | Context name -> Theory.resolve_entities result.theory (Some Locale) name
      | _ -> [] in
    Ok {result with theory; declared = written; documented; allowed; locales}
  with Rejected diagnostic -> Error diagnostic

(* Each reference is resolved in the namespace its command was written in,
   among everything the theory declares, so documentation may refer ahead as
   well as back. The theory's own documentation is read in the scope its
   commands leave and, failing that, as the command that declared what it
   names wrote that name. *)
(* Documentation warnings and unused import alias hints, including those a
   reused result carries, are recomputed, since what the whole theory
   writes decides them; every other warning about a command, such as the
   host's or one about its statement, survives resolution. *)
let survives_resolution (warning : Diagnostic.t) =
  not (Documentation.analysed warning) && warning.code <> Diagnostic.Import_unused_alias

(* Each import's unused alias hint, with the command that binds the alias,
   read from the theory's [name.shorter] hints and its text. *)
let with_alias_hints (document : Theory_syntax.t) results =
  let shortened = List.concat_map (fun (result : result) ->
      List.filter (fun (hint : Diagnostic.t) -> hint.code = Diagnostic.Name_shorter) result.warnings) results in
  match Import_aliases.hints document ~shortened with
  | [] -> results
  | hints ->
      List.mapi (fun index (result : result) ->
          match List.nth_opt document.commands index with
          | Some (command : Theory_syntax.command) ->
              let own = List.filter (fun (hint : Diagnostic.t) ->
                  command.range.start <= hint.primary.start && hint.primary.stop <= command.range.stop) hints in
              if own = [] then result else {result with warnings = result.warnings @ own}
          | None -> result) results

let host (result : result) = List.filter survives_resolution result.warnings

let resolve ?(theory_exists = fun _ -> false) (document : Theory_syntax.t) theory results =
  let references scope kind name =
    match Theory.resolve_entities scope kind name with
    | [] when kind = Some Documentation.Theory && theory_exists name ->
        [{Documentation.kind = Theory; name}]
    | found -> found in
  let theory, results = List.fold_left_map (fun theory (result : result) ->
      let scope = Theory.with_scope theory (Theory.scope result.theory) in
      let (theory, warnings), documented = List.fold_left_map (fun (theory, warnings) (entities, documentation) ->
          let documentation, more = Documentation.analyse (Documentation.source documentation)
              ~resolve:(references scope) in
          (List.fold_left (fun theory entity -> Theory.document theory entity documentation) theory entities, warnings @ more),
          (entities, documentation)) (theory, host result) result.documented in
      theory, {result with documented; warnings}) theory results in
  let results = with_alias_hints document results in
  match document.documentation with
  | None -> theory, results, []
  | Some block ->
      (* The theory's documentation introduces what the theory declares. A
         name that the scope its commands leave does not reach, such as a
         lemma of one of its contexts or locales, is also read in the scope
         of each command that declared something it could name, and means
         what that command declared. *)
      let declared_under kind name =
        let written = Ident.components name in
        let ends_with entity =
          let components = Ident.components entity.Documentation.name in
          let skip = List.length components - List.length written in
          skip >= 0 && List.filteri (fun index _ -> index >= skip) components = written in
        List.concat_map (fun (result : result) ->
            if not (List.exists ends_with result.declared) then [] else
            let scope = Theory.with_scope theory (Theory.scope result.theory) in
            List.filter (fun entity -> List.exists (fun own -> Documentation.compare_entity own entity = 0) result.declared)
              (references scope kind name)) results
        |> List.sort_uniq Documentation.compare_entity in
      let theory_references kind name = match references theory kind name with
        | [] -> declared_under kind name
        | found -> found in
      let documentation, warnings = Documentation.analyse block ~resolve:theory_references in
      Theory.document theory (Documentation.theory_entity (Theory.name theory)) documentation, results, warnings

(* Instance members use the ordinary checked declaration packages. Keep their
   evolving theory private until the enclosing obligation has been proved. *)
let instance_definitions ~control ~on_occurrences ~on_members theory (instance : Theory_syntax.instance) =
  let cancelled () = Search_control.poll control; false in
  let read = function Ok value -> value | Error diagnostic -> raise (Rejected diagnostic) in
  let header = Parser.parse_instance_header_range ~cancelled ~on_occurrences
      (Theory.syntax theory) ~scope:(Theory.scope theory) instance.declaration |> read in
  let outer_scope = Theory.scope theory in
  let scope = Namespace.members header.instance_name outer_scope in
  let local = Theory.with_scope theory scope in
  let constraints = List.map (fun dictionary ->
      Ident.of_string (fst (Syntax.destruct_type (Kernel.type_of dictionary)))) header.instance_context in
  let local, definitions = List.fold_left (fun (local, definitions) (member : Theory_syntax.command) ->
      let declaration = Parser.parse_command_range ~fixed:header.instance_context ~cancelled ~on_occurrences
          (Theory.syntax local) ~scope member.range |> read in
      (* An instance body admits three forms of declaration and no other. *)
      let[@warning "-4"] spec, declaration = match declaration with
        | Command.Definition {oracle = true; _} -> Refusal.refuse "an instance's operation cannot be an oracle"
        | Command.Definition {spec; oracle} -> spec, Command.Definition {spec = {spec with context = constraints}; oracle}
        | Command.Function {spec; simp} -> spec, Command.Function {spec = {spec with context = constraints}; simp}
        | Command.Match_function {spec = rich; simp} ->
            Match_spec.metadata rich, Command.Match_function {spec = {rich with context = constraints}; simp}
        | _ -> Refusal.refuse "an instance body may contain only def and fun declarations" in
      if List.rev (List.tl (List.rev (Ident.components spec.name))) <> Ident.components header.instance_name then
        Refusal.refuse "instance definitions must have unqualified names";
      let local, _ = Theory.apply ~origin:member.range local declaration in
      let entity = Documentation.{kind = Constant; name = spec.name} in
      if Option.is_some member.documentation || member.pragmas <> [] then
        on_members {Parser.entity; range = member.range; documentation = member.documentation; pragmas = member.pragmas};
      local, (Ident.basename spec.name, spec.name) :: definitions) (local, []) instance.definitions in
  let bindings superclass = header.instance_operations |> List.filter_map (fun (operation : Parser.instance_operation) ->
      if operation.superclass <> superclass then None else
      let value = match List.assoc_opt (Ident.basename operation.operation) definitions with
        | Some name -> Parser.parse_term (Theory.syntax local) ~scope ~fixed:header.instance_context
            ~expected:operation.ty (Ident.to_string name)
        | None when superclass ->
            (match Dictionary.resolve (Theory.syntax local) ~scope:(List.map Syntax.destruct_variable header.instance_context) operation.ty with
             | Ok value -> value
             | Error message ->
                 let required = Printer.string_of_type (Printer.options (Theory.syntax local)) operation.ty in
                 (* A hidden superclass instance needs an import, not a declaration. *)
                 let hidden = match operation.ty with
                   | Kernel.Type_application ({name = type_class; _}, [Kernel.Type_application _ as carrier], _) ->
                       Class_registry.hidden_at (Theory.syntax local).classes
                         ~type_class:(Ident.of_string type_class) carrier <> None
                   | Kernel.Type_variable _ | Kernel.Type_application _ -> false in
                 raise (Rejected (Diagnostic.error ~code:Diagnostic.Instance_missing_superclass
                   ~phase:Diagnostic.Declaration instance.declaration
                   ("Cannot construct required superclass " ^ required ^ " for instance "
                    ^ Ident.to_string header.instance_class ^ ". " ^ message
                    ^ (if hidden then "." else ". Declare the superclass instance before this one.")))))
        | None -> Refusal.refuse ("nothing is defined for " ^ Ident.basename operation.operation) in
      Some Instance_spec.{name = operation.operation; value}) in
  let spec = Instance_spec.{name = header.instance_name; type_class = header.instance_class;
      head = header.instance_head; context = header.instance_context;
      superclasses = bindings true; methods = bindings false} in
  Instance_spec.check spec;
  local, spec

(* A premise the proof never used is reported where it is written, as
   information: the theorem is sound, and only stronger than it needs to be
   in what it asks. A premise the author did not name is cited by the name
   the statement gives it, [assms] or [assms_i]. *)
let unused_premises range ranges assumptions used =
  List.concat (List.mapi (fun index (name, _) ->
      if used.(index) then [] else
      let where = Option.value ~default:range (List.nth_opt ranges index) in
      [Diagnostic.information ~code:Diagnostic.Statement_unused_premise ~phase:Diagnostic.Declaration where
         (Printf.sprintf "the proof does not use assumption %s" name)]) assumptions)

(* An alternative [a | b] whose [b] never ran, in any run of its script,
   is dead text: [a] succeeded wherever the script ran. It is reported on
   [b], faded, with the edit that writes [a] alone, unless it lies within
   another such alternative, whose edit removes it too. *)
let unreached_alternatives alternatives =
  let key ((script : Proof_script.t), _) = script.range.start, script.range.stop in
  let ran = Hashtbl.create 16 in
  List.iter (fun ((_, reached) as alternative) ->
      Hashtbl.replace ran (key alternative) (reached || Option.value ~default:false (Hashtbl.find_opt ran (key alternative))))
    alternatives;
  let dead = Hashtbl.fold (fun extent reached dead -> if reached then dead else extent :: dead) ran [] in
  let within (start, stop) = List.exists (fun (start', stop') -> (start', stop') <> (start, stop) && start' <= start && stop <= stop') dead in
  let seen = Hashtbl.create 16 in
  List.filter_map (fun ((script : Proof_script.t), _) ->
      let extent = script.range.start, script.range.stop in
      match script.node with
      | Or_else (left, right) when List.mem extent dead && not (within extent) && not (Hashtbl.mem seen extent) ->
          Hashtbl.add seen extent ();
          let kept = Source.slice left.range in
          (* A lone method name kept needs no parentheses: [by (refl | simp)]
             becomes [by refl]. *)
          let text = Source.text script.range.source in
          let rec back index = if index > 0 && (text.[index - 1] = ' ' || text.[index - 1] = '\n') then back (index - 1) else index in
          let rec ahead index = if index < String.length text && (text.[index] = ' ' || text.[index] = '\n') then ahead (index + 1) else index in
          let opening = back script.range.start and closing = ahead script.range.stop in
          let bare = String.for_all (fun c -> c <> ' ' && c <> '\n' && c <> '(') kept in
          let site = if bare && opening > 0 && text.[opening - 1] = '(' && closing < String.length text && text.[closing] = ')'
            then Source.range script.range.source (opening - 1) (closing + 1) else script.range in
          Some {(Diagnostic.information ~code:Diagnostic.Proof_unreached_method ~phase:Diagnostic.Proof right.range
                   (Printf.sprintf "the alternative %s is never tried: %s succeeds wherever the script runs"
                      (Syntax_error.quoted (Source.slice right.range)) (Syntax_error.quoted kept)))
                with suggestions = [{title = "Remove the alternative"; edits = [{range = site; replacement = kept}]}]}
      | Call _ | Then _ | Or_else _ | Try _ | Repeat _ -> None) alternatives
  |> List.sort (fun (a : Diagnostic.t) (b : Diagnostic.t) -> compare a.primary.start b.primary.start)

(* The edit that removes a grade bound, with the blanks that separate it
   from what follows, or else from what precedes it, so that the command
   reads as though it had never been written. *)
let removal (site : Source.range) =
  let text = Source.text site.source in
  let blank index = index >= 0 && index < String.length text && (text.[index] = ' ' || text.[index] = '\t') in
  let rec forward index = if blank index then forward (index + 1) else index in
  let rec backward index = if blank (index - 1) then backward (index - 1) else index in
  let stop = forward site.stop in
  let start = if stop > site.stop then site.start else backward site.start in
  Diagnostic.{range = Source.range site.source start stop; replacement = ""}

(* A grade bound is compared with the least bound the declaration admits:
   the grade the kernel recorded for its proof, joined with the support of
   its statement, as a bound must be ({!Tactics.support}), and with
   [needs], whatever else the declaration holds to its bound besides the
   proof, such as an interpretation's arguments ({!Locale.support}), which
   its obligation need not mention, and the assumptions of the open locale
   that a sublocale's proof starts from, used or not. The theorem carries
   its part however it was obtained, from source or from a theory image,
   and the declaration's own terms are read from its source either way, so
   the comparison does not depend on how. [I] is the default and need not be written. A bound
   above the least one makes the declaration ask for more foundational
   principles than it uses, so it is reported where it is written, with the
   least bound as its fix: removed where that is [I], and lowered to it
   otherwise. The declaration was checked within its bound, so the least
   bound is never above it. *)
let grade_warnings ?(needs = World.intuitionistic) (bound : Theory_syntax.grade_bound option) theorem =
  match bound with
  | None -> []
  | Some {world; site} ->
      let warning code message (suggestion : Diagnostic.suggestion) =
        [{(Diagnostic.warning ~code ~phase:Diagnostic.Declaration site message) with suggestions = [suggestion]}] in
      let remove = Diagnostic.{title = "Remove the grade bound"; edits = [removal site]} in
      let least = World.join (Tactics.support theorem) needs in
      let declared = World_name.name world and name = World_name.name least in
      if World.equal world World.intuitionistic then
        warning Diagnostic.Statement_redundant_grade "grade I is the default; omit the grade bound" remove
      else if World.leq world least then []
      else if World.equal least World.intuitionistic then
        warning Diagnostic.Statement_excess_grade
          (Printf.sprintf "this is proved at grade I, below its bound %s; omit the bound, since grade I is the default" declared)
          remove
      else
        let replacement = if String.starts_with ~prefix:"(" (Source.slice site)
          then "(at grade " ^ name ^ ")" else "grade " ^ name in
        warning Diagnostic.Statement_excess_grade
          (Printf.sprintf "this needs only grade %s, below its bound %s; state it at grade %s" name declared name)
          {title = "State it at grade " ^ name; edits = [{range = site; replacement}]}

(* A Latin type variable that is a near miss of a type in scope, or a free
   variable that is a near miss of a constant, is reported where it is
   written, with the type's or constant's spelling as the fix: it is more
   likely a misspelling than a deliberate variable, and a misspelt name would
   otherwise silently make a statement more general than intended. *)
let resembling occurrences =
  let warning (occurrence : Parser.occurrence) ~code ~read_as ~kind resembled =
    let written = Source.slice occurrence.range in
    {(Diagnostic.warning ~code ~phase:Diagnostic.Elaboration occurrence.range
        (Printf.sprintf "%s is read as %s; the %s %s is in scope"
           (Syntax_error.quoted written) read_as kind (Syntax_error.quoted resembled)))
     with suggestions = [{title = Printf.sprintf "Replace %s with %s" written resembled;
                          edits = [{range = occurrence.range; replacement = resembled}]}]} in
  List.filter_map (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
      | Type_variable (Some resembled) ->
          Some (warning occurrence ~code:Diagnostic.Type_resembles_name ~read_as:"a type variable" ~kind:"type" resembled)
      | Variable {resembles = Some resembled; _} ->
          Some (warning occurrence ~code:Diagnostic.Term_resembles_constant ~read_as:"a free variable" ~kind:"constant" resembled)
      | Type_variable None | Variable {resembles = None; _} | Constant _ | Type_constructor _ | Type_alias _ | Notation _ | Fact _
      | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None) occurrences

(* The hints sought so far for one theory, found or not. A hint is a
   function of the theory, the written name, what was inferred of it and
   whether its type is evidence, so the same question is not asked twice. *)
type hints = {
  type_hints : (string, string option) Hashtbl.t;
  constant_hints : (string, (Parser.inferred_type option * bool * string option) list) Hashtbl.t;
}

let hints () = {type_hints = Hashtbl.create 16; constant_hints = Hashtbl.create 64}

let type_hint hints theory written = match Hashtbl.find_opt hints.type_hints written with
  | Some hint -> hint
  | None -> let hint = Theory.hidden_type_hint theory written in Hashtbl.add hints.type_hints written hint; hint

let constant_hint hints theory written (inferred : Parser.inferred_type option) observing =
  let same_types = List.equal Kernel.type_equal in
  let same (known, evidence, _) = evidence = observing && match known, inferred with
    | None, None -> true
    | Some (known : Parser.inferred_type), Some inferred ->
        Kernel.type_equal known.ty inferred.ty && same_types known.flexible inferred.flexible
    | _ -> false in
  let asked = Option.value ~default:[] (Hashtbl.find_opt hints.constant_hints written) in
  match List.find_opt same asked with
  | Some (_, _, hint) -> hint
  | None ->
      let observed = match inferred with
        | Some {ty; flexible} when observing -> Some (ty, flexible)
        | _ -> None in
      let hint = match inferred with
        | Some {ty; flexible} -> Theory.hidden_constant_hint ~ty ~flexible ?observed theory written
        | None -> Theory.hidden_constant_hint ?observed theory written in
      Hashtbl.replace hints.constant_hints written ((inferred, observing, hint) :: asked);
      hint

(* A variable bound only implicitly, by the statement quantifying it, whose
   name a theory of the loaded ancestry declares as a constant that no
   import makes visible, and whose inferred type that constant's type is
   compatible with, is reported once, at the first such occurrence: the
   author most likely meant the constant, and the statement is otherwise
   silently more general than intended, failing far from the cause. The
   rule is the same in what a command states as in a proof's local
   statements. A misreading shows in the use the text makes of the name:
   applied as the constant is, or used at its type. A variable whose use
   the constant could not have, such as data where the constant is a
   function, is an ordinary variable that shares the constant's name, and
   one whose inferred type is a bare type variable is used at no type in
   particular, which says nothing about the constant
   ({!Theory.hidden_constant_hint}). A variable meant to shadow a
   compatible constant is written among the fixed ones. A variable may
   still share its name with a constant, so this never rejects; the proof
   checker refuses a local claim that generalises such a name, by the
   theory's ancestry alone, before its proof runs. One whose
   name is a locale's in scope is reported as reading that locale, which is
   no term, as a variable ({!Theory.locale_name_hint}). *)
let hidden_warnings ?(defining = fun _ -> false) ~hints theory occurrences =
  let seen = Hashtbl.create 8 in
  List.filter_map (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
      (* A type name read as a type variable that is no near miss of a type
         in scope, which {!resembling} reports, may still name a type the
         scope does not reach. *)
      | Type_variable None ->
          let written = Source.slice occurrence.range in
          if Hashtbl.mem seen written then None else
            Option.map (fun message ->
                Hashtbl.add seen written ();
                Diagnostic.warning ~code:Diagnostic.Type_hidden_type ~phase:Diagnostic.Elaboration occurrence.range message)
              (type_hint hints theory written)
      | Variable {implicit = true; inferred; _} ->
          let written = Source.slice occurrence.range in
          if Hashtbl.mem seen written then None else
            let found code hint = Option.map (fun message ->
                Hashtbl.add seen written ();
                Diagnostic.warning ~code ~phase:Diagnostic.Elaboration occurrence.range message) hint in
            (match Theory.locale_name_hint theory written with
             | Some _ as hint -> found Diagnostic.Term_locale_name hint
             | None ->
                 found Diagnostic.Term_hidden_constant
                   (constant_hint hints theory written inferred (Option.is_some inferred && not (defining occurrence))))
      | Type_variable (Some _) | Variable {implicit = false; _} | Constant _ | Type_constructor _ | Type_alias _ | Notation _ | Fact _
      | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None) occurrences

let hidden_constant_warnings ?defining theory occurrences = hidden_warnings ?defining ~hints:(hints ()) theory occurrences

let encloses (range : Source.range) (inner : Source.range) =
  Source.uri inner.source = Source.uri range.source
  && Source.version inner.source = Source.version range.source
  && range.start <= inner.start && inner.stop <= range.stop

let within range (occurrence : Parser.occurrence) = encloses range occurrence.range

(* What a definition writes: the variables of its equations are deliberate,
   so a constant of a theory the workspace has not loaded with this one,
   which only a variable's inferred type could tie to the name, is not
   looked for. *)
(* Only a declaration has text an occurrence can fall within. *)
let[@warning "-4"] defining (command : Theory_syntax.command) = match command.node with
  | Declaration (_, text) -> within text
  | _ -> fun _ -> false

(* A name read as a variable where a hidden constant was meant leaves a
   statement more general than intended, whose proof may search long
   before it fails: the warning is reported as soon as the name is read,
   once for each name, besides with the command's result. *)
let early_warnings ?defining ~hints ~on_warning theory =
  let warned = Hashtbl.create 4 in
  fun batch ->
    List.iter (fun (warning : Diagnostic.t) ->
        let written = Source.slice warning.primary in
        if not (Hashtbl.mem warned written) then (Hashtbl.add warned written (); on_warning warning))
      (hidden_warnings ?defining ~hints theory batch)

let watch ?on_warning theory =
  let occurrences = ref [] and hints = hints () in
  let early = Option.fold ~none:ignore ~some:(fun on_warning -> early_warnings ~hints ~on_warning theory) on_warning in
  (fun batch ->
     let batch = List.filter (fun occurrence -> not (Notation_availability.written occurrence || Redundant_parentheses.written occurrence)) batch in
     occurrences := List.rev_append batch !occurrences; early batch),
  (fun () -> hidden_warnings ~hints theory (List.rev !occurrences))

(* A proof the caller checks itself, in place of the proof the source gives:
   a research session supplies the theorem it has found. It is given the
   prelude and the labels the prelude binds for the declaration itself, as
   {!Proof_check.prove} is. *)
type prover =
  Theory.t -> (Theory.t * Instance_spec.t * Parser.member list) option -> Tactics.tactic option -> string list ->
  Tactics.goal -> Proof_text.t -> (Proof_check.result, Diagnostic.t) Stdlib.result

type phase_profile = {
  phase_now : unit -> float;
  on_phase : string -> float -> unit;
  on_count : string -> int -> unit;
}

(* What every step of one command reads: the theory it starts from, how its
   proofs are checked, and where what it observes is reported. The references
   are this command's own, and [checked_natively] stays true only while each
   of its proofs has been run from source here. *)
type run = {
  theory : Theory.t;
  command : Theory_syntax.command;
  control : Search_control.t;
  phase_profile : phase_profile option;
  extensions : Proof_method.extension list;
  host : host option;
  prover : prover option;
  prepared_instance : (Theory.t * Instance_spec.t * Parser.member list) option;
  replay : (Search_control.t -> Proof_check.snapshot list) option;
  defer_proofs : bool;
  on_failed_observations : (observations -> unit) option;
  on_proved : (proved_obligation -> unit) option;
  image : image option;
  reuse : image option;
      (* The theorems a previous check of the same command proved, offered
         as [image] offers stored ones; accepted, one stands for the
         authored proof that proved it, so the proof counts as checked. *)
  on_proof_failure : (Proof_check.snapshot list -> unit) option;
  on_occurrences : Parser.occurrence list -> unit;
  cancelled : unit -> bool;
  members : Parser.member list ref;
  next_ordinal : int ref;
  checked_natively : bool ref;
  inherited : (Ident.t * Locale.t) option;
  fixed : Kernel.term list;
  assumptions : (string * Kernel.term) list;
  alternatives : (Proof_script.t * bool) list ref;
      (* Each alternative [a | b] of the command's method scripts, each time
         one succeeded, with whether a call of [b] ran. *)
}

(* A command's result leaving [theory]. Occurrences and documentation are
   those of the whole command, added once it has finished. *)
let finished ?theorem ?(proof = no_observations) ?(warnings = []) (run : run) theory =
  let theory = Theory.unrestrict_local_facts theory in
  {theory; source_checked = !(run.checked_natively); theorem; proof; occurrences = []; declared = [];
   documented = []; allowed = []; locales = []; warnings; timing = None; provenance = Ran}

(* The run of a command that localises only the facts of the open locale its
   text can cite ({!Theory.restrict_local_facts}): a locale's ancestry gives
   it thousands, and a proof cites a few. *)
let restrict_always (run : run) =
  {run with theory = Theory.restrict_local_facts run.theory ~citing:(Source.slice run.command.range)}

(* The run of a command that proves in the open locale. A proof whose
   observations are taken as it runs is not restricted, as they list the
   facts in its context; one whose observations are replayed on request, or
   whose obligation is saved to be observed, is, and the replay is not. *)
let restricted (run : run) =
  if Option.is_none run.replay && not run.defer_proofs then run else restrict_always run

let ordinary (run : run) action =
  try Diagnostic.protect ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration run.command.range action
  with Rejected diagnostic -> Error diagnostic

let profile_phase (run : run) phase work =
  match run.phase_profile with
  | None -> work ()
  | Some {phase_now; on_phase; _} ->
      let started = phase_now () in
      Control_exception.cleanup_first ~finally:(fun () -> on_phase phase (phase_now () -. started)) work

let allowance (bound : Theory_syntax.grade_bound option) =
  Option.fold bound ~none:Theory.allowance ~some:(fun (bound : Theory_syntax.grade_bound) -> bound.world)

let capture_proof ?prelude (run : run) language goal body action =
  (* Package obligations currently have no prelude. Preserve eager execution
     if a future package supplies a callback rather than saving that callback. *)
  let deferred = if run.defer_proofs && Option.is_none prelude then Some (obligation_observations language goal body) else None in
  match action (Option.is_none deferred) with
  | Ok proof ->
      let observations = match deferred with
        | Some observations -> observations
        | None -> observed_snapshots proof.Proof_check.snapshots in
      Ok (proof, observations)
  | Error diagnostic ->
      Option.iter (fun observations -> Option.iter (fun report -> report observations) run.on_failed_observations) deferred;
      Error diagnostic

(* A method resolves its arguments once for each goal and alternative it
   tries, so the same occurrence may be reported many times: each is kept
   once, where it was first reported. *)
let distinct_occurrences occurrences =
  let seen = Hashtbl.create 64 in
  List.filter (fun (o : Parser.occurrence) ->
      let place = (o.range.start, o.range.stop) in
      let kinds = Option.value ~default:[] (Hashtbl.find_opt seen place) in
      not (List.exists (same_kind o.kind) kinds) && (Hashtbl.replace seen place (o.kind :: kinds); true)) occurrences

(* A stored theorem stands for a proof only once it certifies the goal
   this source has just elaborated; otherwise the proof runs. Each offer
   says whether its theorem stands for the authored proof, and how a
   certificate it fails is described; a previous check's comes first. *)
let proof_offers (run : run) =
  if Option.is_none run.prover && run.extensions = [] && Option.is_none run.host
  then List.filter_map Fun.id [Option.map (fun reuse -> reuse, true, "previous check") run.reuse;
                               Option.map (fun image -> image, false, "theory image") run.image]
  else []

let imaged (run : run) local goal current =
  List.find_map (fun ((image : image), source_checked, operation) ->
      Option.bind (image.image_theorem run.command current (Theory.signature local)) (fun stored ->
          let accepted = match Proof_state.try_certify (Theory.signature local) goal ~operation stored.stored_theorem with
            | Ok theorem -> Some ({Proof_check.theorem; snapshots = []; source_checked}, stored.stored_occurrences,
                                  stored.stored_methods, stored.stored_seconds)
            | Error _ -> None in
          image.image_outcome run.command current (Option.is_some accepted);
          accepted)) (proof_offers run)

(* The proof obligation's result, with the occurrences it reported and
   the methods it called.  A proof that is not run reports those its image
   recorded when it did, in the places it would have: the document reads
   the same names either way, and the command's timing counts the same
   methods. The proof's own reports reach [run] through [report]. *)
let proved (run : run) local goal proof action =
  let current = !(run.next_ordinal) in
  incr run.next_ordinal;
  let reported = ref [] in
  let report batch = reported := List.rev_append batch !reported; run.on_occurrences batch in
  let result, methods, seconds = match imaged run local goal current with
    | Some (proof, occurrences, methods, seconds) ->
        if occurrences <> [] then report occurrences;
        Mechanism_usage.note_all methods;
        Ok proof, methods, seconds
    | None ->
        let timer = Runtime_memory.start_timer () in
        let result, methods = Mechanism_usage.recording (fun () -> action report) in
        result, methods, Runtime_memory.working_seconds timer in
  Result.iter (fun (result : Proof_check.result) ->
      run.checked_natively := !(run.checked_natively) && result.source_checked;
      Option.iter (fun observe ->
          observe {command = run.command; ordinal = current; language = local; goal; source_proof = proof;
                   certificate = result.theorem; proof_occurrences = distinct_occurrences (List.rev !reported);
                   proof_methods = methods; proof_seconds = seconds; source_checked = result.source_checked}) run.on_proved) result;
  result

let prove_goal ?prelude ?(own = []) (run : run) goal proof =
  capture_proof ?prelude run run.theory goal proof (fun observe ->
      proved run run.theory goal proof (fun on_occurrences ->
          let prelude = Option.map (fun prepare -> prepare ()) prelude in
          match run.prover with
          | None -> Proof_check.prove ~observe:(observe && Option.is_none run.replay)
                      ?extensions:(match run.extensions with [] -> None | _ -> Some run.extensions)
                      ~control:run.control ?prelude ~own ?on_failure:run.on_proof_failure ~on_occurrences
                      ~on_alternatives:(fun alternative -> run.alternatives := alternative :: !(run.alternatives))
                      run.theory goal proof
          | Some check -> check run.theory None prelude own goal proof))

let prove_at ?prelude ?own run statement bound proof =
  prove_goal ?prelude ?own run (Tactics.mk_goal ~bound statement) proof

let prove ?prelude run statement bound proof =
  prove_at ?prelude run statement (allowance bound) proof

let register theory name attributes =
  if attributes = [] then theory
  else fst (Theory.apply theory (Command.Attributes {name; attributes}))

(* The statement's assumptions are discharged in order and labelled once
   all of them are in hand: each under its own name, and together as the
   bundle [assms]. An [obtains] statement's continuations follow them under
   their case names, outside the bundle. Labels prepend their theorem, so
   they are installed backwards for the bundle's members to keep the order
   written. A locale's assumptions make its bundle only where the lemma
   states none of its own, whose [assms] would otherwise run into it. *)
let introductions ?(bundle = true) ?(aliases = []) ?used (presentation : Lemma_presentation.t) =
  let introductions = List.fold_left (fun tactic variable -> Tactics.then_ tactic (Tactics.x_gen_tac variable))
      Tactics.all_tac presentation.fixed in
  let written = List.length (Lemma_presentation.written_assumptions presentation) in
  let label facts =
    let assumptions = List.filteri (fun index _ -> index < written) facts in
    let continuations = List.filteri (fun index _ -> index >= written) facts in
    let labelled = if bundle then Lemma_presentation.assumption_facts assumptions
      else List.map (fun (name, th) -> (if name = Lemma_presentation.assumptions_bundle then "" else name), th) assumptions in
    let labelled = labelled
      @ List.filter_map (fun (alias, label) -> Option.map (fun th -> alias, th) (List.assoc_opt label assumptions)) aliases
      @ continuations in
    (* Labelling a fact unions its hypothesis into the theorem it helps to
       prove, used or not, so use is read from what the rest of the proof
       returns: tactics applied later are nested inside earlier ones, and
       the theorem this last step receives is the proof's own, whose
       hypotheses contain an assumption exactly when some step used it. *)
    let observe : Tactics.tactic = fun goal ->
      [goal], (function
        | [theorem] ->
            Option.iter (fun used -> List.iteri (fun index (_, assumption) ->
                used.(index) <- List.exists (Kernel.term_equal (Kernel.conclusion assumption)) (Kernel.hypotheses theorem)) assumptions) used;
            theorem
        | _ -> Refusal.refuse "an assumption observer is given exactly one theorem") in
    Tactics.then_ (List.fold_right (fun (name, th) tactic -> Tactics.then_ tactic (Tactics.label_tac name th)) labelled Tactics.all_tac)
      observe in
  (* The coherence premises of the statement's sorts follow the written
     assumptions. They are local facts nobody names, which the methods
     read as they read a class's coherence laws. *)
  let coherence = List.fold_left (fun tactic _ -> Tactics.then_ tactic Tactics.disch_tac)
      Tactics.all_tac presentation.coherence in
  let rec discharge facts rest =
    if List.length facts = written && presentation.coherence <> [] then Tactics.then_ coherence (discharge_rest facts rest)
    else discharge_rest facts rest
  and discharge_rest facts = function
    | [] -> label (List.rev facts)
    | (name, _) :: rest -> Tactics.disch_then (fun th -> discharge ((name, th) :: facts) rest) in
  Tactics.then_ introductions (discharge [] presentation.assumptions)

let locale_facts (run : run) assumptions =
  let context = Kernel.Context.of_terms run.fixed in
  let facts = List.map (fun (name, proposition) -> name, Kernel.assume ~context proposition) assumptions in
  (* An unlabelled parent's assumptions, and those under a namespace of the
     locale that the scope opens, are known by their shorter names too,
     outside the bundle. *)
  Lemma_presentation.assumption_facts facts
  @ List.filter_map (fun (alias, label) -> Option.map (fun th -> alias, th) (List.assoc_opt label facts))
      (Theory.label_aliases run.theory)

(* A local fact above a proof's grade stays out of its context, exactly as
   a theory fact above it does: naming it still finds the locale's exported
   theorem, which is refused where it is used, not here. Every proof that
   starts in the open locale, whatever command states it, sees the same
   facts. *)
let usable_local_facts bound facts =
  let usable th = try Tactics.admit "local fact" (Tactics.mk_goal ~bound Syntax.truth_term) th; true
    with Refusal.Refused _ -> false in
  List.map (fun (name, ths) -> name, List.filter usable ths) facts

(* A fact of the open locale yields its name to a label of the lemma's own,
   which would otherwise gather both, and stays in the context under the
   empty label, so that ‹p› still finds it ({!Theory.locale_labels}). *)
let local_facts ?(own = []) facts introductions =
  let labels = List.concat_map (fun (name, theorems) ->
      let name = if List.mem name own then "" else name in
      (* Install a bundle backwards so name selection keeps its declared order. *)
      List.rev_map (fun theorem -> name, theorem) theorems) facts in
  match labels with
  | [] -> introductions
  | _ -> Tactics.then_ introductions (Tactics.labels_tac labels)

let labelled_local_facts (run : run) bound =
  let facts = usable_local_facts bound (Theory.local_facts run.theory) in
  List.concat_map (fun (name, theorems) -> List.map (fun th -> name, th) theorems) facts

(* The refusal of a declaration that an open locale context cannot hold. *)
let requires_theory_context range =
  Error (Diagnostic.error ~code:Diagnostic.Locale_declaration ~phase:Diagnostic.Declaration range
           "this declaration requires a theory context; close the locale context first")

(* Two checked commands are handled apart; every other declaration is applied
   to the theory as it is. *)
let[@warning "-4"] declaration_command ({theory; command; control; fixed; on_occurrences; cancelled; members; _} as run : run) (text : Source.range) =
  match Parser.parse_command_range ~fixed ~on_occurrences ~on_members:(fun documented -> members := documented)
          ~registered:(Theory.registered_fact theory) ~cancelled (Theory.syntax theory) ~scope:(Theory.scope theory) text with
  | Error diagnostic -> Error diagnostic
  | Ok (Command.Reflection spec) -> ordinary run (fun () ->
      let entry = Reflection_check.declare ~control theory spec in
      let theory, () = Theory.run theory (fun environment -> Environment.register_reflection environment entry) in
      let theory = Theory.record_entity theory {Documentation.kind = Reflection; name = spec.name} in
      finished run theory)
  | Ok (Command.Native_mapping spec) -> ordinary run (fun () ->
      let package = Native_mapping_check.declare ~control ~world:Theory.allowance theory spec
          ~origin:(Some command.range) in
      let theory, () = Theory.run theory (fun environment -> Environment.register_target_mapping environment package) in
      let theory = Theory.record_entity theory {Documentation.kind = Mapping; name = Native_mapping_spec.name spec} in
      finished run theory)
  | Ok declaration -> ordinary run (fun () ->
      let theory, result = Theory.apply ~origin:command.range theory declaration in
      (* Only a definition returns a theorem. *)
      let[@warning "-4"] theorem = match result with Theory.Definition theorem -> Some theorem | _ -> None in
      finished run ?theorem theory)

let lemma_command ({theory; command; replay; fixed; assumptions; on_occurrences; cancelled; _} as run : run) (lemma : Theory_syntax.lemma) =
  let assumption_ranges = ref [] in
  let prepare () =
    let syntax = profile_phase run "statement-syntax" (fun () -> Theory.syntax theory) in
    let parsed = profile_phase run "statement" (fun () ->
        Parser.parse_lemma_range ~fixed ~on_occurrences ~cancelled
          ~on_assumptions:(fun ranges -> assumption_ranges := ranges)
          syntax ~scope:(Theory.scope theory) lemma.statement) in
    match parsed with
    | Error diagnostic -> Error diagnostic
    | Ok presentation ->
        let presentation = {presentation with Lemma_presentation.fixed = List.filter (fun v -> not (Syntax.term_member v fixed)) presentation.fixed} in
        (* The lemma's own labels shadow the open locale's: an assumption of
           the locale labelled alike stays in the context under the empty
           label, as its facts do ({!local_facts}). *)
        let own = List.filter (fun name -> name <> "") (List.map fst presentation.assumptions) in
        let assumptions = List.map (fun (name, proposition) -> (if List.mem name own then "" else name), proposition) assumptions in
        let outer = Lemma_presentation.{fixed; coherence = []; assumptions; conclusion = proposition presentation; case_names = None} in
        let statement = Lemma_presentation.proposition outer in
        (* Fixing and naming are steps of the proof, not of the theorem:
           the obligation stays closed, and the script simply starts after
           them. A lemma that presented nothing supplies no prelude and is
           proved exactly as before. *)
        let bound = allowance lemma.bound in
        let written = Lemma_presentation.written_assumptions presentation in
        (* Unused until observed unused, so a proof that never reports leaves no claim. *)
        let used = Array.make (List.length written) true in
        let make_prelude () =
          let label_aliases, read_facts = profile_phase run "label-aliases" (fun () -> Theory.prepare_local_facts theory) in
          let aliases = List.filter (fun (alias, _) -> not (List.mem alias own)) label_aliases in
          profile_phase run "prelude" (fun () ->
              let read_facts () = match run.phase_profile with
                | None -> read_facts ()
                | Some {phase_now; on_phase; on_count} ->
                    Theory.profile_local_values ~now:phase_now ~phase:on_phase ~count:on_count read_facts in
              let facts = profile_phase run "local-values" read_facts in
              let facts = profile_phase run "local-grade-filter" (fun () -> usable_local_facts bound facts) in
              profile_phase run "local-label-tactics" (fun () ->
                  Tactics.then_ (introductions ~bundle:(presentation.assumptions = []) ~aliases outer)
                    (introductions ~used presentation) |> local_facts ~own facts)) in
        (* A certified image has already discharged the closed source goal.
           Its authored proof and the locale facts that proof would read
           are both needed only if certificate admission falls back. The
           ordinary source route keeps the same preparation profile. *)
        let prelude =
          if proof_offers run <> [] then make_prelude
          else let prepared = make_prelude () in fun () -> prepared in
        Ok (presentation, own, statement, bound, written, used, prelude) in
  match profile_phase run "preparation" prepare with
  | Error diagnostic -> Error diagnostic
  | Ok (presentation, own, statement, bound, written, used, prelude) ->
      match profile_phase run "proof" (fun () -> prove_at run ~prelude ~own statement bound lemma.proof) with
      | Error diagnostic -> Error diagnostic
      | Ok (proof, observations) -> ordinary run (fun () ->
          let theorem = proof.Proof_check.theorem in
          let name = Namespace.qualify (Theory.scope theory) lemma.name in
          let value = Fact_value.make theorem in
          let value = Option.fold ~none:value ~some:(fun names -> Fact_value.name_continuation names value) presentation.case_names in
          let source_signature = match Theory.target theory with
            | None -> Some (Source.range command.range.source command.range.start lemma.statement.stop)
            | Some _ -> None in
          let theory = profile_phase run "transport" (fun () ->
              let theory = Theory.publish_values ~origin:command.range ?written:source_signature theory name [value] in
              register theory name lemma.attributes) in
          let warnings = grade_warnings lemma.bound theorem @ unused_premises lemma.statement !assumption_ranges written used
                         @ unreached_alternatives !(run.alternatives) in
          (* The observations are replayed, not kept, where [replay] says so. *)
          let proof = match replay with Some replay -> defer replay | None -> observations in
          finished run ~theorem ~proof ~warnings theory)

let lemmas_command ({theory; command; control; inherited; fixed; assumptions; on_occurrences; cancelled; _} as run : run) (binding : Theory_syntax.fact_binding) =
  ordinary run (fun () ->
    let read = function Ok value -> value | Error diagnostic -> raise (Rejected diagnostic) in
    let facts = locale_facts run assumptions in
    let local = List.map (fun name -> name, List.filter_map (fun (label, th) ->
        if label = name then Some (Fact_value.make th) else None) facts)
        (List.sort_uniq String.compare (List.map fst facts)) @ Theory.local_values theory in
    let context = Kernel.Context.of_terms fixed in
    let assumptions = List.map (fun (name, proposition) -> name, Kernel.assume ~context proposition) assumptions in
    let resolve (reference : Fact_expression.t) = match List.assoc_opt (Ident.to_string reference.name) local with
      | Some values -> Some values
      | None -> Option.map (fun (fact : Theory.fact) ->
          on_occurrences [{Parser.range = reference.site; kind = Fact (Ident.to_string fact.name)}]; fact.values)
          (Theory.resolve_fact theory reference.name) in
    let term ?expected range = Parser.parse_term_range ~fixed ?expected ~on_occurrences ~cancelled (Theory.syntax theory)
        ~scope:(Theory.scope theory) range |> read in
    let expressions = Fact_expression.parse ~cancelled binding.facts |> read in
    let values = try Proof_facts.evaluate_values ~elaboration_failure:(function Rejected _ | Refusal.Refused _ -> true | _ -> false) ~unknown:(Theory.unknown_fact theory) ~syntax:(Theory.syntax theory) ~scope:(Theory.scope theory) ~control ~resolve ~term ~fixed
        ~mismatch:(Proof_report.premise_mismatch theory ~fixed)
        ~calculation:(Theory.environment theory).calculation
        ~simplifier:(Theory.fact_simplifier theory) expressions
      with Proof_facts.Rejected diagnostic -> raise (Rejected diagnostic) in
    let export theorem =
      let variables = Syntax.variable_set (fixed @ Kernel.context theorem @ Kernel.free_variables (Kernel.conclusion theorem)) in
      (* Fact expressions supply actual theorems. Generalise their remaining
         parameters, but never promote an undischarged hypothesis to a fact. *)
      let theorem = Tactics.finalise Tactics.{ctx = variables; asl = assumptions; ambient = [];
          w = Kernel.conclusion theorem; bound = Kernel.grade theorem} theorem in
      (* Quantify in order of first occurrence, as a lemma statement does;
         a variable only the context mentions comes after the rest. *)
      let occurring = (Statement.make ~fixed (Kernel.conclusion theorem)).parameters in
      let remaining = List.filter (fun v -> not (Syntax.term_member v fixed || Syntax.term_member v occurring)) (Kernel.context theorem) in
      let theorem = Logic.generalise_list (occurring @ Syntax.variable_set remaining) theorem in
      match inherited with None -> theorem | Some (_, locale) -> Locale.export locale theorem in
    let name = Namespace.qualify (Theory.scope theory) binding.name in
    let theory = Theory.publish_values ~origin:command.range theory name (List.map (Fact_value.map export) values) in
    finished run (register theory name binding.attributes))

(* A locale's header is read as its body is, in the context its parents
   make: their definitions at the locale's parameters, their notation and
   their prefixes are in scope in the assumptions, as they are in the body,
   and shadow the same outer names. That context exists only once the
   parents are interpreted at the parameters, so a header with parents and
   assumptions is read first for its parameters, then composed
   provisionally, without its own assumptions, for the assumptions to be
   read in; the locale is then composed from the theory as it was. The
   parents' arguments, which precede the fixes, are read where the locale
   is declared. *)
let locale_command ({theory; on_occurrences; cancelled; _} as run : run) (declaration : Theory_syntax.locale_declaration) =
  let syntax = Theory.syntax theory and scope = Theory.scope theory in
  let parents parameters = List.map (fun (parent : Theory_syntax.locale_parent) ->
      let type_arguments = locale_types theory ~on_occurrences ~cancelled parent.type_arguments in
      let arguments = List.map (fun range ->
          match Parser.parse_term_range ~fixed:parameters ~on_occurrences ~cancelled syntax ~scope range with
          | Ok term -> term | Error diagnostic -> raise (Rejected diagnostic)) parent.arguments in
      let parent' = Theory.{prefix = parent.prefix; labelled = parent.labelled; source = parent.locale; type_arguments; arguments; origin = Some parent.range} in
      (match Diagnostic.protect ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration parent.range
               (fun () -> Theory.check_locale_parent theory ~parameters parent') with
       | Ok _ -> parent'
       | Error diagnostic -> raise (Rejected diagnostic))) declaration.parents in
  let compose (presentation : Lemma_presentation.t) parents =
    let theory = Theory.compose_locale ~opening:declaration.opening theory declaration.name
        ~parameters:presentation.fixed ~assumptions:presentation.assumptions parents in
    finished run theory in
  let read ?parameters syntax scope =
    Parser.parse_context_range ~on_occurrences ~cancelled ?parameters syntax ~scope declaration.context in
  let alone () = match read syntax scope with
    | Error diagnostic -> Error diagnostic
    | Ok presentation -> ordinary run (fun () -> compose presentation (parents presentation.fixed)) in
  if declaration.parents = [] then alone () else
  match Parser.parse_context_parameters_range ~cancelled syntax ~scope declaration.context with
  | Error diagnostic -> Error diagnostic
  | Ok (_, false) -> alone ()
  | Ok (parameters, true) -> ordinary run (fun () ->
      let parents = parents parameters in
      let provisional = Theory.compose_locale ~opening:true theory declaration.name ~parameters ~assumptions:[] parents in
      match read ~parameters (Theory.syntax provisional) (Theory.scope provisional) with
      | Error diagnostic -> raise (Rejected diagnostic)
      | Ok presentation -> compose presentation parents)

let interpretation_command ({theory; command; inherited; fixed; assumptions; on_occurrences; cancelled; _} as run : run) (declaration : Theory_syntax.interpretation) =
  let prepare () =
    if declaration.sublocale && Option.is_none inherited then Refusal.refuse "sublocale requires an open locale context";
    let bound = allowance declaration.bound in
    let name, specification = Theory.locale theory declaration.locale in
    (* The dictionaries of [for α : {c}] are in scope for the arguments,
       which may then use the classes at their own types; the
       interpretation generalises over those it uses. *)
    let dictionaries = match declaration.classes with
      | None -> []
      | Some range ->
          match Parser.parse_sorts_range ~on_occurrences ~cancelled (Theory.syntax theory) ~scope:(Theory.scope theory) range with
          | Ok dictionaries -> dictionaries | Error diagnostic -> raise (Rejected diagnostic) in
    let within = fixed @ dictionaries in
    let arguments = List.map (fun range ->
        match Parser.parse_term_range ~fixed:within ~on_occurrences ~cancelled (Theory.syntax theory)
            ~scope:(Theory.scope theory) range with
        | Ok term -> term | Error diagnostic -> raise (Rejected diagnostic)) declaration.arguments in
    let type_arguments = locale_types theory ~on_occurrences ~cancelled declaration.type_arguments in
    let arguments = Theory.locale_arguments theory ~fixed:within ~name ~type_arguments specification arguments in
    (match List.find_opt (fun d -> not (Syntax.term_member d (Kernel.free_variables_of_list arguments))) dictionaries with
     | Some unused ->
         let _, ty = Syntax.destruct_variable unused in
         Refusal.refuse ("the interpretation's arguments never use the class constraint "
                   ^ Printer.string_of_type_in (Printer.options (Theory.syntax theory)) (Theory.scope theory) ty)
     | None -> ());
    let instance = Locale.instantiate ~name:(Ident.to_string name) specification arguments in
    let ctx = Syntax.variable_set (fixed @ Kernel.free_variables_of_list arguments) in
    let context = Kernel.Context.of_terms ctx in
    let assumed = List.map (fun (name, p) -> name, Kernel.assume ~context p) assumptions in
    (* The proof starts from every assumption of the open locale, each of
       which must lie within the bound whether the proof uses it or not, so
       the declaration holds them to its bound as it does its arguments. *)
    let needs = List.fold_left (fun world (_, th) -> World.join world (Kernel.grade th)) (Locale.support instance) assumed in
    let asl = labelled_local_facts run bound @ Lemma_presentation.assumption_facts assumed in
    arguments, instance, needs, Tactics.{ctx; asl; ambient = []; w = Locale.obligation instance; bound} in
  match profile_phase run "preparation" (fun () -> ordinary run prepare) with
  | Error diagnostic -> Error diagnostic
  | Ok (arguments, instance, needs, goal) ->
      match profile_phase run "proof" (fun () -> prove_goal run goal declaration.proof) with
      | Error diagnostic ->
          Error {diagnostic with details = diagnostic.details
                                           @ [Diagnostic.Explanation (Theory.obligation_explanation theory ~fixed:goal.ctx instance)]}
      | Ok (proof, observations) -> ordinary run (fun () ->
          let theory = profile_phase run "transport" (fun () ->
              Theory.interpret ~origin:command.range theory ~prefix:declaration.prefix
                ~source:declaration.locale ~arguments ~goal proof.theorem) in
          let extra = List.filter (fun v -> not (Syntax.term_member v fixed)) goal.ctx in
          let theorem = Logic.generalise_list extra proof.theorem in
          let theorem = match inherited with None -> theorem | Some (_, locale) -> Locale.export locale theorem in
          let warnings = grade_warnings ~needs declaration.bound proof.theorem in
          finished run ~theorem ~proof:observations ~warnings theory)

(* What a termination relation's free variable most likely meant. The
   relation may mention only the fixed parameters, so a name read as a
   variable there is none deliberately, and a constant of that name that no
   import makes visible is sought whatever its spelling. A type variable of
   the variable's type that neither the relation's type nor a fixed
   parameter's has was left by inference, as the element type of the
   [length] in [measure length] is where [measure] is unknown, so the
   constant may specialise it. *)
let relation_variable theory ~rigid variable =
  let name, ty = Syntax.destruct_variable variable in
  let rigid = List.concat_map Kernel.type_variables rigid in
  let flexible = List.filter (fun v -> not (Syntax.type_member v rigid)) (Kernel.type_variables ty) in
  Theory.hidden_constant_hint ~ty ~flexible ~observed:(ty, flexible) ~misread:true theory name

let single_recursion ({theory; command; control; fixed; on_occurrences; cancelled; _} as run : run) (function_ : Theory_syntax.recursive_function) ~with_defaults ~(spec : Definition_spec.t) ~simp ~literals ~analyse =
  (match ordinary run (fun () ->
       let count = List.length fixed + List.length spec.context in
       let arguments = (List.hd spec.clauses).arguments |> List.map Definition_spec.pattern_term in
       let parameters = List.filteri (fun index _ -> index < count) arguments in
       let explicit = List.filteri (fun index _ -> index >= count) arguments in
       if explicit = [] then Refusal.refuse "recursion: expected an explicit argument";
       let expected =
         let module T = (val Theory.tuple theory) in
         let input = T.tuple_type (List.map Kernel.type_of explicit) in
         Syntax.make_function_type (input, Syntax.make_function_type (input, Kernel.prop_type)) in
       parameters, expected) with
   | Error diagnostic -> Error diagnostic
   | Ok (parameters, expected) ->
  (match Parser.parse_term_range ~fixed:parameters ~expected ~on_occurrences ~cancelled
      (Theory.syntax theory) ~scope:(Theory.scope theory) function_.relation with
   | Error diagnostic -> Error diagnostic
   | Ok relation ->
       (* Reading the calls may certify a container they pass through,
          declaring its operations, which the obligation and the definition
          name: both are made in the theory that declares them. *)
       match ordinary run (fun () -> Theory.run theory (fun environment ->
           let analysis = analyse environment in
           (* The clause is unnecessary where the search along the
              arguments' subterms, which a clause-free [fun] makes,
              finds an order. *)
           let found = match Subterm_recursion.plan environment ~tuple:(Theory.tuple theory)
                               ~fact:(Theory.recursion_fact theory) analysis with
             | _ -> true
             | exception Subterm_recursion.No_order _ -> false in
           let rigid = expected :: List.map Kernel.type_of parameters in
           Well_founded_definition.prepare ~describe:(relation_variable theory ~rigid) ~order:relation analysis, found)) with
       | Error diagnostic -> Error diagnostic
       | Ok (analysed, (prepared, found)) ->
           let run = {run with theory = analysed} in
           let bound = allowance function_.bound in
           match prove_at run (Well_founded_definition.obligation prepared) bound function_.proof with
           | Error diagnostic -> Error diagnostic
           | Ok (proof, observations) -> ordinary run (fun () ->
               let theory, theorem = Theory.finish_recursion ~origin:command.range ~control ~simp ~literals analysed spec
                   ~bound prepared proof.theorem in
               let theory = with_defaults theory in
               let warnings = grade_warnings function_.bound proof.theorem @ if not found then [] else
                   [Diagnostic.warning ~code:Diagnostic.Recursion_unnecessary_termination ~phase:Diagnostic.Declaration command.range
                      "termination clause unnecessary: the recursive calls decrease along the subterms of the arguments in an order found automatically, so the clause can be removed"] in
               finished run ~theorem ~proof:observations ~warnings theory)))

let mutual_recursion ({theory; command; control; fixed; on_occurrences; cancelled; _} as run : run) (function_ : Theory_syntax.recursive_function) ~with_defaults ~specs ~simp =
  (match ordinary run (fun () ->
       if fixed <> [] then
         Refusal.refuse "fun: functions defined together are defined in a theory context; close the locale context first";
       let explicit = (List.hd (List.hd specs).Definition_spec.clauses).arguments |> List.map Definition_spec.pattern_term in
       let module T = (val Theory.tuple theory) in
       let input = T.tuple_type (List.map Kernel.type_of explicit) in
       Syntax.make_function_type (input, Syntax.make_function_type (input, Kernel.prop_type))) with
   | Error diagnostic -> Error diagnostic
   | Ok expected ->
  (match Parser.parse_term_range ~expected ~on_occurrences ~cancelled
      (Theory.syntax theory) ~scope:(Theory.scope theory) function_.relation with
   | Error diagnostic -> Error diagnostic
   | Ok relation ->
       (* As for one function, the obligation and the definition are made
          where the reading of the calls left the theory. *)
       match ordinary run (fun () -> Theory.run theory (fun environment ->
           let analysis = match Mutual_definition.analyse environment ~control ~tuple:(Theory.tuple theory) specs with
             | analysis -> analysis
             | exception Mutual_definition.Different_arguments reason -> Refusal.refuse reason in
           let tupled = Mutual_definition.tupled analysis in
           let found = match Subterm_recursion.plan environment ~tuple:(Theory.tuple theory)
                               ~fact:(Theory.recursion_fact theory) tupled with
             | _ -> true
             | exception Subterm_recursion.No_order _ -> false in
           let describe = relation_variable theory ~rigid:[expected] in
           let prepared = Well_founded_definition.prepare ~describe ~order:relation tupled in
           analysis, prepared, found)) with
       | Error diagnostic -> Error diagnostic
       | Ok (analysed, (analysis, prepared, found)) ->
           let run = {run with theory = analysed} in
           let bound = allowance function_.bound in
           match prove_at run (Well_founded_definition.obligation prepared) bound function_.proof with
           | Error diagnostic -> Error diagnostic
           | Ok (proof, observations) -> ordinary run (fun () ->
               let theory, theorem = Theory.finish_mutual_recursion ~origin:command.range ~control ~simp analysed specs
                   ~bound analysis prepared proof.theorem in
               let theory = with_defaults theory in
               let warnings = grade_warnings function_.bound proof.theorem @ if not found then [] else
                   [Diagnostic.warning ~code:Diagnostic.Recursion_unnecessary_termination ~phase:Diagnostic.Declaration command.range
                      "termination clause unnecessary: the recursive calls decrease along the subterms of the arguments in an order found automatically, so the clause can be removed"] in
               finished run ~theorem ~proof:observations ~warnings theory)))

(* This command expects one form of parsed declaration; any other is refused. *)
let[@warning "-4"] recursive_function ({theory; control; fixed; on_occurrences; cancelled; members; _} as run : run) (function_ : Theory_syntax.recursive_function) =
  let declared_defaults = ref None in
  let parsed = Parser.parse_command_range ~termination:true ~fixed ~on_occurrences ~cancelled
      ~on_members:(fun documented -> members := documented) (Theory.syntax theory) ~scope:(Theory.scope theory) function_.declaration
               |> Result.map (function
                   | Command.Defaulted {command; constant; defaults} ->
                       declared_defaults := Some (constant, defaults); command
                   | command -> command) in
  let with_defaults theory = match !declared_defaults with
    | Some (constant, defaults) -> Theory.register_type_defaults theory constant defaults
    | None -> theory in
  match parsed with
  | Error diagnostic -> Error diagnostic
  | Ok (Command.Function {spec; simp}) ->
      single_recursion run function_ ~with_defaults ~spec ~simp ~literals:false ~analyse:(fun environment ->
          Well_founded_definition.analyse environment ~control ?resolve:(Theory.containers theory environment ~name:spec.name)
            ~tuple:(Theory.tuple theory) ~parameters:fixed spec)
  | Ok (Command.Match_function {spec = rich; simp}) ->
      single_recursion run function_ ~with_defaults ~spec:(Match_spec.metadata rich) ~simp
        ~literals:(Match_spec.has_literals rich) ~analyse:(fun environment ->
          Well_founded_definition.analyse_match environment ~control ?resolve:(Theory.containers theory environment ~name:rich.name)
            ~tuple:(Theory.tuple theory) ~parameters:fixed rich)
  | Ok (Command.Mutual_function {specs; simp}) -> mutual_recursion run function_ ~with_defaults ~specs ~simp
  | Ok _ -> ordinary run (fun () -> Refusal.refuse "termination belongs to a function declaration")

(* This command expects one form of parsed declaration; any other is refused. *)
let[@warning "-4"] corecursive_function ({theory; command; on_occurrences; cancelled; _} as run : run) (function_ : Theory_syntax.specification) =
  match Parser.parse_command_range ~on_occurrences ~cancelled (Theory.syntax theory)
     ~scope:(Theory.scope theory) function_.declaration with
  | Error diagnostic -> Error diagnostic
  | Ok (Command.Corec presentation) ->
      (* Equations in constructor form are specified by their observations. *)
      (match ordinary run (fun () ->
           let environment = Environment.create (Theory.environment theory) in
           let observed = Corec_view.observe (Environment.syntax environment) presentation in
           observed, Corec.specification environment (Option.fold ~none:presentation ~some:fst observed)) with
       | Error diagnostic -> Error diagnostic
       | Ok (observed, specification) ->
           match prove run (Specification_spec.goal (Theory.syntax theory).classes specification) function_.bound function_.proof with
           | Error diagnostic -> Error diagnostic
           | Ok (proof, observations) -> ordinary run (fun () ->
               let theory, theorem = Theory.apply_specification ~origin:command.range theory specification proof.theorem in
               let name = Ident.make (Ident.components presentation.name @ ["simps"]) in
               let theory = Theory.publish ~origin:command.range theory name (Logic.conjuncts theorem) in
               let theory = match observed with
                 | Some (_, view) ->
                     Theory.publish ~origin:command.range theory (Ident.make (Ident.components presentation.name @ ["equations"]))
                       (Corec_view.restate (Theory.syntax theory) view (Logic.conjuncts theorem))
                 | None -> theory in
               finished run ~theorem ~proof:observations ~warnings:(grade_warnings function_.bound proof.theorem) theory))
  | Ok _ -> ordinary run (fun () -> Refusal.refuse "productivity belongs to a cofun declaration")

let specification_command ({theory; command; on_occurrences; cancelled; _} as run : run) (specification : Theory_syntax.specification) =
  let declared_defaults = ref None in
  match Parser.parse_specification_range ~on_occurrences ~on_defaults:(fun declared -> declared_defaults := Some declared)
          ~cancelled (Theory.syntax theory) ~scope:(Theory.scope theory) specification.declaration with
  | Error diagnostic -> Error diagnostic
  | Ok spec ->
      match prove run (Specification_spec.goal (Theory.syntax theory).classes spec) specification.bound specification.proof with
      | Error diagnostic -> Error diagnostic
      | Ok (proof, observations) -> ordinary run (fun () ->
          let theory, theorem = Theory.apply_specification ~origin:command.range ?defaults:!declared_defaults theory spec proof.theorem in
          let name = Ident.make (Ident.components spec.name @ ["spec"]) in
          let theory = register theory name specification.attributes in
          finished run ~theorem ~proof:observations ~warnings:(grade_warnings specification.bound proof.theorem) theory)

(* An instance states nothing of its own: its obligation is the class's
   laws at the operations it supplies, which only the class knows, so the
   goal is assembled after the declaration is read. *)
let instance_command ({theory; command; control; extensions; prover; prepared_instance; on_occurrences; members; on_proof_failure; _} as run : run) (instance : Theory_syntax.instance) =
  match ordinary run (fun () -> match prepared_instance with
     | Some (local, spec, documentation) -> members := documentation; local, spec
     | None -> instance_definitions ~control ~on_occurrences
         ~on_members:(fun member -> members := member :: !members) theory instance) with
  | Error diagnostic -> Error diagnostic
  | Ok (local, spec) ->
      match ordinary run (fun () -> Theory.obligation local spec) with
      | Error diagnostic -> Error diagnostic
      | Ok goal ->
          let checked = (fun bound ->
              let goal = Tactics.mk_goal ~bound goal in
              capture_proof run local goal instance.proof (fun observe ->
                proved run local goal instance.proof (fun on_occurrences -> match prover with
                  | Some check -> check local (Some (local, spec, !members)) None [] goal instance.proof
                  | None -> Proof_check.prove ~observe ~extensions ~control ?on_failure:on_proof_failure ~on_occurrences local goal instance.proof))) (allowance instance.bound) in
          match checked with
          | Error diagnostic -> Error diagnostic
          | Ok (proof, observations) -> ordinary run (fun () ->
              let local, _ = Theory.apply ~origin:command.range local (Command.Instance (spec, proof.theorem)) in
              let theory = Theory.with_scope local (Theory.scope theory) in
              finished run ~theorem:proof.theorem ~proof:observations ~warnings:(grade_warnings instance.bound proof.theorem) theory)

(* A quotient's obligation, that its relation is an equivalence, is
   stated by the package once the relation has been read. *)
let quotient_command ({theory; command; on_occurrences; cancelled; _} as run : run) (quotient : Theory_syntax.quotient) =
  match Parser.parse_quotient_range ~on_occurrences ~cancelled (Theory.syntax theory) ~scope:(Theory.scope theory) quotient.declaration with
  | Error diagnostic -> Error diagnostic
  | Ok spec ->
      match ordinary run (fun () -> Quotient_spec.obligation spec) with
      | Error diagnostic -> Error diagnostic
      | Ok goal ->
          match prove run goal quotient.bound quotient.proof with
          | Error diagnostic -> Error diagnostic
          | Ok (proof, observations) -> ordinary run (fun () ->
              let theory, _ = Theory.apply ~origin:command.range theory (Command.Quotient (spec, proof.theorem)) in
              finished run ~theorem:proof.theorem ~proof:observations ~warnings:(grade_warnings quotient.bound proof.theorem) theory)

(* A comprehension's invariance under its host's map is stated by the
   deriving package once the request's map has been read. *)
(* This command expects one form of parsed declaration; any other is refused. *)
let[@warning "-4"] deriving_command ({theory; command; on_occurrences; cancelled; _} as run : run) (deriving : Theory_syntax.quotient) =
  match Parser.parse_command_range ~on_occurrences ~registered:(Theory.registered_fact theory) ~cancelled
          (Theory.syntax theory) ~scope:(Theory.scope theory) deriving.declaration with
  | Error diagnostic -> Error diagnostic
  | Ok (Command.Deriving {request; _}) ->
      (match ordinary run (fun () -> Theory.deriving_obligation theory request) with
       | Error diagnostic -> Error diagnostic
       | Ok goal ->
           match prove run goal deriving.bound deriving.proof with
           | Error diagnostic -> Error diagnostic
           | Ok (proof, observations) -> ordinary run (fun () ->
               let theory, _ = Theory.apply ~origin:command.range theory
                   (Command.Deriving {request; invariance = Some proof.theorem}) in
               finished run ~theorem:proof.theorem ~proof:observations ~warnings:(grade_warnings deriving.bound proof.theorem) theory))
  | Ok _ -> ordinary run (fun () -> Refusal.refuse "a proof after deriving is of a comprehension's invariance")

let macro_command ({theory; command; extensions; on_occurrences; _} as run : run) (macro : Theory_syntax.macro) =
  (* The script is read where it is declared, and the macro is a method
     like the others: it may neither shadow a built-in one nor share the
     name of another. *)
  let canonical = Ident.to_string (Namespace.qualify (Theory.scope theory) macro.name) in
  if List.mem_assoc (Ident.to_string macro.name) Proof_method.documentation then
    Error (Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration command.range
             (Ident.to_string macro.name ^ " is a built-in proof method"))
  else if List.exists (fun (name, _) -> Ident.to_string name = canonical) extensions then
    Error (Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration command.range
             ("proof method " ^ canonical ^ " is already declared"))
  else
    (match Proof_method.check_macro ~extensions ~on_occurrences theory macro.name macro.script with
     | Error diagnostic -> Error diagnostic
     | Ok () -> ordinary run (fun () ->
         finished run (Theory.define_macro ~origin:command.range theory macro.name macro.script)))

(* A declaration in embedded OCaml, which only an isolated host can run. *)
let hosted_command ({theory; command; host; _} as run : run) (entity : Documentation.entity) =
  match host with
  | None -> Error (Diagnostic.error ~code:Diagnostic.Extension_host_required ~phase:Diagnostic.Extension command.range
      "embedded OCaml requires an isolated extension host")
  | Some host ->
      Result.map (fun (theory, warnings) -> finished run ~warnings (Theory.record_entity theory entity))
        (host.declaration theory command)

let dispatch ({theory; command; control; on_occurrences; inherited; fixed; assumptions; extensions; _} as run : run) =
  match command.node with
  | Heading _ -> Ok (finished run theory)
  | Import {path; alias; opened; public} -> ordinary run (fun () ->
      finished run (fst (Theory.apply theory (Command.Import {path; alias; opened; public}))))
  | Scope scope -> ordinary run (fun () ->
      finished run (fst (Theory.apply ~origin:command.range theory scope)))
  | Declaration (kind, text) when Option.is_some inherited
                                 && not (List.mem kind [Attributes; Notation; Include; Definition; Function; Registration]) ->
      requires_theory_context text
  | Declaration (_, text) -> declaration_command run text
  | Lemma lemma -> lemma_command (restricted run) lemma
  | Lemmas binding -> lemmas_command (restrict_always run) binding
  | Notepad body ->
      let facts = locale_facts run assumptions @ labelled_local_facts run Theory.allowance in
      (match Proof_check.notepad ~extensions ~control ?on_failure:run.on_proof_failure ~on_occurrences
          theory ~variables:fixed ~facts body with
       | Error diagnostic -> Error diagnostic
       | Ok proof -> Ok (finished run ~proof:(observed_snapshots proof) theory))
  | Bundle declaration ->
      Result.map (finished run)
        (Bundle_check.define ~on_occurrences ~control ~range:command.range theory declaration.name declaration.declarations)
  | Locale declaration -> locale_command run declaration
  | Context name when Option.is_none (Theory.resolve_locale theory name) ->
      Error (Diagnostic.error ~code:Diagnostic.Locale_unknown ~phase:Diagnostic.Declaration command.range
               ("unknown locale " ^ Ident.to_string name))
  | Context name -> ordinary run (fun () -> finished run (Theory.enter_locale theory name))
  | Interpretation declaration -> interpretation_command (restricted run) declaration
  | Recursive_function function_ -> recursive_function run function_
  | (Specification _ | Instance _ | Quotient _ | Proved_deriving _ | Corecursive_function _) when Option.is_some inherited ->
      requires_theory_context command.range
  | Corecursive_function function_ -> corecursive_function run function_
  | Specification specification -> specification_command run specification
  | Instance instance -> instance_command run instance
  | Quotient quotient -> quotient_command run quotient
  | Proved_deriving deriving -> deriving_command run deriving
  | Macro macro -> macro_command run macro
  | ML ml -> hosted_command run {kind = Module; name = Namespace.qualify (Theory.scope theory) ml.name}
  | Method method_ -> hosted_command run {kind = Method; name = method_.name}

(* A text that does not elaborate may have been written for a notation
   that is not in scope, and read by another with the same tokens; the
   failure may lie in a subterm of that reading, so the lines it spans
   are searched for the notation. It may equally have named a constant
   that no import makes visible, which it then read as a variable whose
   type nothing determines, so they are searched for such names too. A
   text that does not parse may likewise have been written for a notation
   out of scope that shares its opening literal with one in scope, as
   [let y = x in y] does with a binding [let y ← p in q]: the parse then
   fails at a literal of the notation out of scope, which is named. Every
   parse failure is so annotated, whatever its kind: a symbol of several
   characters out of scope, as [≤?] is where [Order.Linear] is not
   opened, is read as shorter symbols, so that two of its uses in one
   formula read as a chain of [≤] that does not associate. *)
(* With no notation in scope sharing its opening literal, a text written
   for one out of scope is read by what is in scope, its words as names,
   as [let y = x in case y of …] is without any let notation, and fails
   only where that reading gives out, which may be far from the notation.
   When the text up to the failure writes every literal of such a
   notation, the failure is located at its opening literal, the last one
   before, and names it, the parse error being related. That text is the
   fragment the failure is in, since each fragment of a proof is read on
   its own, and the proof's own syntax is read by no notation at all. *)
let misread theory (command : Theory_syntax.command) (diagnostic : Diagnostic.t) =
  let proofs = Theory_syntax.proofs command in
  let start = List.fold_left (fun start (proof : Proof_text.t) ->
      if encloses proof.range diagnostic.primary then (Proof_text.innermost proof diagnostic.primary).start else start)
      command.range.start proofs in
  let before = Source.range diagnostic.primary.source start diagnostic.primary.start in
  let begins spelling = List.exists (fun (notation : Mixfix.t) -> match notation.pattern with
      | first :: _ -> List.mem spelling (Option.value (Mixfix.literal_spellings first) ~default:[])
      | [] -> false) (Notation.mixfixes (Notation.in_scope (Theory.scope theory) (Theory.syntax theory).notation)) in
  let unread proof = match Proof_text.failure proof with
    | Some (failure : Diagnostic.t) -> failure.primary.start = diagnostic.primary.start && failure.message = diagnostic.message
    | None -> false in
  if List.exists unread proofs then diagnostic
  else match Theory.missing_notation theory (Source.slice before) with
  | Some ((_ :: _) as opening, note) ->
      let tokens = try Lexer.scan_theory before with Lexer.Error _ -> [||] in
      (match Array.fold_left (fun last (token : Lexer.token) ->
           if List.mem (Lexer.spelling token) opening then Some token else last) None tokens with
       | Some token when not (begins (Lexer.spelling token)) ->
           {diagnostic with primary = token.range;
                            message = Printf.sprintf "“%s” begins no notation in scope%s" (Lexer.spelling token) note;
                            related = {Diagnostic.range = diagnostic.primary; message = "the text then fails to parse here: "
                                                                               ^ diagnostic.message} :: diagnostic.related}
       | Some _ | None -> diagnostic)
  | _ -> diagnostic

let lines (range : Source.range) =
  let first = (Source.position range.source range.start).line
  and last = (Source.position range.source range.stop).line in
  String.concat "\n" (List.init (last - first + 1) (fun index -> Source.line range.source (first + index)))

let explained theory (command : Theory_syntax.command) (diagnostic : Diagnostic.t) =
  if diagnostic.phase = Diagnostic.Elaboration
     && List.mem diagnostic.code [Diagnostic.Elaboration_failed; Diagnostic.Elaboration_application; Diagnostic.Elaboration_dictionary;
                                   Diagnostic.Elaboration_unknown] then
    let text = lines diagnostic.primary in
    (* A notation that spans lines writes only some of its literals on the
       failure's, as [if c then x] does before an [else y] on the next: it
       is named when they write one of them and the command all of them. *)
    let notation = match Theory.notation_note theory text with
      | "" -> Theory.notation_note ~near:text theory (Source.slice command.range)
      | note -> note in
    (* A locale's own declaration, reopening and interpretations name it
       where it is meant, never as a term, and a failure reported outside
       the command, as at a view an interpretation made, is in text the
       command did not write. *)
    let locales =
      encloses command.range diagnostic.primary
      && match command.node with
      | Locale _ | Context _ | Interpretation _ -> false
      | Declaration _ | Scope _ | Import _ | Lemma _ | Notepad _ | Lemmas _ | Bundle _ | Recursive_function _
      | Corecursive_function _ | Specification _ | Instance _ | Quotient _ | Proved_deriving _ | ML _ | Method _
      | Macro _ | Heading _ -> true in
    {diagnostic with message = diagnostic.message ^ notation ^ Theory.hidden_constant_note ~locales theory text}
  else if diagnostic.phase = Diagnostic.Parsing then
    let found = Source.slice diagnostic.primary in
    if found = "" then diagnostic
    else match Theory.notation_note ~found theory (lines diagnostic.primary) with
      | "" when diagnostic.code = Diagnostic.Parse_expected -> misread theory command diagnostic
      | "" -> diagnostic
      | note -> {diagnostic with message = diagnostic.message ^ note}
  else diagnostic

let advisory hints =
  try hints () with exn when not (Control_exception.is_control exn) -> []

let execute_with ?prover ?prepared_instance ?replay ?phase_profile ?(defer_proofs = false) ?on_failed_observations ?on_proved ?image ?reuse ?(extensions = []) ?host ?control ?on_proof_failure ?on_occurrences ?on_warning
    ?(observed = ignore) theory (command : Theory_syntax.command) =
  let report_occurrences = on_occurrences in
  let members = ref [] in
  let occurrences = ref [] and written = ref [] and parenthesised = ref [] in
  let defining = defining command and hints = hints () in
  let early = Option.fold ~none:ignore ~some:(fun on_warning ->
      early_warnings ~defining ~hints ~on_warning theory) on_warning in
  let on_occurrences batch =
    let applications, batch = List.partition Notation_availability.written batch in
    let fragments, batch = List.partition Redundant_parentheses.written batch in
    written := List.rev_append applications !written;
    parenthesised := List.rev_append fragments !parenthesised;
    observed batch; occurrences := List.rev_append batch !occurrences; early batch in
  let control = Search_control.resolve control in
  let extensions = extensions @ (match host with None -> [] | Some host -> host.methods theory) in
  let inherited = Theory.target theory in
  let run = {
    theory; command; control; phase_profile; extensions; host; prover; prepared_instance; replay; on_failed_observations;
    on_proved; image; reuse; on_proof_failure; on_occurrences; members; inherited; alternatives = ref [];
    defer_proofs = defer_proofs && extensions = [] && Option.is_none host && Option.is_none prover;
    cancelled = (fun () -> Search_control.poll control; false);
    next_ordinal = ref 0;
    checked_natively = ref (Option.is_none prover);
    fixed = (match inherited with None -> [] | Some (_, locale) -> Locale.parameters locale);
    assumptions = (match inherited with None -> [] | Some (_, locale) -> Locale.assumptions locale);
  } in
  (* Each command reports its own failures at their own ranges; this only
     locates a failure none of them claimed, at the command, so that it never
     escapes the checker. A budget a declaration exhausted is reported the
     same way; cancellation still propagates. *)
  let result = try dispatch run with
    | Refusal.Refused {reason = message; _} ->
        Error (Diagnostic.error ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration command.range message)
    | Search_control.Resource_limit {message; _} ->
        Error (Diagnostic.exhaustion ~code:Diagnostic.Declaration_resource ~phase:Diagnostic.Declaration command.range message) in
  let result = Result.map_error (explained theory command) result in
  let result = Result.bind result (attach ~members:!members theory command) in
  let occurrences = distinct_occurrences (List.rev !occurrences) |> Kinds.share in
  Option.iter (fun report -> report occurrences) report_occurrences;
  let hidden = hidden_warnings ~defining ~hints theory occurrences in
  (* A command that fails, its proof perhaps defeated by a statement more
     general than meant, says which names it read as variables where a
     hidden constant was meant, unless its message already does. *)
  let result = Result.map_error (fun (diagnostic : Diagnostic.t) ->
      let related = List.filter_map (fun (warning : Diagnostic.t) ->
          if Text.contains diagnostic.message warning.message then None
          else Some {Diagnostic.range = warning.primary; message = warning.message}) hidden in
      {diagnostic with related = diagnostic.related @ related}) result in
  Result.map (fun result -> {result with occurrences;
                                        warnings = result.warnings @ resembling occurrences @ hidden
                                                   @ advisory (fun () -> Notation_availability.hints (List.rev !written))
                                                   @ advisory (fun () -> Redundant_parentheses.hints (List.rev !parenthesised))}) result

(* What a trace calls a command: a lemma by its name, anything else by the
   start of its source. *)
(* Only a lemma has a name of its own. *)
let[@warning "-4"] command_label (command : Theory_syntax.command) = match command.node with
  | Lemma lemma -> Ident.to_string lemma.name
  | _ ->
      let text = Source.slice command.range in
      let first = match String.index_opt text '\n' with Some i -> String.sub text 0 i | None -> text in
      Proof_trace.summary first

(* A method's [(trace)] modifier reports what it recorded as information at
   the method, with the facts of the theory it ran in named. *)
let trace_information theory =
  match Proof_trace.take_local () with
  | [] -> []
  | reports ->
      let names = Proof_profile.names (List.map (fun (fact : Theory.fact) ->
          Ident.to_string fact.name, fact.theorems) (Theory.facts theory)) in
      List.filter_map (fun (report : Proof_trace.report) ->
          Option.map (fun range ->
              Diagnostic.information ~code:Diagnostic.Proof_trace ~phase:Diagnostic.Proof range
                (Proof_profile.text ~names ~tree:true ~max_lines:80 report)) (Option.bind report.location Trace_location.range)) reports

(* A warning checking a proof gave the author ({!Proof_trace.warn}), with
   the code of its concern, where it was given, or at [at] where it names
   no source. *)
let proof_warning ~at (warning : Proof_trace.warning) =
  let range = Option.value ~default:at (Option.bind warning.at Trace_location.range) in
  let code = match warning.concern with
    | Proof_trace.Fallback -> Diagnostic.Proof_fallback
    | Variable_conclusion -> Diagnostic.Proof_variable_conclusion in
  Diagnostic.warning ~code ~phase:Diagnostic.Proof range warning.message

let collect_proof_warnings ?on_warning ~at action =
  let collected = ref [] in
  let result = Proof_trace.collect_warnings (fun warning ->
      let diagnostic = proof_warning ~at warning in
      collected := diagnostic :: !collected;
      Option.iter (fun on_warning -> on_warning diagnostic) on_warning) action in
  result, List.rev !collected

(* A failure of the checker itself fails only this command: any exception
   that is not control becomes an internal diagnostic here, so the theory
   fails and the rest of a load goes on. *)
(* Native lemmas can replay the command itself. Packages instead save their
   already prepared obligation, including any private nominal declarations. *)
let plain_lemma ?host ?extensions (command : Theory_syntax.command) =
  Option.is_none host && (match extensions with None | Some [] -> true | Some _ -> false)
  && ((match command.node with Lemma _ -> true | _ -> false) [@warning "-4"])

let rec replay_observations theory command control =
  let failed = ref None in
  match execute ~control ~on_proof_failure:(fun trace -> failed := Some trace) theory command with
  | Ok result -> snapshots result.proof
  | Error diagnostic when diagnostic.Diagnostic.exhausted -> raise (Diagnostic.Rejected diagnostic)
  | Error diagnostic -> (match !failed with
      | Some trace -> trace
      | None -> raise (Diagnostic.Rejected diagnostic))

and execute ?(observe = true) ?extensions ?host ?control ?on_proved ?image ?on_proof_failure ?on_occurrences ?on_warning theory (command : Theory_syntax.command) =
  execute_command ~observe ?extensions ?host ?control ?on_proved ?image ?on_proof_failure ?on_occurrences ?on_warning theory command

and execute_command ?(observe = true) ?extensions ?host ?control ?on_proved ?image ?reuse ?phase_profile ?on_proof_failure ?on_failed_observations ?on_occurrences ?on_warning theory (command : Theory_syntax.command) =
  (* Without [observe], and with nothing but the command to run, a lemma's
     observations are replayed when asked for, by executing it again. *)
  let replay = if observe || not (plain_lemma ?host ?extensions command) then None
    else Some (replay_observations theory command) in
  (* Elaboration, definitional packages, the kernel and the printer charge
     the work budget rather than search steps; observing the control lets a
     cancellation stop a long command among them, as it stops a proof. *)
  let control = Search_control.resolve control in
  let proof_warnings = ref [] in
  let result =
    try
      Search_control.observe control @@ fun () ->
      (* A slower route automation took, or a claim unlikely to be meant,
         is reported as it is met, and with the command's result. *)
      let result, warnings = collect_proof_warnings ?on_warning ~at:command.range @@ fun () ->
      Proof_trace.declaration ~name:(command_label command) ~location:(Trace_location.of_range ~theory:(Theory.name theory) command.range)
        ~outcome:(function
          | Ok _ -> Proof_trace.Succeeded
          | Error diagnostic ->
              let message = Proof_trace.summary diagnostic.Diagnostic.message in
              if diagnostic.exhausted then Proof_trace.Exhausted message else Proof_trace.Failed message)
        (fun () ->
          execute_with ~defer_proofs:(not observe && Option.is_some (package_proof command)) ?on_failed_observations ?replay ?phase_profile ?on_proved ?image ?reuse ?extensions ?host ~control ?on_proof_failure ?on_occurrences ?on_warning theory command) in
      proof_warnings := warnings;
      result
    with
    | Diagnostic.Rejected diagnostic -> Error diagnostic
    | exn when not (Control_exception.is_control exn) -> Error (Diagnostic.internal_exception command.range exn) in
  match !proof_warnings @ trace_information theory with
  | [] -> result
  | warnings -> Result.map (fun (result : result) -> {result with warnings = result.warnings @ warnings}) result

type prepared = {
  input : Theory.t;
  command : Theory_syntax.command;
  goal : Tactics.goal;
  continuation : Proof_check.continuation;
  instance : (Theory.t * Instance_spec.t * Parser.member list) option;
  warnings : Diagnostic.t list;
}

exception Prepare of Theory.t * (Theory.t * Instance_spec.t * Parser.member list) option * Tactics.goal * Tactics.tactic option * string list

let prepare ?control theory command =
  let prover local instance prelude own goal _ = raise (Prepare (local, instance, goal, prelude, own)) in
  (* What the statement elaborated to is observed as it is read, since the
     obligation interrupts the command before it reports anything. *)
  let occurrences = ref [] in
  let observed batch = occurrences := List.rev_append batch !occurrences in
  try
    match execute_with ~prover ?control ~observed theory command with
    | Error diagnostic -> Error diagnostic
    | Ok _ -> Error (Diagnostic.error ~code:Diagnostic.Research_no_obligation ~phase:Diagnostic.Declaration command.range
        "this command has no proof obligation; execute it in a private scratch context instead")
  with Prepare (local, instance, goal, prelude, own) ->
    Ok {input = theory; command; goal; continuation = Proof_check.start ?control ?prelude ~own local goal; instance;
        warnings = hidden_constant_warnings ~defining:(defining command) theory (List.rev !occurrences)}

let obligation prepared = prepared.goal
let continuation prepared = prepared.continuation
let warnings (prepared : prepared) = prepared.warnings

let finalise ?control prepared theorem =
  let prover local _ _ _ goal _ =
    Diagnostic.protect ~code:Diagnostic.Research_finalise ~phase:Diagnostic.Proof prepared.command.range (fun () ->
        let theorem = Proof_state.certify (Theory.signature local) goal ~operation:"research result" theorem in
        {Proof_check.theorem; snapshots = []; source_checked = false}) in
  execute_with ~prover ?prepared_instance:prepared.instance ?control prepared.input prepared.command

type checked = {
  document : Theory_syntax.t;
  initial : Theory.t;
  theory : Theory.t;
  results : result list;
  warnings : Diagnostic.t list;
  reused : int;
  reused_suffix : int;
  forked : int;
  reusable : bool;
  source_checked : bool;
}

module Presentation = struct
  type result = {
    theorem : Kernel.thm option;
    occurrences : Parser.occurrence list;
    declared : Documentation.entity list;
    documented : (Documentation.entity list * Documentation.t) list;
    allowed : (Documentation.entity * Pragma.t) list;
    locales : Documentation.entity list;
  }

  type t = {
    document : Theory_syntax.t;
    theory : Theory.t;
    results : result list;
  }
end

let without_results checked = {checked with results = []}

let document_only ~placeholder checked =
  {checked with initial = placeholder; theory = placeholder; results = []; warnings = []}

let has_embedded_ocaml checked =
  List.exists (fun (command : Theory_syntax.command) -> Theory_syntax.runs_embedded_ocaml command.node) checked.document.commands

let defer_observations (checked : checked) =
  if not checked.reusable || has_embedded_ocaml checked
     || List.compare_lengths checked.document.commands checked.results <> 0 then checked
  else
    let input = ref checked.initial and changed = ref false in
    let results = List.map2 (fun command (result : result) ->
        let before = !input in
        input := result.theory;
        match result.proof with
        | Observed (_ :: _) when plain_lemma command ->
            changed := true;
            {result with proof = defer (replay_observations before command)}
        | Observed _ | Obligation _ | Deferred _ -> result) checked.document.commands checked.results in
    if !changed then {checked with results} else checked

let presentation_of_checked (checked : checked) =
  let results = List.map (fun (result : result) ->
      {Presentation.theorem = result.theorem; occurrences = result.occurrences; declared = result.declared;
       documented = result.documented; allowed = result.allowed; locales = result.locales}) checked.results in
  {Presentation.document = checked.document; theory = checked.theory; results}

type backend = {
  native : bool;
  start : Search_control.t -> Theory.t -> checked list -> Theory_syntax.t ->
    (host option, Diagnostic.t) Stdlib.result;
}
(** Create a private session for one theory on its checking domain. Ancestors
    are checked snapshots in canonical dependency order, without duplicates.
    Initialise their modules against their original declaration contexts;
    ancestor proofs are not replayed. [None] permits ordinary checkpoint reuse.
    The caller closes the host on its owning domain on every exit. *)

let backend ?(native = false) start = {native; start}

type prefix = {
  document : Theory_syntax.t;
  initial : Theory.t;
  theory : Theory.t;
  results : result list;
  failed_command : Source.range;
  failed_proof : observations;
  failed_occurrences : Parser.occurrence list;
}
(** Successfully checked commands before a failure. This is a query snapshot,
    not a checked document or an importable loader entry. *)

let same_text (a : Theory_syntax.command) (b : Theory_syntax.command) =
  String.equal (Source.slice (Theory_syntax.extent a)) (Source.slice (Theory_syntax.extent b))

(* The move of a command whose text is unchanged. *)
let moved (old : Theory_syntax.command) (current : Theory_syntax.command) =
  Command_relocation.moved ~was:(Theory_syntax.extent old) ~now:(Theory_syntax.extent current)

(* The commands both checks begin with alike, each with its previous result;
   then the rest of the previous commands, with their results, as far as it
   has them; then the rest of the current commands. *)
let common_prefix control (previous : checked) commands =
  let rec collect prefix old results current =
    Search_control.poll control;
    match old, results, current with
    | a :: old, result :: results, b :: current when same_text a b -> collect ((a, b, result) :: prefix) old results current
    | old, results, remaining ->
        let rec zip acc old results = match old, results with
          | a :: old, result :: results -> zip ((a, result) :: acc) old results
          | _ -> List.rev acc in
        List.rev prefix, zip [] old results, remaining in
  collect [] previous.document.commands previous.results commands

let relocate_timing relocate = Option.map (fun (timing : timing) ->
    {timing with calls = {timing.calls with
                          slowest = List.map (fun (call : Proof_method.timed_call) -> {call with range = relocate call.range})
                              timing.calls.slowest}})

(* The previous results of reused commands, in the current source: their
   theories and everything they report relocated, one after another from
   [input], the theory the first of them starts from. [map_origins] is
   shared by every relocation of one check, so that the snapshots the
   theories share stay shared. The warnings that resolution recomputes from
   the whole theory ({!survives_resolution}) are dropped, not relocated: one
   about a command may reach into others, as an unused alias hint on an
   import has a fix writing the alias's uses throughout the theory. *)
let relocate_results control relocate map_origins ~input reused =
  let relocate_theory theory =
    Search_control.poll control;
    map_origins theory in
  let before = ref input in
  List.map (fun (_, command, (result : result)) ->
      Search_control.poll control;
      let input = !before in
      let theory = relocate_theory result.theory in
      before := theory;
      let proof = match result.proof with
        | Obligation saved ->
          let body = Internal_error.expected "the proof a package's obligation came from" (package_proof command) in
          obligation_observations (relocate_theory saved.language) saved.goal body
        | Deferred _ ->
          (* Rebuild the recipe in this revision. Wrapping the old recipe
             would retain every earlier document and relocation memo. *)
          defer (replay_observations input command)
        | Observed observed ->
          observed_snapshots (List.map (fun (snapshot : Proof_check.snapshot) ->
              {snapshot with range = relocate snapshot.range; proof = relocate snapshot.proof;
                context = Option.map (fun (context : Proof_check.context_snapshot) ->
                    {context with language = map_origins context.language}) snapshot.context}) observed) in
      {result with occurrences = List.map (fun (occurrence : Parser.occurrence) -> {occurrence with range = relocate occurrence.range}) result.occurrences;
                   documented = List.map (fun (entities, documentation) -> entities, Documentation.map_ranges relocate documentation)
                       result.documented;
                   allowed = List.map (fun (entity, (pragma : Pragma.t)) -> entity, {pragma with range = relocate pragma.range})
                       result.allowed;
                   warnings = List.map (Diagnostic.map_ranges relocate) (host result);
                   timing = relocate_timing relocate result.timing;
                   theory; proof; provenance = Kept}) reused

(* A lemma of the previous check edited only within its proof, as the
   current command, with the unchanged commands after it: each previous,
   current, and with its previous result. *)
type edited_proof = {
  old_result : result;
  current : Theory_syntax.command;
  after : (Theory_syntax.command * Theory_syntax.command * result) list;
}

(* The move of a lemma whose text is unchanged but for its proof, with the
   space before it. *)
let[@warning "-4"] proof_edit (old : Theory_syntax.command) (current : Theory_syntax.command) =
  match old.node, current.node with
  | Lemma {statement = old_statement; proof = old_proof; _}, Lemma {statement; proof; _} ->
      let old_extent = Theory_syntax.extent old and extent = Theory_syntax.extent current in
      let edited (statement : Source.range) (proof : Source.range) (extent : Source.range) =
        if extent.start <= statement.stop && statement.stop <= proof.start && proof.stop <= extent.stop
        then Some (statement.stop, proof.stop) else None in
      let text (extent : Source.range) start stop = Source.slice (Source.range extent.source start stop) in
      (match edited old_statement old_proof.range old_extent, edited statement proof.range extent with
       | Some (old_start, old_stop), Some (start, stop)
         when String.equal (text old_extent old_extent.start old_start) (text extent extent.start start)
              && String.equal (text old_extent old_stop old_extent.stop) (text extent stop extent.stop) ->
           Some (Command_relocation.around ~was:old_extent ~now:extent ~edited:(Source.range old_extent.source old_start old_stop))
       | _ -> None)
  | _ -> None

(* The edit, if the commands after the common prefix differ from the
   previous check's only in one lemma's proof. *)
let edited_proof old_rest remaining =
  match old_rest, remaining with
  | (old, old_result) :: old_after, current :: after when List.compare_lengths old_after after = 0
      && List.for_all2 (fun (a, _) b -> same_text a b) old_after after ->
      Option.map (fun move ->
          {old_result; current; after = List.map2 (fun (a, result) b -> a, b, result) old_after after},
          move :: List.map2 (fun (a, _) b -> moved a b) old_after after)
        (proof_edit old current)
  | _ -> None

(* Whether two theorems are indistinguishable to every later command: the
   same statement, grade and declarations used. *)
let alike (a : Kernel.thm option) (b : Kernel.thm option) = match a, b with
  | Some a, Some b -> Kernel.Image.recorded_alike a b
  | _ -> false

(* A command's tokens, without documentation; as many as lex where the rest
   does not. *)
let words range =
  let partial = ref [||] in
  let tokens = try Lexer.scan_theory ~on_failure:(fun tokens -> partial := tokens) range with Lexer.Error _ -> !partial in
  List.filter (fun (token : Lexer.token) -> not (Lexer.is_documentation token.kind)) (Array.to_list tokens)

(* The components of the name a lemma declares in [theory], below the
   theory's own namespace or the open locale's: a citation of it writes
   some of them, at least the last. Nothing for any other command. [None]
   for a name under a constant's or a type's, where a package or method
   looks a fact up by a name it builds, as [compute] finds [c.spec] and
   [induct] finds [t.induct], so that no citation need write it. *)
let[@warning "-4"] lemma_name theory (command : Theory_syntax.command) = match command.node with
  | Lemma {name; _} ->
      let components = match Ident.components name with
        | first :: rest -> Ident.components (Namespace.qualify (Theory.scope theory) (Ident.make [first])) @ rest
        | [] -> [] in
      let qualifier = String.concat "." (List.filteri (fun index _ -> index < List.length components - 1) components) in
      let signature = Theory.signature theory in
      if Option.is_some (Kernel.constant_symbol_opt signature qualifier) || Option.is_some (Kernel.type_symbol_opt signature qualifier)
      then None
      else
        let rec below prefix components = match prefix, components with
          | [], rest -> Some rest
          | first :: prefix, component :: rest when String.equal first component -> below prefix rest
          | _ :: _, _ -> None in
        let locale = Option.fold ~none:[] ~some:(fun (locale, _) -> Ident.components locale) (Theory.target theory) in
        let root = Theory_name.components (Theory.name theory) in
        Some (List.find_map (fun prefix -> if prefix = [] then None else below prefix components) [locale; root]
              |> Option.value ~default:components)
  | _ -> Some []

let[@warning "-4"] lemma_attributes (command : Theory_syntax.command) = match command.node with
  | Lemma {attributes; _} -> Some attributes
  | _ -> None

let contains text word =
  let length = String.length word in
  let rec from start = start + length <= String.length text
                       && (String.equal (String.sub text start length) word || from (start + 1)) in
  from 0

(* Whether a command may read what one of the names stands for: it writes
   one of them as a name or a name's component, or it cites a fact by its
   statement between quotation marks, which may find any fact in its
   context ({!Theory.restrict_local_facts}), or it traces a method, whose
   report names facts from the whole theory. *)
let may_read names (command : Theory_syntax.command) =
  names <> []
  && (contains (Source.slice command.range) "\u{2039}"
      || List.exists (fun (token : Lexer.token) -> match Lexer.name_text token.kind with
          | Some "trace" -> true
          | Some spelling -> List.exists (fun component -> List.mem component names) (String.split_on_char '.' spelling)
          | None -> false) (words command.range))

(* Whether a lemma's proof may consult facts of the theory it does not
   name: [cases] on a proposition looks for a decision of it among them all
   ({!Theory.support}), and a proof method that is a script may run [cases]
   where the lemma does not write it. *)
let may_read_any theory (command : Theory_syntax.command) =
  let macros = List.map Ident.basename (Theory.macro_names theory) in
  List.exists (fun (token : Lexer.token) -> match Lexer.name_text token.kind with
      | Some spelling ->
          let last = List.fold_left (fun _ component -> component) spelling (String.split_on_char '.' spelling) in
          String.equal last "cases" || List.mem last macros
      | None -> false) (words command.range)

(* The commands after a change of lemmas alone, as the current check
   executes them again: [changes] are those lemmas, before and now,
   [local] whether one of them lay in an open locale, and [after] each
   later command, current, with its previous command and result, in
   order. *)
type restated = {
  changes : Theory_syntax.command list;
  local : bool;
  after : (Theory_syntax.command * (Theory_syntax.command * result)) list;
}

(* The change, if the commands after the common prefix differ from the
   previous check's in lemmas without attributes alone: those of the
   previous commands and of the current ones that differ, the longest
   common suffix of both set apart. *)
let restated old_rest remaining =
  let rec common suffix old current = match old, current with
    | (a, result) :: old, b :: current when same_text a b -> common ((b, (a, result)) :: suffix) old current
    | old, current -> suffix, old, current in
  let after, removed, added = common [] (List.rev old_rest) (List.rev remaining) in
  let changes = List.map fst removed @ added in
  (* A lemma leaves the scope it was read in as it found it, so the
     theory it produced says whether it lay in a locale. *)
  let local = List.exists (fun (_, (result : result)) -> Option.is_some (Theory.target result.theory)) removed in
  if changes <> [] && List.for_all (fun command -> lemma_attributes command = Some []) changes
  then Some {changes; local; after}
  else None

(* The offer of a theorem a lemma's proof proved elsewhere, as the stored
   proof of its one obligation, reporting the occurrences and methods its
   proof reported and the seconds it took; and whether it was accepted. *)
let theorem_offer ~occurrences ~(timing : timing option) theorem =
  let accepted = ref false in
  let offer = {
    image_theorem = (fun _ ordinal _ ->
        if ordinal = 0 then
          Some {stored_theorem = theorem; stored_occurrences = occurrences;
                stored_methods = Option.fold ~none:[] ~some:(fun (timing : timing) -> timing.methods) timing;
                stored_seconds = Option.fold ~none:0. ~some:(fun (timing : timing) -> timing.calls.seconds) timing}
        else None);
    image_outcome = (fun _ ordinal outcome -> if ordinal = 0 then accepted := outcome);
  } in
  offer, accepted

(* The offer of the theorem a lemma of the previous check proved to the
   same lemma checked again, with what its proof reported there, in the
   current source: the occurrences its proof read, the command's warnings
   that survive resolution, and its timing; and whether the offer was
   accepted. Nothing where a range it reported has no place in the current
   source. *)
let[@warning "-4"] previous_proof (previous : checked) (old : Theory_syntax.command) (result : result) current theorem =
  match old.node with
  | Lemma {statement; _} ->
      let relocate = Command_relocation.relocation previous.document.source [moved old current] in
      let in_proof (occurrence : Parser.occurrence) =
        occurrence.range.source != statement.source || occurrence.range.start >= statement.stop in
      (match List.map (fun (occurrence : Parser.occurrence) -> {occurrence with range = relocate occurrence.range})
               (List.filter in_proof result.occurrences),
             List.map (Diagnostic.map_ranges relocate) (host result),
             relocate_timing relocate result.timing with
       | exception Invalid_argument _ -> None
       | occurrences, warnings, timing ->
           let offer, accepted = theorem_offer ~occurrences ~timing:result.timing theorem in
           Some (offer, accepted, warnings, timing))
  | _ -> None

(* Forked proofs. A theory's commands are checked in order on one domain,
   the main one, which alone builds the theory: it elaborates each
   statement, publishes each theorem and registers each declaration, so
   that the checked theory, its facts and their order, its warnings and its
   interface digest are those of a check without forking. Helpers on other
   domains run ahead of it only the proofs of
   later lemmas that cannot see the lemmas before them: from the theory as
   it stands before a lemma, each later lemma is checked whole, but its
   result is discarded save its theorem, what its proof reported and what
   it cost, while the commands between are lemmas without attributes, which
   add facts and nothing else, and the later lemma writes none of their
   names, cites no fact by its statement, traces no method, and neither
   splits cases nor calls a method script, which may consult every fact.
   This is the condition under which a check reusing a previous one keeps
   a later lemma's theorem ({!restated}), so it reads the facts it would read
   in order. Outside a locale only: a lemma in an open locale holds the
   locale's earlier lemmas among the facts of its context.

   When the main domain reaches such a lemma, it waits for a helper that
   has started its proof, or claims one not yet started and proves it
   itself, as it does when no helper ran it or its proof failed, ran out of
   a budget or was stopped: every failure is the main domain's own, found in
   order, as a check without forking finds it. A theorem proved ahead is a
   kernel theorem, offered as a stored proof is ({!theorem_offer}): it
   stands for the proof only once {!Proof_state.try_certify} accepts it for
   the goal the main domain has just elaborated, in the current signature,
   with its context, hypotheses and grade. Nothing is published before its
   proof has succeeded, so no command ever sees an unproved statement, and
   the check returns only once every proof it adopted has. The steps a
   proof ahead charged its own count are charged to the theory's allowance
   when it is adopted, and one that would not fit in what remains is proved
   again in order, so that the allowance is exhausted where it would be.
   When the check ends, helpers still running are stopped and their work
   discarded.

   Helpers hold places of the load checking the theory, which they borrow
   only while idle ({!Theory_scheduler.lend}): the theory's check and its
   helpers never run on more domains than the load's jobs, a theory of the
   load ready to run takes back the places lent as their helpers finish
   their current proofs, and a helper with nothing queued ends rather than
   waiting. The main domain waits for a helper's proof holding its own
   place. *)
type speculated = { spec_result : result; spec_steps : int; spec_timing : timing }

type speculation_state =
  | Queued
  | Running
  | Claimed  (* The main domain proves the lemma itself. *)
  | Finished of speculated option  (* [None]: the proof failed or was stopped. *)

type speculation = { snapshot : Theory.t; speculative : Theory_syntax.command; state : speculation_state Atomic.t }

type forking = {
  places : Theory_scheduler.places;  (* The load's, from which helpers borrow. *)
  window : int;  (* How many lemmas past the current one may be queued. *)
  mutable recruit : unit -> unit;  (* Starts a helper for each place idle. *)
  lock : Mutex.t;
  queue : speculation Queue.t;
  slots : (int, speculation) Hashtbl.t;  (* By the command's first offset, owned by the main domain. *)
}

(* How far past the lemma the main domain is checking it looks for proofs
   to run ahead, at most: four for each of the load's places, enough to
   keep every helper busy through a long run of independent lemmas, while
   bounding what finished proofs retain until they are adopted. *)
let speculation_window = 64

let speculative_lemma (command : Theory_syntax.command) = plain_lemma command

(* Queue for helpers the later lemmas whose proofs can run ahead from
   [theory], the theory before [command], which the main domain is about to
   check, as the comment above describes. *)
let launch forking theory (command : Theory_syntax.command) rest =
  match lemma_attributes command, lemma_name theory command with
  | Some [], Some names when Option.is_none (Theory.target theory) ->
      let rec scan names count = function
        | [] -> ()
        | (later : Theory_syntax.command) :: rest when count < forking.window && speculative_lemma later ->
            if not (Hashtbl.mem forking.slots later.range.start) && not (may_read names later) && not (may_read_any theory later)
            then (
              let speculation = {snapshot = theory; speculative = later; state = Atomic.make Queued} in
              Hashtbl.replace forking.slots later.range.start speculation;
              Mutex.protect forking.lock (fun () -> Queue.push speculation forking.queue));
            (match lemma_attributes later, lemma_name theory later with
             | Some [], Some declared -> scan (declared @ names) (count + 1) rest
             | _ -> ())
        | _ :: _ -> () in
      scan names 0 rest
  | _ -> ()

(* Run one lemma ahead on a helper, under a count of steps of its own and
   the helper's cancellation. *)
let speculate local (speculation : speculation) =
  let run () =
    let own = Search_control.start {Search_control.default with
        max_steps = Search_control.maximum_steps local;
        cancelled = (fun () -> match Search_control.poll local with () -> false | exception Search_control.Cancelled -> true)} in
    Search_control.quiet own;
    let timer = Runtime_memory.start_timer () in
    match Proof_method.recording_calls (fun () -> Mechanism_usage.recording (fun () ->
        execute_command ~observe:false ~control:own speculation.snapshot speculation.speculative)) with
    | (Ok result, methods), calls ->
        Some {spec_result = result; spec_steps = Search_control.used own;
              spec_timing = {seconds = Runtime_memory.working_seconds timer; calls; methods}}
    | (Error _, _), _ -> None in
  (* A proof stopped is no proof: the main domain then proves the lemma. *)
  match run () with
  | outcome -> Atomic.set speculation.state (Finished outcome)
  | exception error ->
      let backtrace = Printexc.get_raw_backtrace () in
      Atomic.set speculation.state (Finished None);
      Printexc.raise_with_backtrace error backtrace

(* A helper takes the lemmas queued in order until none is left, its place
   is wanted for a theory, or the check ends, which cancels [local]. *)
let rec help forking ~wanted local =
  Search_control.poll local;
  let next = if not (wanted ()) then None else Mutex.protect forking.lock (fun () ->
      let rec take () = match Queue.take_opt forking.queue with
        | Some speculation when Atomic.compare_and_set speculation.state Queued Running -> Some speculation
        | Some _ -> take ()
        | None -> None in
      take ()) in
  match next with
  | Some speculation -> speculate local speculation; help forking ~wanted local
  | None -> ()

(* What a helper proved of [command] ahead, once it has, if anything: a lemma
   not yet started is claimed by the main domain, which proves it itself. *)
let speculated forking control (command : Theory_syntax.command) =
  match Hashtbl.find_opt forking.slots command.range.start with
  | None -> None
  | Some speculation ->
      Hashtbl.remove forking.slots command.range.start;
      if Atomic.compare_and_set speculation.state Queued Claimed then None
      else
        (* The main domain keeps its place while it waits, so that the
           theory and its helpers hold no more places than they borrowed. *)
        let rec await () = match Atomic.get speculation.state with
          | Finished outcome -> outcome
          | Queued | Claimed | Running -> Search_control.poll control; Unix.sleepf 0.0005; await () in
        await ()

(* The offer to the main domain of the theorem a proof ahead proved, with
   what that proof reported, if it fits in the steps the theory has left. *)
let[@warning "-4"] speculation_offer control (command : Theory_syntax.command) (speculated : speculated) =
  let remaining = Search_control.maximum_steps control - Search_control.used control in
  match command.node, speculated.spec_result.theorem with
  | Lemma {statement; _}, Some theorem when speculated.spec_steps <= remaining ->
      let in_proof (occurrence : Parser.occurrence) =
        occurrence.range.source != statement.source || occurrence.range.start >= statement.stop in
      let offer, accepted = theorem_offer ~occurrences:(List.filter in_proof speculated.spec_result.occurrences)
          ~timing:(Some speculated.spec_timing) theorem in
      Some (offer, accepted, speculated.spec_result.warnings, Some speculated.spec_timing, speculated.spec_steps)
  | _ -> None

type progress = { document : Theory_syntax.t; checked : int; next : Source.range option; ahead : Source.range list }

type command_outcome =
  | Command_checked of {source_checked : bool}
  | Command_rejected
  | Command_interrupted

type command_profile = {
  now : unit -> float;
  on_command : Source.range -> float -> command_outcome -> string list -> (string * float) list -> (string * int) list -> unit;
}

type check_options = {
  command_profile : command_profile option;
  observe : bool;
  extensions : Proof_method.extension list;
  host : host option;
  control : Search_control.t option;
  on_proved : (proved_obligation -> unit) option;
  image : image option;
  previous : checked option;
  on_failure : (prefix -> unit) option;
  on_progress : (progress -> unit) option;
  on_warning : (Diagnostic.t -> unit) option;
  parse_error : Diagnostic.t option;
  places : Theory_scheduler.places option;
}

let default_check_options = {
  command_profile = None;
  observe = true; extensions = []; host = None; control = None; on_proved = None; image = None; previous = None;
  on_failure = None; on_progress = None; on_warning = None; parse_error = None; places = None;
}

let check ?(options = default_check_options) theory (document : Theory_syntax.t) =
  let {observe; extensions; host; control; on_proved; image; previous; on_failure; on_progress; on_warning; parse_error; command_profile;
       places} = options in
  let control = Search_control.resolve control in
  if Theory_name.components (Theory.name theory) <> Theory_name.components document.name then
    invalid_arg "document name does not match its initial theory";
  let prefix, remaining, edited, restated = match previous with
    | Some previous when previous.initial == theory
        && Source.uri previous.document.source = Source.uri document.source
        && previous.reusable && previous.source_checked && extensions = [] && Option.is_none host ->
        let prefix, old_rest, remaining = common_prefix control previous document.commands in
        (* A traced check reports what its proofs do, which a kept result
           or theorem would not. *)
        let suffix_reusable = List.compare_lengths previous.document.commands previous.results = 0
                       && not (Search_control.has_trace control || Proof_trace.requested ()) in
        let edited = if suffix_reusable then edited_proof old_rest remaining else None in
        let restated = if suffix_reusable then Option.map (fun restated -> restated, previous) (restated old_rest remaining) else None in
        let moves = List.map (fun (old, current, _) -> moved old current) prefix
                    @ Option.fold ~none:[] ~some:snd edited in
        let relocate = Command_relocation.relocation previous.document.source moves in
        (* One mapper preserves shared theory snapshots and metadata subtrees. *)
        let relocate_reused = relocate_results control relocate (Theory.map_origins relocate) in
        (match relocate_reused ~input:previous.initial prefix with
         | reused -> reused, remaining, Option.map (fun (edited, _) -> edited, relocate_reused) edited, restated
         | exception Invalid_argument _ ->
             (* A result reporting a range with no place in the current
                source is not reusable: the commands are checked afresh. *)
             [], document.commands, None, None)
    | _ -> [], document.commands, None, None in
  (* Proofs run ahead only in a check of the whole text that reuses
     nothing, takes no stored theorem, has neither extension nor host, and
     traces nothing, whose proofs must report what they do in order. *)
  let forking = match places with
    | Some places when Theory_scheduler.capacity places > 1 && Option.is_none previous && Option.is_none image && extensions = [] && Option.is_none host
                   && Option.is_none parse_error && not (Search_control.has_trace control || Proof_trace.requested ())
      -> Some {places; lock = Mutex.create (); queue = Queue.create (); slots = Hashtbl.create 64; recruit = ignore;
               window = min speculation_window (4 * Theory_scheduler.capacity places)}
    | Some _ | None -> None in
  let reused_suffix = ref 0 and forked = ref 0 in
  (* The names whose meaning may have changed since the previous check, or
     nothing once any change may matter to every later command; and the
     later commands still to come, each with its previous command and
     result. *)
  let changed = ref (Option.bind restated (fun (restated, _) ->
      (* Only lemmas changed, so each was read in the scope the reused
         commands leave. *)
      let scope = match List.rev prefix with (result : result) :: _ -> result.theory | [] -> theory in
      List.fold_left (fun names command -> Option.bind names (fun names ->
          Option.map (fun declared -> declared @ names) (lemma_name scope command))) (Some []) restated.changes)) in
  (* Whether a lemma whose meaning may have changed lay in an open locale.
     Every later proof in a locale then holds it among the facts of its
     context, which its methods set aside unless cited; that is each
     method's discipline, not the theory's structure, so those proofs are
     checked again. *)
  let local_change = ref (Option.fold ~none:false ~some:(fun (restated, _) -> restated.local) restated) in
  let pending = ref (Option.fold ~none:[] ~some:(fun (restated, _) -> restated.after) restated) in
  let initial = theory in
  let report checked remaining = Option.iter (fun report ->
      let next = match remaining with
        | (command : Theory_syntax.command) :: _ -> Some command.range
        | [] -> None in
      (* The lemmas whose proofs run ahead now, or ran ahead and await
         adoption; one whose proof ahead failed awaits the ordered check. *)
      let ahead = match forking with
        | None -> []
        | Some forking ->
            Hashtbl.fold (fun _ (speculation : speculation) ahead -> match Atomic.get speculation.state with
                | Running | Finished (Some _) -> speculation.speculative.range :: ahead
                | Queued | Claimed | Finished None -> ahead) forking.slots []
            |> List.sort (fun (left : Source.range) (right : Source.range) -> Int.compare left.start right.start) in
      report {document; checked; next; ahead}) on_progress in
  let reused = List.length prefix in
  report reused remaining;
  let reversed = List.rev prefix in
  let theory = match reversed with (result : result) :: _ -> result.theory | [] -> theory in
  let rec commands theory results checked = function
    | [] ->
        Search_control.poll control;
        (* The theory's own documentation is validated once its commands
           are, and a malformed diagram in it fails the theory there. *)
        let header_error = Option.bind document.documentation (fun block ->
            Option.map (fun error -> error, Documentation.span block)
              (List.nth_opt (Documentation.diagram_errors block) 0)) in
        let parse_error = match parse_error, header_error with
          | Some diagnostic, _ -> Some (diagnostic, None)
          | None, Some (diagnostic, span) -> Some (diagnostic, Some span)
          | None, None -> None in
        (match parse_error with
         | None ->
             let theory, results, warnings = resolve document theory (List.rev results) in
             Ok {document; initial; theory; results; warnings;
                 reused; reused_suffix = !reused_suffix; forked = !forked; reusable = extensions = [] && Option.is_none host;
                 source_checked = List.for_all (fun (result : result) -> result.source_checked) results}
         | Some (diagnostic, span) ->
             let start = match List.rev document.commands with
               | command :: _ -> command.range.stop
               | [] -> 0 in
             let failed_command = match span with
               | Some span -> span
               | None -> Source.range document.source start (String.length (Source.text document.source)) in
             Option.iter (fun report ->
                 let theory, results, _ = resolve document theory (List.rev results) in
                 report {document; initial; theory; results; failed_command; failed_proof = no_observations; failed_occurrences = []}) on_failure;
             Error diagnostic)
    | command :: rest ->
        let failed_proof = ref [] and failed_occurrences = ref [] and failed_observations = ref None in
        let previous_command = match !pending with
          | (current, previous_command) :: later when current == command -> pending := later; Some previous_command
          | _ -> None in
        (* A lemma that reads none of the changed names is offered the
           theorem it proved before, which certifies only the goal its
           statement elaborates to now, in the current signature. *)
        let offered = match !changed, previous_command, restated with
          | Some names, Some (old, (old_result : result)), Some (_, previous)
            when old_result.source_checked && plain_lemma ?host ~extensions command && not (may_read names command)
                 && not (may_read_any theory command)
                 && not (!local_change && Option.is_some (Theory.target theory)) ->
              Option.bind old_result.theorem (previous_proof previous old old_result command)
          | _ -> None in
        (* A lemma whose proof ran ahead is offered the theorem it proved. *)
        let ahead = match forking with
          | Some forking when Option.is_none offered ->
              launch forking theory command rest;
              forking.recruit ();
              Option.bind (speculated forking control command) (speculation_offer control command)
          | Some _ | None -> None in
        let accepted () = match offered, ahead with
          | Some (_, accepted, _, _), _ | None, Some (_, accepted, _, _, _) -> !accepted
          | None, None -> false in
        let execute ?phase_profile () =
          let reuse = match offered, ahead with
            | Some (offer, _, _, _), _ | None, Some (offer, _, _, _, _) -> Some offer
            | None, None -> None in
          let run ?reuse () =
            execute_command ~observe ?phase_profile ~on_failed_observations:(fun observations -> failed_observations := Some observations)
              ~extensions ?host ~control ?on_proved ?image ?reuse
              ~on_proof_failure:(fun trace -> failed_proof := trace)
              ~on_occurrences:(fun occurrences -> failed_occurrences := occurrences) ?on_warning theory command in
          let result = run ?reuse () in
          match ahead with
          | Some (_, accepted, _, timing, steps) when !accepted ->
              (* The theory's allowance pays for the proof adopted, as it
                 would have had the proof run here, and this command's
                 record names what it used; one that no longer fits runs
                 here, to exhaust the allowance where it would. *)
              if steps <= Search_control.maximum_steps control - Search_control.used control
              then (Search_control.charge control steps;
                    Option.iter (fun (timing : timing) -> Mechanism_usage.note_all timing.methods) timing;
                    result)
              else (accepted := false; run ())
          | Some _ | None -> result in
        (* Every command is timed, with the calls its proofs make, so that
           a surface can say which declarations were slow and where. A
           compaction that stopped every domain meanwhile, as another load
           in the same process may start, is no part of the command's time. *)
        let timer = Runtime_memory.start_timer () in
        let timed () = Proof_method.recording_calls @@ fun () -> Mechanism_usage.recording (fun () -> match command_profile with
          | None -> execute ()
          | Some {now; on_command} ->
              let phases = ref [] and counts = ref [] in
              let phase_profile = {
                phase_now = now;
                on_phase = (fun phase elapsed -> phases := (phase, elapsed) :: !phases);
                on_count = (fun count total -> counts := (count, total) :: !counts);
              } in
              let profiled = Runtime_memory.start_timer ~clock:now () in
              (match Mechanism_usage.recording (fun () -> execute ~phase_profile ()) with
               | result, methods ->
                   let seconds = Runtime_memory.working_seconds profiled in
                   let outcome = match result with
                     | Ok (result : result) -> Command_checked {source_checked = result.source_checked}
                     | Error _ -> Command_rejected in
                   on_command command.range seconds outcome methods (List.rev !phases) (List.rev !counts);
                   result
               | exception error ->
                   let backtrace = Printexc.get_raw_backtrace () in
                   let seconds = Runtime_memory.working_seconds profiled in
                   on_command command.range seconds Command_interrupted [] (List.rev !phases) (List.rev !counts);
                   Printexc.raise_with_backtrace error backtrace)) in
        let (result, methods), calls = timed () in
        let result = Result.map (fun (result : result) ->
            {result with timing = Some {seconds = Runtime_memory.working_seconds timer; calls; methods}}) result in
        match result with
        | Error diagnostic ->
            let input = theory in
            Option.iter (fun report ->
                let theory, results, _ = resolve document theory (List.rev results) in
                report {document; initial; theory; results;
                        failed_command = command.range;
                        failed_proof = (match !failed_observations with
                          | Some observations -> observations
                          | None -> if not observe && plain_lemma ?host ~extensions command
                              then defer (replay_observations input command)
                              else observed_snapshots !failed_proof);
                        failed_occurrences = !failed_occurrences}) on_failure;
            Error diagnostic
        | Ok result ->
            let result = match offered, ahead with
              | Some (_, _, warnings, timing), _ when accepted () ->
                  (* What the proof reported is what it reported when it
                     ran; its observations are replayed on request. *)
                  incr reused_suffix;
                  {result with warnings; timing; proof = defer (replay_observations theory command); provenance = Theorem_kept}
              | None, Some (_, _, warnings, timing, _) when accepted () ->
                  (* Its proof ran in this check, on another domain. *)
                  incr forked;
                  {result with warnings; timing; proof = defer (replay_observations theory command)}
              | (Some _ | None), _ -> result in
            let in_locale = Option.is_some (Theory.target theory) in
            changed := (match !changed, previous_command with
              | None, _ -> None
              | Some names, None ->
                  (* One of the lemmas edited. *)
                  if in_locale then local_change := true;
                  Some names
              | Some names, Some (_, (old_result : result)) ->
                  if accepted () then Some names
                  else match lemma_attributes command with
                    | Some _ when alike old_result.theorem result.theorem -> Some names
                    | Some [] ->
                        if in_locale then local_change := true;
                        Option.map (fun declared -> declared @ names) (lemma_name theory command)
                    | Some _ -> None
                    | None -> if may_read names command then None else Some names);
            let checked = checked + 1 in
            let continue () =
              report checked rest;
              commands result.theory (result :: results) checked rest in
            match edited with
            | Some ({current; old_result; after}, relocate_reused)
              when command == current && alike old_result.theorem result.theorem ->
                (* The lemma whose proof alone was edited proved what it
                   proved before, so the commands after it read exactly
                   what they read before and keep their results. *)
                (match relocate_reused ~input:result.theory after with
                 | exception Invalid_argument _ -> continue ()
                 | kept ->
                     let checked = checked + List.length kept in
                     reused_suffix := List.length kept;
                     report checked [];
                     let theory = match List.rev kept with (last : result) :: _ -> last.theory | [] -> result.theory in
                     commands theory (List.rev_append kept (result :: results)) checked [])
            | Some _ | None -> continue () in
  match forking with
  | None -> commands theory reversed reused remaining
  | Some forking ->
      Theory_scheduler.lend forking.places ~control ~helper:(help forking) (fun ~recruit ->
          forking.recruit <- recruit;
          commands theory reversed reused remaining)

let forget_caches (checked : checked) =
  Theory.forget_caches (checked.initial :: List.map (fun (result : result) -> result.theory) checked.results)

type failure = { command : Source.range; diagnostic : Diagnostic.t; dependencies : (string * Source.range) list }

let symbol (token : Lexer.token) text = Lexer.symbol_text token.kind = Some text
let keyword (token : Lexer.token) text = Lexer.name_text token.kind = Some text

(* The names a declaration writes in its head and members; see the
   interface. Its first token is its keyword. *)
let declaration_names (kind : Theory_syntax.declaration_kind option) range =
  let tokens = match words range with
    | first :: second :: rest when kind = Some Notation && keyword first "notation" && keyword second "type" -> rest
    | _ :: rest -> rest
    | [] -> [] in
  let nesting (token : Lexer.token) = match Lexer.symbol_text token.kind with
    | Some ("(" | "[" | "{") -> 1 | Some (")" | "]" | "}") -> -1 | Some _ | None -> 0 in
  let head_ends (token : Lexer.token) = symbol token ":" || symbol token "=" || keyword token "where" in
  let rec head depth found = function
    | [] -> Option.to_list found, []
    | token :: rest when depth = 0 && head_ends token -> Option.to_list found, token :: rest
    | (token : Lexer.token) :: rest ->
        let found = match Lexer.name_text token.kind, Lexer.symbol_text token.kind with
          | Some name, _ when depth = 0 && Option.is_none found -> Some name
          | _, Some "⇒" when depth = 0 -> None
          | (Some _ | None), (Some _ | None) -> found in
        head (max 0 (depth + nesting token)) found rest in
  let introduces (token : Lexer.token) =
    symbol token "=" || symbol token "," || symbol token "|" || keyword token "where" || keyword token "satisfying" in
  let rec members depth previous names = function
    | [] -> List.rev names
    | (token : Lexer.token) :: rest ->
        let names = match Lexer.name_text token.kind, previous, rest with
          | Some name, Some previous, next :: _ when depth = 0 && kind <> Some Data && introduces previous && symbol next ":" ->
              name :: names
          | Some name, Some previous, _ when depth = 0 && kind = Some Data && (symbol previous "=" || symbol previous "|") ->
              name :: names
          | (Some _ | None), (Some _ | None), ([] | _ :: _) -> names in
        members (max 0 (depth + nesting token)) (Some token) names rest in
  let names, rest = head 0 None tokens in
  if List.mem kind [Some Theory_syntax.Data; Some Codata; Some Structure; Some Class] then names @ members 0 None [] rest
  else names

let last name = match List.rev (Ident.components name) with last :: _ -> [last] | [] -> []

(* A declaration's own kinds are named here only to exclude those that
   declare nothing; every other is read from its text. *)
let[@warning "-4"] declared_names (command : Theory_syntax.command) = match command.node with
  | Lemma {name; _} | Lemmas {name; _} | Locale {name; _} | Bundle {name; _} | ML {name; _} | Method {name; _}
  | Macro {name; _} -> last name
  | Interpretation {prefix; _} -> last prefix
  | Declaration ((Attributes | Include | Native_mapping | Deriving), _) | Proved_deriving _ -> []
  | Declaration (kind, range) -> declaration_names (Some kind) range
  | Specification {declaration; _} | Quotient {declaration; _} | Recursive_function {declaration; _}
  | Corecursive_function {declaration; _} -> declaration_names None declaration
  | Scope _ | Import _ | Notepad _ | Context _ | Instance _ | Heading _ -> []

(* Whether a command opens a scope that [end] closes, or is that [end]: no
   other command has anything to do with scopes. *)
let[@warning "-4"] opens (command : Theory_syntax.command) = match command.node with
  | Scope (Command.Namespace _ | Command.Include_scope _) | Context _ | Locale {opening = true; _} -> true
  | _ -> false

let[@warning "-4"] closes (command : Theory_syntax.command) = match command.node with Scope Command.End -> true | _ -> false

let survey ?extensions ?host ?control ?(on_progress = fun _ _ -> ()) (prefix : prefix) diagnostic =
  let control = Search_control.resolve control in
  let surveyed = ref 0 in
  let same (range : Source.range) (other : Source.range) = range.start = other.start && range.stop = other.stop in
  let rec after = function
    | [] -> None
    | (command : Theory_syntax.command) :: rest -> if same command.range prefix.failed_command then Some (command, rest) else after rest in
  (* Each name a failed command declares, with that command, in the order
     first declared. *)
  let failed = Hashtbl.create 16 in
  let fail (command : Theory_syntax.command) =
    List.iter (fun name -> if not (Hashtbl.mem failed name) then Hashtbl.add failed name command.range) (declared_names command) in
  let needed (command : Theory_syntax.command) =
    List.fold_left (fun needed (token : Lexer.token) -> match Lexer.name_text token.kind with
        | Some spelling ->
            List.fold_left (fun needed component -> match Hashtbl.find_opt failed component with
                | Some range when not (List.mem_assoc component needed) -> (component, range) :: needed
                | _ -> needed) needed (String.split_on_char '.' spelling)
        | None -> needed) [] (words command.range) |> List.rev in
  let unavailable (command : Theory_syntax.command) dependencies =
    let message = Printf.sprintf "not checked, since it needs what failed before it: %s"
        (String.concat ", " (List.map fst dependencies)) in
    {(Diagnostic.error ~code:Diagnostic.Declaration_unavailable ~phase:Diagnostic.Declaration command.range message)
     with related = List.map (fun (name, range) -> {Diagnostic.range; message = name ^ " failed here"}) dependencies} in
  (* The scopes opened since the failure, innermost first, each with the
     failed command that opened it, if it failed to open. *)
  let scope (command : Theory_syntax.command) ok scopes =
    if opens command then (if ok then None else Some (command_label command, command.range)) :: scopes
    else if closes command then (match scopes with _ :: outer -> outer | [] -> [])
    else scopes in
  (* Only the diagnostics are kept, so no proof is observed. *)
  let rec continue theory scopes failures = function
    | [] -> on_progress !surveyed None; List.rev failures
    | (command : Theory_syntax.command) :: rest when closes command && (match scopes with Some _ :: _ -> true | _ -> false) ->
        (* The [end] of a scope that failed to open has nothing to close. *)
        incr surveyed;
        continue theory (List.tl scopes) failures rest
    | (command : Theory_syntax.command) :: rest ->
        Search_control.poll control;
        on_progress !surveyed (Some command.range);
        incr surveyed;
        let dependencies = needed command @ Option.to_list (List.find_map Fun.id scopes) in
        if dependencies <> [] then (
          fail command;
          continue theory (scope command false scopes)
            ({command = command.range; diagnostic = unavailable command dependencies; dependencies} :: failures) rest)
        else match execute ~observe:false ?extensions ?host ~control theory command with
          | Ok result -> continue result.theory (scope command true scopes) failures rest
          | Error diagnostic ->
              fail command;
              continue theory (scope command false scopes)
                ({command = command.range; diagnostic; dependencies = []} :: failures) rest in
  let first = {command = prefix.failed_command; diagnostic; dependencies = []} in
  match after prefix.document.commands with
  | None -> [first]
  | Some (command, rest) -> fail command; continue prefix.theory (scope command false []) [first] rest

(* {2 Presentation in theory images}

   What a page shows of each command: its scope, theorem, occurrences, what it
   declared and documented, its pragmas, the locale it reopens and its
   warnings.  The command's own theory is not recorded: an installed result
   has the installed theory in the command's scope, which is all that
   resolving its documentation reads. *)

module C = Image_codec

let write_inferred writer (inferred : Parser.inferred_type) = C.type_ writer inferred.ty; C.list C.type_ writer inferred.flexible

let read_inferred reader : Parser.inferred_type =
  let ty = C.read_type reader in {ty; flexible = C.read_list C.read_type reader}

let write_occurrence writer (occurrence : Parser.occurrence) =
  C.range writer occurrence.range;
  match occurrence.kind with
  | Variable {implicit; resembles; inferred} ->
      C.int writer 0; C.bool writer implicit; C.option C.string writer resembles; C.option write_inferred writer inferred
  | Constant name -> C.int writer 1; C.string writer name
  | Type_constructor name -> C.int writer 2; C.string writer name
  | Type_alias (name, arguments) -> C.int writer 3; C.string writer name; C.option (C.list C.type_) writer arguments
  | Type_variable resembles -> C.int writer 4; C.option C.string writer resembles
  | Notation name -> C.int writer 5; C.string writer name
  | Fact name -> C.int writer 6; C.string writer name
  | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> Internal_error.violated "a checked command keeps no written application or parenthesised fragment"

let read_occurrence reader : Parser.occurrence =
  let range = C.read_range reader in
  let kind : Parser.occurrence_kind = match C.read_int reader with
    | 0 ->
        let implicit = C.read_bool reader in
        let resembles = C.read_option C.read_string reader in
        Variable {implicit; resembles; inferred = C.read_option read_inferred reader}
    | 1 -> Constant (C.read_string reader)
    | 2 -> Type_constructor (C.read_string reader)
    | 3 -> let name = C.read_string reader in Type_alias (name, C.read_option (C.read_list C.read_type) reader)
    | 4 -> Type_variable (C.read_option C.read_string reader)
    | 5 -> Notation (C.read_string reader)
    | 6 -> Fact (C.read_string reader)
    | _ -> C.malformed "occurrence" in
  {range; kind}

let recorded (occurrence : Parser.occurrence) =
  not (Notation_availability.written occurrence || Redundant_parentheses.written occurrence)

let write_proof_occurrences writer occurrences = C.list write_occurrence writer (List.filter recorded occurrences)

let read_proof_occurrences reader = Kinds.share (C.read_list read_occurrence reader)

let write_pragma writer (pragma : Pragma.t) =
  C.list (fun writer Pragma.Missing_documentation -> C.int writer 0) writer pragma.allowed; C.range writer pragma.range

let read_pragma reader : Pragma.t =
  let allowed = C.read_list (fun reader -> match C.read_int reader with
      | 0 -> Pragma.Missing_documentation
      | _ -> C.malformed "lint") reader in
  {allowed; range = C.read_range reader}

let codes values = List.mapi (fun index value -> value, index) values
let severities = codes Diagnostic.[Error; Warning; Information]
let phases = codes Diagnostic.[Lexing; Parsing; Elaboration; Declaration; Proof; Extension; Internal]
let enumerated table writer value = C.int writer (List.assoc value table)
let read_enumerated what table reader =
  let code = C.read_int reader in
  match List.find_opt (fun (_, index) -> index = code) table with
  | Some (value, _) -> value
  | None -> C.malformed what

let rec write_diagnostic writer (diagnostic : Diagnostic.t) =
  C.string writer (Diagnostic.code_name diagnostic.code); enumerated severities writer diagnostic.severity;
  enumerated phases writer diagnostic.phase; C.range writer diagnostic.primary; C.string writer diagnostic.message;
  C.list (fun writer (related : Diagnostic.related) -> C.range writer related.range; C.string writer related.message)
    writer diagnostic.related;
  C.list (fun writer -> function
      | Diagnostic.Expected_actual {expected; actual} -> C.int writer 0; C.string writer expected; C.string writer actual
      | Candidates candidates -> C.int writer 1; C.list (C.pair C.string (C.option C.range)) writer candidates
      | Goals goals -> C.int writer 2; C.list C.string writer goals
      | Proof_state goals ->
          C.int writer 3;
          C.list (fun writer (goal : Diagnostic.goal) ->
              C.list (C.pair C.string C.string) writer goal.variables;
              C.list (C.pair C.string C.string) writer goal.assumptions;
              C.string writer goal.conclusion; C.string writer goal.grade) writer goals
      | Explanation text -> C.int writer 4; C.string writer text) writer diagnostic.details;
  C.list (fun writer (suggestion : Diagnostic.suggestion) ->
      C.string writer suggestion.title;
      C.list (fun writer (edit : Diagnostic.edit) -> C.range writer edit.range; C.string writer edit.replacement)
        writer suggestion.edits) writer diagnostic.suggestions;
  C.list write_diagnostic writer diagnostic.causes; C.bool writer diagnostic.exhausted

let rec read_diagnostic reader : Diagnostic.t =
  let code = Diagnostic.code_of_name (C.read_string reader) in
  let severity = read_enumerated "severity" severities reader in
  let phase = read_enumerated "phase" phases reader in
  let primary = C.read_range reader in
  let message = C.read_string reader in
  let related = C.read_list (fun reader : Diagnostic.related ->
      let range = C.read_range reader in {range; message = C.read_string reader}) reader in
  let details = C.read_list (fun reader : Diagnostic.detail -> match C.read_int reader with
      | 0 -> let expected = C.read_string reader in Expected_actual {expected; actual = C.read_string reader}
      | 1 -> Candidates (C.read_list (C.read_pair C.read_string (C.read_option C.read_range)) reader)
      | 2 -> Goals (C.read_list C.read_string reader)
      | 3 ->
          Proof_state (C.read_list (fun reader : Diagnostic.goal ->
              let variables = C.read_list (C.read_pair C.read_string C.read_string) reader in
              let assumptions = C.read_list (C.read_pair C.read_string C.read_string) reader in
              let conclusion = C.read_string reader in
              {variables; assumptions; conclusion; grade = C.read_string reader}) reader)
      | 4 -> Explanation (C.read_string reader)
      | _ -> C.malformed "diagnostic detail") reader in
  let suggestions = C.read_list (fun reader : Diagnostic.suggestion ->
      let title = C.read_string reader in
      {title; edits = C.read_list (fun reader : Diagnostic.edit ->
           let range = C.read_range reader in {range; replacement = C.read_string reader}) reader}) reader in
  let causes = C.read_list read_diagnostic reader in
  {code; severity; phase; primary; message; related; details; suggestions; causes; exhausted = C.read_bool reader}

let write_presentation writer (checked : checked) =
  ignore (List.fold_left (fun previous (result : result) ->
      let scope = Theory.scope result.theory in
      Namespace.write_since ~previous writer scope;
      C.option C.thm writer result.theorem;
      C.list write_occurrence writer result.occurrences;
      C.list Documentation.write_entity writer result.declared;
      C.list (C.pair (C.list Documentation.write_entity) Documentation.write) writer result.documented;
      C.list (C.pair Documentation.write_entity write_pragma) writer result.allowed;
      C.list Documentation.write_entity writer result.locales;
      C.list write_diagnostic writer result.warnings;
      Some scope) None checked.results)

let read_presentation reader (document : Theory_syntax.t) theory =
  List.rev (snd (List.fold_left (fun (previous, results) (_ : Theory_syntax.command) ->
      let scope = Namespace.read_since ~previous reader in
      let theorem = C.read_option C.read_thm reader in
      let occurrences = Kinds.share (C.read_list read_occurrence reader) in
      let declared = C.read_list Documentation.read_entity reader in
      let documented = C.read_list (C.read_pair (C.read_list Documentation.read_entity) Documentation.read) reader in
      let allowed = C.read_list (C.read_pair Documentation.read_entity read_pragma) reader in
      let locales = C.read_list Documentation.read_entity reader in
      let warnings = C.read_list read_diagnostic reader in
      Some scope,
      {theory = Theory.with_scope theory scope; source_checked = false; theorem; proof = no_observations; occurrences;
       declared; documented; allowed; locales; warnings; timing = None; provenance = Installed} :: results) (None, []) document.commands))

(* A theory installed from its image elaborated no command.  With its
   presentation, each command has the result a page reads; its
   documentation is resolved as a checked theory's is. *)
let installed ?(results = []) (document : Theory_syntax.t) ~initial theory =
  let theory, results, warnings = resolve document theory results in
  {document; initial; theory; results; warnings; reused = 0; reused_suffix = 0; forked = 0; reusable = true; source_checked = false}

type resolution = { resolved : Documentation.t; resolution_warnings : Diagnostic.t list; asked : string list }

let header_resolution (document : Theory_syntax.t) theory =
  Option.map (fun _ ->
      let asked = ref [] in
      let theory_exists name = asked := Ident.to_string name :: !asked; false in
      let resolved_theory, _, warnings = resolve ~theory_exists document theory [] in
      let entity = Documentation.theory_entity (Theory.name theory) in
      match Theory.documentation resolved_theory entity with
      | Some resolved -> {resolved; resolution_warnings = warnings; asked = List.sort_uniq String.compare !asked}
      | None -> Internal_error.violated "a theory's resolved documentation is recorded")
    document.documentation

let write_resolution writer resolution =
  C.option (fun writer {resolved; resolution_warnings; asked} ->
      Documentation.write writer resolved; C.list write_diagnostic writer resolution_warnings; C.list C.string writer asked)
    writer resolution

let read_resolution reader =
  C.read_option (fun reader ->
      let resolved = Documentation.read reader in
      let resolution_warnings = C.read_list read_diagnostic reader in
      {resolved; resolution_warnings; asked = C.read_list C.read_string reader}) reader

let resolution_holds ~linked resolution =
  Option.fold ~none:true ~some:(fun {asked; _} -> not (List.exists linked asked)) resolution

let installed_resolved resolution (document : Theory_syntax.t) ~initial theory =
  let theory, warnings = match resolution with
    | None -> theory, []
    | Some {resolved; resolution_warnings; _} ->
        Theory.document theory (Documentation.theory_entity (Theory.name theory)) resolved, resolution_warnings in
  {document; initial; theory; results = []; warnings; reused = 0; reused_suffix = 0; forked = 0; reusable = true;
   source_checked = false}

(* Navigation to a source theory does not import it. Refresh this metadata
   even for reused proofs: adding or removing the target must update links.
   The warnings are compared by {!Diagnostic.equal}: each range they hold
   points into the theory's source snapshot, which polymorphic equality
   would compare in full, text and line index, for every range of every
   warning of every command, as each load relinks its whole closure. *)
let link_theories ~exists (checked : checked) =
  let theory, results, warnings = resolve ~theory_exists:exists checked.document checked.theory checked.results in
  let same_warnings = List.equal Diagnostic.equal in
  if theory == checked.theory && same_warnings warnings checked.warnings
     && List.equal (fun (a : result) (b : result) -> same_warnings a.warnings b.warnings) results checked.results
  then checked
  else {checked with theory; results; warnings}

let undocumented (checked : checked) =
  let documented entity = Option.is_some (Theory.documentation checked.theory entity) in
  let names entities = String.concat ", " (List.map (fun (entity : Documentation.entity) ->
      Documentation.kind_name entity.kind ^ " " ^ Ident.to_string entity.name) entities) in
  let allowing = Pragma.allows Missing_documentation in
  let warnings = ref [] in
  let warn warning = warnings := warning :: !warnings in
  let unnecessary (pragma : Pragma.t) reason =
    warn (Diagnostic.warning ~code:Diagnostic.Documentation_unnecessary_allow ~phase:Diagnostic.Declaration pragma.range
            ("This pragma allows nothing: " ^ reason ^ ".")) in
  let enclosed = "an enclosing pragma already allows it" in
  (match checked.document.documentation, allowing checked.document.pragmas with
   | Some _, Some pragma -> unnecessary pragma "the theory is documented"
   | Some _, None | None, Some _ -> ()
   | None, None ->
       let source = checked.document.source in
       warn (Diagnostic.warning ~code:Diagnostic.Documentation_missing ~phase:Diagnostic.Declaration
               (Source.range source 0 (String.length (Source.line source 0)))
               ("Document the theory " ^ Theory_name.to_string checked.document.name ^ " before its header.")));
  (* The open scopes, innermost first: the pragma that allows what each
     declares, if one does, and whether anything has needed it. *)
  let scopes = ref [] in
  let close () = match !scopes with
    | (pragma, used) :: rest ->
        if not !used then Option.iter (fun pragma -> unnecessary pragma "nothing in its scope lacks documentation") pragma;
        scopes := rest
    | [] -> () in
  List.iter2 (fun (command : Theory_syntax.command) (result : result) ->
      if closes command then close ();
      let own = allowing command.pragmas in
      let outer = List.find_map (fun (pragma, used) -> Option.map (fun _ -> used) pragma) !scopes in
      let covered = Option.is_some own || Option.is_some outer in
      List.iter (fun (entity, pragma) ->
          if documented entity then unnecessary pragma ("the " ^ names [entity] ^ " is documented")
          else if covered then unnecessary pragma enclosed) result.allowed;
      (* A member's own pragma counts only where nothing covers it already. *)
      let lacking = List.filter (fun entity ->
          not (documented entity
               || (not covered && List.exists (fun (member, _) -> Documentation.compare_entity entity member = 0) result.allowed)))
          result.declared in
      (match own, outer with
       | Some pragma, Some used -> unnecessary pragma enclosed; if lacking <> [] then used := true
       | Some pragma, None when lacking = [] && not (opens command) ->
           unnecessary pragma (if result.declared = [] then "the command after it declares nothing"
                               else "everything the command declares is documented")
       | Some _, None -> ()
       | None, Some used -> if lacking <> [] then used := true
       | None, None ->
           if lacking <> [] then
             warn (Diagnostic.warning ~code:Diagnostic.Documentation_missing ~phase:Diagnostic.Declaration command.range
                     ("Document this declaration: it declares " ^ names lacking ^ " without documentation.")));
      if opens command then scopes := ((if Option.is_some outer then None else own), ref (lacking <> [])) :: !scopes)
    checked.document.commands checked.results;
  while !scopes <> [] do close () done;
  List.rev !warnings
