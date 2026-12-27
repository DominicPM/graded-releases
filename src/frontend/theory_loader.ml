(** Reuse retains actual immutable kernel objects whose original source and
    dependency snapshots still match. A theory not held is checked from its
    source, except that an import may be installed or have its proofs
    discharged from an image of an earlier check, which the {!verifier} the
    loader was created with reads from disk and checks
    ({!Theory_image.verifier}). Without a verifier nothing is read from disk
    but sources. *)
module Names = Map.Make (String)

[@@@warning "+4"]

module Ready = Stdlib.Set.Make (String)

(* Release bookkeeping owners before copying any exception backtrace:
   Fun.protect copies that backtrace before running its finalizer. Our
   finalizers are prepared before acquisition and clear owned roots first. *)
let[@inline never] protect_bookkeeping ~finally action =
  match action () with
  | value -> finally (); value
  | exception error -> finally (); raise error

type import_identity =
  | Builtin of Theory.t
  | Checked of {
      name : Theory_name.t;
      source : Source.t;
      signature : Kernel.Signature.t;
      reusable : bool;
      imports : import_identity list;
      linked : Ready.t;
      (* The theories its documentation's explicit links reach, to which
         those links resolve. Importers join that documentation, so a version
         whose links reach other theories is another version. *)
      interface : string option option Atomic.t;
      (* Its interface digest ({!Theory_interface}) once taken: [None] until
         then, [Some None] for a theory with none. The entry takes it, and
         the loader does so for the imports of a theory it asks the
         verifier about, whose image keys use it; the identity holds only
         the digest, as a digest not yet taken holds the theory it is of,
         and importers' identities hold their imports'. *)
    }

(* An entry whose links still resolve to the same theories needs no new
   documentation resolution. *)
type links = { linked : Ready.t }
type navigation = links option Atomic.t

type held =
  | Base
  | Whole of Theory_document.checked
  | Without_results of Theory_document.checked
  | Released

type entry = {
  held : held;
  theory : Theory.t;
  dependencies : (Theory_name.t * Theory.t) list;
  identity : import_identity;
  navigation : navigation;
  interface : string option Deferred.t;
  (* What importers can observe of the theory it publishes
     ({!Theory_interface}), taken when a later check of the theory is
     compared with it, or when an importer's image is looked up; taking it
     records it in the identity. *)
}

let checked_of (entry : entry) = match entry.held with
  | Whole checked | Without_results checked -> Some checked
  | Base | Released -> None

(* Whether the entry's results, or its whole checked document, went. *)
let released_entry (entry : entry) = match entry.held with
  | Without_results _ | Released -> true
  | Base | Whole _ -> false

(* An entry, if any, with the checked document it holds, if it holds one. *)
let documented = function
  | Some entry -> Option.map (fun checked -> entry, checked) (checked_of entry)
  | None -> None

(* The entry holding another checked document of its theory as it held the
   one it has: whole or without its results. *)
let with_checked (entry : entry) checked =
  {entry with held = match entry.held with
     | Without_results _ -> Without_results checked
     | Base | Whole _ | Released -> Whole checked}

type verification_input = {
  verification_base : Theory.t * import_identity;
  verification_document : Theory_syntax.t;
  verification_imports : (Theory_name.t * Theory.t * import_identity) list;
  verification_control : Search_control.t;
}

type verification_session = {
  image : Theory_document.image option;
  interface : string option option;
  exportable : bool;
  install_exported : linked:(string -> bool) -> Theory_syntax.t -> Theory.t -> Theory_document.checked option;
  observe_proved : Theory_document.proved_obligation -> unit;
  install : Theory_syntax.t -> Theory.t -> Theory_document.checked option;
  (** The theory installed whole from its image over the theory its imports
      joined, elaborating none of its commands, or [None] to check it. The
      loader asks only for an import, never for a requested root. *)
  complete_theory : Theory_document.checked -> unit;
  close_verification : unit -> unit;
}

type verifier = verification_input -> verification_session option

type identity_view =
  | Builtin_source of Theory_name.t
  | Checked_source of { name : Theory_name.t; source : Source.t; imports : import_identity list; reusable : bool;
                        interface : string option option }

let identity_view = function
  | Builtin theory -> Builtin_source (Theory.name theory)
  | Checked {name; source; imports; reusable; interface; _} ->
      Checked_source {name; source; imports; reusable; interface = Atomic.get interface}

type t = {
  base : entry;
  checked : entry Names.t;
  verifier : verifier option;
  recorded : Theory_name.t -> float option;  (* How long each theory's latest check took, where known. *)
  admit : importer:Theory_name.t -> Theory_name.t -> (unit, string) result;
      (* Whether a theory may import another, as libraries decide. *)
  vouched : Theory_name.t -> Source.t -> bool;
      (* Whether an image store vouches that this front end read exactly this
         source without failure, and holds the interface digest of its image. *)
}

exception Rejected of Diagnostic.t

let builtin theory = {held = Base; theory; dependencies = []; identity = Builtin theory; navigation = Atomic.make None;
                      interface = Deferred.settled None}

let create ?verifier ?(recorded = fun _ -> None) ?(admit = fun ~importer:_ _ -> Ok ()) ?(vouched = fun _ _ -> false) theory = {
  base = builtin theory;
  checked = Names.empty;
  verifier;
  recorded;
  admit;
  vouched;
}

let same_text left right =
  left == right || (Source.uri left = Source.uri right && Source.text left = Source.text right)

(* A document's revision is part of what a load's roots report: editor
   diagnostics and research positions name it. An import's outcome is the
   same at any revision of the same text, so overlapping loads reading it
   from an editor overlay and from disk share it. *)
let same_source left right =
  left == right || (Source.version left = Source.version right && same_text left right)

let same_dependencies left right =
  List.length left = List.length right && List.for_all2 (fun (a, x) (b, y) ->
      Theory_name.components a = Theory_name.components b && x == y) left right

(* Relocating an unchanged document to another editor revision preserves its
   declarations but changes its theory's metadata object. Such a relocation
   must not force descendants to redeclare their constants. Require the same
   source text, actual nominal declarations and recursively unchanged imports;
   signature equality alone would miss changed automation registrations. *)
let same_import_identities control left right =
  List.length left = List.length right && List.for_all2 (fun left right ->
      Search_control.poll control;
      left == right || match left, right with
        | Builtin left, Builtin right -> left == right
        | (Builtin _ | Checked _), (Builtin _ | Checked _) -> false) left right

(* [linked]: the theories the load finds that the document's explicit links
   reach, which {!link_theories} resolves the links to. *)
(* The closure is walked only as far as the key asked about, breadth
   first: depth first, reaching a theory's second import crossed the whole
   ancestry of its first, and the ranges of a digest or an image lie mostly
   in near imports. Each key is reached once, so its theory's imports are
   expanded once; the first theory reached with a key names it. *)
let closure_lookup project imports =
  let found = Hashtbl.create 16 and unexpanded = Queue.create () and lock = Mutex.create () in
  Queue.add imports unexpanded;
  let reach = function
    | Builtin _ -> ()
    | Checked {name; source; imports; _} ->
        let key = project name source in
        if not (Hashtbl.mem found key) then (
          Hashtbl.add found key (name, source);
          Queue.add imports unexpanded) in
  let rec seek key =
    match Hashtbl.find_opt found key with
    | Some _ as hit -> hit
    | None ->
        match Queue.take_opt unexpanded with
        | None -> None
        | Some imports -> List.iter reach imports; seek key in
  fun key -> Mutex.protect lock (fun () -> seek key)

(* The theory each source of an import closure is checked as, for the
   ranges of an interface digest, which asks about few sources, if any, and
   is taken only when an importer or an image wants it. *)
let closure_sources imports =
  let lookup = closure_lookup (fun _ source -> Source.identity source) imports in
  fun source -> Option.map fst (lookup (Source.identity source))

(* The interface digest of a check, which records itself in the identity
   that publishes it when taken. *)
let recorded_interface identity digest =
  match identity with
  | Builtin _ -> digest
  | Checked {interface; _} ->
      Deferred.defer (fun () -> let taken = Deferred.force digest in Atomic.set interface (Some taken); taken)

let checked_entry control ?previous ?interface ~linked ~dependencies ~imports (checked : Theory_document.checked) =
  let source = checked.document.source and signature = Theory.signature checked.theory in
  let interface = match interface with
    | Some digest -> Deferred.settled digest
    | None -> Theory_interface.deferred ~imported:(closure_sources imports) checked in
  (* What a later check is compared with: the previous entry's, reusable,
     holding its checked document, over the same imports and links; and
     whether the two validated their proofs alike. *)
  let comparable = match previous with
    | Some ({identity = Checked old; _} as entry)
      when old.reusable && checked.reusable
        && Source.uri old.source = Source.uri source
        && same_import_identities control old.imports imports
        && Ready.equal old.linked linked ->
        Option.map (fun (previous : Theory_document.checked) ->
            entry, old.source, old.signature, previous.source_checked = checked.source_checked) (checked_of entry)
    | Some {identity = Builtin _ | Checked _; _} | None -> None in
  match comparable with
  (* A source-validation change can change imported proof grades even where
     the declared constants are identical, so only a check validated alike
     keeps the identity by its declarations. The interface digest below
     records every theorem's grade, so an equal digest needs no such care:
     a source check of a theory installed from its image keeps the theory
     and identity its importers hold. *)
  | Some (entry, old_source, old_signature, true) when Source.text old_source = Source.text source
                                                      && Kernel.Signature.same_declarations old_signature signature ->
      {held = Whole checked; theory = checked.theory; dependencies; identity = entry.identity; navigation = Atomic.make None;
       interface = recorded_interface entry.identity interface}
  | Some (entry, old_source, _, _) when (match Deferred.force interface with
      | Some digest -> Deferred.force entry.interface = Some digest
      | None -> false) ->
      (* Early cut-off: importers can observe nothing of the new check that
         they could not of the theory they joined, so they keep joining that
         theory, under its identity, and are not checked again; only the
         theory's own document, with its links resolved as before, is the
         new check's. *)
      let checked = Theory_document.link_theories ~exists:(fun name -> Ready.mem (Ident.to_string name) linked) checked in
      (* What importers hold of the theory lies in the source it was
         checked from; a client is shown it where it now lies. *)
      Source_forwarding.succeed ~earlier:old_source ~later:source;
      {held = Whole checked; theory = entry.theory; dependencies; identity = entry.identity;
       navigation = Atomic.make (Some {linked}); interface = entry.interface}
  | Some _ | None ->
      let identity = Checked {name = checked.document.name; source; signature; reusable = checked.reusable; imports; linked;
                              interface = Atomic.make None} in
      {held = Whole checked; theory = checked.theory; dependencies; identity; navigation = Atomic.make None;
       interface = recorded_interface identity interface}

type release = Keep | Results | Documents

(* The entry as importers and later loads need it ([Results]): its
   document, theories and identity, without its commands' results, which are
   most of what it holds; or as only the importers of this load need it
   ([Documents]): what they read of its theory, and its identity. An
   extension host replays the results of an ancestor that runs OCaml, and
   such a theory is not reusable, so its entry keeps them; so does one
   whose results some other reason keeps from reuse.

   An entry released whole serves only the importers of this load, which
   read of its theory what {!Theory.for_importers} keeps, so that is all it
   keeps: not the tables its own imports joined, which are most of a
   theory. Its interface digest, which holds the whole theory until taken,
   is taken now if an importer's verifier may ask for it ([digest_wanted]);
   otherwise nothing will, as no later load takes a theory released so, and
   a digest never taken is recorded as none, which only ever means
   checking again. *)
let released ~digest_wanted release (entry : entry) = match release, entry.held with
  | Keep, _ -> entry
  | Results, Whole checked when checked.reusable && not (Theory_document.has_embedded_ocaml checked) ->
      {entry with held = Without_results (Theory_document.without_results checked)}
  | Documents, Whole checked when checked.reusable && not (Theory_document.has_embedded_ocaml checked) ->
      let interface = match Deferred.peek entry.interface with
        | Some digest -> Deferred.settled digest
        | None when digest_wanted -> Deferred.settled (Deferred.force entry.interface)
        | None -> Deferred.settled None in
      {entry with held = Released; theory = Theory.for_importers entry.theory; interface}
  | (Results | Documents), (Base | Whole _ | Without_results _ | Released) -> entry

(* What a host needs of a theory above its own once no importer remains: the
   whole of one that runs OCaml, and of any other only its document, which
   the host reads to plan its modules ({!Theory_document.document_only}). The
   theory and identity importers used are replaced by [placeholder]. *)
let host_stub placeholder (entry : entry) =
  match checked_of entry with
  | Some checked when not (Theory_document.has_embedded_ocaml checked) ->
      {(with_checked entry (Theory_document.document_only ~placeholder checked)) with theory = placeholder;
                  identity = Builtin placeholder}
  | Some _ | None -> entry

type parsed = { document : Theory_syntax.t; previous : entry option; parse_error : Diagnostic.t option }

(* What a load reads of a theory's document before it dispatches the
   theory's check: its name, source and imports, the theories its
   documentation links to, whether it runs OCaml, and whether its warm
   entry holds this very document. *)
type summary = { name : Theory_name.t; source : Source.t; written_imports : Theory_syntax.import list;
                 links : string list; embedded : bool; shared : bool }

let summarise ~(previous : entry option) (document : Theory_syntax.t) =
  {name = document.name; source = document.source; written_imports = document.imports; links = document.theory_links;
   embedded = List.exists (fun (command : Theory_syntax.command) -> Theory_syntax.runs_embedded_ocaml command.node)
       document.commands;
   shared = (match previous with
     | Some {held = Whole old | Without_results old; _} -> old.document == document
     | Some {held = Base | Released; _} | None -> false)}

(* A discovered theory: its parsed document until its check is done, with
   its imports and its summary. A publication drops, as it discovers them,
   the documents of theories it has yet to check ([deferred]) and parses
   each again when it is dispatched, so that a library's whole syntax is
   never resident at once. *)
type pending = { mutable parsed : parsed option; mutable deferred : (unit -> parsed) option;
                 imports : (Theory_name.t * Source.range) list; summary : summary; header_only : bool }

let pending_parse entry =
  match entry.parsed with
  | Some parsed -> parsed
  | None ->
      match entry.deferred with
      | Some parse -> let parsed = parse () in entry.parsed <- Some parsed; parsed
      | None -> invalid_arg "theory loader: a completed theory was requested for checking"

(* What discovery reads of one theory before deciding what it means for the
   load: its source, its warm entry, and its document, taken from that entry,
   given, or parsed, with the parse's failure where a root recovers from it,
   and summarised. A document the load will parse again when it dispatches
   the theory is not kept. *)
type discovered = { summary : summary; document : Theory_syntax.t option; parse_error : Diagnostic.t option;
                    header_only : bool }

type examined = { source : Source.t; previous : entry option; outcome : (discovered, Diagnostic.t) result }

(* Loading follows every import, public or not, since the kernel signature
   holds every constant the imported theorems mention. What an importer sees
   is decided by {!Theory.import}: an import and, along public imports, what
   it re-exports. A theory outside the prelude also imports the prelude, when
   the theory root supplies one, without naming it: the dependency is
   reported at the theory's first character. *)
let imports_of ~prelude ~name ~source (imports : Theory_syntax.import list) =
  let explicit = List.map (fun (import : Theory_syntax.import) -> import.path, import.site) imports in
  if not prelude || Namespace.in_prelude name
     || List.exists (fun (path, _) -> Theory_name.components path = Theory_name.components Namespace.prelude) explicit then explicit
  else (Namespace.prelude, Source.range source 0 0) :: explicit

let imported ~prelude (document : Theory_syntax.t) =
  imports_of ~prelude ~name:document.name ~source:document.source document.imports

(* Whether a theory that a link names, outside the closure, exists: a warm
   theory whose source is still the one checked, or otherwise one whose
   source header names it. *)
let linked_theory ~control ~read ~(warm : string -> Source.t option) written =
  let name = Theory_name.of_string written in
  match read name with
  | Error _ -> false
  | Ok source ->
      match warm written with
      | Some checked when same_text checked source -> true
      | _ ->
          match Theory_syntax.parse ~cancelled:(fun () -> Search_control.poll control; false) source with
          | Ok document -> Theory_name.components document.name = Theory_name.components name
          | Error _ -> false

(* The theories a load's documents link to that exist: a theory of the
   closure, whose header discovery has matched, or else a {!linked_theory}.
   [outside] gives what is already known of the latter. *)
let documentation_theories ~control ~read ~(closure : string -> bool) ~warm ~(outside : string -> bool option) =
  let known = ref Names.empty in
  let exists written =
    match Names.find_opt written !known with
    | Some exists -> exists
    | None ->
        let exists = closure written || match outside written with
          | Some exists -> exists
          | None -> linked_theory ~control ~read ~warm written in
        known := Names.add written exists !known;
        exists in
  fun links ->
    {linked = List.fold_left (fun linked written ->
         if exists written then Ready.add written linked else linked) Ready.empty links}

(* Resolving the links again gives the documentation of the theories they
   reach now. Importers join that documentation, so where those theories
   differ from its identity's, the entry has a new identity, and importers
   join it again rather than keep what they joined before. *)
let link_theories links (entry : entry) =
  match checked_of entry with
  | None -> entry
  | Some checked ->
      match Atomic.get entry.navigation with
      | Some known when Ready.equal known.linked links.linked -> entry
      | _ ->
          let linked = Theory_document.link_theories ~exists:(fun name -> Ready.mem (Ident.to_string name) links.linked) checked in
          let identity = match entry.identity with
            | Checked identity when not (Ready.equal identity.linked links.linked) -> Checked {identity with linked = links.linked}
            | Builtin _ | Checked _ -> entry.identity in
          if linked == checked && identity == entry.identity then (Atomic.set entry.navigation (Some links); entry)
          else {(with_checked entry linked) with theory = linked.theory; identity; navigation = Atomic.make (Some links)}

let canonical_order control (pending : (Theory_name.t * Source.range) list Names.t) =
  let dependants = ref Names.empty and degrees = ref Names.empty and ready = ref Ready.empty in
  Names.iter (fun key entry_imports ->
      let imports = List.filter_map (fun (name, _) ->
          let name = Theory_name.to_string name in if Names.mem name pending then Some name else None) entry_imports in
      degrees := Names.add key (List.length imports) !degrees;
      if imports = [] then ready := Ready.add key !ready;
      List.iter (fun imported ->
          let previous = match Names.find_opt imported !dependants with Some names -> names | None -> [] in
          dependants := Names.add imported (key :: previous) !dependants) imports) pending;
  let order = ref [] in
  while not (Ready.is_empty !ready) do
    Search_control.poll control;
    let key = Ready.min_elt !ready in
    ready := Ready.remove key !ready;
    order := key :: !order;
    let next = match Names.find_opt key !dependants with Some next -> next | None -> [] in
    List.iter (fun key ->
        let remaining = Names.find key !degrees - 1 in
        degrees := Names.add key remaining !degrees;
        if remaining = 0 then ready := Ready.add key !ready) next
  done;
  List.rev !order

(* Visit each of [roots], and each item a visit finds, once, on the calling
   domain helped by pool workers ({!Theory_scheduler.assist}), until none is
   left. [visit] runs on any of those domains, at once with others; what a
   visit that raises would have found is not visited unless another finds
   it. A cancellation or another control exception ends the caller's work
   as ever, and a helper's alone. Between its own steps the caller passes
   [progress] how many items have been visited, how many found, the roots
   among them, and the latest visited, whenever those counts have changed. *)
let explore ?(progress = fun ~visited:_ ~found:_ _ -> ()) ~jobs ~control ~visit roots =
  let lock = Mutex.create () and queue = Queue.create () and seen = Hashtbl.create 1024 and busy = ref 0 in
  let visited = ref 0 and latest = ref "" and reported = ref (0, 0) in
  let add key = if not (Hashtbl.mem seen key) then (Hashtbl.replace seen key (); Queue.push key queue) in
  List.iter add roots;
  let report () =
    let counts, latest = Mutex.protect lock (fun () -> (!visited, Hashtbl.length seen), !latest) in
    if counts <> !reported && fst counts > 0 then (reported := counts; progress ~visited:(fst counts) ~found:(snd counts) latest) in
  let rec work pause local =
    if local == control then report ();
    (* Nothing is allocated once an item is counted busy and before its
       visit's bookkeeping owns it, so that no failure leaves it counted. *)
    let taken = ref "" and found = ref [] in
    let take () =
      if Queue.is_empty queue then if !busy = 0 then `Done else `Wait
      else (taken := Queue.take queue; incr busy; `Visit) in
    let settle () = decr busy; incr visited; latest := !taken; List.iter add !found in
    let finally () = Mutex.protect lock settle in
    let run () =
      match visit local !taken with
      | keys -> found := keys
      | exception error when not (Control_exception.is_control error) -> () in
    match Mutex.protect lock take with
    | `Done -> if local == control then report ()
    | `Wait ->
        (* Another domain's visit may yet find more. *)
        Search_control.poll local;
        Unix.sleepf pause;
        work (Float.min 0.002 (2. *. pause)) local
    | `Visit ->
        protect_bookkeeping ~finally run;
        work 0.0001 local in
  Theory_scheduler.assist ~jobs ~control (work 0.0001)

let entries state = List.map (fun (name, entry) -> Theory_name.of_string name, entry) (Names.bindings state.checked)

let retain ~previous current =
  if previous.base.theory != current.base.theory then invalid_arg "cannot combine loaders with independent foundations";
  {current with checked = Names.union (fun _ _ latest -> Some latest) previous.checked current.checked}

type status = Passed | Failed of Diagnostic.t | Blocked of Theory_name.t

type profile_route =
  | Setup
  | Memory_entry
  | Shared_result
  | Retained_failure
  | Whole_image
  | Document

type profile_outcome = Completed | Rejected_check | Interrupted_check

type profile_command = {
  line : int;
  heading : string;
  seconds : float;
  outcome : Theory_document.command_outcome;
  methods : string list;
  phases : (string * float) list;
  counts : (string * int) list;
}

type profile_timing = {
  slowest_command : profile_command option;
  slow_commands : profile_command list;
  route : profile_route;
  outcome : profile_outcome;
  lookup_seconds : float;
  coordinator_wait_seconds : float;
  prepare_seconds : float;
  worker_wait_seconds : float;
  work_seconds : float;
  shared_wait_seconds : float;
  image_read_seconds : float;
  document_seconds : float;
  image_record_seconds : float;
  document_steps : int;
  document_uncharged_steps : int;
}

type profile_event =
  | Profile_roster of Theory_name.t array
  | Profile_finished of int * profile_timing
  | Profile_closed of (Theory_name.t * status) list

type profile_observer = {
  now : unit -> float;
  report : profile_event -> unit;
}

type share_profile = {
  now : unit -> float;
  reused : profile_route -> unit;
  waited : float -> unit;
}

let measure report work =
  match report with
  | None -> work ()
  | Some (now, report) ->
      let started = now () in
      Control_exception.cleanup_first ~finally:(fun () -> report (now () -. started)) work

type worker_profile = {
  mutable slow_commands : profile_command list;
  now : unit -> float;
  mutable route : profile_route;
  mutable shared_wait_seconds : float;
  mutable image_read_seconds : float;
  mutable document_seconds : float;
  mutable image_record_seconds : float;
  mutable document_steps : int;
  mutable document_uncharged_steps : int;
}

let profiled_commands = 5

let remember_command timing (range : Source.range) seconds outcome methods phases counts =
  (* Keep the fastest retained command first so an ordinary command can be
     discarded without extracting its heading or position. *)
  let retained = match timing.slow_commands with
    | first :: rest when List.length rest = profiled_commands - 1 ->
        if first.seconds < seconds then Some rest else None
    | commands -> Some commands in
  Option.iter (fun commands ->
    let source = Source.text range.source in
    let heading_bytes = 100 in
    (* The lookahead covers a UTF-8 character crossing the truncation point. *)
    let limit = Int.min range.stop (range.start + heading_bytes + 4) in
    let stop = ref range.start in
    while !stop < limit && source.[!stop] <> '\n' do incr stop done;
    let heading = String.sub source range.start (!stop - range.start) |> Text.truncate ~bytes:heading_bytes |> String.trim in
    let line = (Source.position range.source range.start).line in
    let by_time first second =
      match Float.compare first.seconds second.seconds with
      | 0 -> Int.compare second.line first.line
      | order -> order in
    timing.slow_commands <- List.merge by_time [{line; heading; seconds; outcome; methods; phases; counts}] commands) retained

type activity =
  | Discovering of {read : int; found : int; latest : Theory_name.t}
  | Closure of int
  | Queued of Theory_name.t
  | Checking of Theory_name.t
  | Commands of Theory_name.t * int * Source.range option
  | Finished of Theory_name.t
  | Checked of Theory_name.t
  | Check_failed of Theory_name.t
  | Surveying of Theory_name.t * int * Source.range option
  | Waiting of string
  | Acquired of float
  | Awaiting of Theory_name.t * string
  | Warned of Theory_name.t * Diagnostic.t

(* Check the union of the roots' closures once. With [independent], a
   failure blocks only its dependants: every other theory is still checked,
   and published, so that what a failing load checked outlives it. Without
   it, the first canonical failure rejects the load as soon as every theory
   before it has finished, cancelling those after it; what finished
   meanwhile is published as it finished. [published] reads a
   theory's current published entry, which a theory checked by a
   concurrent load since the snapshot may have become; [parsed] gives a
   document already parsed from exactly this source. *)
let alone _ _ _ ~exact:_ ~answers:_ ~source_required:_ ~control ~awaiting:_ ~profile:_ compute =
  compute ~report:(fun _ _ -> ()) ~control

type dependencies = (Theory_name.t * Theory.t) list

type closure_result = (entry, Theory_document.prefix option * Diagnostic.t) result

(* What the caller of a load or check asks of it. *)
(* One depth policy for ordinary discovery and complete imports-only joins. *)
let default_import_depth = 256

type request = {
  jobs : int option;
  max_theories : int option;
  max_depth : int option;
  control : Search_control.t option;
  on_steps : (int -> unit) option;
  backend : Theory_document.backend option;
  on_failure : (Theory_document.prefix -> unit) option;
  on_progress : (Theory_document.progress -> unit) option;
  on_activity : (activity -> unit) option;
  on_profile : profile_observer option;
  concurrent_reads : bool option;
  on_checked : (Theory_name.t -> Theory_document.checked -> unit) option;
  release : release;
  fork_proofs : bool;
      (* Whether a theory's checks fork proofs onto the load's idle places
         ({!Theory_document.check_options}): a batch {!check} or the
         editor's loads, never a research session's. *)
}

(* How a load takes part in a session's shared state, so far as it does. *)
type sharing = {
  source_targets : Ready.t;
  release_import_results : bool;
      (* Whether a theory the load checks only as an import, or as a root
         that need not answer queries about its commands, keeps only what
         importers and later loads read of it ({!released}), so that the
         load and the authority hold no command results for it. *)
  root_results : bool;
      (* Whether the requested roots answer queries about their commands,
         and so keep their results; edited targets always do. *)
  admit_closure : (int -> unit) option;
      (* Called once the closure is discovered, before any of it is checked,
         with the bytes of source of the theories the load is likely to
         check, which are unlikely to be taken warm; it returns once the
         load may go on. *)
  snapshot_entry : string -> entry option;
  share : string -> Source.t -> dependencies -> exact:bool -> answers:bool -> source_required:bool -> control:Search_control.t ->
    awaiting:(string -> unit) -> profile:share_profile option ->
    (report:(int -> Source.range option -> unit) -> control:Search_control.t -> closure_result * bool) ->
    closure_result * bool;
  on_published : (string -> entry -> unit) option;
  consume : (Theory_name.t -> Theory_document.checked -> unit) option;
  cached_failure : (string -> Source.t -> dependencies -> (Theory_document.prefix * Diagnostic.t) option) option;
  on_failed : (string -> dependencies -> Theory_document.prefix -> Diagnostic.t -> unit) option;
  published : (string -> entry option) option;
  parsed : (string -> Source.t -> Theory_syntax.t option) option;
  workspace : Theory.workspace option;
}

let unshared = {
  source_targets = Ready.empty; release_import_results = false; root_results = true; admit_closure = None;
  snapshot_entry = (fun _ -> None);
  share = alone; on_published = None; consume = None; cached_failure = None; on_failed = None;
  published = None; parsed = None; workspace = None;
}

(* What each theory of a load weighs on its critical path, in
   milliseconds: how long its latest check took, as the loader's record says
   ({!create}'s [recorded]), and for a theory without a record, its source's
   bytes at the rate at which the recorded theories of the load were checked,
   or at one millisecond a byte when none was. A theory likely to be reused
   weighs a millisecond. A record is a theory's, not its source's: a theory
   edited since checks for about as long, which is what the order needs. *)
let critical_weights state (theories : summary array) =
  let bytes (summary : summary) = String.length (Source.text summary.source) in
  let recorded = Array.map (fun (summary : summary) ->
      if summary.shared then None else state.recorded summary.name) theories in
  let known_seconds, known_bytes = ref 0., ref 0 in
  Array.iteri (fun index recorded -> Option.iter (fun seconds ->
      known_seconds := !known_seconds +. seconds; known_bytes := !known_bytes + bytes theories.(index)) recorded)
    recorded;
  let milliseconds_a_byte = if !known_bytes > 0 then 1000. *. !known_seconds /. float_of_int !known_bytes else 1. in
  Array.mapi (fun index (summary : summary) ->
      if summary.shared then 1
      else
        let milliseconds = match recorded.(index) with
          | Some seconds -> 1000. *. seconds
          | None -> milliseconds_a_byte *. float_of_int (bytes summary) in
        1 + int_of_float (Float.min 1e12 (Float.max 0. milliseconds))) theories

let check_closure ?(stream = false) ?on_imports ~independent request sharing state ~read names =
  let {jobs; max_theories; max_depth; control; on_steps; backend; on_failure; on_progress; on_activity; concurrent_reads;
       on_checked; release; on_profile; fork_proofs} = request in
  let {source_targets; release_import_results; root_results; admit_closure; snapshot_entry; share; on_published; consume; cached_failure; on_failed;
       published; parsed; workspace} = sharing in
  let jobs = Option.value jobs ~default:(Theory_scheduler.default_jobs ()) in
  let max_depth = Option.value max_depth ~default:default_import_depth in
  let on_activity = Option.value on_activity ~default:ignore in
  let concurrent_reads = Option.value concurrent_reads ~default:false in
  if jobs < 1 then invalid_arg "theory checking jobs must be positive";
  let places = Theory_scheduler.places ~jobs in
  (match max_theories with
   | Some limit when limit < 1 -> invalid_arg "theory loader: invalid theory count limit"
   | _ -> ());
  if max_depth < 1 then invalid_arg "theory loader: invalid import depth limit";
  let control = Search_control.resolve control in
  let known_failure key source dependencies =
    match Option.bind cached_failure (fun find -> find key source dependencies) with
    | Some ((prefix : Theory_document.prefix), _) when Ready.mem key source_targets
        && not (List.for_all (fun (result : Theory_document.result) ->
            Search_control.poll control; result.source_checked) prefix.results) -> None
    | found -> found in
  (* Discovery reads every source of the closure; unless the caller vouches
     that [read] may run on several domains at once, it runs on one at a
     time, while parsing proceeds on all of them. *)
  let read_source = if concurrent_reads then read else
      let lock = Mutex.create () in fun name -> Mutex.protect lock (fun () -> read name) in
  let pending = ref Names.empty in
  let previous_entry key = match Names.find_opt key state.checked with
    | Some _ as entry -> entry
    | None -> snapshot_entry key in
  let warm key = Option.bind (previous_entry key) (fun (entry : entry) ->
      Option.map (fun (checked : Theory_document.checked) -> checked.document.source) (checked_of entry)) in
  (* Exploration finds each theory's reading and whether a theory outside
     the closure that its documentation links to exists. Helpers write
     these under [explored_lock]; after exploration only the caller reads them. *)
  let explored = Hashtbl.create 1024 and outside = Hashtbl.create 64 in
  let explored_lock = Mutex.create () in
  let record table key value = Mutex.protect explored_lock (fun () -> Hashtbl.replace table key value) in
  let documentation_theories = documentation_theories ~control ~read:read_source ~closure:(fun key -> Names.mem key !pending)
      ~warm ~outside:(Hashtbl.find_opt outside) in
  let visited = ref 0 in
  let reject code range message =
    raise (Rejected (Diagnostic.error ~code ~phase:Diagnostic.Declaration range message)) in
  let root name = Source.make ~uri:("theory:///" ^ Theory_name.to_string name) ~version:0 "" |> Source.whole in
  let root_names = List.map Theory_name.to_string names in
  let roots = Ready.of_list root_names in
  (* Roots and edited targets report their exact revision; imports are
     shared at any revision of the same text. *)
  let exact key = Ready.mem key roots || Ready.mem key source_targets in
  (* A theory answering queries about its commands keeps their results. *)
  let answers key = Ready.mem key source_targets || (root_results && Ready.mem key roots) in
  let matches key = if exact key then same_source else same_text in
  let base_name = Theory_name.to_string (Theory.name state.base.theory) in
  let prelude = lazy (let key = Theory_name.to_string Namespace.prelude in
                      key <> base_name && (Option.is_some (previous_entry key) || Result.is_ok (read_source Namespace.prelude))) in
  (* A fresh publication has no later callers of its checked entries.
     An extension host can still read indirect imports, so keep the
     ordinary load lifetime whenever a host may be acquired. *)
  let native = match backend with
    | None -> true
    | Some backend -> backend.Theory_document.native in
  let retire = stream && native in
  (* No later load takes a theory released whole ({!Documents}), so a load
     releasing so keeps each theory's entry, as a publication does, only
     until the theories importing it have taken it, and its requested
     theories' to the end. *)
  let retiring = native && (stream || release = Documents) in
  (* Everything the load reads of a document before it dispatches the
     theory is in its summary. A publication parses a theory again when it
     dispatches it, rather than keep every document until then, unless it
     shares a document already held, is a requested theory or has a parse
     error to report. *)
  let reparse ~previous source () =
    match Theory_syntax.parse ~cancelled:(fun () -> Search_control.poll control; false) source with
    | Ok document -> {document; previous; parse_error = None}
    | Error failure -> raise (Rejected (Theory_syntax.summary failure)) in
  let discovered key ~previous (document, parse_error, header_only) =
    let summary = summarise ~previous document in
    let dropped = retire && not (exact key) && Option.is_none parse_error && not summary.shared in
    {summary; document = (if dropped then None else Some document); parse_error; header_only} in
  (* A check releasing what it does not return ({!Documents}) keeps of an
     import only what its importers read, and so needs only the header of
     one an image store vouches this front end read without failure, whose
     whole image it will install: the rest is read only if it is not
     installed so. Requested theories and edited targets are always read
     whole. *)
  let headers = native && not stream && release = Documents in
  let examine ~control key name =
    match read_source name with
    | Error message -> Error message
    | Ok source ->
        (* An edited target must not inherit compiled proof bodies as a warm
           success or checkpoint. Imports may retain their checked identities. *)
        let previous = match previous_entry key with
          | Some entry when Ready.mem key source_targets
              && not (Option.fold ~none:true ~some:(fun (checked : Theory_document.checked) -> checked.source_checked) (checked_of entry)) -> None
          | previous -> previous in
        let header () =
          if headers && not (exact key) && state.vouched name source then Theory_syntax.parse_header source else None in
        let outcome = match documented previous, Option.bind parsed (fun parsed -> parsed key source) with
          | Some (_, checked), _ when matches key source checked.document.source -> Ok (checked.document, None, false)
          | _, Some document -> Ok (document, None, false)
          | _ ->
              match header () with
              | Some document -> Ok (document, None, true)
              | None ->
              let recovered = ref None in
              let on_failure document = if Ready.mem key roots then recovered := Some document in
              match Theory_syntax.parse ~cancelled:(fun () -> Search_control.poll control; false) ~on_failure source |> Result.map_error Theory_syntax.summary with
              | Ok document -> Ok (document, None, false)
              | Error diagnostic ->
                  match !recovered with
                  | Some document -> Ok (document, Some diagnostic, false)
                  | None -> Error diagnostic in
        Ok {source; previous; outcome = Result.map (discovered key ~previous) outcome} in
  (* Explore the closure on every domain the pool spares, reading and parsing
     each theory as soon as an import names it. The walk below then makes
     every decision in its own order, on
     this domain, from what exploration found, examining afresh any theory
     exploration did not reach: what it reports cannot depend on which
     domain read what, or when. A theory-count bound bounds exploration too. *)
  let explore_closure () =
    let prelude = match Lazy.force prelude with
      | prelude -> Some prelude
      | exception error when not (Control_exception.is_control error) -> None in
    let remaining = Atomic.make (match max_theories with Some limit -> limit + 1 | None -> max_int) in
    let visit local key =
      if key = base_name || Atomic.fetch_and_add remaining (-1) <= 0 then [] else
      let name = Theory_name.of_string key in
      let examined = examine ~control:local key name in
      record explored key examined;
      match examined, prelude with
      | Ok {outcome = Ok {summary; _}; _}, Some prelude when Theory_name.components summary.name = Theory_name.components name ->
          List.sort String.compare (List.map (fun (name, _) -> Theory_name.to_string name)
                                      (imports_of ~prelude ~name:summary.name ~source:summary.source summary.written_imports))
      | (Ok {outcome = Ok _ | Error _; _} | Error _), (Some _ | None) -> [] in
    let progress ~visited ~found latest = on_activity (Discovering {read = visited; found; latest = Theory_name.of_string latest}) in
    explore ~progress ~jobs ~control ~visit root_names in
  (* Whether the theories outside the closure that its links name exist. *)
  let explore_links () =
    let named = Names.fold (fun _ (pending_theory : pending) named ->
        List.fold_left (fun named link -> if Names.mem link !pending then named else Ready.add link named)
          named pending_theory.summary.links) !pending Ready.empty in
    if not (Ready.is_empty named) then
      explore ~jobs ~control ~visit:(fun local link -> record outside link (linked_theory ~control:local ~read:read_source ~warm link); [])
        (Ready.elements named) in
  let rec discover stack via name =
    Search_control.poll control;
    let key = Theory_name.to_string name in
    if List.mem key stack then
      reject Diagnostic.Import_cycle via ("cyclic theory import: " ^ String.concat " -> " (List.rev (key :: stack)));
    if List.length stack >= max_depth then reject Diagnostic.Import_resource via "theory import depth limit exceeded";
    (match stack with
     | importer :: _ ->
         Result.iter_error (reject Diagnostic.Import_boundary via) (state.admit ~importer:(Theory_name.of_string importer) name)
     | [] -> ());
    (* The base is built in, never read from source. A theory file of the same
       name would otherwise be skipped without a word: checking it would report
       success for whatever it contains, and importing it would bind the base. *)
    if key = base_name then (
      if stack = [] then
        reject Diagnostic.Import_reserved via (key ^ " is the built-in base theory and cannot be checked from source");
      match read_source name with
      | Ok source -> reject Diagnostic.Import_reserved via ("theory name " ^ key
          ^ " is reserved for the built-in base theory, but a source theory " ^ Source.uri source
          ^ " uses it; rename that theory")
      | Error _ -> ())
    else if not (Names.mem key !pending) then (
      incr visited;
      Option.iter (fun limit ->
          if !visited > limit then reject Diagnostic.Import_resource via
              (Printf.sprintf "theory import count %d exceeds limit %d" !visited limit)) max_theories;
      let examined = match Hashtbl.find_opt explored key with
        | Some examined -> examined
        | None -> examine ~control key name in
      let {source; previous; outcome} = match examined with
        | Ok examined -> examined
        | Error message -> reject Diagnostic.Import_source via ("cannot load " ^ key ^ ": " ^ message) in
      let {summary; document; parse_error; header_only} = match outcome with
        | Ok discovered -> discovered
        | Error diagnostic -> raise (Rejected diagnostic) in
      if Theory_name.components summary.name <> Theory_name.components name then
        reject Diagnostic.Import_name (Source.whole source)
          ("expected theory " ^ key ^ ", but this file declares " ^ Theory_name.to_string summary.name);
      let imports = imports_of ~prelude:(Lazy.force prelude) ~name:summary.name ~source:summary.source summary.written_imports in
      List.iter (fun (name, range) -> discover (key :: stack) range name)
        (List.sort (fun (a, _) (b, _) -> Theory_name.compare_spelling a b) imports);
      (* A header read alone is followed, when the whole document is wanted,
         by a reading of the whole. *)
      let parsed, deferred = match document with
        | Some document -> Some {document; previous; parse_error}, (if header_only then Some (reparse ~previous summary.source) else None)
        | None -> None, Some (reparse ~previous summary.source) in
      pending := Names.add key {parsed; deferred; imports; summary; header_only} !pending) in
  let failures = ref Names.empty in
  (try
    if jobs > 1 then explore_closure ();
    List.iter (fun name -> discover [] (root name) name) names;
    Hashtbl.clear explored;
    if jobs > 1 then explore_links ();
    let navigation = Names.map (fun (pending : pending) -> documentation_theories pending.summary.links) !pending in
    let order = canonical_order control (Names.map (fun (pending : pending) -> pending.imports) !pending) in
    let order = Array.of_list order in
    on_activity (Closure (Array.length order));
    Option.iter (fun admit ->
        admit (Array.fold_left (fun bytes key -> let (pending : pending) = Names.find key !pending in
                                 if pending.summary.shared then bytes
                                 else bytes + String.length (Source.text pending.summary.source)) 0 order))
      admit_closure;
    let indices = ref Names.empty in
    Array.iteri (fun index key -> indices := Names.add key index !indices) order;
    let dependencies = Array.map (fun key ->
        List.filter_map (fun (name, _) -> Names.find_opt (Theory_name.to_string name) !indices)
          (Names.find key !pending).imports |> List.sort_uniq Int.compare) order in
    let pending_at index = Names.find order.(index) !pending in
    (* Native successful loads need direct edges only. An extension host
       reads the theories above its own, found by a walk of the edges when
       it starts, and kept by no table. *)
    let ancestor_indices index =
      let seen = Array.make (Array.length order) false in
      let rec visit index =
        List.iter (fun imported -> if not seen.(imported) then (seen.(imported) <- true; visit imported)) dependencies.(index) in
      visit index;
      List.filter (fun candidate -> seen.(candidate)) (List.init (Array.length order) Fun.id) in
    let document_name = Array.map (fun key -> (Names.find key !pending).summary.name) order in
    let probes = Option.map (fun ({report; _} : profile_observer) ->
        report (Profile_roster document_name);
        Array.make (Array.length order) None) on_profile in
    (* An edited target and every theory above one is private: it executes
       its authored proofs, without a verification session, while the
       unchanged theories beneath validate and record artefacts as ever. *)
    let private_ = Array.make (Array.length order) false in
    Array.iteri (fun index key -> private_.(index) <- Ready.mem key source_targets
                                   || List.exists (fun imported -> private_.(imported)) dependencies.(index)) order;
    (* Private ancestors between edited theories can be promoted with the
       edits. Keep their presentation so the promotion can record images
       that both the editor and the documentation publisher can install. *)
    let proposal_prerequisite = Array.make (Array.length order) false in
    if release_import_results then
      for index = Array.length order - 1 downto 0 do
        if proposal_prerequisite.(index) || Ready.mem order.(index) source_targets then
          List.iter (fun imported ->
              if private_.(imported) then proposal_prerequisite.(imported) <- true) dependencies.(index)
      done;
    let completed = ref (Names.singleton base_name state.base) in
    (* An extension host is given the checked documents of every ancestor of
       its theory: one that runs OCaml, imports one that does, directly or
       not, or is checked by a backend that is not native. Those ancestors
       keep their documents whatever the release. *)
    let drops_documents = match release with Documents -> true | Keep | Results -> Option.is_some consume in
    let read_by_hosts = Array.make (Array.length order) false in
    (match backend with
     | Some backend when drops_documents ->
         let hosted = Array.make (Array.length order) false in
         Array.iteri (fun index _ ->
             hosted.(index) <- not backend.Theory_document.native
                               || (pending_at index).summary.embedded
                               || List.exists (fun imported -> hosted.(imported)) dependencies.(index)) order;
         (* A theory marked has every theory above it marked already. *)
         let rec mark index =
           List.iter (fun imported -> if not read_by_hosts.(imported) then (read_by_hosts.(imported) <- true; mark imported))
             dependencies.(index) in
         Array.iteri (fun index host -> if host then mark index) hosted
     | Some _ | None -> ());
    let uses = if retiring then Array.make (Array.length order) 0 else [||] in
    let passed = if retiring then Array.make (Array.length order) false else [||] in
    if retiring then Array.iter (List.iter (fun index -> uses.(index) <- uses.(index) + 1)) dependencies;
    let release_imports index =
      if retiring then List.iter (fun imported ->
          uses.(imported) <- uses.(imported) - 1;
          if uses.(imported) = 0 && not (Ready.mem order.(imported) roots) then
            (* No importer remains. A host later reads the theory above its
               own, which needs the document of one that runs no OCaml and
               nothing else of it. *)
            completed := if read_by_hosts.(imported) then Names.update order.(imported) (Option.map (host_stub state.base.theory)) !completed
              else Names.remove order.(imported) !completed)
          dependencies.(index) in
    (* Whether a theory has importers in this load whose verifier may ask
       for its interface digest. *)
    let digest_wanted =
      let imported = Array.make (Array.length order) false in
      if Option.is_some state.verifier then Array.iter (List.iter (fun index -> imported.(index) <- true)) dependencies;
      imported in
    let released_to release index entry = match release with
      | Documents when read_by_hosts.(index) -> released ~digest_wanted:digest_wanted.(index) Results entry
      | Keep | Results | Documents -> released ~digest_wanted:digest_wanted.(index) release entry in
    (* A checked theory is shown to [on_checked] once, on the domain that
       checked it or, for one taken unchanged, on this one, unless its results
       went before; then they go as [release] says ({!released}). *)
    let observed index (entry : entry) =
      (match checked_of entry with
       | Some checked when not (released_entry entry) -> Option.iter (fun observe -> observe document_name.(index) checked) on_checked
       | Some _ | None -> ());
      let release =
        if release_import_results && not (proposal_prerequisite.(index)) && not (answers order.(index))
        then Results else release in
      released_to release index entry in
    (* A theory answering queries about its commands is never taken from an
       entry whose results went. *)
    let serves key (entry : entry) = not (released_entry entry && answers key) in
    (* A theory's imports, in order of name, as checked: their theories, their
       identities and their interface digests, still to be taken. *)
    let checked_imports key =
      let {imports; _} = Names.find key !pending in
      let imports = List.sort (fun (a, _) (b, _) -> Theory_name.compare_spelling a b) imports in
      let checked_imports = List.map (fun (name, _) -> Names.find (Theory_name.to_string name) !completed) imports in
      let dependencies = List.map2 (fun (name, _) entry -> name, entry.theory) imports checked_imports in
      dependencies, List.map (fun entry -> entry.identity) checked_imports,
      List.map (fun (entry : entry) -> entry.interface) checked_imports in
    (* A theory unchanged since it was checked, over imports unchanged since,
       is the entry it had, which the check below would take without
       checking anything: the load takes it at once, without waiting for a
       core behind other loads' checks. *)
    let warm index =
      let key = order.(index) in
      let {document; previous; _} = pending_parse (pending_at index) in
      if not (Option.fold ~none:true ~some:(fun backend -> backend.Theory_document.native) backend) then None else
      let dependencies, import_identities, _ = checked_imports key in
      let reuse entry =
        if Option.is_some (known_failure key document.source dependencies) then None
        else Some (dependencies, Ok (observed index (link_theories (Names.find key navigation) entry)), true, 0) in
      let snapshot = match documented previous with
        | Some (({identity = Checked identity; _} as entry), old)
          when old.reusable && old.document == document && serves key entry
               && same_import_identities control identity.imports import_identities -> reuse entry
        | Some ({identity = Builtin _ | Checked _; _}, _) | None -> None in
      (* Or the entry a concurrent load has published since the snapshot,
         as {!share} would take it, but without a place on the pool. *)
      match snapshot with
      | Some _ -> snapshot
      | None ->
          match documented (Option.bind published (fun find -> find key)) with
          | Some (entry, old)
            when old.reusable && (not (Ready.mem key source_targets) || old.source_checked) && serves key entry
                 && matches key old.document.source document.source && same_dependencies entry.dependencies dependencies ->
              reuse entry
          | _ -> None in
    let ready index =
      if retire then None else
      match on_profile, probes with
      | Some {now; report}, Some probes ->
          let started = now () in
          let result = warm index in
          let lookup_seconds = now () -. started in
          (match result with
           | Some _ ->
               report (Profile_finished (index, {
                   route = Memory_entry; outcome = Completed; lookup_seconds;
                   slowest_command = None; slow_commands = [];
                   coordinator_wait_seconds = 0.; prepare_seconds = 0.; worker_wait_seconds = 0.;
                   work_seconds = 0.; shared_wait_seconds = 0.; image_read_seconds = 0.;
                   document_seconds = 0.; image_record_seconds = 0.; document_steps = 0; document_uncharged_steps = 0}))
           | None -> probes.(index) <- Some (lookup_seconds, now ()));
          result
      | _ -> warm index in
    let prepare index =
      let prepared_from = Option.map (fun ({now; _} : profile_observer) ->
          let lookup_seconds, coordinator_wait_seconds = match Option.bind probes (fun probes -> probes.(index)) with
            | Some (seconds, missed_at) -> seconds, now () -. missed_at
            | None -> 0., 0. in
          lookup_seconds, coordinator_wait_seconds, now, now ()) on_profile in
      let key = order.(index) in
      let requested = Ready.mem key roots in
      let pending_theory = pending_at index in
      let {document; previous; parse_error} = pending_parse pending_theory in
      (* The whole document of a theory discovered by its header alone,
         read on the worker if it is wanted. *)
      let whole_document = match pending_theory.deferred with
        | Some parse when pending_theory.header_only -> (fun () -> (parse ()).document)
        | Some _ | None -> Fun.const document in
      let dependencies, import_identities, import_interfaces = checked_imports key in
      let needs_host = match backend with
        | None -> false
        | Some backend -> not backend.Theory_document.native
            || List.exists (fun (command : Theory_syntax.command) -> Theory_syntax.runs_embedded_ocaml command.node) document.commands
            || List.exists (fun (name, _) -> match checked_of (Names.find (Theory_name.to_string name) !completed) with
                | Some checked -> not checked.reusable | None -> false) dependencies in
      let checked_ancestors = if not needs_host then [] else
          List.filter_map (fun ancestor -> checked_of (Names.find order.(ancestor) !completed)) (ancestor_indices index) in
      (* Only an import that keeps no document past its importers is
         installed over its header: a host reads its ancestors' documents. *)
      let header_only = pending_theory.header_only && not needs_host && not read_by_hosts.(index) in
      let cached = known_failure key document.source dependencies in
      (* The worker now holds the theories and identities it will use.
         Neither its work nor publication needs the coordinator's entries. *)
      release_imports index;
      let queued_from = Option.map (fun (lookup, coordinator, now, started) ->
          let queued_at = now () in
          lookup, coordinator, queued_at -. started, now, queued_at) prepared_from in
      on_activity (Queued document.name);
      fun local ->
        let started = Option.map (fun (lookup, coordinator, preparation, now, queued_at) ->
            let started = now () in
            lookup, coordinator, preparation, started -. queued_at, started) queued_from in
        let profile = Option.map (fun ({now; _} : profile_observer) -> {
            now; route = Setup; slow_commands = []; shared_wait_seconds = 0.; image_read_seconds = 0.;
            document_seconds = 0.; image_record_seconds = 0.; document_steps = 0; document_uncharged_steps = 0}) on_profile in
        let route route = Option.iter (fun (timing : worker_profile) -> timing.route <- route) profile in
        let image_read = Option.map (fun (timing : worker_profile) ->
            timing.now, (fun elapsed -> timing.image_read_seconds <- timing.image_read_seconds +. elapsed)) profile in
        let sharing_profile = Option.map (fun (timing : worker_profile) ->
            {now = timing.now; reused = route; waited = (fun elapsed -> timing.shared_wait_seconds <- timing.shared_wait_seconds +. elapsed)}) profile in
        on_activity (Checking document.name);
        let compute ~report ~control:local =
          let failed = ref None and cacheable = ref false in
          let result = try
            let document = if header_only then document else whole_document () in
            let host = match backend with
              | _ when not needs_host -> None
              | None -> None
              | Some backend ->
                  match backend.Theory_document.start local state.base.theory checked_ancestors document with
                  | Ok host -> host | Error diagnostic -> raise (Rejected diagnostic) in
            cacheable := Option.is_none host;
            Fun.protect ~finally:(fun () -> Option.iter (fun host -> host.Theory_document.close ()) host) (fun () ->
                (match if !cacheable then cached else None with
                 | Some (prefix, diagnostic) ->
                     route Retained_failure;
                     failed := Some prefix;
                     raise (Rejected diagnostic)
                 | None -> ());
                let unchanged_imports = match previous with
                  | Some {identity = Checked old; _} when !cacheable ->
                      same_import_identities local old.imports import_identities
                  | Some {identity = Builtin _ | Checked _; _} | None -> false in
                let entry = match previous with
                  | Some entry when !cacheable
                      && (match checked_of entry with Some old -> old.reusable && old.document == document | None -> false)
                      && serves key entry && unchanged_imports -> route Memory_entry; entry
                  | _ ->
                      let checkpoint = match previous with
                        | Some entry when !cacheable && unchanged_imports && not (released_entry entry) -> checked_of entry
                        | _ -> None in
                      (* The previous check's join of the same imports, which
                         the theory its importers hold was checked over, is
                         kept even once its results went: a check over it
                         shares those tables with that theory rather than
                         joining the imports again, as when a theory kept
                         for its importers is asked about its commands and
                         its importers keep the theory they hold. *)
                      let joined_before = match previous with
                        | Some entry when !cacheable && unchanged_imports ->
                            Option.map (fun (checked : Theory_document.checked) -> checked.initial) (checked_of entry)
                        | _ -> None in
                      let joined join = match Diagnostic.protect ~code:Diagnostic.Import_conflict ~phase:Diagnostic.Declaration
                                                 (Source.whole document.source) join with
                        | Ok theory -> theory | Error diagnostic -> raise (Rejected diagnostic) in
                      let initial = lazy (match joined_before with
                        | Some initial -> initial
                        | None -> joined (fun () ->
                            Theory.import ~control:local ?workspace ~name:document.name state.base.theory (List.map snd dependencies))) in
                      let on_progress (progress : Theory_document.progress) =
                        report progress.checked progress.next;
                        on_activity (Commands (document.name, progress.checked, progress.next));
                        if requested then Option.iter (fun report -> report progress) on_progress in
                      (* A fallback to a slower route is reported from every theory
                         checked, as an importer of a changed theory meets it. *)
                      let on_warning (warning : Diagnostic.t) =
                        if requested || warning.code = Diagnostic.Proof_fallback then
                          on_activity (Warned (document.name, warning)) in
                      (* Only a theory a load returns is asked for the observations of its proofs, and
                         they are most of what a checked theory holds in memory, so every other theory
                         of the closure, and every theory of a check, which reports verdicts, keeps the
                         means to observe them again instead. *)
                      let verification = ref None in
                      protect_bookkeeping ~finally:(fun () -> match !verification with
                          | None -> () | Some session -> session.close_verification ()) (fun () ->
                      verification := if needs_host || not !cacheable || private_.(index) || Search_control.has_trace local || Proof_trace.requested () then None
                        else measure image_read (fun () ->
                            Option.bind state.verifier (fun verify ->
                                (* The image key names each import by its
                                   interface digest, taken here; the
                                   coordinator may have released the imports'
                                   entries since the worker took them. *)
                                List.iter (fun interface -> ignore (Deferred.force interface)) import_interfaces;
                                verify {
                                verification_base = state.base.theory, state.base.identity; verification_document = document;
                                verification_imports = List.map2 (fun (name, theory) identity -> name, theory, identity) dependencies import_identities;
                                verification_control = local}));
                      let on_proved = Option.map (fun verification -> verification.observe_proved) !verification in
                      (* A requested theory always executes its own proofs; an
                         image discharges only what it imports. *)
                      let image = if requested then None
                        else Option.bind !verification (fun verification -> verification.image) in
                      let observe = (not independent) && requested in
                      (* An import with a whole image is installed from it,
                         elaborating none of its commands. One whose
                         importers alone read it, once they have, is
                         installed over the join of what its imports declare
                         themselves, without their facts, where its image
                         reads alike so: its interface digest is the pack's,
                         and what it exports is its own declarations. *)
                      let installed = if requested || Option.is_some parse_error then None
                        else measure image_read (fun () ->
                            Option.bind !verification (fun verification ->
                                (* Over its header, only with the interface
                                   digest its image's pack records, which the
                                   header could not give. *)
                                let document = if header_only && Option.is_none verification.interface then whole_document ()
                                  else document in
                                let installed_over () = Option.map (fun checked -> checked, verification.interface, false)
                                    (verification.install document (Lazy.force initial)) in
                                if header_only && verification.exportable && Option.is_none checkpoint
                                   && Option.is_some verification.interface then
                                  (* A conflict among the imports is reported
                                     as their import join reports it. *)
                                  match Theory.export_join ?workspace ~name:document.name state.base.theory (List.map snd dependencies) with
                                  | exception Refusal.Refused _ -> installed_over ()
                                  | view ->
                                      let linked = (Names.find key navigation).linked in
                                      match verification.install_exported ~linked:(fun name -> Ready.mem name linked) document view with
                                      | Some checked -> Some (checked, verification.interface, true)
                                      | None -> installed_over ()
                                else installed_over ())) in
                      match installed with
                      | Some (checked, interface, exported) ->
                          route Whole_image;
                          let links = Names.find key navigation in
                          let entry = checked_entry local ?previous ?interface ~linked:links.linked ~dependencies
                              ~imports:import_identities checked in
                          (* No other load shares a theory installed so, and
                             its documentation is resolved already, with the
                             links of this load. *)
                          if exported then (cacheable := false; Atomic.set entry.navigation (Some links));
                          entry
                      | None ->
                      let document = if header_only then whole_document () else document in
                      route Document;
                      (* The import join is joined before the check is timed
                         and its work counted, which are the document's own. *)
                      let initial = Lazy.force initial in
                      let document_time = Option.map (fun (timing : worker_profile) ->
                          timing.now, (fun elapsed -> timing.document_seconds <- elapsed)) profile in
                      let command_profile = Option.map (fun (timing : worker_profile) ->
                          {Theory_document.now = timing.now; on_command = remember_command timing}) profile in
                      let check_document () =
                        Theory_document.check ~options:{Theory_document.default_check_options with
                          command_profile; image; observe; control = Some local; host; on_proved; previous = checkpoint;
                          on_failure = Some (fun prefix -> failed := Some prefix); on_progress = Some on_progress;
                          on_warning = Some on_warning; parse_error;
                          places = if fork_proofs then Some places else None} initial document in
                      (* A profiled check also counts the work it charges, which
                         is the same on every machine, and the work it does
                         uncharged; counting changes no budget and no result. *)
                      let counted () = match profile with
                        | None -> check_document ()
                        | Some timing ->
                            let (checked, steps), uncharged =
                              Work_budget.measured_uncharged (fun () -> Work_budget.measured check_document) in
                            timing.document_steps <- steps;
                            timing.document_uncharged_steps <- uncharged;
                            checked in
                      match measure document_time counted with
                      | Error diagnostic -> raise (Rejected diagnostic)
                      | Ok checked ->
                          (* What its proofs established is wanted only where
                             they are observed, as a requested theory's are. *)
                          if not observe then Theory_document.forget_caches checked;
                          Option.iter (fun verification ->
                              let recording_time = Option.map (fun (timing : worker_profile) ->
                                  timing.now, (fun elapsed -> timing.image_record_seconds <- elapsed)) profile in
                              measure recording_time (fun () -> verification.complete_theory checked)) !verification;
                          checked_entry local ?previous ~linked:(Names.find key navigation).linked ~dependencies ~imports:import_identities checked) in
                Ok entry)
            with
            | Rejected diagnostic -> Error (!failed, diagnostic)
            | exn when not (Control_exception.is_control exn) ->
                (* Outside any one command, a defect fails the whole theory. *)
                Error (!failed, Diagnostic.internal_exception (Source.whole document.source) exn) in
          result, !cacheable in
        let check () =
          let result, cacheable = share key document.source dependencies ~exact:(exact key) ~answers:(answers key) ~source_required:(Ready.mem key source_targets) ~control:local
              ~awaiting:(fun requester -> on_activity (Awaiting (document.name, requester))) ~profile:sharing_profile compute in
          Result.map (fun entry -> observed index (link_theories (Names.find key navigation) entry)) result, cacheable in
        let result, cacheable = match on_profile, started, profile with
          | Some {report; _}, Some (lookup_seconds, coordinator_wait_seconds, prepare_seconds, worker_wait_seconds, started), Some profile ->
              let finish outcome =
                let work_seconds = profile.now () -. started in
                let slow_commands = List.rev profile.slow_commands in
                report (Profile_finished (index, {
                    route = profile.route; outcome; slowest_command = List.nth_opt slow_commands 0; slow_commands;
                    lookup_seconds; coordinator_wait_seconds; prepare_seconds;
                    worker_wait_seconds; work_seconds; shared_wait_seconds = profile.shared_wait_seconds;
                    image_read_seconds = profile.image_read_seconds; document_seconds = profile.document_seconds;
                    image_record_seconds = profile.image_record_seconds; document_steps = profile.document_steps;
                    document_uncharged_steps = profile.document_uncharged_steps})) in
              (match check () with
               | (result, _) as checked ->
                   finish (if Result.is_ok result then Completed else Rejected_check);
                   checked
               | exception exn ->
                   let backtrace = Printexc.get_raw_backtrace () in
                   finish Interrupted_check;
                   Printexc.raise_with_backtrace exn backtrace)
          | _ -> check () in
        on_activity (Finished document.name);
        dependencies, result, cacheable, Search_control.used local in
    let successful (_, result, _, _) = Result.is_ok result in
    let complete index (_, result, _, _) = match result with
      | Ok entry ->
          if retiring then begin
            passed.(index) <- true;
            if Ready.mem order.(index) roots then completed := Names.add order.(index) entry !completed
            else if uses.(index) > 0 then
              completed := Names.add order.(index) {entry with dependencies = []} !completed
          end else
            completed := Names.add order.(index) entry !completed;
          (* Dependants still need the import edges, but this task will
             never read its parser input again. *)
          (pending_at index).parsed <- None;
          (pending_at index).deferred <- None
      | Error _ -> () in
    let publish index (dependencies, result, cacheable, steps) =
      let key = order.(index) in
      Option.iter (fun report -> report steps) on_steps;
      (* What checking this theory discarded is free now, and only a load of
         many theories comes near the footprint thresholds. *)
      Runtime_memory.reclaim ();
      match result with
      | Ok entry ->
          Option.iter (fun report -> report document_name.(index) (List.map fst dependencies)) on_imports;
          on_activity (Checked document_name.(index));
          Option.iter (fun report -> report key entry) on_published;
          (* Dependants need an import's theory, not its proofs, so the checked
             document goes as soon as the consumer has seen it. *)
          Option.iter (fun consume ->
              Option.iter (consume document_name.(index)) (checked_of entry);
              (* An importer may have started, and retired the entry, since
                 this one finished; it must not return. *)
              if not retiring || uses.(index) > 0 || Ready.mem key roots then
                completed := Names.add key (released_to Documents index entry) !completed) consume
      | Error (prefix, (diagnostic : Diagnostic.t)) ->
          on_activity (Check_failed document_name.(index));
          (* A dependent load stops at its first canonical failure, which
             is published once every earlier theory has been, and cancels
             the theories after it. *)
          Option.iter (fun prefix ->
              Option.iter (fun report -> report prefix) on_failure;
              (* Neither exhaustion nor a defect of the checker is a verdict
                 on the source. *)
              if cacheable && not diagnostic.exhausted && diagnostic.phase <> Diagnostic.Internal then
                Option.iter (fun report -> report key dependencies prefix diagnostic) on_failed) prefix;
          if independent then failures := Names.add key (diagnostic, prefix) !failures
          else raise (Rejected diagnostic) in
    (* This load dispatches first the check with the longest chain of
       checking still to do above it: its critical path to this load's roots,
       weighted by how long each theory's latest check took, a theory likely
       to be reused weighing almost nothing. Higher priorities run first.
       Paths to other loads' roots are not comparable, so the pool lets loads
       take turns instead. *)
    let critical = Array.make (Array.length order) 0 and above = Array.make (Array.length order) 0 in
    let weights = critical_weights state (Array.init (Array.length order) (fun index -> (pending_at index).summary)) in
    for index = Array.length order - 1 downto 0 do
      critical.(index) <- weights.(index) + above.(index);
      List.iter (fun imported -> above.(imported) <- max above.(imported) critical.(index)) dependencies.(index)
    done;
    (* A publication keeps every checked theory only until the theories
       importing it have been checked, so it dispatches in the order that
       finishes them soonest: the postorder of a depth-first walk down from
       the theories nothing imports, imports in canonical order. The longest
       chain first would instead leave most of a library's theories waiting
       for their importers, a frontier thirteen times wider on this
       library's import graph. *)
    let postorder =
      if not retire then [||] else begin
        let rank = Array.make (Array.length order) (-1) and next = ref 0 in
        let rec visit index =
          if rank.(index) < 0 then begin
            rank.(index) <- max_int;
            List.iter visit dependencies.(index);
            rank.(index) <- !next;
            incr next
          end in
        Array.iteri (fun index count -> if count = 0 then visit index) uses;
        rank
      end in
    let priority index = if retire then Array.length order - postorder.(index) else critical.(index) in
    let steps index = Theory_resources.source_steps ~control (pending_parse (pending_at index)).document in
    Theory_scheduler.run_with_steps ~places ~steps ~ready ~priority ~independent ~control ~dependencies ~prepare ~successful ~complete ~publish;
    (* The first failed theory of the canonical order that a theory imports,
       directly or not, by one pass over the edges: a failed import, else the
       first failure of an import's own ancestry. A closure beneath one
       failed theory has almost every theory blocked, so this must not
       materialise each theory's ancestry. *)
    let first_failed = Array.make (Array.length order) (-2) in
    let rec blocker index =
      if first_failed.(index) <> -2 then first_failed.(index)
      else begin
        let found = List.fold_left (fun found imported ->
            let candidate = if Names.mem order.(imported) !failures then imported else blocker imported in
            if candidate < 0 then found else if found < 0 then candidate else min found candidate)
            (-1) dependencies.(index) in
        first_failed.(index) <- found;
        found
      end in
    (* A root that neither completed nor failed was skipped: it reports the
       first canonical failure among its imports. *)
    let outcome name =
      let key = Theory_name.to_string name in
      match Names.find_opt key !completed, Names.find_opt key !failures with
      | Some entry, _ -> Ok entry
      | None, Some failure -> Error failure
      | None, None ->
          match blocker (Names.find key !indices) with
          | failed when failed >= 0 -> Error (Names.find order.(failed) !failures)
          | _ -> invalid_arg "theory loader: an unchecked root has no failed import" in
    (* Every theory of the closure, in canonical order: checked, failed, or
       blocked by the first canonical failure among its imports. *)
    let closure = Array.to_list (Array.mapi (fun index key ->
        let name = document_name.(index) in
        let passed = if retiring then passed.(index) else Names.mem key !completed in
        match passed, Names.find_opt key !failures with
        | true, _ -> name, Passed
        | false, Some (diagnostic, _) -> name, Failed diagnostic
        | false, None ->
            match blocker index with
            | failed when failed >= 0 -> name, Blocked document_name.(failed)
            | _ -> name, Blocked name) order) in
    Option.iter (fun ({report; _} : profile_observer) -> report (Profile_closed closure)) on_profile;
    let outcomes = if stream then [] else List.map (fun name -> name, outcome name) names in
    Ok ({state with checked = !completed}, outcomes, closure)
  with Rejected diagnostic -> Error diagnostic)

let load_with request sharing state ~read name =
  match check_closure ~independent:false request sharing state ~read [name] with
  | Error _ as error -> error
  | Ok (state, [_, Ok entry], _) -> Ok (state, entry)
  | Ok (_, _, _) -> invalid_arg "theory loader: a dependent load completed without its root"

let load ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_failure ?on_progress ?on_activity ?concurrent_reads
    ?(fork_proofs = false) state ~read name =
  load_with {jobs; max_theories; max_depth; control; on_steps; backend; on_failure; on_progress; on_activity; concurrent_reads;
             on_checked = None; release = Keep; on_profile = None; fork_proofs}
    unshared state ~read name

let consume ?jobs state ~read name consumer =
  let request = {jobs; max_theories = None; max_depth = None; control = None; on_steps = None; backend = None; on_failure = None;
                 on_progress = None; on_activity = None; concurrent_reads = None; on_checked = None; release = Keep; on_profile = None;
                 fork_proofs = false} in
  Result.map ignore (load_with request {unshared with consume = Some consumer} state ~read name)

let check ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?concurrent_reads ?on_checked
    ?on_profile ?(release = Keep) ?(fork_proofs = false) state ~read name =
  let request = {jobs; max_theories; max_depth; control; on_steps; backend; on_failure = None; on_progress = None; on_activity;
                 concurrent_reads; on_checked; release; on_profile; fork_proofs} in
  match check_closure ~independent:true request unshared state ~read [name] with
  | Error _ as error -> error
  | Ok (state, _, closure) -> Ok (state, closure)

let check_publication ?jobs ?control ?on_steps ?backend ?on_activity ?on_imports ~on_checked ?verifier ?recorded ?admit base ~read name =
  let request = {jobs; max_theories = None; max_depth = None; control; on_steps; backend;
                 on_failure = None; on_progress = None; on_activity; concurrent_reads = None;
                 on_checked = Some on_checked; release = Documents; on_profile = None; fork_proofs = false} in
  match check_closure ~stream:true ?on_imports ~independent:true request unshared (create ?verifier ?recorded ?admit base) ~read [name] with
  | Error _ as error -> error
  | Ok (_, _, closure) -> Ok closure


type failed = { prefix : Theory_document.prefix; diagnostic : Diagnostic.t; dependencies : (Theory_name.t * Theory.t) list }
(* A theory one load is checking, with the source and dependencies it is
   checking it at, the serial number of that load, its [leader], and the
   requester whose load it is; [outcome] is no longer [Pending] once that
   check has ended, [Decided] with its verdict where that may be shared:
   the entry where it succeeded, or the failure and its prefix where its own
   commands failed, as a retained failure is. Its leader prepares that
   outcome in [terminal], which is [Undecided] until the check gives a
   verdict, and publishes it as the check ends. A flight that ended with a
   verdict stays,
   holding it, until the theory's outcome is published, until a check of it
   at another source or dependencies replaces it, or until its leader ends,
   whichever is first: what a load has not published by then, such as a
   private proposal, no later load takes.

   The check belongs to every load that wants its verdict, not to the one
   that happens to run it. [wanted] counts those loads: the leader until
   its own control is cancelled, and each follower until it stops waiting.
   The check is cancelled only once that count reaches zero, so that one
   caller's cancellation or deadline leaves the others' check running, and
   the last to leave stops it. A check no load wants is joined by no later
   load, which leads a new check instead. *)
type verdict = (entry, Theory_document.prefix * Diagnostic.t) result

type flight_outcome =
  | Pending  (** The check runs. *)
  | Decided of verdict  (** The check ended with a verdict its followers share. *)
  | Undecided
      (** The check ended without one, as when its leader was cancelled or
          it was exhausted: its followers share the theory again. *)

type flight = { source : Source.t; flight_dependencies : (Theory_name.t * Theory.t) list; leader : int; requester : string; source_required : bool;
                outcome : flight_outcome Atomic.t; mutable terminal : flight_outcome; wanted : int Atomic.t; leader_wants : bool Atomic.t;
                progress : (int * Source.range option) Atomic.t }

let pending flight = match Atomic.get flight.outcome with Pending -> true | Decided _ | Undecided -> false

(* Whether the check is still wanted by some load, or has ended. *)
let abandoned flight = pending flight && Atomic.get flight.wanted = 0

(* A load takes its place among those awaiting the flight: a check already
   ended is awaited only for its verdict, which stays available, and one
   that every load has left is not joined. *)
let join flight =
  let rec admit () =
    let wanted = Atomic.get flight.wanted in
    if wanted = 0 && pending flight then false
    else Atomic.compare_and_set flight.wanted wanted (wanted + 1) || admit () in
  admit ()

let leave flight = Atomic.decr flight.wanted

(* The loads awaiting the flight besides its leader. *)
let followers flight = Atomic.get flight.wanted - (if Atomic.get flight.leader_wants then 1 else 0)

(* The control the check runs under: its leader's control observed for the
   leader's own cancellation, which only withdraws the leader's interest,
   and cancelled once nobody is left to want the verdict. *)
let flight_control flight leader =
  let cancelled () =
    if Atomic.get flight.leader_wants then
      (match Search_control.poll leader with
       | () -> ()
       | exception Search_control.Cancelled -> if Atomic.compare_and_set flight.leader_wants true false then leave flight);
    abandoned flight in
  let trace = if Search_control.has_trace leader then Some (Search_control.forward_trace leader) else None in
  Search_control.worker leader ~cancelled ~trace

type share_role = Alone | Published of entry | Lead of flight | Follow of flight
exception Retry_share

(* No load holds [lock] while it checks: the lock guards only taking a
   snapshot of [cache], [proposals] and [failed], and publishing into them,
   each a few map operations. [retentions] holds, newest first, the
   publications a check could not make because another held the lock for
   one of those; whoever releases it next makes them, each deciding then
   whether it still applies. [loads] names the loads running over the
   authority, by a serial number, with the roots each asked for; it and
   [flights] are guarded by [flights_lock]. [declared] indexes the
   constants and types the theories of [cache] declare, by the last
   component of their names, so that a diagnostic can say which theory
   declares what a statement left unbound; [containers] indexes the
   theories of [cache] that themselves register a container interface, by
   the qualified name of its type constructor, so that a nested datatype
   refused for want of one can name the theory to import; [declared_lock]
   guards both.
   [listeners] hear of every publication; one that changes [cache] or
   [failed] advances [revision] once they hold it. [faults] describes,
   newest first, the deferred publications and listeners that raised a
   defect, which neither stops the others nor reaches the load that
   happened to run them. *)
type retained_metadata =
  | Full_metadata of entry
  | Replayable_metadata of entry Weak.t * entry

type retained =
  | By_signature of Kernel.Signature.t Weak.t * (Kernel.Signature.t, retained_metadata) Ephemeron.K1.t
  | By_theory of Theory.t Weak.t * (Theory.t, retained_metadata) Ephemeron.K1.t

let weak_entry (key, entry) =
  Option.map (function
      | Full_metadata entry -> entry
      | Replayable_metadata (full, replayable) -> Option.value ~default:replayable (Weak.get full 0))
    (Option.bind (Weak.get key 0) (Ephemeron.K1.query entry))

let retained_entry = function
  | By_signature (key, entry) -> weak_entry (key, entry)
  | By_theory (key, entry) -> weak_entry (key, entry)

let ephemeron key entry =
  let weak = Weak.create 1 in
  Weak.set weak 0 (Some key);
  weak, Ephemeron.K1.make key entry

let retain_entry (entry : entry) =
  (* Full observations belong to their editor/load owners and the hot cache.
     A live nominal signature beyond those owners needs the exact command
     contexts and means to replay proofs, not every observed local state. *)
  let metadata = match checked_of entry with
    | Some checked ->
        let replayable = Theory_document.defer_observations checked in
        if replayable == checked then Full_metadata entry
        else
          let full = Weak.create 1 in
          Weak.set full 0 (Some entry);
          Replayable_metadata (full, with_checked entry replayable)
    | None -> Full_metadata entry in
  (* An alias has a source Type/Constant entity without owning a kernel
     declaration. Using its inherited signature as key would let a live
     base/import pin this whole metadata entry after hot-cache eviction. *)
  let owns_declarations = match checked_of entry with
    | None -> false
    | Some checked ->
        let types, constants = Kernel.Signature.declared_since
            ~origin:(Theory.signature checked.initial) (Theory.signature entry.theory) in
        types <> [] || constants <> [] in
  if owns_declarations then
    let key, value = ephemeron (Theory.signature entry.theory) metadata in By_signature (key, value)
  else let key, value = ephemeron entry.theory metadata in By_theory (key, value)

module Ages = Map.Make (Int)

(* [cache.checked] holds the canonical entries the authority owns strongly,
   at most [retention] of them, holding at most [retained_bytes] by their
   estimates ({!estimated_bytes}), or a quarter of physical memory without
   one; [recency] gives each its age, the clock when a load last published
   or reused it, its estimate and the theories it imports, and [ages]
   inverts it. [importers] counts, for each entry, the hot entries that
   import it, and [tops] holds, by age, the hot entries no hot entry
   imports: only such an entry is evicted, the least recently used first,
   since one an importer still holds frees nothing when it goes. An entry
   owned strongly owns the entries of its imports too, so that what the
   hot entries keep reachable is what their estimates count. [recent_roots]
   names the roots of the latest loads, which relief of memory pressure
   keeps. [answering] names, newest first, the theories whose canonical
   entries keep their commands' results, at most {!answering_count}: every
   other canonical entry is an importer's ({!released}). *)
type proposal = { entry : entry; prerequisites : entry Names.t }

type hot = { age : int; bytes : int; imports : string list }

type authority = { lock : Shared_lock.t; mutable cache : t; source_exists : Theory_name.t -> bool;
                   mutable canonical : retained Names.t; retention : int; retained_bytes : int option;
                   mutable recency : hot Names.t; mutable ages : string Ages.t; mutable clock : int;
                   mutable importers : int Names.t; mutable tops : string Ages.t;
                   mutable hot_count : int; mutable hot_bytes : int; recent_roots : string list Atomic.t;
                   mutable answering : string list;
                   mutable proposal_order : string list; mutable failure_order : string list;
                   mutable proposals : proposal Names.t;
                   mutable failed : failed Names.t; revision : int Atomic.t;
                   declared_lock : Mutex.t; declared : (string, (Documentation.kind * Ident.t * Theory_name.t) list) Hashtbl.t;
                   containers : (string, Theory_name.t list) Hashtbl.t;
                   flights_lock : Mutex.t; flights : (string, flight list) Hashtbl.t;
                   loads : (int, string * Theory_name.t list * Theory_scheduler.demand) Hashtbl.t; mutable serial : int;
                   retentions : (unit -> unit) list Atomic.t; listeners : (unit -> unit) list Atomic.t;
                   faults : string list Atomic.t; mutable swept : int }

let default_retention = 65_536
let recent_root_count = 16
let answering_count = 16

(* What a checked theory holds in memory, estimated from its source
   (bench/retained.exe, 2026-12-26): 26 to 38 bytes for each byte of source
   once released to what importers and warm reuse need, 26 over the 1,343
   theories, 13.8 MB of source, of an Odd Order and a ZFC root and 38 over 377
   shallower ones from twenty subjects, so that the size of a theory does not
   grow with the depth of its ancestry; and 63 with every command's results
   of a check from source. *)
let released_bytes_per_source_byte = 32
let full_bytes_per_source_byte = 64

let estimated_bytes (entry : entry) = match entry.identity with
  | Builtin _ -> 0
  | Checked {source; _} ->
      let per_byte = match checked_of entry with
        | Some _ when not (released_entry entry) -> full_bytes_per_source_byte
        | Some _ | None -> released_bytes_per_source_byte in
      per_byte * String.length (Source.text source)

(* The share of physical memory the warm entries may hold by their
   estimates, unless the authority was given a budget. *)
let retained_percent = 40

let retained_budget authority = match authority.retained_bytes with
  | Some bytes -> bytes
  | None -> Option.fold ~none:max_int ~some:(fun physical -> physical / 100 * retained_percent) (Runtime_memory.usage ()).physical_bytes

(* What registering an authority with {!Runtime_memory.register_relief} asks of
   it, defined with {!relieve_pressure}, below. *)
let relief : (authority -> unit) ref = ref ignore

let authority ?verifier ?recorded ?admit ?(source_exists = fun _ -> false) ?(retention = default_retention) ?retained_bytes base =
  if retention < 1 then invalid_arg "theory loader: canonical retention must be positive";
  if Option.exists (fun bytes -> bytes < 1) retained_bytes then
    invalid_arg "theory loader: the retained bytes must be positive";
  let authority = {lock = Shared_lock.create (); cache = create ?verifier ?recorded ?admit base; source_exists; canonical = Names.empty; retention;
                      retained_bytes; hot_bytes = 0;
                      recency = Names.empty; ages = Ages.empty; clock = 0; importers = Names.empty; tops = Ages.empty;
                      hot_count = 0; recent_roots = Atomic.make []; answering = [];
                      proposal_order = []; failure_order = []; proposals = Names.empty; failed = Names.empty;
                      revision = Atomic.make 0;
                      declared_lock = Mutex.create (); declared = Hashtbl.create 4096; containers = Hashtbl.create 64;
                      flights_lock = Mutex.create (); flights = Hashtbl.create 64; loads = Hashtbl.create 16; serial = 0;
                      retentions = Atomic.make []; listeners = Atomic.make []; faults = Atomic.make []; swept = -1} in
  Runtime_memory.register_relief authority (fun authority -> !relief authority);
  authority

(* A bounded set owns canonical metadata. Ephemerons preserve the exact
   entry while a live handle or imported theory owns its nominal theory,
   without keeping an otherwise unused proof graph alive merely for reuse. *)
let cached_entry checked canonical key =
  match Names.find_opt key canonical with
  | Some entry -> retained_entry entry
  | None -> Names.find_opt key checked

let canonical_entry authority key =
  cached_entry authority.cache.checked authority.canonical key

let canonical_entries authority =
  Names.fold (fun key weak entries -> match retained_entry weak with
      | Some entry -> Names.add key entry entries | None -> entries)
    authority.canonical authority.cache.checked

(* Under the lock. The hot entries importing [key] change by [change]; an
   entry no hot entry imports is a top. *)
let count_importers authority change key =
  let count = change + Option.value ~default:0 (Names.find_opt key authority.importers) in
  authority.importers <- (if count = 0 then Names.remove key authority.importers else Names.add key count authority.importers);
  match Names.find_opt key authority.recency with
  | Some hot when count = 0 -> authority.tops <- Ages.add hot.age key authority.tops
  | Some hot -> authority.tops <- Ages.remove hot.age authority.tops
  | None -> ()

let is_top authority key = not (Names.mem key authority.importers)

(* Under the lock. Stop owning a canonical entry strongly. *)
let release_hot authority key =
  match Names.find_opt key authority.recency with
  | None -> ()
  | Some hot ->
      authority.ages <- Ages.remove hot.age authority.ages;
      authority.tops <- Ages.remove hot.age authority.tops;
      authority.recency <- Names.remove key authority.recency;
      authority.cache <- {authority.cache with checked = Names.remove key authority.cache.checked};
      authority.hot_count <- authority.hot_count - 1;
      authority.hot_bytes <- authority.hot_bytes - hot.bytes;
      List.iter (count_importers authority (-1)) hot.imports

(* Under the lock. Own a canonical entry strongly as the most recently
   used, and first the entries of its imports that it holds and that are
   not already owned. *)
let rec own authority key (entry : entry) =
  let imports = List.filter_map (fun (name, theory) ->
      let import = Theory_name.to_string name in
      match Names.find_opt import authority.recency, canonical_entry authority import with
      | Some _, _ -> Some import
      | None, Some (dependency : entry) when dependency.theory == theory -> own authority import dependency; Some import
      | None, (Some _ | None) -> None) entry.dependencies in
  Option.iter (fun _ -> release_hot authority key) (Names.find_opt key authority.recency);
  let bytes = estimated_bytes entry in
  authority.clock <- authority.clock + 1;
  authority.recency <- Names.add key {age = authority.clock; bytes; imports} authority.recency;
  authority.ages <- Ages.add authority.clock key authority.ages;
  if is_top authority key then authority.tops <- Ages.add authority.clock key authority.tops;
  authority.hot_count <- authority.hot_count + 1;
  authority.hot_bytes <- authority.hot_bytes + bytes;
  authority.cache <- {authority.cache with checked = Names.add key entry authority.cache.checked};
  List.iter (count_importers authority 1) imports

(* Under the lock. The entry to evict next, other than [keep]: the least
   recently used of those no hot entry imports, or, where every hot entry
   other than [keep] is imported, as by one chain of imports longer than the
   retention, the least recently used. *)
let victim authority ~keep =
  match Seq.find (fun (_, key) -> not (List.mem key keep)) (Ages.to_seq authority.tops) with
  | Some (_, key) -> Some key
  | None -> Option.map snd (Seq.find (fun (_, key) -> not (List.mem key keep)) (Ages.to_seq authority.ages))

(* Under the lock. Own a canonical entry strongly as the most recently
   used, evicting beyond the retention budget, in entries or in estimated
   bytes, as {!victim} chooses; the entry itself is kept, whatever its
   size. *)
let touch authority key entry =
  own authority key entry;
  let budget = retained_budget authority in
  let rec evict () =
    if authority.hot_count > authority.retention || (authority.hot_bytes > budget && authority.hot_count > 1) then
      match victim authority ~keep:[key] with
      | Some victim -> release_hot authority victim; evict ()
      | None -> () in
  evict ()

let remember key order = key :: List.filter (fun previous -> previous <> key) order

let trim_map limit order entries =
  let kept = List.filteri (fun index _ -> index < limit) order in
  kept, List.fold_left (fun retained key -> match Names.find_opt key entries with
      | Some entry -> Names.add key entry retained | None -> retained) Names.empty kept

let trim_private authority =
  let proposal_order, proposals = trim_map 64 authority.proposal_order authority.proposals in
  authority.proposal_order <- proposal_order; authority.proposals <- proposals;
  let failure_order, failed = trim_map 64 authority.failure_order authority.failed in
  authority.failure_order <- failure_order; authority.failed <- failed

(* Under the lock, as [key]'s canonical entry [previous] is replaced by
   [entry]. A retained failure reached over [previous]'s theory can never
   match again, nor can a proposal over another identity serve as a
   checkpoint; neither may pin the superseded tower. *)
let drop_built_over authority key (previous : entry) (entry : entry) =
  let over theory dependencies = List.exists (fun (name, dependency) ->
      dependency == theory && Theory_name.to_string name = key) dependencies in
  if previous.theory != entry.theory then
    authority.failed <- Names.filter (fun _ (failed : failed) -> not (over previous.theory failed.dependencies)) authority.failed;
  if previous.identity != entry.identity then
    authority.proposals <- Names.filter (fun _ proposal -> not (over previous.theory proposal.entry.dependencies)) authority.proposals

type usage = { hot : int; hot_bytes : int; canonical : int; with_results : int; proposals : int; failures : int;
               faults : string list }

let cache_usage (authority : authority) =
  let canonical, with_results = Names.fold (fun _ weak (live, with_results) -> match retained_entry weak with
      | Some {held = Whole _; _} -> live + 1, with_results + 1
      | Some {held = Base | Without_results _ | Released; _} -> live + 1, with_results
      | None -> live, with_results) authority.canonical (0, 0) in
  {hot = authority.hot_count; hot_bytes = authority.hot_bytes; canonical; with_results;
   proposals = Names.cardinal authority.proposals; failures = Names.cardinal authority.failed;
   faults = Atomic.get authority.faults}

type trimmed = { hot : int; proposals : int; failures : int }

let trim_caches (authority : authority) =
  Shared_lock.attempt ~nonblocking:true ~holder:"memory pressure cache maintenance" authority.lock (fun () ->
      let trimmed = {hot = authority.hot_count;
                     proposals = Names.cardinal authority.proposals; failures = Names.cardinal authority.failed} in
      if trimmed.hot <> 0 || trimmed.proposals <> 0 || trimmed.failures <> 0 then (
        authority.cache <- {authority.cache with checked = Names.empty};
        authority.recency <- Names.empty;
        authority.ages <- Ages.empty;
        authority.importers <- Names.empty;
        authority.tops <- Ages.empty;
        authority.hot_count <- 0;
        authority.hot_bytes <- 0;
        authority.proposals <- Names.empty;
        authority.proposal_order <- [];
        authority.failed <- Names.empty;
        authority.failure_order <- [];
        Atomic.incr authority.revision);
      trimmed)

let relieve_pressure ?(keep_proposals = false) ?(all = false) (authority : authority) =
  Shared_lock.attempt ~nonblocking:true ~holder:"memory pressure relief" authority.lock (fun () ->
      let quarter count = (count + 3) / 4 in
      let recent = if all then [] else Atomic.get authority.recent_roots in
      (* An entry imported by a recent root, which keeps it, is never a
         victim, even where every other entry is imported. *)
      let rec shed victims remaining =
        if remaining = 0 then victims
        else match Seq.find (fun (_, key) -> not (List.mem key recent)) (Ages.to_seq authority.tops) with
          | Some (_, key) -> release_hot authority key; shed (key :: victims) (remaining - 1)
          | None -> victims in
      let victims = shed [] (if all then authority.hot_count else quarter authority.hot_count) in
      let oldest order entries =
        let present = List.filter (fun key -> Names.mem key entries) order in
        let count = List.length present in
        let order, entries = trim_map (count - quarter count) present entries in
        order, entries, quarter count in
      let dropped_proposals =
        if keep_proposals then 0
        else (
          let order, proposals, dropped = oldest authority.proposal_order authority.proposals in
          authority.proposal_order <- order;
          authority.proposals <- proposals;
          dropped) in
      let failure_order, failed, dropped_failures = oldest authority.failure_order authority.failed in
      authority.failure_order <- failure_order; authority.failed <- failed;
      let trimmed = {hot = List.length victims; proposals = dropped_proposals; failures = dropped_failures} in
      if trimmed.hot <> 0 || trimmed.proposals <> 0 || trimmed.failures <> 0 then Atomic.incr authority.revision;
      trimmed)

(* Live data a full collection confirms near exhausting the host sheds every
   warm entry at once: only handles and running work then keep theories. *)
let () = relief := (fun authority ->
    ignore (relieve_pressure ~keep_proposals:true ~all:(Runtime_memory.live_confirmed_dangerous ()) authority))

let rec on_publish authority listener =
  let listeners = Atomic.get authority.listeners in
  if not (Atomic.compare_and_set authority.listeners listeners (listener :: listeners)) then on_publish authority listener

let fault_count = 16

let rec record_fault (authority : authority) what error =
  let faults = Atomic.get authority.faults in
  let fault = what ^ ": " ^ Internal_error.describe error in
  if not (Atomic.compare_and_set authority.faults faults (List.filteri (fun index _ -> index < fault_count - 1) (fault :: faults)))
  then record_fault authority what error

(* Run each of [actions], each isolated from the others: a defect one raises
   is recorded and the rest still run. A control exception, such as an
   interrupt, stops the run and propagates, once [unrun] has been given the
   actions not yet run. *)
let isolated authority what ~unrun actions =
  let rec run = function
    | [] -> ()
    | action :: rest ->
        (match action () with
         | () -> ()
         | exception error when Control_exception.is_control error -> unrun rest; raise error
         | exception error -> record_fault authority what error);
        run rest in
  run actions

let published authority =
  isolated authority "a publication listener" ~unrun:ignore (Atomic.get authority.listeners)

let revision authority = Atomic.get authority.revision

(* Under the lock. Deferred publications are made oldest first; those an
   interrupt leaves unmade go back, before any deferred since, for the next
   holder. *)
let retain_deferred authority =
  let rec restore unrun =
    let deferred = Atomic.get authority.retentions in
    if not (Atomic.compare_and_set authority.retentions deferred (deferred @ List.rev unrun)) then restore unrun in
  isolated authority "a deferred publication" ~unrun:restore (List.rev (Atomic.exchange authority.retentions []))

(* Make the deferred publications if the lock is free. Every holder calls
   this after releasing the lock, and every publisher after deferring, so a
   publication deferred while another held the lock is made once that holder
   releases it, unless someone made it before. *)
let rec flush authority ~holder =
  if Atomic.get authority.retentions <> [] then
    match Shared_lock.attempt ~holder authority.lock (fun () -> retain_deferred authority) with
    | Some () -> flush authority ~holder
    | None -> ()

(* A publication made under the lock at once if it is free, and otherwise
   as its holder releases it, so that it never waits: neither behind
   another load, nor on the publisher's cancellation. *)
let retain_soon authority ~holder retention =
  let rec defer () =
    let deferred = Atomic.get authority.retentions in
    if not (Atomic.compare_and_set authority.retentions deferred (retention :: deferred)) then defer () in
  defer ();
  flush authority ~holder

(* Loads over one authority check their closures concurrently, and closures
   overlap: four requests reloading theories above a changed import would
   each check every theory between them. A theory already being checked at
   the same source and dependencies is awaited instead, observing the
   waiter's own cancellation, and its verdict taken; only where that check
   ends without a verdict to share is the theory checked again.

   Two loads must agree on every theory they share, not merely check it
   once: a load holding its own object for a theory has dependants whose
   dependencies no other load shares, so neither awaits the other's checks
   above it, and only one load's tower is ever published. Equally, two
   loads stopped by the same failure report the same prefix, whose local
   declarations a later request may combine. So a check that ends with a
   verdict keeps its flight until a check of the theory at another source
   or dependencies begins: a load reaching the theory after that check
   ended, and before the load that made it publishes it, which it does
   once its imports are published, takes its verdict as a waiter would. A
   theory published since the load's snapshot, at the same source and
   dependencies and reusable as a warm entry is, is taken as published.
   Checks of one theory at different sources or dependencies are distinct
   flights, each awaited by the loads that share it. [exact] compares the
   source's revision, as a load's root does. *)
let flights_of authority key = Option.value ~default:[] (Hashtbl.find_opt authority.flights key)

let set_flights authority key = function
  | [] -> Hashtbl.remove authority.flights key
  | flights -> Hashtbl.replace authority.flights key flights

let rec share authority ~load ~requester key source dependencies ~exact ~answers ~source_required ~control ~awaiting ~profile compute =
  let owned = ref Alone in
  let matches = if exact then same_source else same_text in
  let remove_lead () = match !owned with
    | Lead flight -> set_flights authority key (List.filter (fun other -> other != flight) (flights_of authority key))
    | Alone | Published _ | Follow _ -> () in
  let finally () = match !owned with
    | Lead flight ->
        Atomic.set flight.outcome flight.terminal;
        (match flight.terminal with
         | Undecided -> Mutex.protect authority.flights_lock remove_lead
         | Decided _ | Pending -> ())
    | Follow flight -> leave flight
    | Alone | Published _ -> () in
  let run () =
    let role = Mutex.protect authority.flights_lock (fun () ->
        let lead () =
          let flight = {source; flight_dependencies = dependencies; leader = load; requester; source_required; outcome = Atomic.make Pending;
                        terminal = Undecided; wanted = Atomic.make 1; leader_wants = Atomic.make true; progress = Atomic.make (0, None)} in
          let role = Lead flight in
          owned := role;
          (* A finished flight of another source or dependencies goes; a
             pending one stays for the loads awaiting it. *)
          set_flights authority key (flight :: List.filter pending (flights_of authority key));
          role in
        (* A private authored-source check cannot wait for a flight that may
           finish with compiled certificates instead of tactic validation. *)
        match List.find_opt (fun flight -> matches flight.source source && same_dependencies flight.flight_dependencies dependencies
                                           && (not source_required || flight.source_required) && join flight) (flights_of authority key) with
        | Some flight ->
            let role = Follow flight in
            owned := role;
            role
        | None ->
            match documented (canonical_entry authority key) with
            | Some (entry, checked)
              when checked.reusable && (not source_required || checked.source_checked) && not (answers && released_entry entry)
                   && matches checked.document.source source
                   && same_dependencies entry.dependencies dependencies -> Published entry
            | _ -> lead ()) in
    match role with
    | Alone -> compute ~report:(fun _ _ -> ()) ~control
    | Published entry ->
        Option.iter (fun profile -> profile.reused Memory_entry) profile;
        Ok entry, true
    | Lead flight ->
        let report count next = Atomic.set flight.progress (count, next) in
        let (result, cacheable) as computed = compute ~report ~control:(flight_control flight control) in
        (* Neither exhaustion nor a defect of the checker is a verdict on
           the source. *)
        (match result with
         | Ok entry when cacheable -> flight.terminal <- Decided (Ok entry)
         | Error (Some prefix, (diagnostic : Diagnostic.t))
           when cacheable && not diagnostic.exhausted && diagnostic.phase <> Diagnostic.Internal ->
             flight.terminal <- Decided (Error (prefix, diagnostic))
         | Ok _ | Error _ -> ());
        computed
    | Follow flight ->
        (* A load awaited by some operation that follows a speculative
           load's check awaits that load too, or the check it waits for
           stays queued behind all the awaited work. *)
        let demands = Mutex.protect authority.flights_lock (fun () ->
            Hashtbl.find_opt authority.loads load, Hashtbl.find_opt authority.loads flight.leader) in
        (match demands with
         | Some (_, _, follower), Some (_, _, leader) when Theory_scheduler.is_awaited follower -> Theory_scheduler.await leader
         | _ -> ());
        let verdict =
            if pending flight then awaiting flight.requester;
            let rec await () = match Atomic.get flight.outcome with
              | Decided verdict -> verdict
              (* The check awaited ended without a verdict, as when the load
                 leading it was cancelled, and its flight is gone.  Its
                 followers share the theory again: the first to come back
                 leads a new check and the others await it.  Each checking it
                 alone would make distinct objects of one theory, and every
                 theory above it would differ between their loads, which no
                 context could then join. *)
              | Undecided -> raise Retry_share
              | Pending -> Search_control.poll control; Unix.sleepf 0.02; await () in
            (* The wait leaves the processor to other work. *)
            measure (Option.map (fun (profile : share_profile) -> profile.now, profile.waited) profile) (fun () ->
                Theory_scheduler.blocking await) in
        Option.iter (fun profile -> profile.reused Shared_result) profile;
        match verdict with
        | Ok entry -> Ok entry, true
        | Error (prefix, diagnostic) -> Error (Some prefix, diagnostic), true in
  match protect_bookkeeping ~finally run with
  | result -> result
  | exception Retry_share -> share authority ~load ~requester key source dependencies ~exact ~answers ~source_required ~control ~awaiting ~profile compute

(* A load waiting for the lock, which another holds only to take a snapshot
   or to publish, still observes its own cancellation while it waits,
   whenever whoever cancels it wakes the authority. *)
let locked ?control ?(on_activity = ignore) ~holder authority action =
  let control = Search_control.resolve control in
  let waiting = ref None in
  let on_wait current = waiting := Some (Unix.gettimeofday ()); on_activity (Waiting current) in
  Fun.protect ~finally:(fun () -> flush authority ~holder) (fun () ->
      Shared_lock.with_lock ~on_wait ~poll:(fun () -> Search_control.poll control) ~holder authority.lock (fun () ->
          Option.iter (fun since -> on_activity (Acquired (Unix.gettimeofday () -. since))) !waiting;
          retain_deferred authority;
          action ()))

let wake authority = Shared_lock.wake authority.lock

let described requester verb names = requester ^ "'s " ^ verb ^ " " ^ String.concat ", " (List.map Theory_name.to_string names)

(* Run a load, given its serial number, registered among the authority's
   running loads with the demand it has ({!Theory_scheduler.current}). Once
   it ends, the finished flights it led go: whatever it could publish it
   has, or has deferred. *)
let tracked authority ~requester roots action =
  let serial = ref (-1) in
  let description = requester, roots, Theory_scheduler.current () in
  let led flight = flight.leader = !serial in
  let end_flight flight = if led flight && pending flight then Atomic.set flight.outcome Undecided in
  let led_by key flights keys = if List.exists led flights then key :: keys else keys in
  let prune key =
    let flights = flights_of authority key in
    List.iter end_flight flights;
    set_flights authority key (List.filter (fun flight -> not (led flight)) flights) in
  let cleanup () =
    if !serial >= 0 then (
      Hashtbl.remove authority.loads !serial;
      List.iter prune (Hashtbl.fold led_by authority.flights [])) in
  let finally () = Mutex.protect authority.flights_lock cleanup in
  let rec remember_roots () =
    let recent = Atomic.get authority.recent_roots in
    let roots = List.map Theory_name.to_string roots in
    let latest = List.filteri (fun index _ -> index < recent_root_count)
        (roots @ List.filter (fun key -> not (List.mem key roots)) recent) in
    if not (Atomic.compare_and_set authority.recent_roots recent latest) then remember_roots () in
  let run () =
    remember_roots ();
    Mutex.protect authority.flights_lock (fun () ->
      authority.serial <- authority.serial + 1;
      serial := authority.serial;
      Hashtbl.replace authority.loads !serial description);
    action !serial in
  protect_bookkeeping ~finally run

(* How often a load waiting for memory looks again. *)
let admission_poll_seconds = 0.1

(* Before the load [load] checks theories of [bytes] of source, which it will
   hold at about {!full_bytes_per_source_byte} each until it releases them:
   wait, observing [control], until live data can grow so much without
   holding work back ({!Runtime_memory.admits}), or until no load over the
   authority started before this one is still running, so that the oldest
   load always goes on and the others queue rather than grow the heap past
   what the host affords. *)
let admit_closure authority ~load ~control bytes =
  let cost = bytes * full_bytes_per_source_byte in
  let oldest () = Mutex.protect authority.flights_lock (fun () ->
      Hashtbl.fold (fun serial _ oldest -> oldest && serial >= load) authority.loads true) in
  if not (Runtime_memory.admits cost || oldest ()) then
    Theory_scheduler.blocking (fun () ->
        while not (Runtime_memory.admits cost || oldest ()) do
          Search_control.poll control;
          Runtime_memory.reclaim ();
          Unix.sleepf admission_poll_seconds
        done)

(* An immutable snapshot of the published state, which a load checks
   against privately. *)
let snapshot ?control ?on_activity ~holder authority =
  locked ?control ?on_activity ~holder authority (fun () ->
      (* A weak entry goes only in a major collection, so the canonical
         entries are swept only after one has completed since the last
         sweep: every load takes a snapshot, under the lock. *)
      let collections = (Gc.quick_stat ()).major_collections in
      let kept = if collections = authority.swept then authority.canonical
        else (authority.swept <- collections;
              Names.filter (fun _ entry -> Option.is_some (retained_entry entry)) authority.canonical) in
      (* The declaration index names only theories of [canonical], so it
         needs sweeping only after a theory left it: a sweep visits every
         declared name, and every load takes a snapshot. *)
      if kept != authority.canonical then begin
        authority.canonical <- kept;
        Mutex.protect authority.declared_lock (fun () ->
            Hashtbl.filter_map_inplace (fun _ declarations ->
                let kept = List.filter (fun (_, _, owner) -> Names.mem (Theory_name.to_string owner) authority.canonical) declarations in
                if kept = [] then None else Some kept) authority.declared;
            Hashtbl.filter_map_inplace (fun _ owners ->
                let kept = List.filter (fun owner -> Names.mem (Theory_name.to_string owner) authority.canonical) owners in
                if kept = [] then None else Some kept) authority.containers)
      end;
      let cache = authority.cache in
      (* Keep the cold entries weak until the load actually reaches them. *)
      cache, cached_entry cache.checked authority.canonical, authority.proposals, authority.failed)

let same_entry left right = match left, right with
  | None, None -> true
  | Some left, Some right -> left == right
  | _ -> false

(* A retained failure of the theory at this source and dependencies: one
   published since the snapshot [failed], read without the lock as
   {!observations} reads, or else the snapshot's. *)
let cached_failure authority ~failed key source dependencies =
  let matching failures = match Names.find_opt key failures with
    | Some failed when same_source source failed.prefix.document.source && same_dependencies dependencies failed.dependencies ->
        Some (failed.prefix, failed.diagnostic)
    | _ -> None in
  match matching authority.failed with
  | Some _ as found -> found
  | None -> matching failed

(* Under the lock: whether each dependency is the canonical published object. *)
let current_dependencies authority dependencies =
  List.for_all (fun (name, dependency) ->
      let key = Theory_name.to_string name in
      if key = Theory_name.to_string (Theory.name authority.cache.base.theory) then
        dependency == authority.cache.base.theory
      else match canonical_entry authority key with
        | Some current -> dependency == current.theory
        | None -> false) dependencies

(* Publish what a load checked against the snapshot [cache] and [failed] as
   soon as the lock allows, but only while it is still current: the same
   base, the theory's published entry and failure unchanged since the
   snapshot, and dependencies that are the exact canonical objects. A
   competing publication of the same name since the snapshot wins, and a
   theory depending on a superseded import is not published. These
   conditions are decided under the lock as the publication is made. *)
let publication_current authority ~cache ~snapshot_entry ~failed key dependencies =
      authority.cache.base.theory == cache.base.theory
         && same_entry (canonical_entry authority key) (snapshot_entry key)
         && same_entry (Names.find_opt key authority.failed) (Names.find_opt key failed)
         && current_dependencies authority dependencies

let retain_unchanged authority ~cache ~snapshot_entry ~failed ~holder key dependencies publish =
  retain_soon authority ~holder (fun () ->
      if publication_current authority ~cache ~snapshot_entry ~failed key dependencies then publish ())

(* Under the lock. A finished flight of the theory goes: it holds either
   the outcome published, now found as published, or one it replaces. *)
let landed authority key =
  Mutex.protect authority.flights_lock (fun () ->
      match flights_of authority key with
      | [] -> ()
      | flights -> set_flights authority key (List.filter pending flights))

(* A literal of a notation that a text writes as a word, as [let] is. *)
let word_literal spelling =
  spelling <> "" && String.for_all (fun c ->
      c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) spelling

(* The constants and types a theory declares itself, each with its
   basename, and its notations, each under every word it is written with.
   A constant a package generated only to build a declaration belongs to
   no interface, so no text means it. *)
let declared_names (entry : entry) =
  let notation = (Theory.syntax entry.theory).notation in
  List.concat_map (fun (declared : Documentation.entity) ->
      match declared.kind with
      | (Documentation.Constant | Type) when not (Generated_name.is_internal (Ident.to_string declared.name)) ->
          [ Ident.basename declared.name, declared.kind, declared.name ]
      | Notation ->
          (match Notation.find notation (Ident.to_string declared.name) with
           | Some mixfix ->
               List.sort_uniq String.compare (List.concat (List.filter_map Mixfix.literal_spellings mixfix.pattern))
               |> List.filter word_literal
               |> List.map (fun spelling -> spelling, declared.kind, declared.name)
           | None -> [])
      | Theory | Constant | Type | Class | Fact | Bundle | Locale | Interpretation | Module | Method | Mapping
      | Derivation | Registration | Reflection | Rule_set -> [])
    (Theory.declared entry.theory)

let index_declared authority key ~previous entry =
  let owner = Theory_name.of_string key in
  Mutex.protect authority.declared_lock (fun () ->
      let forget basename =
        match Hashtbl.find_opt authority.declared basename with
        | None -> ()
        | Some known ->
            match List.filter (fun (_, _, theory) -> Theory_name.to_string theory <> key) known with
            | [] -> Hashtbl.remove authority.declared basename
            | kept -> Hashtbl.replace authority.declared basename kept in
      Option.iter (fun old -> List.iter (fun (basename, _, _) -> forget basename) (declared_names old)) previous;
      List.iter (fun (basename, kind, name) ->
          let known = Option.value ~default:[] (Hashtbl.find_opt authority.declared basename) in
          Hashtbl.replace authority.declared basename ((kind, name, owner) :: known)) (declared_names entry);
      let unregister head =
        match List.filter (fun theory -> Theory_name.to_string theory <> key)
                (Option.value ~default:[] (Hashtbl.find_opt authority.containers head)) with
        | [] -> Hashtbl.remove authority.containers head
        | kept -> Hashtbl.replace authority.containers head kept in
      Option.iter (fun (old : entry) -> List.iter unregister (Theory.registered_containers old.theory)) previous;
      List.iter (fun head ->
          let known = Option.value ~default:[] (Hashtbl.find_opt authority.containers head) in
          Hashtbl.replace authority.containers head (owner :: known)) (Theory.registered_containers entry.theory))

(* Under the lock, as [key]'s canonical entry gains another identity. Every
   warm entry checked over its previous one, directly or through other warm
   entries, was checked over a theory no load takes again, since a load
   takes an entry only over the canonical identities of its imports; none
   of them is taken again either. They go, and with them what only they
   kept of the superseded theories. *)
let release_superseded authority key =
  if Names.mem key authority.importers then begin
    let importers = Names.fold (fun importer (hot : hot) index ->
        List.fold_left (fun index import ->
            Names.update import (fun known -> Some (importer :: Option.value ~default:[] known)) index) index hot.imports)
        authority.recency Names.empty in
    let rec release = function
      | [] -> ()
      | superseded :: rest ->
          let over = List.filter (fun importer -> Names.mem importer authority.recency)
              (Option.value ~default:[] (Names.find_opt superseded importers)) in
          List.iter (release_hot authority) over;
          release (over @ rest) in
    release [key]
  end

(* Under the lock. The warm entry of [key], if any, becomes [entry], an
   entry of the same theory, keeping its age. *)
let replace_hot authority key (entry : entry) =
  match Names.find_opt key authority.recency with
  | None -> ()
  | Some hot ->
      let bytes = estimated_bytes entry in
      authority.hot_bytes <- authority.hot_bytes - hot.bytes + bytes;
      authority.recency <- Names.add key {hot with bytes} authority.recency;
      authority.cache <- {authority.cache with checked = Names.add key entry authority.cache.checked}

(* Under the lock, once [key]'s entry, if it is still canonical, no longer
   answers queries about its commands: it keeps only what importers and later
   loads read of it, so that the authority holds the results of few
   theories, those a request asked about most recently. A load asking about
   the theory's commands again checks it again; that check keeps the theory
   and identity importers hold whenever the interface they observe is
   unchanged ({!checked_entry}). *)
let stop_answering authority key =
  match canonical_entry authority key with
  | Some ({held = Whole _; _} as whole) ->
      let importer = released ~digest_wanted:false Results whole in
      if importer != whole then begin
        authority.canonical <- Names.add key (retain_entry importer) authority.canonical;
        replace_hot authority key importer
      end
  | Some {held = Base | Without_results _ | Released; _} | None -> ()

(* Under the lock, as [key]'s canonical entry becomes [entry]: whether it
   keeps its commands' results, and which theory stops keeping them. *)
let answer authority key (entry : entry) =
  let others = List.filter (fun other -> other <> key) authority.answering in
  let answering = match entry.held with Whole _ -> key :: others | Base | Without_results _ | Released -> others in
  authority.answering <- List.filteri (fun index _ -> index < answering_count) answering;
  List.iteri (fun index other -> if index >= answering_count then stop_answering authority other) answering

(* A theory a load took unchanged from the cache is published as it was, and
   changes nothing, but is used again: it becomes the most recently used. *)
let publish_checked authority key entry =
  let previous = canonical_entry authority key in
  if Option.fold ~none:true ~some:(fun previous -> previous != entry) previous || Names.mem key authority.failed then (
    index_declared authority key ~previous entry;
    authority.failed <- Names.remove key authority.failed;
    authority.canonical <- Names.add key (retain_entry entry) authority.canonical;
    Option.iter (fun (previous : entry) ->
        drop_built_over authority key previous entry;
        if previous.identity != entry.identity then release_superseded authority key) previous;
    Atomic.incr authority.revision);
  touch authority key entry;
  answer authority key entry;
  landed authority key;
  published authority

let retain_checked authority ~cache ~snapshot_entry ~failed ~holder key (entry : entry) =
  retain_soon authority ~holder (fun () ->
      if publication_current authority ~cache ~snapshot_entry ~failed key entry.dependencies then
        publish_checked authority key entry)

let publish_failed authority key dependencies prefix diagnostic =
  authority.failed <- Names.add key {prefix; diagnostic; dependencies} authority.failed;
  authority.failure_order <- remember key authority.failure_order;
  trim_private authority;
  Atomic.incr authority.revision;
  landed authority key;
  published authority

(* Read without the lock, as {!observations} reads the cache: a theory
   published since is at worst missed. A theory that depends on the one asking
   cannot be imported by it, one whose source is no longer read has gone from
   the workspace, and neither is named. A theory keeps its workspace, and every
   theory imported into it inherits it, so the workspace holds its authority
   weakly: a theory outliving its authority, such as a research branch's,
   would otherwise keep every entry the authority cached, and once the
   authority is gone the workspace names nothing. *)
let workspace_available authority available : Theory.workspace =
  let held = Weak.create 1 in
  Weak.set held 0 (Some authority);
  let with_authority answer = match Weak.get held 0 with Some authority -> answer authority | None -> [] in
  let candidates authority kind written =
    match Ident.of_string_opt written with
    | None -> []
    | Some name ->
        let suffix = "." ^ written in
        let means constant = let key = Ident.to_string constant in key = written || String.ends_with ~suffix key in
        Mutex.protect authority.declared_lock (fun () ->
            List.filter_map (fun (declared, constant, owner) ->
                if declared = kind && means constant then Some (constant, owner) else None)
              (Option.value ~default:[] (Hashtbl.find_opt authority.declared (Ident.basename name)))) in
  (* Whether a theory may name [owner] to [asking]: one query asks this of
     each candidate, so the entries are read and each theory's dependence
     on [asking] decided once a query, not once a candidate. *)
  let present authority asking =
    let checked = lazy (canonical_entries authority) and asking = Theory_name.to_string asking in
    let decided = Hashtbl.create 16 in
    let rec depends key =
      key = asking
      || match Hashtbl.find_opt decided key with
         | Some answer -> answer
         | None ->
             (* A theory being decided depends on nothing through itself. *)
             Hashtbl.replace decided key false;
             let answer = match Names.find_opt key (Lazy.force checked) with
               | None -> false
               | Some entry -> List.exists (fun (name, _) -> depends (Theory_name.to_string name)) entry.dependencies in
             Hashtbl.replace decided key answer;
             answer in
    fun owner -> available owner && not (depends (Theory_name.to_string owner)) in
  let ordered = List.sort (fun (a, _) (b, _) -> String.compare (Ident.to_string a) (Ident.to_string b)) in
  {constants = (fun asking written -> with_authority (fun authority ->
       let present = present authority asking in
       List.filter_map (fun (constant, owner) ->
           if not (present owner) then None else
           match canonical_entry authority (Theory_name.to_string owner) with
           | None -> None
           | Some entry ->
               match Theory.constant_interface entry.theory constant with
               | interface -> Some (constant, owner, interface)
               | exception Refusal.Refused _ -> None)
         (ordered (candidates authority Constant written))));
   types = (fun asking written -> with_authority (fun authority ->
       let present = present authority asking in
       List.filter (fun (_, owner) -> present owner) (ordered (candidates authority Type written))));
   notations = (fun asking word -> with_authority (fun authority ->
       let found = Mutex.protect authority.declared_lock (fun () ->
           List.filter_map (fun (declared, notation, owner) ->
               if declared = Documentation.Notation then Some (notation, owner) else None)
             (Option.value ~default:[] (Hashtbl.find_opt authority.declared word))) in
       let present = present authority asking in
       List.filter_map (fun (notation, owner) ->
           if not (present owner) then None else
           match canonical_entry authority (Theory_name.to_string owner) with
           | None -> None
           | Some entry ->
               Option.map (fun mixfix -> mixfix, owner)
                 (Notation.find (Theory.syntax entry.theory).notation (Ident.to_string notation)))
         (ordered found)));
   containers = (fun asking name -> with_authority (fun authority ->
       let owners = Mutex.protect authority.declared_lock (fun () ->
           Option.value ~default:[] (Hashtbl.find_opt authority.containers name)) in
       List.sort (fun a b -> String.compare (Theory_name.to_string a) (Theory_name.to_string b))
         (List.filter (present authority asking) owners)))}

let workspace authority ~read = workspace_available authority (fun name -> Result.is_ok (read name))

(* A load's diagnostic resolver never reads a source itself: what it reads
   through an invocation's reader, which may record what a request depends
   on, would become a dependency of a diagnostic. It knows whether each
   theory the load read was there, and asks the server-owned resolver
   about any other. The persistent callbacks retain only these scalar
   observations, never the reader, sources, overlays, proposals or request
   controls. *)
let with_workspace authority ~read action =
  let lock = Mutex.create () and available = Hashtbl.create 64 in
  let read name =
    let source = read name in
    let key = Theory_name.to_string name and present = Result.is_ok source in
    Mutex.protect lock (fun () -> Hashtbl.replace available key present);
    source in
  let source_exists = authority.source_exists in
  let present name =
    match Mutex.protect lock (fun () -> Hashtbl.find_opt available (Theory_name.to_string name)) with
    | Some present -> present
    | None -> source_exists name in
  action ~read (workspace_available authority present)

let shared_load ?jobs ?(publish = true) ?max_theories ?max_depth ?control ?on_steps ?backend ?on_failure ?on_progress ?on_activity
    ?(requester = "another request") ?concurrent_reads ?(fork_proofs = false) authority ~read name =
  tracked authority ~requester [name] @@ fun load ->
  with_workspace authority ~read @@ fun ~read workspace ->
  let cache, snapshot_entry, _, failed =
    snapshot ?control ?on_activity ~holder:(described requester "snapshot for load of" [name]) authority in
  let holder key = described requester "publication of" [Theory_name.of_string key] in
  (* Each theory is published as it completes, after its imports, so that
     they are decided first; a private proposal publishes nothing. *)
  let on_published key (entry : entry) =
    if publish then retain_checked authority ~cache ~snapshot_entry ~failed ~holder:(holder key) key entry in
  let on_failed key dependencies prefix diagnostic =
    if publish then retain_unchanged authority ~cache ~snapshot_entry ~failed ~holder:(holder key) key dependencies (fun () ->
        publish_failed authority key dependencies prefix diagnostic) in
  let source_targets = if publish then Ready.empty else Ready.singleton (Theory_name.to_string name) in
  load_with {jobs; max_theories; max_depth; control; on_steps; backend; on_failure; on_progress; on_activity; concurrent_reads;
             on_checked = None; release = Keep; on_profile = None; fork_proofs}
    {source_targets; release_import_results = true; root_results = true;
     admit_closure = Some (admit_closure authority ~load ~control:(Search_control.resolve control)); snapshot_entry;
     share = share authority ~load ~requester; on_published = Some on_published; consume = None;
     cached_failure = Some (cached_failure authority ~failed); on_failed = Some on_failed;
     published = Some (canonical_entry authority); parsed = None; workspace = Some workspace}
    cache ~read name

type join =
  | Joined of { unloaded : Theory_name.t list }
  | Join_failed of Diagnostic.t
  | Join_blocked of Theory_name.t

(* Join each imports-only theory over the theories it imports whose checked
   entries are at hand, without checking any other theory. An import comes,
   in this order, from an earlier join, from the checked closure, as the base,
   or from the warm cache when its source and, recursively, its dependencies
   are still current; any other with a source is left out of the join and
   reported, and one without a source fails the join, as it fails a check. A
   conflict among the theories joined is a conflict of the whole join, which
   only adds contributions. An import that [admit] refuses fails the join at
   the import, as discovery refuses it in a check.

   The checked closure is authoritative for every theory in it, including
   as a dependency of a warm entry. Another load may publish its own check
   of such a theory while the closure is checked, since a competing
   publication wins, and then warm entries above that check share nothing
   with the closure. Such an entry is stale for this join and is left out,
   rather than joined into a conflict between two checks of one unchanged
   theory. A closure theory without a completed entry is not current. *)
let join_imports_only_entries ~complete ?backend ?parsed ~control ~admit ~read ~base ~warm ~completed ~closure names =
  let source_of key = Option.bind (warm key) (fun (entry : entry) ->
      Option.map (fun (checked : Theory_document.checked) -> checked.document.source) (checked_of entry)) in
  let documentation_theories = documentation_theories ~control ~read ~closure:(fun key -> Names.mem key completed)
      ~warm:source_of ~outside:(fun _ -> None) in
  let base_name = Theory_name.to_string (Theory.name base) in
  let prelude = let key = Theory_name.to_string Namespace.prelude in
    key <> base_name && (Names.mem key completed || Option.is_some (warm key) || Result.is_ok (read Namespace.prelude)) in
  let statuses = List.fold_left (fun statuses (name, status) -> Names.add (Theory_name.to_string name) status statuses) Names.empty closure in
  let current = Hashtbl.create 64 in
  let rec warm_theory depth key =
    if complete && depth >= default_import_depth then None else
    match Hashtbl.find_opt current key, Names.find_opt key statuses with
    | Some theory, _ -> theory
    | None, Some Passed -> Option.map (fun (entry : entry) -> entry.theory) (Names.find_opt key completed)
    | None, Some (Failed _ | Blocked _) -> None
    | None, None ->
        Hashtbl.replace current key None;
        let theory = match documented (warm key) with
          | Some ({theory; dependencies; _}, checked) when
              (not complete || checked.reusable) &&
              (let expected = imported ~prelude checked.document |> List.map (fun (name, _) -> Theory_name.to_string name) |> List.sort String.compare in
               expected = List.map (fun (name, _) -> Theory_name.to_string name) dependencies) &&
              (match read (Theory_name.of_string key) with Ok source -> same_text source checked.document.source | Error _ -> false)
              && List.for_all (fun (name, dependency) ->
                  let key = Theory_name.to_string name in
                  if key = base_name then dependency == base
                    && (not complete || (depth + 1 < default_import_depth && Result.is_error (read (Theory_name.of_string key))))
                  else match warm_theory (depth + 1) key with Some current -> current == dependency | None -> false) dependencies ->
              Some theory
          | _ -> None in
        Hashtbl.replace current key theory;
        theory in
  let ancestors local imports =
    let entries = ref Names.empty in
    let rec collect name =
      let key = Theory_name.to_string name in
      if key <> base_name && not (Names.mem key !entries) then
        match Names.find_opt key completed, warm key with
        | Some entry, _ | None, Some entry ->
            entries := Names.add key entry !entries;
            List.iter (fun (name, _) -> collect name) entry.dependencies
        | None, None -> () in
    List.iter (fun (name, _) -> collect name) imports;
    let pending = Names.filter_map (fun _ (entry : entry) ->
        Option.map (fun (checked : Theory_document.checked) ->
            List.map (fun (name, _) -> name, Source.whole checked.document.source) entry.dependencies) (checked_of entry)) !entries in
    canonical_order local pending |> List.filter_map (fun key -> checked_of (Names.find key !entries)) in
  let documents = List.map (fun name ->
      let key = Theory_name.to_string name in
      key, match read name with
      | Error message -> Error (Diagnostic.error ~code:Diagnostic.Import_source ~phase:Diagnostic.Declaration
                                  (Source.whole (Source.make ~uri:("theory:///" ^ key) ~version:0 "")) ("cannot load " ^ key ^ ": " ^ message))
      | Ok source ->
          let document = match Option.bind parsed (fun parsed -> parsed key source) with
            | Some document -> Ok document
            | None -> Theory_syntax.parse ~cancelled:(fun () -> Search_control.poll control; false) source in
          match document with
          | Error failure -> Error (Theory_syntax.summary failure)
          | Ok document ->
              if not (Theory_syntax.imports_only document) then invalid_arg ("theory loader: " ^ key ^ " has commands of its own");
              if Theory_name.components document.name <> Theory_name.components name then
                Error (Diagnostic.error ~code:Diagnostic.Import_name ~phase:Diagnostic.Declaration (Source.whole source)
                         ("expected theory " ^ key ^ ", but this file declares " ^ Theory_name.to_string document.name))
              else
                let imports = imported ~prelude document in
                match List.find_map (fun (imported, range) ->
                    Result.fold ~ok:(fun () -> None) ~error:(fun reason -> Some (range, reason)) (admit ~importer:name imported)) imports with
                | Some (range, reason) -> Error (Diagnostic.error ~code:Diagnostic.Import_boundary ~phase:Diagnostic.Declaration range reason)
                | None -> Ok (document, imports)) names in
  (* Joins follow the joins they import. *)
  let order = ref [] and visited = Hashtbl.create 16 in
  let rec visit key =
    if not (Hashtbl.mem visited key) then (
      Hashtbl.replace visited key ();
      (match List.assoc key documents with
       | Ok (_, imports) -> List.iter (fun (name, _) ->
           let name = Theory_name.to_string name in if List.mem_assoc name documents then visit name) imports
       | Error _ -> ());
      order := key :: !order) in
  List.iter (fun (key, _) -> visit key) documents;
  let joined = Hashtbl.create 16 in
  List.iter (fun key ->
      Search_control.poll control;
      (* Complete source joins honour the same explicit requests as scheduled
         checks; imports-only joins retain their default allowance. *)
      let outcome = List.assoc key documents in
      let max_steps = match outcome with
        | Ok (document, _) when complete -> Theory_resources.source_steps ~control document
        | Ok _ | Error _ -> Search_control.default.max_steps in
      let local = let budget = Search_control.start {Search_control.default with max_steps} in
        Search_control.quiet budget;
        Search_control.worker budget ~cancelled:(fun () -> Search_control.poll control; false) ~trace:None in
      let outcome = match outcome with
        | Error diagnostic -> Join_failed diagnostic, None
        | Ok (document, imports) ->
            let resolve (name, site) =
              let import = Theory_name.to_string name in
              match Hashtbl.find_opt joined import with
              | Some ((Joined {unloaded = _ :: _}, _)) when complete -> `Unloaded name
              | Some (_, Some entry) -> `Theory entry.theory
              | Some ((Join_failed _ | Joined _), None) -> `Blocked name
              | Some (Join_blocked failed, _) -> `Blocked failed
              | None ->
                  match Names.find_opt import statuses with
                  (* A closure theory without a completed entry is not
                     current, and is left out. *)
                  | Some Passed -> (match Names.find_opt import completed with
                      | Some entry -> `Theory entry.theory
                      | None -> `Unloaded name)
                  | Some (Failed _) -> `Blocked name
                  | Some (Blocked failed) -> `Blocked failed
                  | None ->
                      (* The reserved base is the built-in theory only
                         while no source of its name is available, so the
                         join reads, and its verdict rests on, that
                         availability. *)
                      if import = base_name then
                        if Result.is_ok (read name) then `Unloaded name else `Theory base
                      (* An import with no source fails as it would in a
                         check; only one with a source can be left out. *)
                      else match read name with
                        | Error message -> `Missing (Diagnostic.error ~code:Diagnostic.Import_source
                                                       ~phase:Diagnostic.Declaration site ("cannot load " ^ import ^ ": " ^ message))
                        | Ok _ -> match warm_theory 1 import with Some theory -> `Theory theory | None -> `Unloaded name in
            let resolved = List.map resolve imports in
            match List.find_map (function `Missing diagnostic -> Some diagnostic | _ -> None) resolved,
                  List.find_map (function `Blocked failed -> Some failed | _ -> None) resolved with
            | Some diagnostic, _ -> Join_failed diagnostic, None
            | None, Some failed -> Join_blocked failed, None
            | None, None ->
                let theories = List.filter_map (function `Theory theory -> Some theory | _ -> None) resolved in
                let unloaded = List.filter_map (function `Unloaded name -> Some name | _ -> None) resolved
                               |> List.sort (fun a b -> String.compare (Theory_name.to_string a) (Theory_name.to_string b)) in
                (* A complete join with an import left out is checked instead,
                   so it is not joined at all. *)
                if complete && unloaded <> [] then Joined {unloaded}, None else
                match Diagnostic.protect ~code:Diagnostic.Import_conflict ~phase:Diagnostic.Declaration (Source.whole document.source)
                        (fun () -> Theory.import ~control:local ~name:document.name base theories) with
                | Error diagnostic -> Join_failed diagnostic, None
                | Ok initial ->
                    let hosted = match backend with
                      | Some backend when complete && unloaded = [] -> backend.Theory_document.start local base (ancestors local imports) document
                      | _ -> Ok None in
                    match hosted with
                    | Error diagnostic -> Join_failed diagnostic, None
                    | Ok host ->
                        Fun.protect ~finally:(fun () -> Option.iter (fun host -> host.Theory_document.close ()) host) (fun () ->
                            match Theory_document.check ~options:{Theory_document.default_check_options with control = Some local; host} initial document with
                            | Error diagnostic -> Join_failed diagnostic, None
                            | Ok checked ->
                                let dependencies = List.filter_map (fun ((name, _), resolved) ->
                                    match resolved with `Theory theory -> Some (name, theory) | _ -> None)
                                    (List.combine imports resolved)
                                    |> List.sort (fun (a, _) (b, _) -> String.compare (Theory_name.to_string a) (Theory_name.to_string b)) in
                                let checked_imports = List.map (fun (name, theory) ->
                                    let key = Theory_name.to_string name in
                                    if key = base_name then
                                      builtin base
                                    else match Hashtbl.find_opt joined key with
                                      | Some (_, Some entry) when entry.theory == theory -> entry
                                      | _ ->
                                          match Names.find_opt key completed, warm key with
                                          | Some entry, _ when entry.theory == theory -> entry
                                          | _, Some entry when entry.theory == theory -> entry
                                          | _ -> invalid_arg "joined import has no checked entry") dependencies in
                                let previous = warm key in
                                let links = documentation_theories document.theory_links in
                                Joined {unloaded}, Some (link_theories links
                                  (checked_entry local ?previous ~linked:links.linked ~dependencies
                                    ~imports:(List.map (fun entry -> entry.identity) checked_imports) checked))) in
      Hashtbl.replace joined key outcome) (List.rev !order);
  List.map (fun name -> name, Hashtbl.find joined (Theory_name.to_string name)) names

let shared_check_joining_with ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?on_profile ?(requester = "another request")
    ?concurrent_reads ?(root_results = true) ~proposals ~joins authority ~read names =
  (* A preparation observes one source snapshot. Joining warm umbrellas and
     checking a cold fallback may ask for the same source more than once. *)
  let sources = ref Names.empty and sources_lock = Mutex.create () in
  let read name =
    let key = Theory_name.to_string name in
    match Mutex.protect sources_lock (fun () -> Names.find_opt key !sources) with
    | Some source -> source
    | None ->
        let source = read name in
        (* Discovery may read on several domains; the first reading stands. *)
        Mutex.protect sources_lock (fun () -> match Names.find_opt key !sources with
            | Some first -> first
            | None -> sources := Names.add key source !sources; source) in
  (* Proposal checks never publish their proposed theories. Take one immutable
     authority snapshot under the lock, then perform the expensive closure
     check privately. Independent preparations can consequently overlap while
     retaining the canonical dependency identities present in that snapshot. *)
  tracked authority ~requester (names @ joins) @@ fun load ->
  with_workspace authority ~read @@ fun ~read workspace ->
  (* Each root is parsed once, whether to classify it, to join it or to
     discover its imports. *)
  let documents = ref Names.empty in
  let parse name =
    let key = Theory_name.to_string name in
    match Names.find_opt key !documents with
    | Some parsed -> parsed
    | None ->
        let parsed = match read name with
          | Ok source -> (match Theory_syntax.parse ~cancelled:(fun () -> Option.iter Search_control.poll control; false) source with
              | Ok document -> Some (source, document)
              | Error _ -> None)
          | Error _ -> None in
        documents := Names.add key parsed !documents;
        parsed in
  let parsed key source = match Names.find_opt key !documents with
    | Some (Some (parsed, document)) when parsed == source -> Some document
    | _ -> None in
  let cache, snapshot_entry, proposals_cache, failed =
    snapshot ?control ?on_activity ~holder:(described requester "snapshot for check of" (names @ joins)) authority in
  let explicit = List.fold_left (fun set name -> Ready.add (Theory_name.to_string name) set) Ready.empty proposals in
  let previous = Names.filter_map (fun key proposal ->
      if Ready.mem key explicit then Some proposal.entry else None) proposals_cache in
  (* The verifier declines each edited target and every theory above one;
     the unchanged theories beneath them still validate artefacts. *)
  let state = {cache with checked = Names.union (fun _ private_ _ -> Some private_) previous cache.checked} in
  let warm_entry key = match Names.find_opt key state.checked with
    | Some _ as entry -> entry
    | None -> snapshot_entry key in
  let proposed = ref explicit and prepared = ref Names.empty in
  (* Retain each completed unchanged import immediately, as {!shared_load}
     publishes what it checks. A cancelled check should not discard its
     successful imports, nor should an unrelated proposal invalidate their
     publication. Proposed theories and every theory depending on them
     remain private. *)
  let retain_import key dependencies publish =
    if not (Ready.mem key !proposed) then
      retain_unchanged authority ~cache ~snapshot_entry ~failed ~holder:(described requester "retention of" [Theory_name.of_string key])
        key dependencies publish in
  let on_published key (entry : entry) =
    if List.exists (fun (name, _) -> Ready.mem (Theory_name.to_string name) !proposed) entry.dependencies then
      proposed := Ready.add key !proposed;
    if Ready.mem key explicit then prepared := Names.add key entry !prepared
    else if not (Ready.mem key !proposed) then (
      (* The proposal needs only an import's theory. An editor request may
         already own the same checked document with all its results. *)
      let entry = match entry.held, snapshot_entry key with
        | Without_results checked, Some ({held = Whole full_checked; _} as full)
          when full.theory == entry.theory && full.identity == entry.identity
               && full_checked.document == checked.document -> full
        | (Base | Whole _ | Without_results _ | Released), _ -> entry in
      retain_checked authority ~cache ~snapshot_entry ~failed ~holder:(described requester "retention of" [Theory_name.of_string key]) key entry) in
  let on_failed key dependencies prefix diagnostic =
    retain_import key dependencies (fun () -> publish_failed authority key dependencies prefix diagnostic) in
  let pure, ordinary = List.partition (fun name ->
      Theory_name.components name <> Theory_name.components (Theory.name state.base.theory)
      && Ready.mem (Theory_name.to_string name) explicit &&
      match parse name with
      | Some (_, document) -> Theory_name.components document.name = Theory_name.components name && Theory_syntax.imports_only document
      | None -> false) names in
  (* Keep explicit discovery budgets on the ordinary loader path. Nested
     edited umbrellas additionally validate their combined header graph below,
     rather than treating an earlier join as a leaf. *)
  let nested = List.exists (fun name -> match parse name with
      | Some (_, document) -> List.exists (fun (import : Theory_syntax.import) -> List.mem import.path pure) document.imports
      | None -> false) pure in
  (* Nested joins omit the edges between joined roots from warm validation.
     Check their combined source graph first, so a warm chain cannot hide a
     cycle or exceed the ordinary loader's default depth. This reads headers,
     not proofs; anything unavailable falls back to normal diagnostics. *)
  let too_deep = ref None in
  let nested_graph_valid () =
    let heights = Hashtbl.create 64 in
    let base_name = Theory_name.to_string (Theory.name state.base.theory) in
    let prelude = Theory_name.to_string Namespace.prelude <> base_name &&
      (Option.is_some (warm_entry (Theory_name.to_string Namespace.prelude)) || Result.is_ok (read Namespace.prelude)) in
    let rec height depth name =
      Option.iter Search_control.poll control;
      if depth >= default_import_depth then Some (default_import_depth + 1) else
      let key = Theory_name.to_string name in
      match Hashtbl.find_opt heights key with
      | Some height -> height
      | None ->
          Hashtbl.add heights key None;
          let document = match read name with
            | Error _ -> None
            | Ok source ->
                match documented (warm_entry key) with
                | Some (_, checked) when same_text source checked.document.source -> Some checked.document
                | _ -> Option.map snd (parse name) in
          let result = match document with
            | None when key = base_name && Result.is_error (read name) -> Some 1
            | None -> None
            | Some document ->
                List.fold_left (fun maximum (name, _) ->
                    match maximum, height (depth + 1) name with
                    | Some maximum, Some child -> Some (min (default_import_depth + 1) (max maximum (child + 1)))
                    | _ -> None) (Some 1) (imported ~prelude document) in
          Hashtbl.replace heights key result;
          result in
    List.for_all (fun name -> match height 0 name with
      | Some depth when depth > default_import_depth -> too_deep := Some name; false
      | Some _ -> true
      | None -> false) pure in
  let pure, ordinary =
    if Option.is_some max_theories || Option.is_some max_depth || (nested && not (nested_graph_valid ())) then [], names
    else pure, ordinary in
  let check state names =
    check_closure ~independent:true
      {jobs; max_theories; max_depth; control; on_steps; backend; on_failure = None; on_progress = None; on_activity; concurrent_reads;
             on_checked = None; release = Keep; on_profile; fork_proofs = false}
      {source_targets = explicit; release_import_results = true; root_results;
       admit_closure = Some (admit_closure authority ~load ~control:(Search_control.resolve control)); snapshot_entry;
       share = share authority ~load ~requester; on_published = Some on_published; consume = None;
       cached_failure = Some (cached_failure authority ~failed); on_failed = Some on_failed;
       published = Some (canonical_entry authority); parsed = Some parsed; workspace = Some workspace}
      state ~read names in
  let ordinary_outcome = match !too_deep with
    | None -> check state ordinary
    | Some name ->
        let source = match read name with Ok source -> source | Error _ -> assert false in
        Error (Diagnostic.error ~code:Diagnostic.Import_resource ~phase:Diagnostic.Declaration
          (Source.whole source) "theory import depth limit exceeded") in
  match ordinary_outcome with
  | Error _ as error -> error
  | Ok (checked, outcomes, closure) ->
      (* An edited imports-only root is a full check, unlike a partial join of
         an unchanged dependant. Join its exact new imports against completed
         proposals and recursively validated warm siblings. Cold or conflicting
         imports fall back to normal checking; no omitted import is accepted. *)
      let already, remaining = List.partition (fun name -> Names.mem (Theory_name.to_string name) checked.checked) pure in
      let joined_roots = join_imports_only_entries ~complete:true ?backend ~parsed ~control:(Search_control.resolve control) ~admit:state.admit ~read
          ~base:state.base.theory ~warm:warm_entry ~completed:checked.checked ~closure remaining in
      let fast, fallback = List.fold_right (fun (name, (outcome, entry)) (fast, fallback) ->
          match outcome, entry with
          | Joined {unloaded = []}, Some entry -> (name, entry) :: fast, fallback
          | (Joined _ | Join_failed _ | Join_blocked _), (Some _ | None) -> fast, name :: fallback) joined_roots ([], []) in
      let completed = List.fold_left (fun state (name, entry) ->
          on_published (Theory_name.to_string name) entry;
          {state with checked = Names.add (Theory_name.to_string name) entry state.checked})
          (retain ~previous:state checked) fast in
      match (if fallback = [] then Ok (completed, [], []) else check completed fallback) with
      | Error _ as error -> error
      | Ok (final, fallback_outcomes, fallback_closure) ->
          let all = outcomes @ List.map (fun name -> name, Ok (Names.find (Theory_name.to_string name) checked.checked)) already
                    @ List.map (fun (name, entry) -> name, Ok entry) fast @ fallback_outcomes in
          let outcomes = List.map (fun name -> name, List.assoc name all) names in
          let closure = closure @ List.map (fun (name, _) -> name, Passed) fast @ fallback_closure in
          let completed = retain ~previous:completed final in
          (* Two edited theories can be separated by an unchanged import
             checked over the proposed sources. Keep these private ancestors
             with the proposal, so promotion can reuse their exact identities. *)
          let rec prerequisites entries dependencies =
            List.fold_left (fun entries (name, theory) ->
                let key = Theory_name.to_string name in
                if not (Ready.mem key !proposed) || Names.mem key entries then entries
                else match Names.find_opt key completed.checked with
                  | Some entry when entry.theory == theory -> prerequisites (Names.add key entry entries) entry.dependencies
                  | Some _ | None -> entries) entries dependencies in
          let prepared = Names.map (fun (entry : entry) ->
              {entry; prerequisites = prerequisites Names.empty entry.dependencies}) !prepared in
          let base, warm = locked ?control ?on_activity ~holder:(described requester "publication of check of" (names @ joins)) authority
            (fun () ->
              (* These are private replay entries, not canonical theories. Do not
                 overwrite a newer preparation of the same proposed name. *)
              Names.iter (fun key proposal ->
                  let superseded = Names.find_opt key authority.proposals in
                  if same_entry superseded (Names.find_opt key proposals_cache) then
                    (authority.proposals <- Names.add key proposal authority.proposals;
                     authority.proposal_order <- remember key authority.proposal_order;
                     Option.iter (fun superseded -> drop_built_over authority key superseded.entry proposal.entry) superseded)) prepared;
              trim_private authority;
              let cache = authority.cache in
              cache.base.theory, cached_entry cache.checked authority.canonical) in
          let joins = if joins = [] then [] else
              join_imports_only_entries ~complete:false ~control:(Search_control.resolve control) ~admit:state.admit ~read ~base
                ~warm ~completed:completed.checked ~closure joins in
          Ok (outcomes, joins)

let shared_check_joining ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?requester
    ?concurrent_reads ~proposals ~joins authority ~read names =
  shared_check_joining_with ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?requester
    ?concurrent_reads ~proposals ~joins authority ~read names

let shared_check ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?on_profile ?requester ?concurrent_reads
    ?root_results ~proposals authority ~read names =
  if Option.is_some on_profile && proposals <> [] then invalid_arg "profiling is available for ordinary closure checks";
  Result.map fst (shared_check_joining_with ?jobs ?max_theories ?max_depth ?control ?on_steps ?backend ?on_activity ?on_profile ?requester
                    ?concurrent_reads ?root_results ~proposals ~joins:[] authority ~read names)

(* The image of an applied proposal, as a load of the text it checked would
   have recorded it. A proposal records none while it checks, since its text
   may never be applied; once it is canonical, an engine that no longer holds
   it, having trimmed its warm theories or restarted, installs it from the
   image rather than checking it again. Its proofs ran, so the whole record
   alone serves, with no proved obligation offered for a fallback check. A
   theory a host checked is never recorded, as no load records one. *)
let record_promoted ~control authority (entry : entry) (checked : Theory_document.checked) =
  match authority.cache.verifier, entry.identity with
  | Some verify, Checked {imports; _}
    when not (released_entry entry) && checked.reusable && List.compare_lengths imports entry.dependencies = 0 ->
      (* The image key names each import by its interface digest, as a load
         that checks the text takes it. *)
      List.iter (fun (name, theory) ->
          match Names.find_opt (Theory_name.to_string name) authority.cache.checked with
          | Some (import : entry) when import.theory == theory -> ignore (Deferred.force import.interface)
          | Some _ | None -> ()) entry.dependencies;
      (match verify {verification_base = authority.cache.base.theory, authority.cache.base.identity;
                     verification_document = checked.document;
                     verification_imports = List.map2 (fun (name, theory) identity -> name, theory, identity) entry.dependencies imports;
                     verification_control = control} with
       | None -> ()
       | Some session -> protect_bookkeeping ~finally:session.close_verification (fun () -> session.complete_theory checked))
  | (Some _ | None), (Builtin _ | Checked _) -> ()

(* A proposal is promoted where it is what the workspace now holds: its
   source is the text [read] gives, its dependencies are the canonical
   objects, and no current canonical entry already holds that text. A
   proposal over another proposal is promoted once that one is, so a whole
   applied batch is promoted in canonical order, and a proposal over one
   that is not promoted is not promoted either. Sources are read before the
   lock is taken, and the images of the promoted proposals are recorded,
   in the same order, after it is released. *)
let promote_proposals ?control (authority : authority) ~read =
  let readable name = try Some (read (Theory_name.of_string name)) with Sys_error _ | Unix.Unix_error _ -> None in
  let snapshot = authority.proposals in
  let candidates proposals =
    let add key entry candidates = Names.update key (fun entries ->
        let entries = Option.value entries ~default:[] in
        Some (entry :: List.filter (( != ) entry) entries)) candidates in
    let support = Names.fold (fun _ proposal candidates -> Names.fold add proposal.prerequisites candidates)
        proposals Names.empty in
    Names.fold (fun key proposal candidates -> add key proposal.entry candidates) proposals support in
  let sources = Names.filter_map (fun key _ -> match readable key with
      | Some (Ok source) -> Some source
      | Some (Error _) | None -> None) (candidates snapshot) in
  if Names.is_empty sources then 0 else
  let promoted = locked ~holder:"promotion of applied proposals" authority (fun () ->
      let promoted = ref [] in
      let matching entries source = List.find_map (fun (entry : entry) -> match checked_of entry with
          | Some checked when same_text source checked.document.source && current_dependencies authority entry.dependencies ->
              Some (entry, checked)
          | _ -> None) entries in
      let rec pass pending =
        let remaining = Names.filter_map (fun key entries ->
            match Names.find_opt key sources with
            | None -> None
            | Some source -> match matching entries source with
              | None -> Some entries
              | Some (entry, checked) ->
                let current = match canonical_entry authority key with
                  | Some ({held = Whole held | Without_results held; _} as canonical) ->
                      canonical == entry
                      || (same_text source held.document.source && current_dependencies authority canonical.dependencies
                          && not (Names.mem key authority.failed))
                  | Some {held = Base | Released; _} | None -> false in
                if not current then (publish_checked authority key entry; promoted := (entry, checked) :: !promoted);
                (match Names.find_opt key authority.proposals with
                 | Some proposal when proposal.entry == entry -> authority.proposals <- Names.remove key authority.proposals
                 | Some _ | None -> ());
                None) pending in
        if Names.cardinal remaining < Names.cardinal pending then pass remaining in
      let active = Names.filter (fun key proposal ->
          same_entry (Some proposal) (Names.find_opt key snapshot)) authority.proposals in
      pass (candidates active);
      List.rev !promoted) in
  let control = Search_control.resolve control in
  List.iter (fun (entry, checked) -> record_promoted ~control authority entry checked) promoted;
  List.length promoted

type active_check = {
  theory_name : string;
  requester : string;
  followers : int;
  awaited : bool;
  commands : int;
  next : Source.range option;
}

type traffic = { holder : string option; loads : (string * bool) list; checks : active_check list }

let traffic authority =
  let loads, checks = Mutex.protect authority.flights_lock (fun () ->
      let awaited serial = match Hashtbl.find_opt authority.loads serial with
        | Some (_, _, demand) -> Theory_scheduler.is_awaited demand
        | None -> false in
      Hashtbl.fold (fun _ (requester, roots, demand) loads ->
          (described requester "load of" roots, Theory_scheduler.is_awaited demand) :: loads) authority.loads [],
      Hashtbl.fold (fun key flights checks -> List.fold_left (fun checks flight ->
          if pending flight then
            let commands, next = Atomic.get flight.progress in
            {theory_name = key; requester = flight.requester; followers = followers flight;
             awaited = awaited flight.leader; commands; next} :: checks
          else checks) checks flights) authority.flights []) in
  let compare_checks left right =
    let by_theory = String.compare left.theory_name right.theory_name in
    if by_theory <> 0 then by_theory else String.compare left.requester right.requester in
  {holder = Shared_lock.holder authority.lock; loads = List.sort compare loads; checks = List.sort compare_checks checks}

type observation = { name : Theory_name.t; source : Source.t; outcome : Theory.t option; imports : (Theory_name.t * Theory.t) list;
                     changed : Theory_name.t list }

(* Read without the lock, which a load holds only to snapshot or publish:
   each field is an immutable map replaced whole, so a reader sees some
   published state,
   including theories published so far by a load still running. A theory
   with a retained failure has failed since it last checked, since checking
   it removes the failure.

   An import has changed unless its latest outcome is the theory the outcome
   was reached against or, for a checked outcome, has the identity it was
   reached against: the same source text and declarations over imports of
   unchanged identity, exactly when a load takes the checked outcome without
   checking it again. A retained failure is reused only over the very
   theories it was reached against, so only they leave its imports
   unchanged. *)
let observations authority =
  let failed = authority.failed and cache = {authority.cache with checked = canonical_entries authority} in
  let base = Theory_name.to_string (Theory.name cache.base.theory) in
  let latest name =
    let key = Theory_name.to_string name in
    if key = base then Some cache.base
    else if Names.mem key failed then None
    else Names.find_opt key cache.checked in
  let changed reached = List.filter_map (fun (name, same) ->
      match latest name with Some entry when same entry -> None | _ -> Some name) reached in
  let theories dependencies = List.map (fun (name, theory) -> name, fun (entry : entry) -> entry.theory == theory) dependencies in
  let checked = Names.fold (fun key (entry : entry) observations -> match checked_of entry with
      | Some checked when not (Names.mem key failed) ->
          let reached = match entry.identity with
            | Checked {imports; _} when List.compare_lengths imports entry.dependencies = 0 ->
                List.map2 (fun (name, theory) identity ->
                    name, fun (latest : entry) -> latest.theory == theory || latest.identity == identity) entry.dependencies imports
            | Builtin _ | Checked _ -> theories entry.dependencies in
          {name = checked.document.name; source = checked.document.source; outcome = Some entry.theory;
           imports = entry.dependencies; changed = changed reached} :: observations
      | _ -> observations) cache.checked [] in
  Names.fold (fun _ (failure : failed) observations ->
      {name = failure.prefix.document.name; source = failure.prefix.document.source; outcome = None;
       imports = failure.dependencies; changed = changed (theories failure.dependencies)} :: observations) failed checked

let checked = checked_of
