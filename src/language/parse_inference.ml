[@@@warning "+4"]

open Kernel
open Parse_types
open Parse_session

(** {2 Transactional inference and choices among readings}

    Candidate inference is transactional: a failed reading cannot
    constrain the next reading, or the following declaration clause. A
    snapshot is everything inference changes. *)

let snapshot session st = {
  issued = !(session.counter); solved = !(session.bindings); free_variables = st.frees; bound_variables = st.bound;
  observed = !(session.occurrences); written_names = !(session.leaves); applied_notations = !(session.notated); instances = st.named_aliases; instance_count = st.alias_count;
  binder_types = st.shared; made = !(session.decided); defaults = !(session.taken_defaults);
  probes = !(session.probes);
}

let restore session st snapshot =
  st.named_aliases <- snapshot.instances;
  st.alias_count <- snapshot.instance_count;
  session.occurrences := snapshot.observed;
  session.leaves := snapshot.written_names;
  session.notated := snapshot.applied_notations;
  session.counter := snapshot.issued;
  session.bindings := snapshot.solved;
  st.frees <- snapshot.free_variables;
  st.bound <- snapshot.bound_variables;
  st.shared <- snapshot.binder_types;
  session.decided := snapshot.made;
  session.taken_defaults := snapshot.defaults;
  session.probes := snapshot.probes

(** Of the failures of several readings, the one that says most: a name
    that names nothing first, since every reading that reaches it fails on
    it alike, then a diagnostic with a specific code before the generic one,
    then the narrowest range, which is the deepest subterm. Sorting the
    distinct failures first makes the choice independent of the order the
    readings were tried in; the others are kept as causes. *)
let most_specific range failures =
  let rank (diagnostic : Diagnostic.t) =
    (diagnostic.code <> Diagnostic.Elaboration_unknown, diagnostic.code = Diagnostic.Elaboration_failed,
     diagnostic.primary.stop - diagnostic.primary.start) in
  match List.sort_uniq compare failures |> List.stable_sort (fun left right -> compare (rank left) (rank right)) with
  | [one] -> one
  | first :: rest -> {first with causes = rest}
  | [] -> Diagnostic.error ~code:Diagnostic.Elaboration_failed ~phase:Diagnostic.Elaboration range "no mathematical parse"

(** The failures an elaboration ended with, as {!Unreadable} lists them. *)
let failures_of range = function
  | Unreadable failures -> Some failures
  | Rejected diagnostic | Diagnostic.Rejected diagnostic -> Some [diagnostic]
  | Refusal.Refused {reason = message; _} ->
      Some [Diagnostic.error ~code:Diagnostic.Elaboration_failed ~phase:Diagnostic.Elaboration range message]
  | _ -> None

(** The names a choice's readings may look up, and the choices within
    them, each once. A choice within is read from its own {!memory}, made
    here if it was not already, so a chain of nested choices, as a long
    conjunction of overloaded notation is, is walked once in all rather
    than once for each choice enclosing each part of it. *)
let rec mentioned search (choice : Math_syntax.term) =
  let names = Hashtbl.create 16 and within = Hashtbl.create 16 in
  let in_order = ref [] and choices = ref [] in
  let note name = if not (Hashtbl.mem names name) then (Hashtbl.add names name (); in_order := name :: !in_order) in
  let inside identity = if not (Hashtbl.mem within identity) then (Hashtbl.add within identity (); choices := identity :: !choices) in
  let rec term (syntax : Math_syntax.term) = match syntax.node with
    | Name ident -> note (Ident.to_string ident)
    | Variable (name, _) | Bound name -> note name
    | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ -> ()
    | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) -> term f; term x
    | Pattern_as (p, binder) -> note binder.name; term p
    | Abstraction (binders, body) -> List.iter (fun (binder : Math_syntax.binder) -> note binder.name) binders; term body
    | Ascription (body, _) | Notated (_, _, body) -> term body
    | Case (scrutinee, arms) -> term scrutinee; List.iter (fun (pattern, body) -> term pattern; term body) arms
    | Choice {identity; _} ->
        inside identity;
        let inner = memory search syntax identity in
        List.iter note inner.names;
        List.iter inside inner.within in
  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
  (match choice.node with
   | Choice {readings; _} -> List.iter term readings
   | _ -> Internal_error.violated "only a choice is remembered") [@warning "-4"];
  List.rev !in_order, !choices

(** The memory of a choice, made on first meeting it. *)
and memory search (choice : Math_syntax.term) identity =
  let known = Option.value ~default:[] (Hashtbl.find_opt search.memories identity) in
  match List.assq_opt choice known with
  | Some memory -> memory
  | None ->
      let names, within = mentioned search choice in
      let memory = {names; within; outcomes = Hashtbl.create 4} in
      Hashtbl.replace search.memories identity ((choice, memory) :: Option.value ~default:[] (Hashtbl.find_opt search.memories identity));
      memory

let view_of session st ?expected names =
  let numbering = Hashtbl.create 8 in
  let rec canonical ty = match resolve session ty with
    | Stv n ->
        Stv (match Hashtbl.find_opt numbering n with
            | Some index -> index
            | None -> let index = Hashtbl.length numbering in Hashtbl.add numbering n index; index)
    | Utv _ as ty -> ty
    | Ptycon (constructor, arguments) -> Ptycon (constructor, List.map canonical arguments) in
  let status name = Option.map canonical (List.assoc_opt name st.bound), Option.map canonical (List.assoc_opt name st.frees) in
  let shared = List.map (fun ((name, (range : Source.range)), ty) -> (name, range.start, range.stop), canonical ty) st.shared in
  let expected = Option.map (fun (ty, dictionaries) ->
      let ty = canonical ty in
      ty, List.map canonical dictionaries) expected in
  (st.pattern_variables, List.map (fun name -> name, status name) names, shared, expected)

(** What a reading's trial leaves that the rest of the term can see: its
    result and every type in it, the types of the free variables, of the
    binders being elaborated and of every inference variable issued
    before the choice was met, and the readings taken at the choices
    within it other than [identity] itself, all as the trial's state
    solves them. Recorded occurrences
    are left out: two notations with one meaning differ only there. A
    result with a case analysis is not compared.

    Of the variables issued before the choice, only those the trial
    solved are recorded, each with its solution; [solved] holds every
    variable the trial may have solved. Two trials are told apart exactly
    as by recording every earlier variable: one solved before the choice
    resolves through the solutions both trials share, and one a trial
    leaves unsolved resolves to itself, which no solution is. Time is
    linear in the result and in the variables the trial solved. *)
let trace session st before identity value after solved =
  restore session st after;
  let rec term = function
    | Pvar (name, ty) -> Some (Traced_variable (name, resolve session ty))
    | Pconst (name, ty) -> Some (Traced_constant (name, resolve session ty))
    | Pcomb (f, x, ty) -> Option.bind (term f) (fun f -> Option.map (fun x -> Traced_application (f, x, resolve session ty)) (term x))
    | Pabs (variable, body) ->
        Option.bind (term variable) (fun variable -> Option.map (fun body -> Traced_abstraction (variable, body)) (term body))
    | Pdict (class_, ty, scope, (range : Source.range)) ->
        Some (Traced_dictionary (class_, resolve session ty, List.map (fun (name, ty) -> name, resolve session ty) scope, range.start, range.stop))
    | Pmatch _ -> None in
  let types = List.map (fun (name, ty) -> name, resolve session ty) in
  Option.map (fun value ->
      value, types st.frees, List.map (fun ((name, (range : Source.range)), ty) -> (name, range.start, range.stop), resolve session ty) st.shared,
      List.sort_uniq Int.compare (List.filter (fun n ->
          n <= before.issued && Int_map.mem n after.solved && not (Int_map.mem n before.solved)) solved)
      |> List.map (fun n -> n, resolve session (Stv n)),
      Int_map.bindings (Int_map.map fst (Int_map.remove identity !(session.decided))))
    (term value)

(** Whether a type variable of the type [ty] once named by [to_type] is
    one that nothing can solve: a written or fixed type variable, which
    unifies only with itself, rather than an inference variable. A
    dictionary at such a type is decided as soon as it is met
    ({!Dictionary.satisfiable}), as one at a ground type is. *)
let determined session ty =
  let written = user_tyvars session ty [] in
  fun name -> List.mem name written

(** The failure of a dictionary that neither the dictionaries of the
    scope, those of the reading's binders and the state's free variables,
    nor any instance can supply at any type
    its inference variables may yet take, as a numeral's at a datatype
    without one or a class's at a fixed type variable no dictionary in
    scope carries it at: a reading that leaves a dictionary so fails
    wherever it is taken, though the dictionary is only resolved once the
    whole term is read ({!to_term}). Nothing for any other preterm. *)
let unsupplied session st = function
  | Pdict (class_, ty, bound, range) ->
      let name n = "?" ^ string_of_int n in
      let target = to_type session name ty in
      let scope = List.map (fun (variable, ty) -> (variable, to_type session name ty)) (bound @ st.frees) in
      (match Dictionary.satisfiable ~determined:(determined session ty) session.context ~scope target with
       | Visible | Hidden_only -> None
       | Impossible -> Some (Diagnostic.error ~code:Diagnostic.Elaboration_dictionary ~phase:Diagnostic.Elaboration range
                    (Printf.sprintf "no instance of %s is declared at %s" (Ident.basename (Ident.of_string class_))
                       (show_pretype session ty))))
  | Pvar _ | Pconst _ | Pcomb _ | Pabs _ | Pmatch _ -> None

(** Whether a pretype, as solved so far, holds no inference variable,
    which is all any later step of elaboration could solve: a written or
    fixed type variable unifies only with itself. *)
let rec settled session ty = match resolve session ty with
  | Stv _ -> false
  | Utv _ -> true
  | Ptycon (_, arguments) -> List.for_all (settled session) arguments

(** The dictionaries of the constant at the head of a function's
    application spine, which {!pconst} applies it to: what its classes
    require of the types of the arguments it takes. *)
let rec carried = function
  | Pcomb (f, (Pdict _ as dictionary), _) -> dictionary :: carried f
  | Pcomb (f, _, _) -> carried f
  | Pvar _ | Pconst _ | Pabs _ | Pdict _ | Pmatch _ -> []

(** A dictionary of a reading that neither the scope nor any instance can
    supply ({!unsupplied}). *)
let unmet_dictionary session st value =
  let rec find = function
    | Pdict _ as dictionary -> unsupplied session st dictionary
    | Pcomb (f, x, _) -> (match find f with Some _ as found -> found | None -> find x)
    | Pabs (v, body) -> (match find v with Some _ as found -> found | None -> find body)
    | Pvar _ | Pconst _ | Pmatch _ -> None in
  find value

(** Elaborate a choice by [elaborate], which elaborates one of its
    readings.

    A choice already decided in this reading, as one in an argument its
    notation uses twice is at its second use, reads the same way again.
    Otherwise each reading is tried on its own, from the state the choice
    is met in: elaboration is deterministic, so a reading that fails here
    fails in every reading of the whole term that takes it here, and is
    dropped. One reading left is taken, its trial's state kept. With
    several left, a reading whose trial left exactly the {!trace} an
    earlier reading's did is a duplicate of it and is dropped, so that two
    notations with one meaning never branch; with several still left, the
    choice is a branch of the {!search}: the first is taken, or the one
    the search forces, and the others are explored by elaborating the
    whole term again. Within a trial, a choice with
    several readings left, or one whose own choices are open, leaves the
    trial {!Undetermined}, never pruned. Trials are remembered by the
    choice and the {!view} of the state, so a choice shared by the
    readings of an enclosing one is tried once for each distinct view
    rather than once for each enclosing reading; a remembered trial is
    not used where a choice within this one is already decided. Every
    reading failing raises {!Unreadable} with all their failures.

    Where the enclosing term already fixes the type the choice must have,
    as the domain of the function it is an argument of does, [expected]
    gives that type, the dictionaries that function carries ({!carried}),
    and [accept], which the enclosing term performs on the choice's value
    straight after it, and which fails exactly when the value has another
    type. Each trial performs it too: a reading failing it fails in every
    reading of the whole term, so it is dropped here, rather than leaving
    a branch of the search for each choice that only the enclosing term's
    types settle.

    A reading that settles the type of one of those dictionaries, open
    when the choice was met, at a type nothing supplies
    ({!unsupplied}), is dropped as well, as a scalar operand of the
    addition of numbers is where SQL's notation is in scope: it too fails
    in every reading of the whole term that takes it here. Nothing later
    can supply the dictionary. Unification, declared type defaults and
    the defaulting of dictionaries to those of the scope only solve
    inference variables, and a settled type has none. {!Dictionary.satisfiable}
    consults everything resolution can use at a constructor-headed type
    or a written or fixed type variable:
    the dictionaries of the scope fixed at that very type and the
    superclass coercions reaching them, the instance at that type or at
    its head constructor, one declared but not visible, and every
    conditional instance at any carrier. So {!to_term} rejects the
    dictionary, lenient or not. A dictionary the reading leaves open is not judged, since an
    instance declared at a closed compound type supplies one only once
    its variables are solved. So the readings of a long chain of an
    operator whose symbol another notation shares, as [+] in [1 + 1 + 1],
    take the carrier the chain's outermost operator gives them as each
    operand is tried, rather than one branch of the search for each
    operand, each elaborating the whole term again. *)
let choose session st ?expected (choice : Math_syntax.term) identity readings elaborate =
  (* A dictionary already settled is the same in every reading of this
     choice, which leaves it as it found it. *)
  let expected = Option.map (fun (ty, dictionaries, accept) ->
      ty, List.filter (fun dictionary -> not (settled session (pretype_of dictionary))) dictionaries, accept) expected in
  let elaborate = match expected with
    | None -> elaborate
    | Some (_, dictionaries, accept) -> fun reading ->
        let value = elaborate reading in
        accept value;
        let unmet dictionary = if settled session (pretype_of dictionary) then unsupplied session st dictionary else None in
        Option.iter (fun failure -> raise (Rejected failure)) (List.find_map unmet dictionaries);
        value in
  let commit index value = session.decided := Int_map.add identity (index, pretype_of value) !(session.decided); value in
  match Int_map.find_opt identity !(session.decided) with
  | Some (index, _) -> elaborate (List.nth readings index)
  | None ->
      let search = match !(session.search) with
        | Some search -> search
        | None -> Internal_error.violated "a choice outside the elaboration of packed syntax" in
      Hashtbl.replace search.choices identity choice;
      let before = snapshot session st in
      let memory = memory search choice identity in
      let remembered = not (List.exists (fun within -> Int_map.mem within !(session.decided)) memory.within) in
      let key = if remembered then
          Some (view_of session st ?expected:(Option.map (fun (ty, dictionaries, _) -> ty, List.map pretype_of dictionaries) expected)
                  memory.names)
        else None in
      let trial index reading =
        restore session st before;
        let unsolved = !(session.solving) and deferred = search.deferred in
        search.trying <- search.trying + 1;
        Fun.protect ~finally:(fun () -> search.trying <- search.trying - 1) (fun () ->
            match commit index (elaborate reading) with
            | value ->
                (match unmet_dictionary session st value with
                 | Some failure -> Failed [failure]
                 | None when search.deferred > deferred -> Open
                 | None ->
                     let rec since = function
                       | list when list == unsolved -> []
                       | n :: rest -> n :: since rest
                       | [] -> Internal_error.violated "the solved variables lost a trial's start" in
                     Elaborated (value, snapshot session st, since !(session.solving)))
            | exception Undetermined -> Open
            | exception error ->
                match failures_of reading.Math_syntax.range error with
                | Some failures -> Failed failures
                | None -> raise error) in
      let trials = match Option.bind key (Hashtbl.find_opt memory.outcomes) with
        | Some outcomes -> List.map (function
            | Fails failures -> Failed failures | Succeeds -> Elaborates | Undecided -> Open | Duplicates -> Duplicate) outcomes
        | None ->
            let trials = List.mapi trial readings in
            (* Traces are compared only where several readings elaborated. *)
            let elaborated = List.filter (function Elaborated _ -> true | Failed _ | Elaborates | Open | Duplicate -> false) trials in
            let trials = if List.length elaborated < 2 then trials else
                let traces = List.map (function Elaborated (value, after, solved) -> trace session st before identity value after solved | Failed _ | Elaborates | Open | Duplicate -> None) trials in
                List.mapi (fun index trial ->
                    match List.nth traces index with
                    | Some traced when List.exists (fun earlier -> earlier = Some traced) (List.filteri (fun position _ -> position < index) traces) -> Duplicate
                    | _ -> trial) trials in
            restore session st before;
            Option.iter (fun key ->
                Hashtbl.replace memory.outcomes key (List.map (function
                    | Failed failures -> Fails failures
                    | Elaborated _ | Elaborates -> Succeeds
                    | Open -> Undecided
                    | Duplicate -> Duplicates) trials))
              key;
            trials in
      List.iter (function Failed failures -> search.dropped := failures @ !(search.dropped) | Elaborated _ | Elaborates | Open | Duplicate -> ()) trials;
      let left = List.filter_map (fun (index, trial) -> match trial with
          | Failed _ | Duplicate -> None
          | Elaborated _ | Elaborates | Open -> Some index) (List.mapi (fun index trial -> index, trial) trials) in
      (* Within a trial, a choice the rest of the term must settle is read
         as a value of a type it leaves open, of the type the enclosing
         term expects of it if any: what follows is checked under fewer
         constraints than any of its readings would give, so a failure
         there is a failure of every one of them. *)
      let defer () =
        if st.pattern_variables then raise Undetermined;
        search.deferred <- search.deferred + 1;
        let placeholder = Pvar (Printf.sprintf "?choice%d" identity, fresh session ()) in
        Option.iter (fun (_, _, accept) -> accept placeholder) expected;
        placeholder in
      let take index = match List.nth trials index with
        | Elaborated (value, after, _) -> restore session st after; value
        | Open when search.trying > 0 -> defer ()
        | Elaborates | Open | Failed _ | Duplicate -> commit index (elaborate (List.nth readings index)) in
      match left with
      | [] -> raise (Unreadable (List.concat_map (function Failed failures -> failures | Elaborated _ | Elaborates | Open | Duplicate -> []) trials))
      | [index] -> take index
      | _ when search.trying > 0 -> defer ()
      | several ->
          let position = search.met in
          search.met <- position + 1;
          let pick = match List.nth_opt search.forced position with
            | Some pick -> pick
            | None -> search.found <- List.length several :: search.found; 0 in
          take (List.nth several pick)

(** The constants heading the readable term notation of a table, an
    application of which a display might write with that notation: found
    once per table and kept in a small domain-local cache compared by
    identity, as the tables in scope are. *)
let notation_heads : (Notation.t, (string, unit) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(==)

let headed table =
  Identity_cache.find_or_compute notation_heads table (fun () ->
      let heads = Hashtbl.create 64 in
      List.iter (fun (notation : Mixfix.t) ->
          if notation.mode = Mixfix.Both then
            Option.iter (fun constant -> Hashtbl.replace heads constant ()) (Mixfix.template_head notation))
        (Notation.mixfixes table);
      heads)

(** The term a solved preterm denotes, with its dictionaries resolved, or
    [None] where one cannot be: {!to_term}, which is defined below the
    elaborator that reports what it converts. *)
let written_term : (session -> state -> abbreviated:bool -> preterm -> term option) ref =
  ref (fun _ _ ~abbreviated:_ _ -> Internal_error.violated "a written application was converted before the conversion was defined")

(** The variables that stand for a proof's abbreviations in a term being
    read, each with the abbreviation as the source spells it. *)
let spelled_abbreviations st =
  let spelled name = if name = "..." then name else "?" ^ name in
  List.map (fun (name, (placeholder, _)) -> fst (Syntax.destruct_variable placeholder), spelled name) st.abbreviations
  @ List.filter_map (fun alias -> if alias.contracted then Some (alias.placeholder, alias.canonical) else None) st.named_aliases

(** What a reading reports of a term it may be asked to write otherwise:
    the term converted once the reading is settled, if anyone asks (a
    reading that is not chosen is restored away with its occurrences), and
    the text written in place of the term, within the parentheses around
    it, which whatever is written there keeps: what precedes and follows
    them may need them. [outer] is the term's own syntax, spanning them. *)
let written_at session st (outer : Source.range) place value =
  let elaborated = lazy (!written_term session st ~abbreviated:false value) in
  {elaborated; place;
   displayed = lazy (
     if st.abbreviations = [] then Option.map (fun term -> term, []) (Lazy.force elaborated)
     else Option.map (fun term -> term, spelled_abbreviations st) (!written_term session st ~abbreviated:true value));
   rewritten = (match session.reread with
       | Some reread -> reread ~outer place
       | None -> fun _ -> []);
   syntax = session.context; namespace = st.scope}

let[@warning "-4"] rec head = function Pcomb (f, _, _) -> head f | value -> value

(** Whether notation in scope is headed by the constant a value applies. *)
let notated_head session st value =
  match[@warning "-4"] head value with
  | Pconst (constant, _) when Hashtbl.mem (headed (Notation.in_scope st.scope session.notation)) constant -> Some constant
  | _ -> None

(** An application spine headed by a name the source writes for a constant
    that heads notation in scope is reported at its whole text. *)
let written_application session st (syntax : Math_syntax.term) value =
  let[@warning "-4"] rec named (syntax : Math_syntax.term) = match syntax.node with
    | Application (f, _) -> named f
    | Name _ -> true
    | _ -> false in
  match notated_head session st value with
  | Some constant when named syntax ->
      (* The place spans the name and its arguments, wherever the name is
         written among them, as between its operands in [a `f` b]. *)
      let[@warning "-4"] rec spine (syntax : Math_syntax.term) = match syntax.node with
        | Application (f, x) -> x.range :: spine f
        | _ -> [syntax.range] in
      let parts = spine syntax in
      let start = List.fold_left (fun start (range : Source.range) -> min start range.start) max_int parts in
      let stop = List.fold_left (fun stop (range : Source.range) -> max stop range.stop) min_int parts in
      let place = Source.range syntax.range.source start stop in
      occurrence session syntax.range (Application (constant, written_at session st syntax.range place value))
  | Some _ | None -> ()

(** The term notations of a table that write more than one constant, by the
    constant heading them, as [≠], writing [¬(a = b)], is by negation: found
    once per table, like {!headed}. *)
let compound_heads : (Notation.t, (string, Mixfix.t) Hashtbl.t) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(==)

let compounds table =
  Identity_cache.find_or_compute compound_heads table (fun () ->
      let heads = Hashtbl.create 16 in
      List.iter (fun (notation : Mixfix.t) ->
          if notation.mode = Mixfix.Both && Mixfix.template_constants notation > 1 then
            Option.iter (fun constant -> Hashtbl.add heads constant notation) (Mixfix.template_head notation))
        (Notation.mixfixes table);
      heads)

(** A term written with a term notation, where a notation in scope headed by
    the same constant writes more of its constants, is reported at its text:
    its display might write more of it with that notation. *)
let written_notated session st (syntax : Math_syntax.term) name value =
  let table = Notation.in_scope st.scope session.notation in
  match Notation.find table name, notated_head session st value with
  | Some notation, Some constant
    when List.exists (fun (other : Mixfix.t) ->
        Mixfix.template_constants other > Mixfix.template_constants notation)
        (Hashtbl.find_all (compounds table) constant) ->
      occurrence session syntax.range (Notated (notation, written_at session st syntax.range syntax.range value))
  | (Some _ | None), _ -> ()

let blank = function ' ' | '\t' | '\n' | '\r' -> true | _ -> false

(** Whether the source writes a binder alone after the [λ] that opens the
    function, [λx.], with nothing between them but blanks, and no type: not
    one of several, whose later ones follow the first, nor a pattern or a
    binder of a notation, which the [λ] of an abstraction does not precede. *)
let sole_binder (binder : Math_syntax.binder) =
  let text = Source.text binder.range.source in
  let rec before index = if index > 0 && blank text.[index - 1] then before (index - 1) else index in
  let rec after index = if index < String.length text && blank text.[index] then after (index + 1) else index in
  let opened = before binder.range.start and closed = after binder.range.stop in
  let preceded lambda = opened >= String.length lambda && String.sub text (opened - String.length lambda) (String.length lambda) = lambda in
  binder.annotation = None && (preceded "λ" || preceded "\\") && closed < String.length text && text.[closed] = '.'

(** Whether the source of a term writes a term abbreviation, [?name] or
    [...]. The readings of a choice write the same words, so one of them
    answers for all. *)
let rec abbreviating (syntax : Math_syntax.term) = match syntax.node with
  | Abbreviation _ -> true
  | Name _ | Constant _ | Raw_constant _ | Captured _ | Variable _ | Typed_constant _ | Bound _ -> false
  | Application (f, x) | Explicit_abstraction (f, x) | Pattern_or (f, x) | Pattern_when (f, x) ->
      abbreviating f || abbreviating x
  | Abstraction (_, body) | Ascription (body, _) | Pattern_as (body, _) | Notated (_, _, body) -> abbreviating body
  | Case (scrutinee, arms) -> abbreviating scrutinee || List.exists (fun (_, body) -> abbreviating body) arms
  | Choice {readings; _} -> (match readings with reading :: _ -> abbreviating reading | [] -> false)

(** A function written with one untyped binder, whose body is headed by a
    constant that heads notation in scope, is reported at its text: its
    display might be an operator section. One that writes an abbreviation is
    not, since the display writes what the abbreviation stands for. *)
let written_lambda session st (syntax : Math_syntax.term) variables value =
  match[@warning "-4"] variables, value with
  | [variable], Pabs (_, body)
    when sole_binder variable && notated_head session st body <> None && not (abbreviating syntax) ->
      occurrence session syntax.range (Lambda (written_at session st syntax.range syntax.range value))
  | _ -> ()

(** In a session reading a rewritten source, the value elaborated for the
    outermost syntax spanning exactly the text written in place of a term
    is kept in place of those of the syntax within it, which a notation's
    expansion locates at the same text, as its partial applications. *)
let probed session st (syntax : Math_syntax.term) before value =
  (match session.probe with
   | Some (probe : Source.range)
     when Source.identity probe.source = Source.identity syntax.range.source
          && probe.start = syntax.range.start && probe.stop = syntax.range.stop ->
       session.probes := (fun () -> !written_term session st ~abbreviated:false value) :: before
   | Some _ | None -> ());
  value

(** Elaborating an abstraction extends only its body’s lexical environment.
    Translations never pass through source strings or unchecked kernel terms.
    A term [expected] at a type, as a fragment such as a definition's right
    side or an ascribed term is, is an argument of no function, so it
    carries no dictionaries ({!choose}); [accept], which checks its type,
    is tried by the head of its application spine before any argument is
    elaborated ({!elaborate_applied}), so that the type reaches the
    arguments' choices, as a declared [list num] reaches each numeral of a
    table. There a mismatch is undone rather than reported: what is
    reported is what elaborating the whole term in order meets first, as an
    ill-typed argument is, whose report says more than the head's type. *)
let rec elaborate_term session ?expected st syntax =
  let tentative accept value =
    let bindings = !(session.bindings) and solving = !(session.solving) in
    try accept value with Refusal.Refused _ | Rejected _ -> session.bindings := bindings; session.solving := solving in
  elaborate_applied session ?expected:(Option.map (fun (ty, accept) -> ty, [], accept) expected) st syntax
    (Option.map (fun (_, accept) -> tentative accept, 0) expected)

(** [elaborate_term], where [applied] is [Some (accept, k)] when the term
    is a reading of a choice or an argument within one, or the head of such
    a term's application spine to [k] more arguments, and [accept] is what
    the enclosing term performs on the term's value ({!choose}): the head's
    own type then gives the type of that value, which [accept] checks
    before any argument is elaborated, so a reading of the wrong type, such
    as a proposition where a datum is expected, fails at once, as it would
    after elaborating every operand. Elaborating the arguments would unify
    the same types, so the readings that succeed are those that did; only
    the work of the failing ones is saved. *)
and elaborate_applied session ?expected st (syntax : Math_syntax.term) applied =
  if session.cancelled () then raise Control_exception.Cancelled;
  Work_budget.step ();
  Option.iter (fun search ->
      search.walked <- search.walked + 1;
      if search.walked > search.allowance then
        raise (Oversized (Diagnostic.error ~code:Diagnostic.Parse_resource ~phase:Diagnostic.Elaboration syntax.range
          (Printf.sprintf "notation expansion exceeds its size limit of %d nodes" search.allowance))))
    !(session.search);
  let settle value =
    (match applied, syntax.node with
     | Some (accept, arguments), (Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Typed_constant _ | Captured _
                                 | Variable _ | Bound _) when arguments > 0 ->
         (* A head that is not a function of so many arguments fails where
            they are applied, with that failure. *)
         let result = fresh session () in
         let rec arrows count = if count = 0 then result else pfun (fresh session ()) (arrows (count - 1)) in
         let bindings = !(session.bindings) and solving = !(session.solving) in
         (match unify session (pretype_of value) (arrows arguments) with
          | () -> accept (Pvar ("?result", result))
          | exception Refusal.Refused _ -> session.bindings := bindings; session.solving := solving)
     | Some _, (Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Typed_constant _ | Captured _ | Variable _
               | Bound _ | Application _ | Explicit_abstraction _ | Abstraction _ | Ascription _ | Case _ | Notated _
               | Choice _ | Pattern_or _ | Pattern_as _ | Pattern_when _)
     | None, _ -> ());
    value in
  let probes = !(session.probes) in
  probed session st syntax probes @@ located syntax.range (fun () -> settle @@ match syntax.node with
  | Name name ->
      let written = Ident.to_string name in
      let term = identifier session st ~range:syntax.range written in
      (* A variable that is neither bound nor fixed is free, and its name
         may be a near miss of a constant. One that no pattern introduced
         either is bound only implicitly, by the statement quantifying it. *)
      let free variable = variable = written && not (List.mem_assoc written st.bound) in
      let implicit variable = free variable && not st.pattern_variables && not (List.mem written st.patterned) in
      let rec head = function Pcomb (f, _, _) -> head f | Pconst (name, _) -> fun () -> Constant name
        | Pvar (name, ty) -> (match List.find_opt (fun alias -> alias.placeholder = name) st.named_aliases with
            | Some alias -> fun () -> Constant alias.canonical
            | None ->
              if List.exists (fun (_, canonical, _, _) -> name = canonical) st.defining then fun () -> Constant name
              else
                  let resembles = if free name then resembled_constant session st written ty else fun () -> None in
                  let implicit = implicit name in
                  fun () -> Variable {implicit; resembles = resembles ();
                    inferred = if implicit then Some (inferred_type session ty) else None})
        | Pabs _ | Pdict _ | Pmatch _ -> fun () -> Variable {implicit = false; resembles = None; inferred = None} in
      let kind = head term in
      session.occurrences := (fun () -> {range = syntax.range; kind = kind ()}) :: !(session.occurrences);
      (* A constant written with a qualified name is reported at the name,
         so that a shorter spelling might be read in its place. *)
      (let rec constant = function Pcomb (f, _, _) -> constant f | Pconst (name, _) -> Some name
         | Pvar _ | Pabs _ | Pdict _ | Pmatch _ -> None in
       match constant term with
       | Some name when String.contains written '.' ->
           occurrence session syntax.range (Qualified (name, Constant_name (written_at session st syntax.range syntax.range term)))
       | Some _ | None -> ());
      session.leaves := {written = syntax.range; leaf_type = pretype_of term;
                 (* Only these forms have what is asked for here; any other form has nothing. *)
                 variable = (match term with Pvar _ -> true | _ -> false) [@warning "-4"]} :: !(session.leaves);
      term
  | Abbreviation name ->
      (match List.assoc_opt name st.abbreviations with
       | Some (placeholder, value) ->
           occurrence session syntax.range (Variable {implicit = false; resembles = None; inferred = None});
           (* As in Isar, an abbreviation is polymorphic in the type
              variables that neither the context's variables, the claim
              being proved nor its value's own variables mention:
              [let ?f = λw. [w]] is read at each use at the type that use
              gives it. *)
           let rigid = st.fixed_types @ List.concat_map term_type_variables (free_variables value) in
           if List.for_all (fun ty -> List.exists (type_equal ty) rigid) (term_type_variables value) then
             let name, ty = Syntax.destruct_variable placeholder in Pvar (name, of_type ty)
           else named_alias session ~range:syntax.range ~rigid:st.fixed_types ~contracted:true st ("?" ^ name) value
       | None ->
           raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_unknown ~phase:Diagnostic.Elaboration syntax.range
                              ("no term abbreviation " ^ (if name = "..." then name else "?" ^ name) ^ " in this context"))))
  | Raw_constant written ->
      let exists name = Option.is_some (constant_type_opt session.signature name) in
      let name = match Namespace.resolve st.scope ~exists written with
        | Some name -> Ident.to_string name
        | None -> Refusal.refuse ("no constant named " ^ Ident.to_string written) in
      occurrence session syntax.range (Constant name);
      Pconst (name, instance session (constant_type session.signature name))
  | Constant name -> pconst session ~bound:st.bound ~range:syntax.range name
  (* A captured constant is that constant at a fresh instance of the type
     it was captured at, as [⇔] is [=] at [prop]. Like the explicit form
     it was written in, it takes no dictionary. *)
  | Captured capture ->
      let value = capture.value in
      (match value with
       | Kernel.Constant ({name; _}, ty) ->
           occurrence session syntax.range (Constant name);
           Pconst (name, instance session ty)
       | Kernel.Variable _ | Kernel.Application _ | Kernel.Abstraction _ ->
           let rec head = function
             | Kernel.Application (f, _, _) -> head f
             | Kernel.Constant (symbol, _) -> Some symbol.name
             | Kernel.Variable _ | Kernel.Abstraction _ -> None in
           let constant = head value in
           occurrence session syntax.range
             (match constant with
              | Some name -> Constant name
              | None -> Variable {implicit = false; resembles = None; inferred = None});
           named_alias session ~range:syntax.range st (Option.value constant ~default:"<notation capture>") value)
  | Variable (name, ty) -> Pvar (name, elaborate_type session st ty)
  | Typed_constant (name, ty) ->
      let ty = elaborate_type session st ty in
      unify session ty (instance session (constant_type session.signature name));
      Pconst (name, ty)
  | Application (left, right) ->
      let f = elaborate_applied session st left (Option.map (fun (accept, arguments) -> accept, arguments + 1) applied) in
      (* The argument's type, where the function's already fixes it; within
         a reading, its spine is checked against it as the reading's is. *)
      let expected = match resolve session (pretype_of f) with
        | Ptycon ("fun", [domain; _]) ->
            Some (domain, carried f, fun x -> ignore (application session left.range right.range f x))
        | Utv _ | Stv _ | Ptycon _ -> None in
      let x = match applied, expected with
        | Some _, Some (_, _, accept) -> elaborate_applied session ?expected st right (Some (accept, 0))
        | Some _, None | None, _ -> elaborate_applied session ?expected st right None in
      let value = application session left.range right.range f x in
      written_application session st syntax value;
      value
  | Ascription (body, ty) ->
      (* The type written is the body's expected type, as an argument's is
         its function's domain: a choice within the body, such as a
         numeral two notations read, is settled by it where it occurs, as
         are the choices of the arguments its head then types. A mismatch
         is the ascription's. *)
      let ty = elaborate_type session st ty in
      let accept value = located syntax.range (fun () -> unify session (pretype_of value) ty) in
      let body = elaborate_term session ~expected:(ty, accept) st body in
      accept body;
      body
  | Abstraction (written_variables, body) ->
      let variables = List.map (fun (variable : Math_syntax.binder) ->
          let ty = match variable.annotation with None -> fresh session () | Some ty -> elaborate_type session st ty in
          let written ((name, range), _) = name = variable.name && Source.compare_range range variable.range = 0 in
          (if variable.shared then match List.find_opt written st.shared with
             | Some (_, previous) -> unify session previous ty
             | None -> st.shared <- ((variable.name, variable.range), ty) :: st.shared);
          variable.name, ty) written_variables in
      let previous = st.bound in
      st.bound <- List.rev_append variables previous;
      let body = Fun.protect ~finally:(fun () -> st.bound <- previous) (fun () -> elaborate_term session st body) in
      let value = List.fold_right (fun (name, ty) body -> Pabs (Pvar (name, ty), body)) variables body in
      written_lambda session st syntax written_variables value;
      value
  | Case (scrutinee, arms) -> case_analysis session st syntax.range scrutinee arms
  | Pattern_or _ | Pattern_as _ | Pattern_when _ -> Refusal.refuse "pattern syntax is only available in match positions"
  | Notated (name, literals, inner) ->
      List.iter (fun range -> occurrence session range (Notation name)) literals;
      session.notated := (name, syntax.range) :: !(session.notated);
      (* The abstractions a binder slot labels lie within one expansion. *)
      let previous = st.shared in
      let value = Fun.protect ~finally:(fun () -> st.shared <- previous) (fun () -> elaborate_applied session ?expected st inner applied) in
      written_notated session st syntax name value;
      value
  | Bound name ->
      (match List.assoc_opt name st.bound with
       | Some ty -> Pvar (name, ty)
       | None -> Refusal.refuse "a notation's bound variable escapes its abstraction")
  | Explicit_abstraction (variable, body) ->
      let variable = elaborate_term session st variable in
      (* Only these forms have what is asked for here; any other form has nothing. *)
      (match variable with Pvar _ -> () | _ -> Refusal.refuse "abstraction needs a variable") [@warning "-4"];
      Pabs (variable, elaborate_term session st body)
  | Choice {identity; readings} ->
      let applied = Option.map (fun (_, _, accept) -> accept, 0) expected in
      choose session st ?expected syntax identity readings (fun reading -> elaborate_applied session ?expected st reading applied))

and check_boolean session ty =
  (match resolve session ty with
  | Ptycon ("prop", []) -> Refusal.refuse "when requires a Boolean test, not a proposition"
  | Utv _ | Stv _ | Ptycon _ -> ());
  (* Only some kinds of notation expand to what is wanted here. *)
  let candidates = List.filter_map (fun d -> (match d.Mixfix.expansion with
      | Cases (_, [left; right])
        when List.sort String.compare (List.map (fun c -> Ident.basename (Ident.of_string c)) [left; right])
             = ["False"; "True"] ->
          let left = constant_type session.signature left and right = constant_type session.signature right in
          if type_equal left right then Some left else None
      | _ -> None) [@warning "-4"]) (Notation.mixfixes session.notation)
    |> List.sort_uniq type_compare in
  (* Inference may already determine the guard's nominal Boolean type.
     Another datatype's True/False constructors must not change that answer.
     Trials leave no bindings behind, including partly failed unifications. *)
  let compatible candidate =
    let before = !(session.bindings) in
    Fun.protect ~finally:(fun () -> session.bindings := before) (fun () ->
        unifies session ty (of_type candidate)) in
  match List.filter compatible candidates with
  | [candidate] -> unify session ty (of_type candidate)
  | [] -> Refusal.refuse "when requires a Boolean datatype and its case analysis"
  | _ -> Refusal.refuse "the Boolean type of this guard is ambiguous; annotate the test"

(* Only these forms have what is asked for here; any other form has nothing. *)
and[@warning "-4"] pattern_bindings session = function
  | PPvariable (Pvar (name, ty)) -> if String.starts_with ~prefix:"_·" name then [] else [ (name, ty) ]
  | PPvariable _ -> assert false
  | PPconstructor (_, ps) | PPalias (_, _, ps) -> List.concat_map (pattern_bindings session) ps
  | PPor (p, _) | PPwhen (p, _) -> pattern_bindings session p
  | PPliteral _ -> []
  | PPas (p, Pvar (name, ty)) -> pattern_bindings session p @ [ (name, ty) ]
  | PPas _ -> assert false

(* The pattern alias a canonical name stands for where it is not hidden: a
   hidden alias leaves its name to a constructor of the same name. *)
and visible_alias session st name =
  if List.mem name (Namespace.hidden st.scope) then None else Pattern_alias.find name session.context.patterns

and elaborate_pattern session st expected (syntax : Math_syntax.term) =
  located syntax.range (fun () ->
      let variable name annotation =
        if String.contains name '.' then Refusal.refuse "a pattern variable is a simple name";
        let name = if name = "_" then Printf.sprintf "_·pattern%d" (List.length st.frees) else name in
        let ty =
          match List.assoc_opt name st.frees with
          | Some ty -> ty
          | None ->
              let ty = fresh session () in
              st.frees <- (name, ty) :: st.frees;
              ty
        in
        Option.iter (fun t -> unify session ty (elaborate_type session st t)) annotation;
        unify session ty expected;
        Pvar (name, ty)
      in
      let rec spine args (p : Math_syntax.term) =
        (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
        (match p.node with
        | Notated (_, _, p) -> spine args p
        | Application (f, x) -> spine (x :: args) f
        | _ -> (p, args)) [@warning "-4"]
      in
      (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
      (match syntax.node with
      | Math_syntax.Pattern_or (p, q) ->
          let before = st.frees in
          let p = elaborate_pattern session st expected p in
          let left = pattern_bindings session p in
          st.frees <- before;
          let q = elaborate_pattern session st expected q in
          let right = pattern_bindings session q in
          let sorted = List.sort (fun (a, _) (b, _) -> String.compare a b) in
          let left = sorted left and right = sorted right in
          if List.map fst left <> List.map fst right then
            Refusal.refuse "alternatives must bind the same names at the same types";
          List.iter2 (fun (_, a) (_, b) -> unify session a b) left right;
          st.frees <- left @ List.filter (fun (n, _) -> not (List.mem_assoc n left)) st.frees;
          PPor (p, q)
      | Pattern_as (p, b) -> (
          let p = elaborate_pattern session st expected p in
          PPas (p, variable b.name b.annotation))
      | Pattern_when (p, g) ->
          let p = elaborate_pattern session st expected p in
          let saved = st.bound in
          st.bound <- pattern_bindings session p @ saved;
          let g = Fun.protect ~finally:(fun () -> st.bound <- saved) (fun () -> elaborate_term session st g) in
          check_boolean session (pretype_of g);
          PPwhen (p, g)
      | Ascription (p, ty) ->
          unify session expected (elaborate_type session st ty);
          elaborate_pattern session st expected p
      | _ when literal_syntax session syntax ->
          let literal = elaborate_term session st syntax in
          unify session (pretype_of literal) expected;
          PPliteral literal
      | _ -> (
          let head, args = spine [] syntax in
          let alias_or_constructor name =
            Namespace.resolve st.scope
              ~exists:(fun n -> Option.is_some (visible_alias session st n) || Syntax_context.is_constructor session.context n)
              (Ident.of_string name)
          in
          let resolved =
            (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
            (match head.node with
            | Name id -> Option.map Ident.to_string (alias_or_constructor (Ident.to_string id))
            | Constant c -> Some c
            | Typed_constant (c, ty) ->
                let ct = elaborate_type session st ty in
                unify session ct expected;
                Some c
            | _ -> None) [@warning "-4"]
          in
          match resolved with
          | Some canonical -> (
              let alias = visible_alias session st canonical in
              occurrence session head.range (if Option.is_some alias then Notation canonical else Constant canonical);
              match alias with
              | Some alias ->
                  if List.length args <> List.length alias.parameters then
                    Refusal.refuse "pattern alias has the wrong number of arguments";
                  let types =
                    List.sort_uniq compare
                      (List.concat_map term_type_variables (Match_spec.terms alias.pattern))
                    |> List.map (fun ty -> (ty, fresh session ()))
                  in
                  let rec instantiate = function
                    | Kernel.Type_variable _ as ty -> List.assoc ty types
                    | Type_application ({ name; _ }, args, _) -> Ptycon (name, List.map instantiate args)
                  in
                  unify session expected (instantiate (Match_spec.type_of alias.pattern));
                  let ps =
                    List.map2 (fun (_, ty) p -> elaborate_pattern session st (instantiate ty) p) alias.parameters args
                  in
                  PPalias (alias, types, ps)
              | None ->
                  let c = pconst session ~bound:st.bound ~range:head.range canonical in
                  let rec fields ty = function
                    | [] ->
                        unify session ty expected;
                        []
                    | p :: ps ->
                        let a = fresh session () and b = fresh session () in
                        unify session ty (pfun a b);
                        let p = elaborate_pattern session st a p in
                        p :: fields b ps
                  in
                  PPconstructor (c, fields (pretype_of c) args))
          (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
          | None -> (
              match (head.node, args) with
              | Name id, [] -> PPvariable (variable (Ident.to_string id) None)
              | Variable (name, ty), [] -> PPvariable (variable name (Some ty))
              | Name id, _ :: _ -> Refusal.refuse ("unknown pattern alias or constructor " ^ Ident.to_string id)
              | _ -> Refusal.refuse "a pattern is a variable, constructor, literal, or declared pattern alias") [@warning "-4"])) [@warning "-4"])

(** Whether a pattern is written as a literal: a numeral, character or
    string, a notation of one token such as [0] whose meaning is not a
    constructor, or one prefix operator, such as [-], applied to one of
    those. A string's meaning is a list of characters, but it is still
    matched as a whole by its equality test. *)
and literal_syntax session (syntax : Math_syntax.term) =
  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
  let rec head (term : Math_syntax.term) = (match term.node with
    | Notated (_, _, inner) -> head inner
    | Application (f, _) -> head f
    | Constant c | Typed_constant (c, _) -> Some c
    | _ -> None) [@warning "-4"] in
  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
  let atomic (syntax : Math_syntax.term) = (match syntax.node with
    | Notated (name, _, inner) ->
        (* Only some kinds of notation expand to what is wanted here. *)
        (match Notation.find session.notation name with
         | Some { Mixfix.pattern = [ (Mixfix.Numeral _ | Character _ | Text _) ]; _ } -> true
         | Some { Mixfix.pattern = [ Mixfix.Literal _ ]; expansion = Term _; _ } ->
             not (Option.fold ~none:false ~some:(Syntax_context.is_constructor session.context) (head inner))
         | _ -> false) [@warning "-4"]
    | _ -> false) [@warning "-4"] in
  atomic syntax
  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
  || ((match syntax.node with
     | Notated (name, _, { node = Application (_, operand); _ }) ->
         (* Only some kinds of item matter here; any other kind is handled alike. *)
         (match Notation.find session.notation name with
          | Some { Mixfix.pattern = [ Mixfix.Literal _; Argument _ ]; _ } -> atomic operand
          | _ -> false) [@warning "-4"]
     | _ -> false) [@warning "-4"])

(** Freshen pattern binders which would otherwise collide with lexical variables. Guards rename only bindings
    of their own subpattern; a sibling's shadowing must not capture a reference to the outer variable. *)
and hygienic_arm session st ambient pattern body =
  let constructor id =
    Option.is_some
      (Namespace.resolve st.scope
         ~exists:(fun n ->
           Syntax_context.is_constructor session.context n || Option.is_some (visible_alias session st n))
         id)
  in
  let rec names (p : Math_syntax.term) =
    Work_budget.step ();
    (match p.node with
    | Name id -> if constructor id then [] else [ Ident.to_string id ]
    | Variable (n, _) -> [ n ]
    | Application (f, x) -> names f @ names x
    | Notated (_, _, p) | Ascription (p, _) | Pattern_when (p, _) -> names p
    | Pattern_as (p, b) -> b.name :: names p
    | Pattern_or (p, q) -> names p @ names q
    (* Nothing else a pattern may be binds a name. *)
    | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ | Bound _
    | Abstraction _ | Explicit_abstraction _ | Case _ | Choice _ -> [])
  in
  let without ns mapping = List.filter (fun (n, _) -> not (List.mem n ns)) mapping in
  let rec rewrite mapping (tm : Math_syntax.term) =
    Work_budget.step ();
    let node =
      (match tm.node with
      | Name id -> (
          match List.assoc_opt (Ident.to_string id) mapping with
          | Some n -> Math_syntax.Name (Ident.of_string n)
          | None -> tm.node)
      | Variable (n, ty) -> Variable (Option.value ~default:n (List.assoc_opt n mapping), ty)
      | Application (f, x) -> Application (rewrite mapping f, rewrite mapping x)
      | Explicit_abstraction (v, b) ->
          let bound =
            (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
            (match v.node with Variable (n, _) -> [ n ] | Name id -> [ Ident.to_string id ] | _ -> []) [@warning "-4"]
          in
          Explicit_abstraction (v, rewrite (without bound mapping) b)
      | Abstraction (bs, b) ->
          Abstraction (bs, rewrite (without (List.map (fun (b : Math_syntax.binder) -> b.name) bs) mapping) b)
      | Ascription (p, ty) -> Ascription (rewrite mapping p, ty)
      | Notated (n, rs, p) -> Notated (n, rs, rewrite mapping p)
      | Case (scr, arms) ->
          Case
            ( rewrite mapping scr,
              List.map (fun (p, b) -> (rewrite_guards mapping p, rewrite (without (names p) mapping) b)) arms
            )
      | Pattern_or _ | Pattern_as _ | Pattern_when _ -> (rewrite_guards mapping tm).node
      (* Renaming each reading alike keeps them readings of one choice. *)
      | Choice choice -> Choice {choice with readings = List.map (rewrite mapping) choice.readings}
      | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ | Bound _ -> tm.node)
    in
    { tm with node }
  and rewrite_guards mapping (p : Math_syntax.term) =
    let node =
      (match p.node with
      | Pattern_when (q, g) ->
          Math_syntax.Pattern_when (rewrite_guards mapping q, rewrite (without (names q) mapping) g)
      | Pattern_as (q, b) -> Pattern_as (rewrite_guards mapping q, b)
      | Pattern_or (q, r) -> Pattern_or (rewrite_guards mapping q, rewrite_guards mapping r)
      | Application (f, x) -> Application (rewrite_guards mapping f, rewrite_guards mapping x)
      | Notated (n, rs, q) -> Notated (n, rs, rewrite_guards mapping q)
      | Ascription (q, ty) -> Ascription (rewrite_guards mapping q, ty)
      (* A name, a variable or a literal holds no guard; nor does what a
         pattern cannot be, which elaborating it refuses. *)
      | Name _ | Variable _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ | Bound _
      | Abstraction _ | Explicit_abstraction _ | Case _ | Choice _ -> p.node)
    in
    { p with node }
  in
  let renaming = ref [] in
  (* A wildcard binds nothing, so it collides with nothing, not even a
     binder written [_], as a tuple pattern's is: each stays its own. *)
  let renamed n =
    if n = "_" || not (List.mem_assoc n ambient) then n
    else
      match List.assoc_opt n !renaming with
      | Some fresh -> fresh
      | None ->
          let rec choose () =
            let n = !(session.counter) in
            incr session.counter;
            let fresh = "__pattern_bound_" ^ string_of_int n in
            if Hashtbl.mem st.reserved_names fresh then choose () else fresh
          in
          let fresh = choose () in
          renaming := (n, fresh) :: !renaming;
          fresh
  in
  let rec rename (p : Math_syntax.term) =
    Work_budget.step ();
    let node =
      (match p.node with
      | Name id when not (constructor id) -> Math_syntax.Name (Ident.of_string (renamed (Ident.to_string id)))
      | Variable (n, ty) -> Variable (renamed n, ty)
      | Application (f, x) -> Application (rename f, rename x)
      | Notated (n, rs, p) -> Notated (n, rs, rename p)
      | Ascription (p, ty) -> Ascription (rename p, ty)
      | Pattern_or (p, q) -> Pattern_or (rename p, rename q)
      | Pattern_as (p, b) -> Pattern_as (rename p, { b with name = renamed b.name })
      | Pattern_when (p, g) ->
          let bound = names p in
          let p = rename p in
          let local = List.filter (fun (n, _) -> List.mem n bound) !renaming in
          Pattern_when (p, rewrite local g)
      (* A constructor or a literal binds nothing; nor does what a pattern
         cannot be, which elaborating it refuses. *)
      | Name _ | Abbreviation _ | Constant _ | Raw_constant _ | Captured _ | Typed_constant _ | Bound _
      | Abstraction _ | Explicit_abstraction _ | Case _ | Choice _ -> p.node)
    in
    { p with node }
  in
  let pattern = rename pattern in
  (pattern, rewrite !renaming body)

and case_analysis session st range scrutinee arms =
  let scrutinee = elaborate_term session st scrutinee in
  let result = fresh session () in
  let saved_bound = st.bound and saved_frees = st.frees in
  let ambient = ref saved_frees in
  try
    let arms =
      List.map
        (fun (p, b) ->
          let p, b = hygienic_arm session st (saved_bound @ !ambient) p b in
          st.frees <- [];
          st.bound <- saved_bound @ !ambient;
          let p = elaborate_pattern session st (pretype_of scrutinee) p in
          let locals = pattern_bindings session p in
          List.iter
            (fun (name, ty) ->
              if (not (List.mem_assoc name locals)) && not (String.starts_with ~prefix:"_·" name) then
                match List.assoc_opt name !ambient with
                | Some existing -> unify session existing ty
                | None -> ambient := (name, ty) :: !ambient)
            st.frees;
          st.bound <- locals @ saved_bound;
          st.frees <- !ambient;
          let b = elaborate_term session st b in
          unify session result (pretype_of b);
          ambient := st.frees;
          (p, b))
        arms
    in
    st.bound <- saved_bound;
    st.frees <- !ambient;
    Pmatch (scrutinee, arms, result, range)
  with error ->
    st.bound <- saved_bound;
    st.frees <- saved_frees;
    raise error

let elaborate_lhs session st syntax =
  (* Dispatches on a few forms of tree; every other form is handled alike, by the last arm. *)
  let rec arguments acc (syntax : Math_syntax.term) = (match syntax.node with
    | Notated (_, _, inner) -> arguments acc inner
    | Application (head, argument) -> arguments (argument :: acc) head
    | _ -> syntax, acc) [@warning "-4"] in
  let head, arguments = arguments [] syntax in
  let head = elaborate_term session st head in
  st.pattern_variables <- true;
  Fun.protect ~finally:(fun () -> st.pattern_variables <- false) (fun () ->
      List.fold_left (fun head argument -> pcomb session head (elaborate_term session st argument)) head arguments)

(** {2 From pretypes to types, and preterms to terms} *)

(** The user type variables of a preterm, accumulated. *)
let rec preterm_tyvars session pt acc =
  match pt with
  | Pvar (_, ty) | Pconst (_, ty) | Pdict (_, ty, _, _) -> user_tyvars session ty acc
  | Pcomb (f, x, ty) -> preterm_tyvars session x (preterm_tyvars session f (user_tyvars session ty acc))
  | Pabs (v, b) -> preterm_tyvars session b (preterm_tyvars session v acc)
  | Pmatch (s, arms, ty, _) -> List.fold_left (fun acc (p,b) ->
      List.fold_left (fun acc t -> preterm_tyvars session t acc) (preterm_tyvars session b acc) (pattern_terms p))
      (preterm_tyvars session s (user_tyvars session ty acc)) arms

(** Give each use of a constant with declared defaults the default of
    every such type variable that elaboration has left undetermined. This
    happens once the whole fragment has been read and every other
    constraint solved, so a default never overrides what the text
    determines, and it waits for nothing: a default written in variables
    that others' defaults determine shares them, as the widths of a chain
    of concatenations do. *)
let take_type_defaults session pt =
  let table = session.context.type_defaults in
  if not (Type_default.is_empty table) then (
    let rec uses pt acc =
      match pt with
      | Pconst (c, ty) -> (match Type_default.find table c with [] -> acc | defaults -> (c, ty, defaults) :: acc)
      | Pcomb (f, x, _) -> uses f (uses x acc)
      | Pabs (v, b) -> uses v (uses b acc)
      | Pmatch (scrutinee, arms, _, _) -> List.fold_left (fun acc (pattern, body) ->
          List.fold_left (fun acc term -> uses term acc) (uses body acc) (pattern_terms pattern))
          (uses scrutinee acc) arms
      | Pvar _ | Pdict _ -> acc
    in
    let rec assign generic instance acc =
      match generic with
      | Kernel.Type_variable s -> if List.mem_assoc s acc then acc else (s, instance) :: acc
      | Type_application (_, arguments, _) -> (
          match resolve session instance with
          | Ptycon (_, instances) when List.length instances = List.length arguments ->
              List.fold_left2 (fun acc generic instance -> assign generic instance acc) acc arguments instances
          | Utv _ | Stv _ | Ptycon _ -> acc)
    in
    List.iter (fun (c, ty, defaults) ->
        let assignment = assign (constant_type session.signature c) ty [] in
        let rec instantiate = function
          | Kernel.Type_variable s -> (match List.assoc_opt s assignment with Some instance -> instance | None -> fresh session ())
          | Type_application ({name; _}, arguments, _) -> Ptycon (name, List.map instantiate arguments)
        in
        List.iter (fun (default : Type_default.default) ->
            match List.assoc_opt default.variable assignment with
            | Some instance when (match resolve session instance with Stv _ -> true | Utv _ | Ptycon _ -> false) ->
                let value = instantiate default.value in
                if unifies session instance value then begin
                  let written = Printf.sprintf "%s = %s" default.variable (show_pretype session (of_type default.value)) in
                  session.taken_defaults := (value, Printf.sprintf "%s's default %s" (Ident.basename (Ident.of_string c)) written)
                                            :: !(session.taken_defaults)
                end
            | _ -> ())
          defaults)
      (List.rev (uses pt [])))

(* A notation's own bound variables, and a section's, have names no
   source can write (see {!Math_syntax.template_slot}), so that they
   capture nothing written beside them. Once the term is built that work is
   done, and each is renamed to read as a hand-written binder would: a
   template's after its slot, and a section's [x] or, over a function, [f],
   as the first of those not already a name anywhere in its body, so that
   it neither captures a free variable nor shadows a binder within it, and
   a nested section's binders stay apart. *)
let readable_abstraction variable body =
  let {var_name; var_ty; _} = to_variable variable in
  match Math_syntax.template_slot var_name with
  | None -> make_abstraction (variable, body)
  | Some slot ->
      let names = Hashtbl.create 16 in
      let rec collect term = match term with
        | Kernel.Variable {var_name; _} -> Hashtbl.replace names var_name ()
        | Kernel.Constant _ -> ()
        | Kernel.Application (f, x, _) -> collect f; collect x
        | Kernel.Abstraction ({var_name; _}, inner, _) -> Hashtbl.replace names var_name (); collect inner in
      collect body;
      let candidates =
        if var_name = Math_syntax.section_variable then
          if Option.is_some (Syntax.as_function_type var_ty) then ["f"; "g"; "h"] else ["x"; "y"; "z"]
        else [slot] in
      let rec primed name = if Hashtbl.mem names name then primed (name ^ "'") else name in
      let name = match List.find_opt (fun name -> not (Hashtbl.mem names name)) candidates with
        | Some name -> name
        | None -> primed (List.hd candidates) in
      let readable = make_variable (name, var_ty) in
      make_abstraction (readable, substitute [readable, to_variable variable] body)

(** The term denoted by a solved preterm, built with the kernel's checked
    constructors, with every dictionary the source left implicit resolved.

    Resolution waits until here because it needs types rather than
    pretypes, and because a class parameter is often not determined until
    the last clause of a declaration has been read. A reading that is only
    being scored for ambiguity is elaborated [~lenient], where an
    unresolved constraint becomes a placeholder rather than an error: the
    key must still tell two readings apart, and the reading that is finally
    chosen is converted again, strictly. A constraint no instance can meet
    at any type the reading may yet settle, such as an absolute value of a
    set, or an order at a fixed type variable that no dictionary in scope
    orders, is an error even then: that reading is ill-typed, and the
    readings that remain decide. *)
(* No name the surface language reads begins with this: the placeholder of
   a dictionary only an instance no import makes visible could supply. *)
let hidden_placeholder = "?\u{00B7}hidden_"

let rests_on_hidden tm =
  List.exists (fun v -> String.starts_with ~prefix:hidden_placeholder (fst (Syntax.destruct_variable v))) (free_variables tm)

let rec to_term session ?(lenient = false) ?(defaults = true) ?(abbreviated = false) ?state name pt =
  if defaults then take_type_defaults session pt;
  let dictionary class_ ty bound range =
    let target = to_type session name ty in
    let scope = match state with None -> bound | Some st -> bound @ st.frees in
    let scope = List.map (fun (variable, ty) -> (variable, to_type session name ty)) scope in
    let undetermined = match resolve session ty with
      | Ptycon (_, [argument]) -> (match resolve session argument with Stv _ -> true | Utv _ | Ptycon _ -> false)
      | Utv _ | Stv _ | Ptycon _ -> false in
    let basename = Ident.basename (Ident.of_string class_) in
    let unresolved (satisfiability : Dictionary.satisfiability) message =
      match satisfiability with
      | Visible when lenient -> make_variable ("?" ^ basename, target)
      | Hidden_only when lenient -> make_variable (hidden_placeholder ^ basename, target)
      | Visible | Hidden_only | Impossible -> raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_dictionary
        ~phase:Diagnostic.Elaboration range message)) in
    let undetermined_message = "the type at which " ^ basename ^ " is needed is undetermined; annotate it" in
    (* The defaults whose types still hold one of the variables this
       dictionary's type is open in, which is what they left undetermined. *)
    let leaving () =
      let rec open_in ty acc = match resolve session ty with
        | Stv n -> if List.mem n acc then acc else n :: acc
        | Utv _ -> acc
        | Ptycon (_, arguments) -> List.fold_left (fun acc ty -> open_in ty acc) acc arguments in
      let wanted = open_in ty [] in
      List.filter_map (fun (value, written) ->
          if List.exists (fun n -> List.mem n wanted) (open_in value []) then Some written else None) !(session.taken_defaults)
      |> List.sort_uniq String.compare in
    let explained message taken =
      if taken = [] || lenient then unresolved Visible message
      else
        raise (Rejected {(Diagnostic.error ~code:Diagnostic.Elaboration_dictionary ~phase:Diagnostic.Elaboration range message)
                         with details = List.map (fun written ->
                             Diagnostic.Explanation (written ^ " was taken, and leaves this type undetermined")) taken}) in
    if undetermined then explained undetermined_message (leaving ())
    else
      let coherent_parents = Option.fold ~none:false ~some:(fun st -> st.coherent_parents) state in
      match Dictionary.resolve ~coherent_parents session.context ~scope target with
      | Ok dictionary -> dictionary
      | Error message -> (
          match leaving () with
          | [] -> unresolved (Dictionary.satisfiable ~determined:(determined session ty) session.context ~scope target) message
          | taken -> explained undetermined_message taken) in
  let rec go pt =
    match pt with
    | Pvar (x, ty) -> make_variable (x, to_type session name ty)
    | Pconst (c, ty) -> Kernel.make_constant_at_type session.signature (c, to_type session name ty)
    | Pcomb (f, x, _) -> make_application (go f, go x)
    | Pabs (v, b) -> readable_abstraction (go v) (go b)
    | Pdict (class_, ty, bound, range) -> dictionary class_ ty bound range
    | Pmatch (scrutinee, arms, ty, range) ->
        let scrutinee=go scrutinee in
        let clauses=List.map (fun(p,b) -> {Match_spec.arguments=[to_pattern session ~lenient ~defaults:false ?state name p];guard=None;body=go b}) arms in
        let fixed=List.concat_map (fun (c:Match_spec.clause) ->
            let bound=List.map make_variable (List.concat_map Match_spec.variables c.arguments) in
            List.filter (fun v -> not(List.exists (fun b -> Kernel.term_equal v b) bound))
              (Kernel.free_variables_of_list(c.body::List.concat_map Match_spec.terms c.arguments))) clauses in
        let spec={Match_spec.name=Ident.of_string "__case";signature=Syntax.make_function_type(type_of scrutinee,to_type session name ty);clauses;context=[]} in
        (* A case analysis that covers too little or too much is refused
           at its case expression. *)
        located range (fun () ->
            let compiled=Match_tree.compile_match session.context ~fixed ~cancelled:session.cancelled ~case_expression:true ~prefix:0 spec in
            let body=Match_tree.term_of_syntax session.context compiled.result (fun i -> compiled.leaves.(i).body) compiled.tree in
            substitute [scrutinee,to_variable (List.hd compiled.columns)] body)
  in
  (* Each occurrence in the source is built afresh, as each character of
     each string literal is; shared, the copies are one node each, which
     the kernel's and the conversions' traversals by node visit once. *)
  let term = Term_sharing.term (Term_sharing.create ()) (go pt) in
  match state with
  | None -> term
  | Some st ->
      (* A term to display keeps the variables of a proof's abbreviations. *)
      let aliases = if abbreviated then List.filter (fun alias -> not alias.contracted) st.named_aliases else st.named_aliases in
      let abbreviations = if abbreviated then [] else List.map (fun (_, (placeholder, value)) -> value, to_variable placeholder) st.abbreviations in
      let named = List.map (fun alias ->
          let types = List.map (fun (ty, inferred) -> to_type session name inferred, to_type_variable ty) alias.types in
          let value = instantiate types alias.value in
          let value = substitute (List.map (fun (hole, ty, bound, range) ->
              match resolve session ty with
              | Ptycon (class_, _) -> dictionary class_ ty bound range, to_variable (instantiate types hole)
              | Utv _ | Stv _ -> Internal_error.violated "a dictionary hole has no class type") alias.holes) value in
          value, to_variable (make_variable (alias.placeholder, type_of value))) aliases in
      (* An abbreviation applied to arguments is expanded and the redexes
         that expansion forms are contracted, as Isabelle expands [?R n e]:
         a fact stated through [?R] then has the same form as one stated
         without it, or as a lemma instantiated with its value. Redexes the
         text writes itself are kept. *)
      let abstraction value = match value with
        | Kernel.Abstraction _ -> Some value | Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ -> None in
      let values = List.filter_map (fun (value, _) -> abstraction value) abbreviations
                   @ List.concat (List.map2 (fun alias (value, _) -> if alias.contracted then Option.to_list (abstraction value) else [])
                                    aliases named) in
      let rec contract f = function
        | [] -> f
        | argument :: rest as arguments -> (match f with
            | Kernel.Abstraction (variable, body, _) -> contract (substitute [argument, variable] body) rest
            | Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ -> Syntax.make_applications (f, arguments)) in
      (* Substitution avoids capture; the redexes it forms are then those
         whose head is an abbreviation's value. *)
      let rec expand t = match t with
        | Kernel.Variable _ | Kernel.Constant _ -> t
        | Kernel.Abstraction (variable, body, _) -> make_abstraction (var_term variable, expand body)
        | Kernel.Application _ ->
            let head, arguments = Syntax.strip_applications t in
            let arguments = List.map expand arguments in
            if List.exists (Kernel.alpha_equal head) values then contract head arguments
            else Syntax.make_applications (expand head, arguments) in
      let substituted = substitute (named @ abbreviations) term in
      if values = [] then substituted else expand substituted

and to_pattern session ?(lenient = false) ?(defaults = true) ?state name pp =
  let go = to_term session ~lenient ~defaults ?state name in
  let rec pattern = function
    | PPvariable v -> Match_spec.Variable (Syntax.destruct_variable (go v))
    | PPconstructor (c, ps) -> Match_spec.Constructor (go c, List.map pattern ps)
    | PPor (p, q) -> Match_spec.Or (pattern p, pattern q)
    | PPas (p, v) -> Match_spec.As (pattern p, Syntax.destruct_variable (go v))
    | PPwhen (p, g) -> Match_spec.When (pattern p, go g)
    | PPliteral literal -> Match_spec.Literal (go literal)
    | PPalias (alias, types, ps) ->
        let template =
          Match_spec.map_types (List.map (fun (ty, t) -> (to_type session name t, to_type_variable ty)) types) alias.pattern
        in
        let actuals = List.map pattern ps in
        let variables = Match_spec.all_variables template |> List.sort_uniq compare in
        let renaming =
          List.mapi
            (fun i v ->
              let n = !(session.counter) in
              incr session.counter;
              (make_variable (Printf.sprintf "_·alias%d_%d" n i, snd v), to_variable (make_variable v)))
            variables
        in
        let fresh v =
          List.find_map
            (fun (a, b) -> if Kernel.term_equal (var_term b) (make_variable v) then Some (Syntax.destruct_variable a) else None)
            renaming
          |> Option.get
        in
        let actual v =
          List.find_index (fun (n, _) -> n = fst v) alias.parameters |> Option.map (List.nth actuals)
        in
        let expanded = ref 0 in
        let rec expand p =
          Work_budget.step ();
          incr expanded;
          if !expanded > Math_syntax.max_expansion then
            Search_control.exceeded "pattern alias expansion exceeds the syntax budget";
          match p with
          | Match_spec.Variable v -> (
              match actual v with
              | Some p -> Match_spec.As (p, fresh v)
              | None -> Match_spec.Variable (fresh v))
          | Constructor (c, ps) -> Constructor (c, List.map expand ps)
          | And (p, q) -> And (expand p, expand q)
          | Or (p, q) -> Or (expand p, expand q)
          | As (p, v) -> (
              let p = Match_spec.As (expand p, fresh v) in
              match actual v with Some q -> Match_spec.And (p, q) | None -> p)
          | When (p, g) -> When (expand p, substitute renaming g)
          | Literal literal -> Literal literal
        in
        expand template
  in
  pattern pp

(* A written application is converted strictly, at the types the reading
   settled: a dictionary it cannot resolve leaves no term to display. A type
   the reading leaves open is named apart from every type variable the term,
   the variables in scope and the context fix, so that a text read in the
   term's place which leaves open a type the source wrote, as a binder
   written without its ascription does, converts to a term at a type of its
   own and is never taken for the term written. *)
let () =
  written_term := fun session st ~abbreviated value ->
    let in_scope = List.fold_left (fun used (_, ty) -> user_tyvars session ty used) [] (st.frees @ st.bound) in
    let used = preterm_tyvars session value (List.map Syntax.destruct_type_variable st.fixed_types @ in_scope) in
    match to_term session ~defaults:false ~abbreviated ~state:st (namer session used) value with
    | term -> Some term
    | exception (Rejected _ | Diagnostic.Rejected _ | Refusal.Refused _) -> None

let abbreviation_types session st = List.fold_left (fun used (_, (_, value)) ->
    List.fold_left (fun used ty -> user_tyvars session (of_type ty) used) used (term_type_variables value)) [] st.abbreviations
  |> fun used -> List.fold_left (fun used alias ->
      List.fold_left (fun used (_, ty) -> user_tyvars session ty used) used alias.types) used st.named_aliases

(** A declaration cursor retains ranges into its immutable source. *)
let state_of session ?(scope = Namespace.empty) ?(pending = []) ?(abbreviations = []) ?(avoid = []) ?(assumptions = []) ?(documentation = false) ?lexed input =
  session.display_scope := scope;
  let lexed = match lexed with
    | None -> lex ~documentation ~cancelled:session.cancelled ~scope session.notation input
    | Some lexed ->
        (* A command lexed once, with its documentation gathered, is read
           by a reader that may admit none, as lexing it afresh would. *)
        (match lexed.blocks with
         | (_, block) :: _ when not documentation ->
             raise (Lexer.Error (Diagnostic.error ~code:Diagnostic.Lex_documentation ~phase:Diagnostic.Lexing
                                   (Documentation.span block) Lexer.stray_documentation))
         | _ -> ());
        lexed in
  let names = Hashtbl.create 32 in
  Array.iteri (fun index _ -> match word_or_string_text (view lexed index) with
      | Some name -> Hashtbl.replace names name ()
      | _ -> ()) lexed.tokens;
  List.iter (fun v -> Hashtbl.replace names (fst (Syntax.destruct_variable v)) ())
    (avoid @ free_variables_of_list (List.map snd abbreviations) @ (table_avoidance session.context).variables);
  let aliases = Hashtbl.create 8 in
  let abbreviations = List.mapi (fun index (alias, value) ->
      if Hashtbl.mem aliases alias then invalid_arg ("duplicate term abbreviation " ^ alias);
      Hashtbl.add aliases alias ();
      if not (Signature.admits_term session.signature value) then invalid_arg "term abbreviation belongs to a different signature";
      let rec fresh index =
        let name = "__proof_abbreviation_" ^ string_of_int index in
        if Hashtbl.mem names name then fresh (index + 1) else name in
      let name = fresh index in
      Hashtbl.add names name ();
      alias, (make_variable (name, type_of value), value)) abbreviations in
  { source = input.Source.source; lexed; members = []; claimed_blocks = [];
    consumed = 0; frees = []; bound = []; coherent_parents = false; pending; scope;
    declaring_type = []; declaring_member = None; nonuniform = false; type_parameters = None; defining = []; recursive_calls = None; pattern_variables = false; patterned = []; abbreviations;
    fixed_types = List.concat_map (fun v -> type_variables (type_of v)) avoid
                  @ List.concat_map term_type_variables assumptions
                  @ List.concat_map (fun (alias, (_, value)) -> if alias = "thesis" || alias = "case" then term_type_variables value else [])
                    abbreviations;
    named_aliases = []; alias_count = 0; reserved_names = names; spans = Hashtbl.create 8;
    delimiters = Hashtbl.create 8; shared = [] }

let fragment st first =
  if first = st.consumed then Refusal.refuse "expected mathematical content";
  Source.range st.source (location st first).start (location st (st.consumed - 1)).stop

(** The spelling of the token at an index, which brackets and term
    constructs are recognised by. *)
let spelling st i = match token_at st i with
  | Eof -> None
  | Ident s | Sym s | Tyvar_tok s -> Some s
  | Quoted _ -> Some "\""

(** Consume the tokens up to the first index at which [stop] holds outside
    brackets and term constructs, as {!Fragment.scan} finds it; [~arms]
    says whether the index lies among the arms of a case expression. A
    bracket left open is reported where it opens. [take_until st stops]
    stops at one of [stops], where a bar is no stop among the arms of a
    case expression. *)
let delimited st first stop (range : Source.range) = Hashtbl.replace st.delimiters (range.start, range.stop) (first, stop)

let take_to session st stop =
  let first = st.consumed in
  (match Fragment.scan ~cancelled:session.cancelled ~spelling:(spelling st) ~stop first with
   | Stopped e -> st.consumed <- e; if e > first then delimited st first stop (fragment st first)
   | Unclosed {opener; closing; stop} ->
       st.consumed <- opener;
       Refusal.refuse (Syntax_error.unclosed ~opening:(Option.get (spelling st opener)) ~expected:(Syntax_error.quoted closing)
                   ~found:(if stop < Array.length st.lexed.tokens then Some st.lexed.tokens.(stop) else None))
   | Unexpected e ->
       st.consumed <- e;
       Refusal.refuse (Syntax_error.unexpected (Option.get (spelling st e))));
  fragment st first

let take_until session st stops =
  take_to session st (fun ~arms i -> let token = token_at st i in List.mem token stops && not (arms && token = Sym "|"))
