[@@@warning "+4"]

(** Editor searches over the facts visible at a proof observation; they
    retain no effects in the document or its fact table. *)
open Graded
open Graded_wire.Json

(* A missing string parameter reads as empty. *)
let string name params = Option.fold ~none:"" ~some:as_string (member_opt name params)

let selected ?control view cursor params = Queries.selected_snapshot ?control
    ?observation:(Option.map as_integer (member_opt "observation" params)) view cursor

(* Rendered statements and conclusion sizes of imported facts, both keyed by
   fact name and member index. *)
type tables = {
  table : (string * int, string) Hashtbl.t;
  sizes : (string * int, int) Hashtbl.t;
  facts : Theory.fact list;
  mutable bytes : int;
}

type renderings = {
  lock : Mutex.t;
  mutable entries : (Theory.t Weak.t * (Theory.t, tables) Ephemeron.K1.t) list;
}

let renderings () = {lock = Mutex.create (); entries = []}

let clear cache = Mutex.protect cache.lock (fun () ->
    let removed = List.length cache.entries in
    cache.entries <- [];
    removed)

let tables cache theory =
  let find () = List.find_map (fun (_, entry) -> Ephemeron.K1.query entry theory) cache.entries in
  match Mutex.protect cache.lock find with
  | Some tables -> tables
  | None ->
      (* A rule set is listed with the facts, as the fact of its members a
         citation of it reads. *)
      let facts = Theory.facts theory @ Theory.rule_sets theory in
      Mutex.protect cache.lock (fun () -> match find () with
          | Some tables -> tables
          | None ->
              let tables = {table = Hashtbl.create 256; sizes = Hashtbl.create 256; facts; bytes = 0} in
              let key = Weak.create 1 in Weak.set key 0 (Some theory);
              let entry = Ephemeron.K1.make theory tables in
              let live = List.filter (fun (key, _) -> Weak.check key 0) cache.entries in
              cache.entries <- (key, entry) :: List.filteri (fun index _ -> index < 3) live;
              tables)

exception Cancelled

let default_work = 20_000

(* Count only as far as the remaining budget permits. A full count is a
   function of the statement alone; a partial one is never cached. *)
let term_size ~poll ~limit term =
  let rec size total = function
    | [] -> Some total
    | _ :: _ when total >= limit -> None
    | term :: rest ->
        poll ();
        if Syntax.is_application term then
          let f, x = Syntax.destruct_application term in size (total + 1) (f :: x :: rest)
        else if Syntax.is_abstraction term then
          size (total + 1) (snd (Syntax.destruct_abstraction term) :: rest)
        else size (total + 1) rest in
  size 0 [term]

type candidate = {name : string; index : int; members : int; theorem : Kernel.thm; origins : Source.range list; local : bool}

type grades = Labels | Details

type query = {
  text : string;
  pattern : Source.t option;
  compatible_only : bool;
  names_only : bool;
  offset : int;
  limit : int;
  grades : grades;
  locate : Source.range -> Graded_wire.Json.t option;
}

let default_query = {text = ""; pattern = None; compatible_only = false; names_only = false; offset = 0; limit = 100;
                     grades = Details; locate = (fun range -> Some (Lsp_json.location range))}

let query_of_json params =
  let pattern = match string "pattern" params with
    | "" -> None
    | text -> Some (Source.make ~uri:"graded-search:/pattern" ~version:0 text) in
  {default_query with text = string "query" params; pattern;
                      compatible_only = member_opt "compatibleOnly" params = Some (Bool true);
                      names_only = member_opt "namesOnly" params = Some (Bool true)}

let maximum_text = 4096

(* The request's own text is refused at the member that carries it. *)
let bounded argument text =
  if String.length text > maximum_text then
    raise (Schema {path = [argument]; message = Printf.sprintf "longer than %d bytes" maximum_text})

let pattern_syntax =
  "A conclusion pattern is a proposition. A free name in it that is not a variable of the goal matches any term, \
   while ?name stands for a term abbreviation in scope; annotate a name whose type the pattern leaves undetermined, \
   as in (x : nat)."

let search_context ?(cancelled = fun () -> false) ?(work = default_work) renderings display
    ~theory ~abbreviations ~fixed ~goal ~local (request : query) =
  if request.offset < 0 then invalid_arg "The search offset is negative.";
  if request.limit < 1 || request.limit > 100 then invalid_arg "The search limit is not from 1 to 100.";
  if work < 0 then invalid_arg "The search work limit is negative.";
  let options = {(Printer.options (Theory.syntax theory)) with margin = 1_000_000} in
  let render = Printer.string_of_term_in options (Theory.scope theory) in
  (* Rendered statements depend only on the lexical theory, so repeated
     searches in one context reuse them. *)
  let tables = tables renderings theory in
  let query = request.text in
  bounded "query" query;
  let words = String.split_on_char ' ' (String.lowercase_ascii query) |> List.filter ((<>) "") in
  let pattern = Option.map (fun source ->
      bounded "pattern" (Source.text source);
      match Parser.parse_prop_range ~fixed ~abbreviations (Theory.syntax theory) ~scope:(Theory.scope theory) (Source.whole source) with
      | Ok term -> term
      | Error diagnostic ->
          raise (Diagnostic.Rejected {diagnostic with details = diagnostic.details @ [Diagnostic.Explanation pattern_syntax]}))
      request.pattern in
  let compatible_only = request.compatible_only and names_only = request.names_only in
  let dictionaries = Simp.dictionaries (Theory.fact_simplifier theory) in
  (* Visit immutable facts directly. A page must not allocate a candidate,
     admitted and match list for every theorem in the workspace. *)
  let each visit =
    let members name theorems origins local =
      let members = List.length theorems in
      List.iteri (fun index theorem -> visit {name; index; members; theorem; origins; local}) theorems in
    List.iter (fun (name, theorems) -> members name theorems [] true) local;
    List.iter (fun fact ->
        let name = Ident.to_string fact.Theory.name in
        if not (List.mem_assoc name local) then members name fact.theorems fact.origins false) tables.facts in
  (* Cancellation is external and reported as such; it never turns into a
     shorter answer. *)
  let polls = ref 0 in
  let poll () = incr polls; if !polls land 63 = 1 && cancelled () then raise Cancelled in
  let cached table c compute =
    if c.local then compute () else
      match Mutex.protect renderings.lock (fun () -> Hashtbl.find_opt table (c.name, c.index)) with
      | Some value -> value
      | None ->
          let value = compute () in
          Mutex.protect renderings.lock (fun () ->
              if String.length value <= 8 * 1024 * 1024 - tables.bytes then (
                if not (Hashtbl.mem table (c.name, c.index)) then tables.bytes <- tables.bytes + String.length value;
                Hashtbl.replace table (c.name, c.index) value));
          value in
  let statement c = cached tables.table c (fun () -> render (Kernel.conclusion c.theorem)) in
  let compatible c = Option.map (fun goal -> World.leq (Kernel.grade c.theorem) goal.Tactics.bound) goal in
  (* Cheap tests come first and cover every visible fact: the grade and the
     conclusion pattern need no rendering, and neither does the name. *)
  let admissible c =
    poll ();
    (not compatible_only || compatible c = Some true) && (match pattern with None -> true | Some pattern ->
        (try ignore (Dictionary_matching.term_match ~dictionaries fixed pattern (snd (Syntax.strip_forall (Kernel.conclusion c.theorem)))); true
         with Failure _ | Kernel.Refused _ | Refusal.Refused _ ->
           (* A concrete query can also be an instance of a polymorphic
              class law. Freshen its quantified parameters before matching
              towards the query; hypotheses and contextual types stay rigid.
              This is candidate retrieval, never evidence of applicability. *)
           let _, instance = Logic.specialise_all_variables fixed c.theorem in
           try ignore (Dictionary_matching.term_match ~dictionaries ~fixed:(Rewrite.hypothesis_types c.theorem)
               (Kernel.context c.theorem @ Kernel.free_variables_of_list (Kernel.hypotheses c.theorem)) (Kernel.conclusion instance) pattern); true
           with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> false)) in
  let named c = List.for_all (Text.contains (String.lowercase_ascii c.name)) words in
  let last = if request.offset > max_int - request.limit then max_int else request.offset + request.limit in
  let count = ref 0 and page = ref [] in
  let accept c =
    if !count >= request.offset && !count < last then page := c :: !page;
    incr count in
  each (fun c -> poll (); if named c && admissible c then accept c);
  (* Name matches precede statement matches. The second pass counts all
     admissible unnamed facts but renders only within the work allowance. *)
  let size c remaining =
    let compute () = term_size ~poll ~limit:remaining (Kernel.conclusion c.theorem) in
    if c.local then compute () else
      match Mutex.protect renderings.lock (fun () -> Hashtbl.find_opt tables.sizes (c.name, c.index)) with
      | Some count -> if count <= remaining then Some count else None
      | None -> Option.map (fun count ->
          Mutex.protect renderings.lock (fun () ->
              if Hashtbl.length tables.sizes < 16384 then Hashtbl.replace tables.sizes (c.name, c.index) count);
          count) (compute ()) in
  let spent = ref 0 and examined = ref 0 and unnamed = ref 0 and stopped = ref false in
  if not names_only then each (fun c ->
      poll ();
      if not (named c) && admissible c then (
        incr unnamed;
        if not !stopped then match size c (work - !spent) with
          | None -> stopped := true
          | Some cost ->
              spent := !spent + cost;
              incr examined;
              let text = String.lowercase_ascii c.name ^ " " ^ String.lowercase_ascii (statement c) in
              if List.for_all (Text.contains text) words then accept c));
  let complete = !examined = !unnamed in
  let count = !count and page = List.rev !page in
  let item c = Object [
      "name", String c.name; "local", Bool c.local;
      "reference", String (if c.members = 1 then c.name else c.name ^ "(" ^ string_of_int (c.index + 1) ^ ")");
      "statement", (match display with
          | Queries.Plain -> String (statement c)
          | Annotated -> Query_result.rendered_json (Queries.displayed_term Annotated theory (Kernel.conclusion c.theorem)));
      "grade", (match request.grades with
          | Details -> Query_result.grade_json (Kernel.grade c.theorem)
          | Labels -> String (World_name.name (Kernel.grade c.theorem)));
      "hypotheses", Array (List.map (fun hypothesis -> Query_result.rendered_json (Queries.displayed_term display theory hypothesis)) (Kernel.hypotheses c.theorem));
      "compatible", (match compatible c with None -> Null | Some b -> Bool b);
      "locations", Array (List.filter_map request.locate c.origins)] in
  let fields = ["items", Array (List.map item page);
                "total", integer count; "truncated", Bool (count > last || not complete);
                "complete", Bool complete]
               @ (if count > last then ["nextOffset", integer last] else []) in
  Object (if complete then fields else
      ("message", String (Printf.sprintf "Every fact was searched by name, but the search reached its work limit after \
                                          searching the statements of %d of %d facts. Refine the query or pattern, \
                                          or ask for compatible facts only, to search every statement."
                            !examined !unnamed)) :: fields)

let search ?control ?cancelled ?work renderings view cursor params =
  let snapshot = selected ?control view cursor params in
  let theory, abbreviations, fixed = match snapshot with
    | Some {context = Some context; goals; _} -> context.language, context.term_bindings,
        (match goals with goal :: _ -> goal.Tactics.ctx | [] -> context.variables)
    | _ -> Queries.context ?control view cursor, [], [] in
  let goal = match snapshot with Some {goals = goal :: _; _} -> Some goal | _ -> None in
  let _, local = Queries.local_context snapshot in
  search_context ?cancelled ?work renderings Annotated ~theory ~abbreviations ~fixed ~goal ~local (query_of_json params)
