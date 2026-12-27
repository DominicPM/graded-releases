[@@@warning "+4"]

(** Declaration popups; see the interface. *)
open Graded

module View = Theory.Presentation

type site = {
  index : Entity_index.t;
  base : Theory.t;
  tagged : Tag_index.t;
  lock : Mutex.t;
  scopes : Entity_scope.t;
  cited : (string, Documentation.entity * Theory_name.t * View.t option) Hashtbl.t;
  (** Each declaration a page links that no theory owns, by key, with the
      first, by name, of the theories whose pages link it and its scope, if
      the declaration can be displayed in no other. *)
  store : Documentation_snapshot.Bodies.writer;
  notations : (string * int * int, Documentation_snapshot.Bodies.body) Hashtbl.t;
  (** Where each notation declaration as its theory's cards wrote it is in
      [store], by its source range: an interpretation copies a notation with
      the range of the declaration it copies, which its card shows. Few are
      ever shown so, so none is kept in memory. *)
}

let site index ~base ~tags ~store ~scopes =
  {index; base; tagged = tags; scopes; lock = Mutex.create (); cited = Hashtbl.create 64; store; notations = Hashtbl.create 256}

let range_key (range : Source.range) = Source.uri range.source, range.start, range.stop

let unowned site entity = Option.is_none (Entity_index.owner site.index entity)

(* Whether a card is displayed in the citing theory's scope when no other
   serves: the declaration has a home no scope serves, and neither the
   logic nor the bootstrap supplies it. *)
let displayed_where_cited site entity =
  Option.is_none (Entity_scope.home site.scopes site.index entity)
  && (Option.is_some (Entity_index.command site.index entity)
      || Option.is_none (Foundation.provenance ~base:site.base entity))

(* A card displayed where it is cited reads only its own fact of the
   citing theory's scope ({!build}), so the scope kept for it holds that
   fact alone: a theory's whole fact table holds every theorem of its
   ancestry, which nothing else keeps once the theory is frozen. *)
let note site ~fallback (entity : Documentation.entity) =
  let key = Entity_index.key entity and name = View.name fallback in
  Mutex.protect site.lock (fun () ->
      match Hashtbl.find_opt site.cited key with
      | Some (_, kept, _) when String.compare (Theory_name.to_string kept) (Theory_name.to_string name) <= 0 -> ()
      | Some _ | None ->
          let displayed = if not (displayed_where_cited site entity) then None
            else Some (View.only_facts (fun fact -> entity.kind = Fact && Ident.equal fact entity.name) fallback) in
          Hashtbl.replace site.cited key (entity, name, displayed))

let cite site ~fallback entity = if unowned site entity then note site ~fallback entity

let keep_notation site key html =
  if not (Mutex.protect site.lock (fun () -> Hashtbl.mem site.notations key)) then begin
    let body = Documentation_snapshot.Bodies.add site.store (Html.to_string html) in
    Mutex.protect site.lock (fun () -> Hashtbl.replace site.notations key body)
  end

(* Documentation by identity: the same text shown on a theory's page, in a
   card and in search is one value. *)
module Parsed = Hashtbl.Make (struct
    type t = Documentation.t
    let equal = ( == )
    let hash = Hashtbl.hash
  end)

type t = {
  site : site;
  theory : View.t;
  owner : Theory_name.t;
  commands : Theory_syntax.command array;
  (** The owner's commands, from which its own cards are written; none
      where cards are only displayed in a theory's scope. *)
  source : Source.range -> Html.t option;
  mixfixes : Mixfix.t list Lazy.t;
  described : (string, Graded_editor.Entity_signature.part list option) Hashtbl.t;
  parsed : Cmarkit.Doc.t Parsed.t;  (** Each documentation shown, parsed once. *)
  mutable cited_here : Documentation.entity list;
  (** What these cards' pages noted for {!cited}, newest first. *)
  mutable notations_here : ((string * int * int) * Html.t) list;
  (** The notation declarations these cards wrote, newest first. *)
}

let scoped site ~owner ~commands ~source theory =
  {site; theory; owner; commands; source;
   mixfixes = lazy (Notation.mixfixes (View.syntax theory).notation @ View.bundle_notations theory);
   described = Hashtbl.create 256; parsed = Parsed.create 256; cited_here = []; notations_here = []}

let create site owner (checked : Theory_document.Presentation.t) ~source =
  scoped site ~owner ~commands:(Array.of_list checked.document.commands) ~source (View.of_theory checked.theory)

let index cards = cards.site.index

let tags cards = cards.site.tagged

let cites cards entity =
  if unowned cards.site entity then begin
    cards.cited_here <- entity :: cards.cited_here;
    note cards.site ~fallback:cards.theory entity
  end

type contribution = {
  cited : Documentation.entity list;
  notations : ((string * int * int) * Html.t) list;
}

let contribution cards = {
  cited = List.sort_uniq Documentation.compare_entity cards.cited_here;
  notations = List.sort_uniq compare cards.notations_here}

let contribute site fallback contribution =
  List.iter (fun entity -> cite site ~fallback entity) contribution.cited;
  List.iter (fun (key, html) -> keep_notation site key html) contribution.notations

let parsed cards documentation =
  match Parsed.find_opt cards.parsed documentation with
  | Some doc -> doc
  | None ->
      let doc = Documentation.parse documentation in
      Parsed.add cards.parsed documentation doc;
      doc

(* A declaration's signature is printed once in a theory's job, however
   many of its card, statement and search row show it: printing reads every
   display back through the parser to check that it is faithful, which is
   the costliest step of writing a site. *)
let describe cards entity =
  let key = Entity_index.key entity in
  match Hashtbl.find_opt cards.described key with
  | Some parts -> parts
  | None ->
      (* A display may repeatedly parse an ambiguous rendering. The source
         and the declaration's own page are already available, so keep a
         single signature from holding up the rest of the site. Printing is
         uncharged by the proof engine, but still polls its observers. *)
      let exception Display_limit in
      let cadence = 256 and limit = 65_536 in
      let remaining = ref limit in
      let observe () =
        remaining := !remaining - cadence;
        if !remaining <= 0 then raise Display_limit in
      let parts =
        match Work_budget.with_limit ~steps:limit ~poll_every:cadence ~observe ~poll:ignore
            (fun () -> Graded_editor.Entity_signature.describe_view cards.theory entity) with
        | parts -> parts
        | exception (Display_limit | Work_budget.Exhausted) ->
            Some [Graded_editor.Entity_signature.Text
                    (Ident.to_string entity.name ^ "\n// Elaborated signature omitted. See the source declaration.")] in
      Hashtbl.add cards.described key parts;
      parts

(* Links inside a card lead on, but open no popups of their own. *)
let linker cards : Documentation_html.linker =
  {href = Entity_index.href cards.site.index; referenced = ignore; popups = false; deferred = true}

let keyword cards entity = View.keyword cards.theory entity

let fact_grades_with (find : Ident.t -> Theory.fact option) (entity : Documentation.entity) =
  (* Only a fact has grades. *)
  match[@warning "-4"] entity.kind with
  | Fact ->
      (match find entity.name with
       | Some fact -> List.fold_left (fun grades theorem ->
           let grade = Kernel.grade theorem in
           if List.exists (World.equal grade) grades then grades else grades @ [grade]) [] fact.theorems
       | None -> [])
  | _ -> []

let fact_grades theory = fact_grades_with (Theory.find_fact theory)
let grades cards = fact_grades_with (View.find_fact cards.theory)

let signature cards parts =
  let type_entity = Entity_index.type_entity cards.site.index in
  let constructor = Datatype_registry.is_constructor (View.syntax cards.theory).datatypes in
  Html.concat (List.map (function
      | Graded_editor.Entity_signature.Text text -> Html.text text
      | Grade world -> Html.(markup "  " ++ Grades.badge world)
      | Display (text, occurrences) ->
          Source_html.all (Source_html.display
            ~alias_expansion:(fun name arguments -> Option.map fst
              (Graded_editor.Entity_signature.alias_expansion_view cards.theory name arguments)) ~type_entity ~constructor (text, occurrences)) (linker cards)) parts)

let link cards entity text = match Option.bind entity (Entity_index.href cards.site.index) with
  | Some href -> Html.element "a" ~attributes:["href", href] (Html.text text)
  | None -> Html.text text

(* A notation's declaration as written, where a page has it; one a theory's
   own cards write is kept for the copies interpretations make of it. *)
let written_notation cards range =
  let written = cards.source range in
  Option.iter (fun html ->
      cards.notations_here <- (range_key range, html) :: cards.notations_here;
      keep_notation cards.site (range_key range) html) written;
  written

(* A notation shows its declaration as written and the declarations it
   expands to. *)
let notation cards (entity : Documentation.entity) =
  match Pattern_alias.find (Ident.to_string entity.name) (View.syntax cards.theory).patterns with
  | Some alias -> written_notation cards alias.range, Html.empty
  | None ->
  let declaration = match List.find_opt (fun (mixfix : Mixfix.t) -> Ident.equal mixfix.name entity.name)
                            (Lazy.force cards.mixfixes) with
    | Some notation -> Some notation
    | None -> Notation.find (View.syntax cards.theory).notation (Ident.to_string entity.name) in
  match declaration with
  | None -> None, Html.empty
  | Some mixfix ->
      let expands = List.map (fun name -> link cards (Entity_index.entity Constant name) name) (Mixfix.constants mixfix)
                    @ List.map (fun (name, _) -> link cards (Entity_index.type_entity cards.site.index name) name)
                        (Mixfix.type_constructors mixfix) in
      Option.bind mixfix.origin (written_notation cards),
      if expands = [] then Html.empty
      else Html.(element "div" ~attributes:["class", "expands"] (text "for " ++ concat ~separator:(text ", ") expands))

let shown cards (entity : Documentation.entity) =
  match describe cards entity with
  | Some parts -> signature cards parts
  | None -> Html.text (Ident.to_string entity.name)

(* Where a declaration comes from: the theory whose command declares it;
   the logic itself; the prover's bootstrap, with the theory whose names it
   supplies the declaration under, if that is one of the pages; or nowhere
   the site can say, which is a fault of the site. *)
type origin = Declared of Theory_name.t | Logic | Bootstrap of Theory_name.t option | Unattributed

let origin site (entity : Documentation.entity) =
  match Entity_index.command site.index entity with
  | Some (theory, _) -> Declared theory
  | None ->
      match Foundation.provenance ~base:site.base entity with
      | Some Logic -> Logic
      | Some Bootstrap ->
          let components = Ident.components entity.name in
          let prefix length = Theory_name.make (List.filteri (fun index _ -> index < length) components) in
          Bootstrap (List.find_opt (fun theory -> Option.is_some (Entity_index.href site.index (Documentation.theory_entity theory)))
                       (List.init (List.length components - 1) (fun shorter -> prefix (List.length components - 1 - shorter))))
      | None -> Unattributed

(* The command that declares a declaration the theory owns. *)
let declaration cards entity =
  match Entity_index.command cards.site.index entity with
  | Some (theory, position) when Theory_name.to_string cards.owner = Theory_name.to_string theory
                                 && position < Array.length cards.commands ->
      Some cards.commands.(position)
  | _ -> None

let authored_statement cards entity =
  match[@warning "-4"] declaration cards entity with
  | Some {node = Lemma lemma; _} -> Some (Source.slice lemma.statement)
  | _ -> None

(* A fact's statement exactly as its author wrote it. The source range begins
   at the first statement token, so restore that token's indentation when it
   begins a later line. Remove only the indentation contributed by an
   enclosing namespace or locale from every line. *)
let written_statement cards entity =
  (* Only a lemma has a statement to show. *)
  match[@warning "-4"] declaration cards entity with
  | Some ({node = Lemma lemma; range; _} : Theory_syntax.command) ->
      Option.map (fun html ->
          let text = Source.text range.source in
          let line_start offset = match String.rindex_from_opt text (max 0 (offset - 1)) '\n' with
            | Some newline -> newline + 1
            | None -> 0 in
          let command_line = line_start range.start in
          let statement_line = line_start lemma.statement.start in
          let column = range.start - command_line in
          let indentation = if statement_line = command_line then 0
            else max 0 (lemma.statement.start - statement_line - column) in
          Html.reindent ~indentation ~column html) (cards.source lemma.statement)
  | _ -> None

(* The bundle whose command declared a notation, if one did. *)
let bundle cards (entity : Documentation.entity) =
  if entity.kind <> Notation then None
  else Option.bind (Entity_index.command cards.site.index entity) (fun (theory, position) ->
      List.find_opt (fun (declared : Documentation.entity) -> declared.kind = Bundle)
        (Entity_index.declared_at cards.site.index theory position))

(* A fact as its author wrote it, where a page has its source: its keyword
   and name, its statement, and the grades the kernel records for it. *)
let written_fact cards (entity : Documentation.entity) =
  Option.map (fun statement ->
      let grades = grades cards entity in
      let head = match keyword cards entity with
        | Some keyword -> Html.(text (keyword ^ " " ^ Ident.to_string entity.name ^ ":") ++ markup "\n")
        | None -> Html.empty in
      Html.(head ++ statement ++ concat (List.map (fun world -> markup "  " ++ Grades.badge world) grades)))
    (written_statement cards entity)

let build cards (entity : Documentation.entity) origin =
  let site = cards.site in
  (* Only a notation has written and expanded forms. *)
  let[@warning "-4"] written, expansion = match entity.kind with
    | Notation -> notation cards entity
    | Locale -> Option.bind (Option.bind (declaration cards entity) Entity_index.locale_header) cards.source, Html.empty
    | Fact -> written_fact cards entity, Html.empty
    | _ -> None, Html.empty in
  let bundle = bundle cards entity in
  let shown = match written with
    | Some written -> written
    | None -> shown cards entity in
  let kind = match keyword cards entity with
    | Some keyword -> keyword
    | None -> Documentation.kind_name entity.kind in
  let theory_link name = link cards (Some (Documentation.theory_entity name)) (Theory_name.to_string name) in
  let where = let open Html in match origin with
    | Declared declaring ->
        text " in " ++ theory_link declaring
        ++ Option.fold ~none:empty ~some:(fun (interpretation : Documentation.entity) ->
            text ", through the interpretation " ++ link cards (Some interpretation) (Ident.to_string interpretation.name))
          (Entity_index.interpretation site.index entity)
        ++ Option.fold ~none:empty ~some:(fun (bundle : Documentation.entity) ->
            text ", in the bundle " ++ link cards (Some bundle) (Ident.basename bundle.name)) bundle
    | Logic -> text " built into the logic"
    | Bootstrap (Some prelude) -> text " in " ++ theory_link prelude ++ text ", supplied by the prover's bootstrap"
    | Bootstrap None -> text " supplied by the prover's bootstrap"
    | Unattributed -> empty in
  (* A notation a bundle declares is documented by the bundle. *)
  let documentation = match View.documentation cards.theory entity, bundle with
    | Some documentation, _ -> Some documentation
    | None, Some bundle -> View.documentation cards.theory bundle
    | None, None -> None in
  let summary = Option.fold ~none:Html.empty ~some:(fun documentation ->
      Html.element "div" ~attributes:["class", "summary"] (Documentation_html.summary (linker cards) (parsed cards documentation)))
      documentation in
  let badges = Tag_registry.badges (Tag_index.registry site.tagged) (Tag_index.tags site.tagged entity) in
  Html.(element "div" ~attributes:["class", "card"; "data-key", Entity_index.key entity]
          (element "pre" ~attributes:["class", "sig"] shown ++ expansion
           ++ element "div" ~attributes:["class", "where"] (element "span" ~attributes:["class", "kind"] (text kind) ++ where ++ badges)
           ++ summary))

(* What a declaration says beyond its head: a fact's statements, or a
   constant's type, without the keyword and name that begin its signature or
   the grades that follow each statement. *)
let statement cards entity =
  let parts = Option.value ~default:[] (describe cards entity) in
  let parts = List.filter (function Graded_editor.Entity_signature.Grade _ -> false | Text _ | Display _ -> true) parts in
  let is_text : Graded_editor.Entity_signature.part -> bool = function
    | Text _ -> true
    | Display _ | Grade _ -> false in
  let is_display : Graded_editor.Entity_signature.part -> bool = function
    | Display _ -> true
    | Text _ | Grade _ -> false in
  let parts = match parts with
    | first :: (second :: _ as rest) when is_text first && is_display second -> rest
    | parts -> parts in
  if List.exists is_display parts then Some (signature cards parts) else None

(* The files of one asset of cards, which a browser loads as a script. A
   card's signature is bounded (Entity_signature.shown_statement_bytes),
   so no one card comes near a file's bound; an asset grows with the number
   of declarations its page holds, and is written in as many parts as that
   takes. *)
let asset_files path cards =
  let item (key, html) =
    match Graded_wire.Json.encode ~max_bytes:Site_content.part_bytes
            (Graded_wire.Json.Array [String key; String (Html.to_string html)]) with
    | json -> json
    | exception Graded_wire.Json.Unencodable reason ->
        Publication_error.fail (Printf.sprintf "%s: the popup of %s could not be written: %s" path key reason) in
  Site_content.script_asset ~path ~before:"window.gradedCards=window.gradedCards||new Map();for(const [key,html] of "
    ~after:")window.gradedCards.set(key,html);\n"
    (List.map item (List.sort (fun (left, _) (right, _) -> String.compare left right) cards))

let asset cards =
  let owned = Documentation.theory_entity cards.owner :: Entity_index.declarations cards.site.index cards.owner in
  asset_files ("assets/cards/" ^ Theory_name.to_string cards.owner ^ ".js")
    (List.map (fun entity -> Entity_index.key entity, build cards entity (origin cards.site entity)) owned)

(* The theory a cited declaration is displayed in: the one holding what an
   interpretation transported, the bootstrap's for what the logic or the
   bootstrap supplies, or, where the prelude theory that names a bootstrap
   declaration is a page, that theory, whose notation displays it best;
   failing all of these, the first theory whose page cites it. *)
let scope site ~base ~fallback (entity : Documentation.entity) origin =
  let scopes = site.scopes in
  match Entity_scope.home scopes site.index entity, origin with
  | Some theory, _ -> theory
  | None, Bootstrap (Some prelude) ->
      Option.value ~default:base (Entity_scope.home scopes site.index (Documentation.theory_entity prelude))
  | None, (Logic | Bootstrap None) -> base
  | None, (Declared _ | Unattributed) ->
      match fallback with
      | Some fallback -> fallback
      | None -> base

let cited site =
  (* What a theory declared after the page citing it was written has its
     card in that theory's own asset. *)
  let cited = Mutex.protect site.lock (fun () ->
      Hashtbl.fold (fun key cited found -> (key, cited) :: found) site.cited [])
    |> List.filter (fun (_, (entity, _, _)) -> Option.is_none (Entity_index.owner site.index entity))
    |> List.sort (fun (left, _) (right, _) -> String.compare left right) in
  let written = Mutex.protect site.lock (fun () -> Hashtbl.copy site.notations) in
  Documentation_snapshot.Bodies.flush site.store;
  let path = Documentation_snapshot.Bodies.path site.store in
  (* The declarations as the cards wrote them, read back from the store. *)
  let source range = Option.map (fun body -> Html.trusted (Documentation_snapshot.Bodies.read path body))
      (Hashtbl.find_opt written (range_key range)) in
  let contexts = Hashtbl.create 16 in
  let base = View.of_theory site.base in
  (* Each citing theory's scope was kept with only the fact of each card
     displayed in it ({!note}): its cards are written in one scope holding
     all of them. *)
  let gathered = Hashtbl.create 16 in
  List.iter (fun (_, (_, _, fallback)) -> Option.iter (fun theory ->
      let name = Theory_name.to_string (View.name theory) in
      Hashtbl.replace gathered name (match Hashtbl.find_opt gathered name with
        | Some kept -> View.with_facts_of kept theory
        | None -> theory)) fallback) cited;
  let context theory =
    let name = Theory_name.to_string (View.name theory) in
    match Hashtbl.find_opt contexts name with
    | Some cards -> cards
    | None ->
        let theory = match Hashtbl.find_opt gathered name with
          | Some gathered -> View.with_facts_of theory gathered
          | None -> theory in
        let cards = scoped site ~owner:(View.name theory) ~commands:[||] ~source theory in
        Hashtbl.add contexts name cards;
        cards in
  let grouped = Hashtbl.create 16 and unattributed = ref [] in
  List.iter (fun (key, ((entity : Documentation.entity), _, fallback)) ->
      let origin = origin site entity in
      (match origin with
       | Unattributed when entity.kind <> Theory -> unattributed := entity :: !unattributed
       | Unattributed | Declared _ | Logic | Bootstrap _ -> ());
      let card = build (context (scope site ~base ~fallback entity origin)) entity origin in
      (* What an interpretation transported is linked through it, to the
         page holding the interpretation; anything else no page holds. *)
      let path = match Entity_index.href site.index entity with
        | Some href ->
            let page = match String.index_opt href '#' with Some hash -> String.sub href 0 hash | None -> href in
            "assets/cards/through/" ^ Filename.remove_extension page ^ ".js"
        | None -> "assets/cards.js" in
      Hashtbl.replace grouped path ((key, card) :: Option.value ~default:[] (Hashtbl.find_opt grouped path))) cited;
  let assets = Hashtbl.fold (fun path cards found -> asset_files path cards @ found) grouped []
    |> List.sort (fun (left, _) (right, _) -> String.compare left right) in
  assets, List.sort Documentation.compare_entity !unattributed
