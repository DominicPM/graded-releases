[@@@warning "+4"]

(** Streaming theory-free extraction; see the interface. *)
open Graded
module Snapshot = Documentation_snapshot

(* A page goes to the store as soon as it exists; what stays in memory is
   its metadata and any TikZ occurrences it has. *)
let page store (content : Page_content.t) : Snapshot.page * Site_content.picture_occurrence list =
  let body = Html.to_string content.body_html in
  let occurrences = Site_content.picture_occurrences body in
  let frozen : Snapshot.page = {
    path = content.path; title = content.title; description = content.description;
    body = Snapshot.Bodies.add store body; inserts = None;
    outline = Option.bind content.outline (fun outline ->
        if Html.is_empty outline then None else Some (Snapshot.Bodies.add store (Html.to_string outline)));
    trail_html = List.map Html.to_string content.trail; theory = content.theory} in
  (* Rendering leaves the executable theories live and churns through garbage
     beside them, so this phase needs the same relief as checking does. *)
  Runtime_memory.reclaim ();
  frozen, occurrences

let store_asset store (path, bytes) : Snapshot.asset = {path; body = Snapshot.Bodies.add store bytes}

let theory_metadata (theory : Entity_index.theory) : Snapshot.theory =
  {name = Theory_name.to_string theory.name; path = Entity_index.page theory.name;
   source_path = Entity_index.source_page theory.name; results = theory.results}

let report tagged tags catalogued unattributed =
  let problems = Tag_index.problems tagged in
  let where (item : Tag_index.item) =
    Documentation.kind_name item.entity.kind ^ " " ^ Ident.to_string item.entity.name in
  {Snapshot.unresolved = catalogued.Catalogue.unresolved;
   misgraded = List.map (fun (item : Catalogue.misgraded) ->
       {Snapshot.names = item.names; stated = item.stated; proved = item.proved}) catalogued.misgraded;
   unattributed = List.map Entity_index.key unattributed;
   tag_counts = List.map (fun (set : Tag_registry.set) -> set.name, List.length (Tag_index.members tagged set)) tags;
   unknown_tags = List.filter_map (fun ((item : Tag_index.item), tag, problem) -> match problem with
       | Tag_registry.Unknown_set -> Some (where item, "#" ^ Documentation.tag_to_string tag)
       | Bad_key _ -> None) problems;
   invalid_tags = List.filter_map (fun ((item : Tag_index.item), tag, problem) -> match problem with
       | Tag_registry.Bad_key reason -> Some (where item, "#" ^ Documentation.tag_to_string tag, reason)
       | Unknown_set -> None) problems}

let blocks (checked : Theory_document.Presentation.t) =
  Option.to_list checked.document.documentation
  @ List.concat_map (fun (result : Theory_document.Presentation.result) ->
      List.map (fun (_, documentation) -> Documentation.source documentation) result.documented) checked.results

(* Figure languages come from a fenced code block's info string. Ordinary
   prose needs neither the asset scan nor the picture-location scan. *)
let figure_blocks checked =
  blocks checked |> List.filter (fun block ->
      let text = Documentation.text block in
      Text.contains text "```" || Text.contains text "~~~")

(* Where each TikZ picture of a theory's documentation is written: its
   digest, and the file and one-based line of its fence. *)
let fences blocks =
  List.map (fun (tex, (range : Source.range)) ->
      Digest.to_hex (Digest.string tex), (Source.uri range.source, (Source.position range.source range.start).line + 1))
    (List.concat_map Documentation.tikz_pictures blocks)

(* Each picture a page draws, with the fence of each of its occurrences:
   the fences of the page's own theory where it has the picture, in order,
   and otherwise any theory's. *)
let pictures ~diagnostic_source fenced found =
  let global = Hashtbl.create 64 and located = Hashtbl.create 64 in
  let add table key fence =
    Hashtbl.replace table key (Option.value ~default:[] (Hashtbl.find_opt table key) @ [fence]) in
  List.iter (fun (pages, fences) -> List.iter (fun (key, fence) ->
      add global key fence; List.iter (fun page -> add located (page, key) fence) pages) fences) fenced;
  let used = Hashtbl.create 64 and manifests = Hashtbl.create 64 and order = ref [] in
  let source page key =
    let fences = Option.value ~default:(Option.value ~default:[] (Hashtbl.find_opt global key))
        (Hashtbl.find_opt located (page, key)) in
    let position = Option.value ~default:0 (Hashtbl.find_opt used (page, key)) in
    Hashtbl.replace used (page, key) (position + 1);
    match fences with
    | [] -> diagnostic_source, 1
    | fences -> List.nth fences (min position (List.length fences - 1)) in
  List.iter (fun (path, occurrences) -> List.iter (fun (found : Site_content.picture_occurrence) ->
      if not (Hashtbl.mem manifests found.key) then (Hashtbl.add manifests found.key (found.tex, []); order := found.key :: !order);
      let tex, occurrences = Hashtbl.find manifests found.key in
      let source_uri, fence_line = source path found.key in
      let occurrence : Snapshot.picture_occurrence = {
        page = path; ordinal = found.ordinal; source_uri; fence_line; alt = Html.unescape found.alt} in
      Hashtbl.replace manifests found.key (tex, occurrence :: occurrences))
      occurrences) found;
  List.rev_map (fun key -> let tex, occurrences = Hashtbl.find manifests key in
      {Snapshot.key; tex; occurrences = List.rev occurrences}) !order

(* The grades of the facts the catalogue may name, recorded as each theory
   is added, in the theory that displays the fact, so that no theory need
   be kept for them. *)
type grading = {
  candidates : string list;
  (** Each canonical name the catalogue may name ({!Catalogue.candidates}). *)
  basenames : (string, unit) Hashtbl.t;
  (** Their last components, which any declaration they name has. *)
  under : (string, string list) Hashtbl.t;
  (** The candidates beneath each proper prefix of one: those an
      interpretation of that name would have transported. *)
  copies : (string, Documentation.entity) Hashtbl.t;
  (** The candidates beneath an interpretation added so far, as facts. *)
  owned : (string, World.t list) Hashtbl.t;
  (** By key, the grades of a fact a theory owns. *)
  interpreted : (string, string * World.t list) Hashtbl.t;
  (** By key, the grades of a copy in the theory of the interpretation that
      made it, with that theory's name. *)
  made : (string, string * World.t list) Hashtbl.t;
  (** By key, the grades of a copy in the first by name of the theories
      that hold it although none of their imports does. *)
  holders : (string, (string, unit) Hashtbl.t) Hashtbl.t;
  (** By key, the theories added that hold a copy. *)
}

(* What one theory's job freezes: its pages, the asset of its own cards,
   its search rows, the entries of the tagged declarations it writes and
   the fences of its pictures. *)
type frozen = {
  pages : (Snapshot.page * Site_content.picture_occurrence list) list;
  cards : Snapshot.asset list;
  search : Snapshot.search;
  rows : ((string * string * int) * Tag_page.row) list;
  fences : (string * (string * int)) list;
}

let row_key (item : Tag_index.item) = Entity_index.key item.entity, Theory_name.to_string item.theory, item.line

type t = {
  store : Snapshot.Bodies.writer;
  pool : Parallel.pool;
  cache : Fragment_cache.t option;
  keys : (string, string option) Hashtbl.t;
  (** Each theory added with the key of its fragment, if it may be cached. *)
  tags : Tag_registry.t;
  roots : Theory_name.t list;
  diagnostic_source : string;
  source_fingerprint : string;
  documentation_fingerprint : string;
  index : Entity_index.t;
  scopes : Entity_scope.t;
  tagged : Tag_index.t;
  site : Entity_card.site;
  uses : Cross_reference.t;
  asset_root : Theory_name.t -> string option;
  (** The root of the library owning a theory, beneath which its figures lie. *)
  figures : Figure_assets.collector;
  lock : Mutex.t;
  added : (string, unit) Hashtbl.t;
  active : (string, unit) Hashtbl.t;
  headers : (string, Html.t) Hashtbl.t;
  (** Each locale's header, written as its theory is added. *)
  frozen : (string, frozen) Hashtbl.t;
  graded : grading;
  mutable introduction : Documentation.t option;
  mutable roots_added : (Theory_name.t * Theory_document.Presentation.t * Source_html.t option) list;
  (** The roots, whose pages may present the whole library, written last. *)
  mutable roots_written : Catalogue.area list option;
  (** The catalogue the roots' pages presented, once they are written. *)
}

(* The source bytes the theories being frozen may have between them.
   Freezing holds a theory's pages, which grow with its source, several
   times over: a theory with a source this large, such as a generated
   machine specification, is frozen alone. *)
let freeze_budget = 4 * 1024 * 1024

let grading catalogue =
  let candidates = Catalogue.candidates catalogue in
  let basenames = Hashtbl.create 1024 and under = Hashtbl.create 4096 in
  List.iter (fun candidate ->
      let components = String.split_on_char '.' candidate in
      let count = List.length components in
      Hashtbl.replace basenames (List.nth components (count - 1)) ();
      for length = 1 to count - 1 do
        let prefix = String.concat "." (List.filteri (fun index _ -> index < length) components) in
        Hashtbl.replace under prefix (candidate :: Option.value ~default:[] (Hashtbl.find_opt under prefix))
      done) candidates;
  {candidates; basenames; under; copies = Hashtbl.create 64; owned = Hashtbl.create 1024;
   interpreted = Hashtbl.create 64; made = Hashtbl.create 64; holders = Hashtbl.create 64}

let start ?(jobs = 1) ?(catalogue = []) ?(tags = []) ?(asset_root = fun _ -> None) ?cache ?published ~bodies ~base ~roots ~diagnostic_source
    ~source_fingerprint ~documentation_fingerprint () =
  let store = Snapshot.Bodies.create bodies in
  let jobs = max 1 jobs in
  match Parallel.pool ~workers:jobs ~capacity:jobs ~budget:freeze_budget () with
  | exception error -> Snapshot.Bodies.abandon store; raise error
  | pool ->
      let index = Entity_index.create ?published () and scopes = Entity_scope.create () in
      let tagged = Tag_index.create tags in
      {store; pool; cache; keys = Hashtbl.create 1024; tags; roots; diagnostic_source; source_fingerprint; documentation_fingerprint;
       active = Hashtbl.create jobs;
       index; scopes; tagged; site = Entity_card.site index ~base ~tags:tagged ~store ~scopes;
       uses = Cross_reference.create (); asset_root; figures = Figure_assets.collector (); lock = Mutex.create ();
       added = Hashtbl.create 1024; headers = Hashtbl.create 256; frozen = Hashtbl.create 1024;
       graded = grading catalogue; introduction = None; roots_added = []; roots_written = None}

let card_linker index : Documentation_html.linker = {href = Entity_index.href index; referenced = ignore; popups = false; deferred = true}

let header extraction entity =
  Mutex.protect extraction.lock (fun () -> Hashtbl.find_opt extraction.headers (Entity_index.key entity))

(* Everything a theory's job writes that printing its signatures decides. *)
let render extraction ?overview ?prepared name (checked : Theory_document.Presentation.t) : Fragment_cache.fragment =
  let index = extraction.index in
  let prepared = match prepared with
    | Some prepared -> prepared
    | None -> Theory_page.source index checked in
  let own = Source.uri checked.document.source in
  let source (range : Source.range) =
    if Source.uri range.source = own then Some (Source_html.render prepared (card_linker index) range.start range.stop)
    else None in
  let cards = Entity_card.create extraction.site name checked ~source in
  let theory_page = Theory_page.content cards ~headers:(header extraction) ?overview name checked prepared in
  let source_page = Source_page.content cards name checked prepared in
  let asset = Entity_card.asset cards in
  let search, texts = Search_data.entries cards name checked in
  let rows = List.map (fun item -> row_key item, Tag_page.row cards item) (Tag_index.written_in extraction.tagged name) in
  {pages = [theory_page; source_page]; cards = asset; search; texts; rows; contribution = Entity_card.contribution cards}

(* A theory whose fragment is cached under its key is not written again:
   what its cards added to the site is added as they added it. *)
let fragment extraction ?overview ?prepared ?key name (checked : Theory_document.Presentation.t) =
  match extraction.cache, key with
  | Some cache, Some key ->
      (match Fragment_cache.find cache ~theory:name key with
       | Some fragment -> Entity_card.contribute extraction.site (Theory.Presentation.of_theory checked.theory) fragment.contribution; fragment
       | None ->
           let fragment = render extraction ?overview ?prepared name checked in
           Fragment_cache.add cache ~theory:name key fragment;
           fragment)
  | Some _, None | None, (Some _ | None) -> render extraction ?overview ?prepared name checked

let active extraction =
  Mutex.protect extraction.lock (fun () ->
      Hashtbl.fold (fun name () names -> name :: names) extraction.active [] |> List.sort String.compare)

let freeze_theory extraction ?overview ?prepared ?key name (checked : Theory_document.Presentation.t) =
  let name_string = Theory_name.to_string name in
  Mutex.protect extraction.lock (fun () -> Hashtbl.add extraction.active name_string ());
  Fun.protect ~finally:(fun () ->
      Mutex.protect extraction.lock (fun () -> Hashtbl.remove extraction.active name_string)) @@ fun () ->
  let store = extraction.store in
  let figures = figure_blocks checked in
  if figures <> [] then Figure_assets.gather ?asset_root:(extraction.asset_root name) extraction.figures figures;
  let fragment = fragment extraction ?overview ?prepared ?key name checked in
  let frozen = {
    pages = List.map (page store) fragment.pages; cards = List.map (store_asset store) fragment.cards;
    search = Snapshot.search_of store ~theory:(Theory_name.to_string name) fragment.search fragment.texts;
    rows = fragment.rows; fences = fences figures} in
  Mutex.protect extraction.lock (fun () -> Hashtbl.replace extraction.frozen (Theory_name.to_string name) frozen)

(* The key of a theory's fragment, once every theory it imports has its
   own: none for a theory that runs OCaml embedded in it, whose checking
   its source does not decide, nor for any theory importing one. *)
let key extraction name ~imports (checked : Theory_document.Presentation.t) =
  Option.bind extraction.cache (fun cache ->
      let embedded = List.exists (fun (command : Theory_syntax.command) ->
          Theory_syntax.runs_embedded_ocaml command.node) checked.document.commands in
      let key = Mutex.protect extraction.lock (fun () ->
          let keyed = List.filter_map (fun import ->
              let name = Theory_name.to_string import in
              (* The prelude, which a theory imports without saying so, is
                 only imported where it is a theory of the site. *)
              if Hashtbl.mem extraction.added name || name <> Theory_name.to_string Namespace.prelude
              then Some (import, Option.join (Hashtbl.find_opt extraction.keys name)) else None) imports in
          if embedded || List.exists (fun (_, key) -> Option.is_none key) keyed then None
          else Some (Fragment_cache.key cache ~name ~source:checked.document.source ~registry:extraction.tags
                       ~imports:(List.map (fun (import, key) -> import, Option.get key) keyed))) in
      Mutex.protect extraction.lock (fun () -> Hashtbl.replace extraction.keys (Theory_name.to_string name) key);
      key)

(* A locale's header is shown wherever the locale is reopened, in its own
   theory or in an importer, so it is written before any importer is
   added. The highlighted source it is written from is the theory's job's. *)
let write_headers extraction name (checked : Theory_document.Presentation.t) =
  let index = extraction.index in
  let locales = List.filter (fun (entity : Documentation.entity) -> entity.kind = Locale)
      (Entity_index.declarations index name) in
  if locales = [] then None
  else begin
    let prepared = Theory_page.source index checked in
    let commands = Array.of_list checked.document.commands in
    let linker : Documentation_html.linker = {
      href = Entity_index.href index; popups = true; referenced = Entity_card.cite extraction.site ~fallback:(Theory.Presentation.of_theory checked.theory); deferred = true} in
    let headers = List.filter_map (fun entity ->
        Option.bind (Entity_index.command index entity) (fun (_, position) ->
            Option.map (fun (range : Source.range) ->
                Entity_index.key entity, Source_html.render prepared linker range.start range.stop)
              (Entity_index.locale_header commands.(position)))) locales in
    Mutex.protect extraction.lock (fun () ->
        List.iter (fun (key, header) -> Hashtbl.replace extraction.headers key header) headers);
    Some prepared
  end

let same left right = Theory_name.to_string left = Theory_name.to_string right

(* The grades, in the theory being added, of the facts the catalogue may
   name that it may display: those it owns, and the copies interpretations
   made that it holds. A copy is displayed in the theory of the
   interpretation that made it where that holds it, and otherwise where it
   was made: in a theory that holds it although none of its imports does,
   the first by name of several. A theory's imports were all added before
   it, so which of them hold a copy is known; which interpretation made a
   copy is the index's at the end, so each is kept. *)
let record_grades extraction name (theory : Theory.t) ~imports =
  let graded = extraction.graded and index = extraction.index in
  let named = Theory_name.to_string name in
  let declared = Entity_index.declarations index name in
  let owned = List.filter_map (fun (entity : Documentation.entity) ->
      if entity.kind = Fact && Hashtbl.mem graded.basenames (Ident.basename entity.name)
      then Some (Entity_index.key entity, Entity_card.fact_grades theory entity) else None) declared in
  let copies = Mutex.protect extraction.lock (fun () ->
      List.iter (fun (entity : Documentation.entity) ->
          if entity.kind = Interpretation then
            List.iter (fun candidate ->
                Option.iter (Hashtbl.replace graded.copies candidate) (Entity_index.entity Fact candidate))
              (Option.value ~default:[] (Hashtbl.find_opt graded.under (Ident.to_string entity.name)))) declared;
      Hashtbl.fold (fun _ entity found -> entity :: found) graded.copies []) in
  let copies = List.filter_map (fun (entity : Documentation.entity) ->
      match Entity_index.interpretation index entity with
      | Some interpretation when Option.is_some (Theory.find_fact theory entity.name) ->
          Option.map (fun (declaring, _) ->
              Entity_index.key entity, same declaring name, Entity_card.fact_grades theory entity)
            (Entity_index.command index interpretation)
      | Some _ | None -> None) copies in
  Mutex.protect extraction.lock (fun () ->
      List.iter (fun (key, grades) -> Hashtbl.replace graded.owned key grades) owned;
      List.iter (fun (key, interpreting, grades) ->
          let holders = match Hashtbl.find_opt graded.holders key with
            | Some holders -> holders
            | None -> let holders = Hashtbl.create 8 in Hashtbl.replace graded.holders key holders; holders in
          if interpreting then Hashtbl.replace graded.interpreted key (named, grades);
          if not (List.exists (fun import -> Hashtbl.mem holders (Theory_name.to_string import)) imports) then
            (match Hashtbl.find_opt graded.made key with
             | Some (maker, _) when String.compare maker named <= 0 -> ()
             | Some _ | None -> Hashtbl.replace graded.made key (named, grades));
          Hashtbl.replace holders named ()) copies)

(* The grades a fact the catalogue names shows, as {!record_grades} found
   them in the theory displaying it: none for another declaration. *)
let grade extraction entity =
  let graded = extraction.graded and index = extraction.index in
  let key = Entity_index.key entity in
  let declaring = Option.bind (Entity_index.interpretation index entity) (Entity_index.command index) in
  Mutex.protect extraction.lock (fun () ->
      match Hashtbl.find_opt graded.owned key, declaring with
      | Some grades, _ -> grades
      | None, None -> []
      | None, Some (declaring, _) ->
          match Hashtbl.find_opt graded.interpreted key with
          | Some (theory, grades) when theory = Theory_name.to_string declaring -> grades
          | Some _ | None -> Option.fold ~none:[] ~some:snd (Hashtbl.find_opt graded.made key))

let add extraction name (checked : Theory_document.Presentation.t) =
  let fresh = Mutex.protect extraction.lock (fun () ->
      let key = Theory_name.to_string name in
      not (Hashtbl.mem extraction.added key) && (Hashtbl.add extraction.added key (); true)) in
  match if fresh then Entity_index.published extraction.index name else None with
  | Some address ->
      (* Another site publishes the theory's pages: it is indexed, so that
         what it declares links there, and nothing more is kept of it. Its
         importers' pages depend on where its declarations lie, which its
         source decides, and on that site's address. *)
      Entity_index.declare extraction.index ~summarise:(fun _ _ _ -> Html.empty) name checked;
      let key = Option.map (fun cache ->
          let own = Fragment_cache.key cache ~name ~source:checked.document.source ~registry:extraction.tags ~imports:[] in
          Digest.BLAKE256.to_hex (Digest.BLAKE256.string ("published\000" ^ address ^ "\000" ^ own))) extraction.cache in
      Mutex.protect extraction.lock (fun () -> Hashtbl.replace extraction.keys (Theory_name.to_string name) key)
  | None -> if fresh then begin
    let site = extraction.site in
    let scope = Theory.Presentation.of_theory checked.theory in
    let summarise index _ documentation =
      Documentation_html.summary
        {href = Entity_index.href index; popups = true; referenced = Entity_card.cite site ~fallback:scope; deferred = true}
        (Documentation.parse documentation) in
    Entity_index.declare extraction.index ~summarise name checked;
    (* A theory outside the prelude imports it without saying so. *)
    let imports = List.map (fun (import : Theory_syntax.import) -> import.path) checked.document.imports in
    let imports = if Namespace.in_prelude name then imports else Namespace.prelude :: imports in
    Entity_scope.add extraction.scopes extraction.index name checked.theory ~imports;
    record_grades extraction name checked.theory ~imports;
    let key = key extraction name ~imports checked in
    Tag_index.add extraction.tagged name checked;
    Cross_reference.add extraction.uses extraction.index name checked;
    let prepared = write_headers extraction name checked in
    (match extraction.roots with
     | root :: _ when same root name ->
         let introduction = Theory.documentation checked.theory (Documentation.theory_entity root) in
         Mutex.protect extraction.lock (fun () -> extraction.introduction <- introduction)
     | _ -> ());
    (* A root's page presents the whole library where there is a catalogue,
       with the grades of facts any theory may hold, so it is written once
       every theory is added. *)
    if List.exists (same name) extraction.roots then
      Mutex.protect extraction.lock (fun () ->
          extraction.roots_added <- (name, checked, prepared) :: extraction.roots_added)
    else Parallel.submit extraction.pool ~weight:(String.length (Source.text checked.document.source))
        (fun () -> freeze_theory extraction ?prepared ?key name checked)
  end

(* A root is written with the complete index and may display an overview.
   Use a separate key that includes all shown theories and what the overview
   renders and cites. Declarations reported by more than one theory also
   contribute their chosen locations, which depend on checking order.
   If a theory is uncacheable, the full index may change without its
   sources changing, so the root is uncacheable too. *)
let root_keys extraction theories overview =
  Option.bind extraction.cache (fun _ ->
      let keys = List.map (fun (theory : Entity_index.theory) ->
          Hashtbl.find extraction.keys (Theory_name.to_string theory.name)) theories in
      if List.exists Option.is_none keys then None
      else
        let buffer = Buffer.create 4096 in
        let field text = Printf.bprintf buffer "%d:%s" (String.length text) text in
        let fields texts =
          field (string_of_int (List.length texts));
          List.iter field texts in
        field "graded-root-page-fragment-v2";
        fields (List.map Theory_name.to_string extraction.roots);
        fields (List.map Option.get keys);
        fields (List.concat_map (fun (entity, (theory, command)) ->
            [Entity_index.key entity; Theory_name.to_string theory; string_of_int command])
            (Entity_index.duplicate_locations extraction.index));
        (match overview with
         | None -> field "no overview"
         | Some ((overview : Library_index.overview), cited) ->
             field "overview";
             fields (List.map Html.to_string [overview.results; overview.outline; overview.lists; overview.subjects]);
             fields (List.map Entity_index.key cited));
        let site = Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents buffer)) in
        Some (fun name -> Digest.BLAKE256.to_hex (Digest.BLAKE256.string (site ^ Theory_name.to_string name))))

(* Once every theory is added: the root pages, which may present the whole
   library, written once every other theory's job has ended, so that what
   they cite is cited after everything those jobs cite. Their checked
   theories go with them. *)
let write_roots ?(catalogue = []) extraction =
  match extraction.roots_written with
  | Some written ->
      if written <> catalogue then invalid_arg "Documentation_snapshot_extraction: the roots were written with another catalogue"
  | None ->
      let {index; tagged; roots; _} = extraction in
      Parallel.finish extraction.pool;
      let started = Hashtbl.create 1024 in
      List.iter (fun candidate -> Hashtbl.replace started candidate ()) extraction.graded.candidates;
      if not (List.for_all (Hashtbl.mem started) (Catalogue.candidates catalogue)) then invalid_arg "Documentation_snapshot_extraction.finish: a catalogue the extraction did not start with";
      let grade = grade extraction in
      let roots_added = Mutex.protect extraction.lock (fun () ->
          let added = extraction.roots_added in extraction.roots_added <- []; added) in
      let theories = Entity_index.theories index in
      let overview = if catalogue = [] || roots_added = [] then None
        else
          let cited = ref [] in
          let linker : Documentation_html.linker = {
            href = Entity_index.href index; popups = true; deferred = true;
            referenced = (fun entity -> cited := entity :: !cited)} in
          let rendered, _ = Library_index.overview index ~grades:grade ~tags:tagged ~roots ~catalogue linker in
          Some (rendered, List.sort_uniq Documentation.compare_entity !cited) in
      let keys = if roots_added = [] then None else root_keys extraction theories overview in
      let overview = Option.map (fun (rendered, cited) (linker : Documentation_html.linker) ->
          List.iter linker.referenced cited;
          rendered) overview in
      List.iter (fun (name, checked, prepared) ->
          let key = Option.map (fun key -> key name) keys in
          freeze_theory extraction ?overview ?prepared ?key name checked)
        (List.sort (fun (left, _, _) (right, _, _) ->
             String.compare (Theory_name.to_string left) (Theory_name.to_string right)) roots_added);
      extraction.roots_written <- Some catalogue

(* Once the roots are written: the uses spliced into each theory page, the
   breadcrumbs through the directories above each theory, and everything
   else presenting the whole library. *)
let complete extraction ~catalogue =
  write_roots ~catalogue extraction;
  let {store; index; tagged; site; roots; tags; diagnostic_source; _} = extraction in
  let grade = grade extraction in
  let theories = Entity_index.theories index in
  let frozen = List.map (fun (theory : Entity_index.theory) ->
      let name = theory.name in
      let frozen = Hashtbl.find extraction.frozen (Theory_name.to_string name) in
      let finished ((page : Snapshot.page), occurrences) =
        if page.path = Entity_index.page name then
          let inserts = Snapshot.Inserts.encode (Cross_reference.inserts extraction.uses index name) in
          {page with inserts = Some (Snapshot.Bodies.add store inserts);
                     trail_html = List.map Html.to_string (Theory_page.trail index name ~current:true)}, occurrences
        else {page with trail_html = List.map Html.to_string (Source_page.trail index name)}, occurrences in
      {frozen with pages = List.map finished frozen.pages}) theories in
  let rows = Hashtbl.create 64 in
  List.iter (fun frozen -> List.iter (fun (key, row) -> Hashtbl.replace rows key row) frozen.rows) frozen;
  let first_scope () = match Entity_scope.first extraction.scopes with
    | Some scope -> scope
    | None -> invalid_arg "no theories" in
  let front, catalogued = Library_index.content index ~grades:grade ~tags:tagged ~roots ~catalogue
      ~introduction:extraction.introduction
      ~referenced:(fun entity -> Entity_card.cite site ~fallback:(first_scope ()) entity) in
  (* The front page is the last to cite a declaration: the cited cards are
     written now, and with them the last use of the printing scopes, which
     are released before the rest of the library's pages are written. *)
  let cited, unattributed = Entity_card.cited site in
  Entity_scope.release extraction.scopes;
  let page = page store in
  let frozen_pages = page front :: List.concat_map (fun frozen -> frozen.pages) frozen
    @ List.map (fun subject -> page (Subject_page.content subject)) (Subject_page.subjects index ~roots)
    @ List.map (fun set -> page (Tag_page.content tagged (fun item -> Hashtbl.find rows (row_key item)) set)) tags
    @ [page (Grades.content ())] in
  let assets = List.map (store_asset store) (Figure_assets.collected extraction.figures @ Cross_reference.assets index extraction.uses)
    @ List.concat_map (fun frozen -> frozen.cards) frozen @ List.map (store_asset store) cited in
  let found = List.filter_map (fun ((page : Snapshot.page), occurrences) ->
      if occurrences = [] then None else Some (page.path, occurrences)) frozen_pages in
  (* The first root's pictures are also drawn on the front page. *)
  let fenced = List.map2 (fun (theory : Entity_index.theory) frozen ->
      (Entity_index.page theory.name
       :: (match roots with root :: _ when same root theory.name -> ["index.html"] | _ -> [])), frozen.fences)
      theories frozen in
  let snapshot : Snapshot.t = {
    title = "The Graded library"; diagnostic_source; source_fingerprint = extraction.source_fingerprint;
    documentation_fingerprint = extraction.documentation_fingerprint;
    bodies = Snapshot.Bodies.path store;
    roots = List.map Theory_name.to_string roots; theories = List.map theory_metadata theories;
    search = List.map (fun frozen -> frozen.search) frozen; pages = List.map fst frozen_pages; assets;
    pictures = pictures ~diagnostic_source fenced found;
    indexed_declarations = List.length (Entity_index.entities index);
    producer_report = report tagged tags catalogued unattributed} in
  Snapshot.validate snapshot;
  snapshot

let abandon extraction =
  Parallel.abandon extraction.pool;
  Entity_scope.release extraction.scopes;
  Snapshot.Bodies.abandon extraction.store

let finish ?(catalogue = []) extraction =
  match complete extraction ~catalogue with
  | snapshot ->
      Snapshot.Bodies.close extraction.store;
      snapshot
  | exception error -> abandon extraction; raise error

(* Every import before its importers, as checking finishes them; of
   theories that could come in either order, the first by name. *)
let order presentations =
  let by_name = Hashtbl.create 64 in
  List.iter (fun ((name, _) as entry) ->
      let key = Theory_name.to_string name in
      if not (Hashtbl.mem by_name key) then Hashtbl.add by_name key entry) presentations;
  let visited = Hashtbl.create 64 and ordered = ref [] in
  let rec visit key =
    if not (Hashtbl.mem visited key) then begin
      Hashtbl.add visited key ();
      Option.iter (fun (name, (checked : Theory_document.Presentation.t)) ->
          List.iter visit (List.sort_uniq String.compare (List.map (fun (import : Theory_syntax.import) ->
              Theory_name.to_string import.path) checked.document.imports));
          ordered := (name, checked) :: !ordered) (Hashtbl.find_opt by_name key)
    end in
  List.iter visit (List.sort_uniq String.compare (List.map (fun (name, _) -> Theory_name.to_string name) presentations));
  List.rev !ordered

let freeze ?jobs ?catalogue ?tags ?asset_root ?cache ?published ~bodies ~base ~roots ~diagnostic_source
    ~source_fingerprint ~documentation_fingerprint presentations =
  let extraction = start ?jobs ?catalogue ?tags ?asset_root ?cache ?published ~bodies ~base ~roots ~diagnostic_source
      ~source_fingerprint ~documentation_fingerprint () in
  match List.iter (fun (name, checked) -> add extraction name checked) (order presentations) with
  | () -> finish ?catalogue extraction
  | exception error -> abandon extraction; raise error
