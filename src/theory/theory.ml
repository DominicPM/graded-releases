(** Logical entities and named facts are values in one explicit theory. *)
module Names = Shared_map.Make (String)
module Entities = Shared_map.Make (struct
  type t = Documentation.entity
  let compare = Documentation.compare_entity
end)

[@@@warning "+4"]

module Registrations = struct
  (** Registrations by attribute, then by what the theorem says. *)
  let compare (attribute, theorem) (attribute', theorem') =
    match Stdlib.compare attribute attribute' with
    | 0 -> Syntax.compare_thm theorem theorem'
    | order -> order

  module Members = Stdlib.Set.Make (struct
    type t = Attribute.t * Kernel.thm
    let compare = compare
  end)

  type t = { members : Members.t; reversed : Members.elt list }
  let empty = {members = Members.empty; reversed = []}
  let mem registration registrations = Members.mem registration registrations.members
  let add registration registrations =
    if mem registration registrations then registrations else
    {members = Members.add registration registrations.members; reversed = registration :: registrations.reversed}
  let elements registrations = List.rev registrations.reversed
  let fold f registrations initial = List.fold_left (fun state registration -> f registration state) initial (elements registrations)
  let union left right =
    if left == right || right.reversed = [] then left
    else if left.reversed = [] then right
    else fold add right left
  let difference left right = fold (fun registration kept -> if mem registration right then kept else add registration kept) left empty
end

(** The registrations carried along an interpretation, by its prefix and the
    locale the registration was in. A theory that imports one which already
    carried a registration across need not transport it again. *)
module Crossed = Stdlib.Set.Make (struct
  type t = string * string * (Attribute.t * Kernel.thm)
  let compare (prefix, owner, registration) (prefix', owner', registration') =
    match String.compare prefix prefix' with
    | 0 -> (match String.compare owner owner' with 0 -> Registrations.compare registration registration' | order -> order)
    | order -> order
end)
(** A declaration contains a checked theorem, not a name to resolve again.
    Membership makes repeated paths and import joins idempotent, while insertion
    order preserves rule precedence on reopening. Imports are joined in canonical
    theory order. Locale entries hold closed exports; the active environment
    receives their localised proofs. *)

type fact = {
  name : Ident.t;
  theorems : Kernel.thm list;
  values : Fact_value.t list;
  origins : Source.range list;
  written : Source.range option;
}

type instance_reduction = {
  instance_name : Ident.t;
  instance_constant : Kernel.term;
  operation_constants : Kernel.term list;
  computation_equations : Kernel.thm list;
  declaration_origin : Source.range option;
}

(* Record the local-value work performed by this command's domain. Stage
   totals exclude nested stages, even when a transport forces another
   transport's cells. No recorder is installed during ordinary checks. *)
module Local_value_profile = struct
  type t = {
    now : unit -> float;
    seconds : (string, float) Hashtbl.t;
    mutable children : float;
    mutable computations : int;
    mutable publications : int;
    mutable lost_races : int;
  }

  let active = Domain.DLS.new_key (fun () -> None)

  let measure phase work = match Domain.DLS.get active with
    | None -> work ()
    | Some profile ->
        let started = profile.now () and earlier = profile.children in
        let finally () =
          let elapsed = profile.now () -. started in
          let own = Float.max 0. (elapsed -. profile.children) in
          profile.children <- earlier +. elapsed;
          let total = Option.value ~default:0. (Hashtbl.find_opt profile.seconds phase) in
          Hashtbl.replace profile.seconds phase (total +. own) in
        profile.children <- 0.;
        Control_exception.cleanup_first ~finally work

  let start_computation () =
    let profile = Domain.DLS.get active in
    Option.iter (fun profile -> profile.computations <- profile.computations + 1) profile;
    profile

  let finish_computation profile kept =
    Option.iter (fun profile ->
        if kept then profile.publications <- profile.publications + 1
        else profile.lost_races <- profile.lost_races + 1) profile

  let record ~now ~phase ~count work =
    let previous = Domain.DLS.get active in
    let profile = {now; seconds = Hashtbl.create 8; children = 0.; computations = 0;
                   publications = 0; lost_races = 0} in
    let finally () =
      Domain.DLS.set active previous;
      Hashtbl.fold (fun name seconds entries -> (name, seconds) :: entries) profile.seconds []
      |> List.sort (fun (left, _) (right, _) -> String.compare left right)
      |> List.iter (fun (name, seconds) -> phase name seconds);
      count "local-deferred-computations" profile.computations;
      count "local-deferred-publications" profile.publications;
      count "local-deferred-races-lost" profile.lost_races in
    Domain.DLS.set active (Some profile);
    Control_exception.cleanup_first ~finally work
end

let profile_local_values = Local_value_profile.record

(** A value computed on first use, by whichever domain asks first. What is
    computed is a pure function of immutable values, so a race repeats the
    work and nothing else: the first outcome is kept, and every racer
    returns that one, so that whatever holds the value holds one value, not
    a copy for each racer. The computation is dropped once it is done.
    A computation that fails fails alike whenever it is asked again, so its
    failure is kept and raised again rather than the work repeated; a
    control exception, such as a cancellation of the asker, is no outcome
    of the computation and is not kept.

    The computation charges no budget ({!Work_budget.uncharged}): what it
    computes belongs to the theory, not to the proof that first asks for
    it, and a proof must be charged alike whichever asked first and
    whether the value was computed here or read already computed from an
    image. A cancellation is still noticed within it. *)
module Deferred = struct
  type 'a state = Todo of (unit -> 'a) | Done of 'a | Failed of exn * Printexc.raw_backtrace
  type 'a t = 'a state Atomic.t
  let make compute = Atomic.make (Todo compute)
  let ready value = Atomic.make (Done value)
  let rec force cell = match Atomic.get cell with
    | Done value -> value
    | Failed (error, backtrace) -> Printexc.raise_with_backtrace error backtrace
    | Todo compute as pending ->
        let profile = Local_value_profile.start_computation () in
        let outcome = match Work_budget.uncharged compute with
          | value -> Done value
          | exception error when not (Control_exception.is_control error) ->
              Failed (error, Printexc.get_raw_backtrace ()) in
        let kept = Atomic.compare_and_set cell pending outcome in
        Local_value_profile.finish_computation profile kept;
        force cell
end

(** A fact as the theory keeps it. The theorems of a fact an interpretation
    transported are derived when first asked for, so declaring a locale with
    parents whose many facts are all transported costs a name and a
    promise for each. *)
type content = { content_theorems : Kernel.thm list; content_values : Fact_value.t list }

type template = {
  value : Fact_value.t Deferred.t;
  local : Fact_value.t Deferred.t;
  pristine : Kernel.term;
  opened : Fact_value.t Deferred.t;
  may_have_annotations : bool;
}
(** An exported template; its localisation in the owner's context, computed
    once, when first asked for, rather than for every proof in the locale; the localised
    conclusion of the template it descends from, as that was written, whose
    binder names transport restores wherever no capture forces a rename; and
    the template in the owner's context before its assumptions are assumed,
    from which a template is transported across an interpretation, computed
    when first transported. [may_have_annotations] is false only when the
    closed value has no case or renamed-variable metadata to transport. *)

type locale_entry = {
  specification : Locale.t;
  templates : template list Names.t;
  registrations : Registrations.t;
}

type definition_view = { owner : string option; value : Kernel.term }
(** A partially applied defined constant in a hypothetical context. Outside
    that context its captured parameters are explicitly abstracted. *)

type interpretation = {
  source : string;
  prefix : Ident.t;
  morphism : Locale.interpretation;
  target : string option;
  generalised : Kernel.term list;
  origin : Source.range option;
  inherited : bool;
      (** A locale's unlabelled parent: its members are seen in the locale
          unqualified, as the locale's own. *)
}

(** How a fact derived where it is first cited is derived. A theory image
    records this in place of the fact's theorems, so that writing the image
    derives none of them, and its reader derives them where they are cited,
    as the check did. *)
type derivation =
  | Distinctness of Ident.t  (** The distinctness rules of the datatype of this name. *)
  | Transport of { through : interpretation; short : Ident.t; sources : template list }
  (** The transport along an interpretation of these templates, of its
      source locale's fact of this short name. An image records it when they
      are still that fact's templates. *)

type stored = {
  stored_name : Ident.t;
  stored_origins : Source.range list;
  stored_written : Source.range option;
  content : content Deferred.t;
  cells : Fact_value.t Deferred.t list;
  (** The values the content was taken from, as a locale's templates hold
      them: a template whose values are these very cells is this fact,
      without deriving either. *)
  derivation : derivation option;
  conclusions : string option list option;
  (** For each theorem of the content, in order, the symbol under which a
      conclusion index files it ({!conclusion_index}), where an image
      recorded them: an index files a fact read from an image by these
      without deriving its theorems, which the kernel admits only when the
      fact is first read. [None] where they were not recorded. *)
}

(* Whether two lists of values are the very same cells, and so the same
   values, without deriving any. *)
let same_cells left right = match left with
  | [] -> false
  | _ -> List.compare_lengths left right = 0 && List.for_all2 ( == ) left right

type registration_origin = Written | Transported
(** Written declarations are validated strictly. Certified instances may lose
    their search pattern and are installed with the transport policy. *)

let unusable_rules = function
  | Written -> Environment.Refuse_unusable
  | Transported -> Environment.Ignore_unusable

type bundle_item =
  | Registration of { attributes : Attribute.t list; theorems : Kernel.thm list; origin : registration_origin }
  | Syntax of Mixfix.t

type bundle_context = Global | Locale of string | Proof
type bundle_entry = { context : bundle_context; items : bundle_item list; origins : Source.range list }
(** Locale bundles contain closed exported templates. Proof bundles retain
    their actual local dependencies and cannot be imported or included into a
    persistent theory context. Defining any bundle leaves automation dormant. *)

(** What the workspace's other theories declare, which a theory's own ancestry
    may not contain at all: see {!Theory.import}'s [workspace]. Each function
    is given the name of the theory asking and a written name. *)
type workspace = {
  constants : Theory_name.t -> string -> (Ident.t * Theory_name.t * Kernel.simple_type) list;
  types : Theory_name.t -> string -> (Ident.t * Theory_name.t) list;
  notations : Theory_name.t -> string -> (Mixfix.t * Theory_name.t) list;
  containers : Theory_name.t -> string -> Theory_name.t list;
}

let no_workspace =
  {constants = (fun _ _ -> []); types = (fun _ _ -> []); notations = (fun _ _ -> []); containers = (fun _ _ -> [])}

(* The resolution of nested arguments to certified containers. *)
type nesting = {
  fresh : unit -> (module Datatype.Nesting);
  (** A resolution for a theory's elaboration, made as the theory starts. *)
  resolution : (module Datatype.Nesting);
  (** This theory's own, through which it certifies its container layers. *)
}

type frame = {
  frame_scope : Namespace.t;
  frame_target : string option;
  saved : Environment.snapshot option;
  (** A locale context restores its outer environment; a namespace keeps it. *)
  frame_lexical : bundle_item list;
}

(** What a theory of the ancestry declares itself, by the symbols with which
    a hint looks up the theories that no import makes visible, each table
    built from the theory's own declarations when a hint first asks for its
    kind ({!hidden_symbols}): its constants and types by basename, each in
    the order of its journal and once; its facts by the last component of
    their names, in the order of their names; the words of its notations'
    literals, each notation in the order of its journal and once; the type
    constructors for which it registers a container interface; and the
    classes, types and constants it documents. *)
type symbols = {
  symbol_constants : Ident.t list Names.t option;
  symbol_types : Ident.t list Names.t option;
  symbol_facts : string list Names.t option;
  symbol_notation_words : Ident.t list Names.t option;
  symbol_containers : unit Names.t option;
  symbol_documented : Documentation.entity list Names.t option;
}

let no_symbols = {symbol_constants = None; symbol_types = None; symbol_facts = None; symbol_notation_words = None;
                  symbol_containers = None; symbol_documented = None}

type t = {
  name : Theory_name.t;
  state : Environment.snapshot;
  scope : Namespace.t;
  parents : frame list;
  lexical : bundle_item list;
  (** Bundles included inside a namespace, active until its [end]. They
      overlay [state] in {!environment} and {!syntax} and are never
      registered persistently. *)
  target : string option;
  locales : locale_entry Names.t;
  definitions : definition_view Names.t;
  interpretations : interpretation list;
  ancestral : interpretation list;
  (** The sublocale interpretations of the ancestry that no import makes
      visible. A sublocale belongs to the locale it interprets into, as a
      parent does, so declarations cross these edges as they cross the
      theory's own: a definition or fact of a locale imported here reaches
      every instance of it in a locale imported here, whichever theory
      declared the edges between them. Only the joined imports set this. *)
  global_registrations : Registrations.t;
  crossed : Crossed.t;
  (** Every registration this theory, or what it imported, carried along an
      interpretation. *)
  facts : stored Names.t;
  bundles : bundle_entry Names.t;
  macros : macro Names.t;
  classes : Type_class.t Names.t;
  quotients : Quotient.t Names.t;
  instance_reductions : instance_reduction Names.t;
  datatype : (module Datatype.Package);
  codata : (module Codata.Package) option;
  nesting : nesting option;
  (** The resolution of nested arguments to certified containers, by which
      the theory's datatypes declare their nested arguments and a
      comprehension's obligation states its host's public map. Each theory
      has its own, so each certifies its own container layers. *)
  type_class : (module Type_class.Package);
  tuple : (module Tuple.S);
  journal : int * Documentation.entity list;
  (** What this theory has declared since its imports were joined, newest
      first, with its length. Transported facts are not declared here. *)
  documentation : Documentation.t Entities.t;
  keywords : string Entities.t;
  (** The command keyword that declared each entity, such as [theorem]. *)
  joined : t option;
  (** The theory as {!import} joined its imports, before any declaration of
      its own: what the theory declares itself is what it has beyond this.
      [None] for a theory built from scratch, all of whose content is its own. *)
  imported : (string * t list) list;
  (** What each theory imported here exports ({!exports}), by its name. *)
  exported : (t, t list * gathered * ancestor) Ephemeron.K1.t option Atomic.t;
  (** What the theory exports ({!exports}), their join ({!gathered}) and
      the theory as its importers keep it in their ancestry. Shared by later
      versions, but keyed weakly by the exact version whose exports were
      computed: an old sibling must not retain a newer theory and its
      source/proof graphs through this recomputable cache. *)
  ancestors : ancestor list;
  (** The theories imported here, each as an {!ancestor}, so that a
      diagnostic can name what their ancestry declares but no import makes
      visible. *)
  workspace : workspace;
  (** The constants and types the workspace's other theories declare, which
      no theory of the ancestry does: those whose canonical name is a written
      name or a qualification of it, each with its theory and, for a constant,
      its type as a text writes it ({!constant_interface}). Inherited from
      the base by {!import}. *)
  local_demand : (string -> bool) option;
  (** Which facts of the open locale the command being checked can cite, by
      the label each has there; [None] when it may cite any. A fact no
      command cites is not localised: see {!restrict_local_facts}. *)
}

(** A theory of the ancestry as an importer keeps it: what it declares
    itself, as the readers of a hidden theory read it ({!ancestral_view}),
    which every importer shares, its interpretations and its own ancestry.
    The theory itself, with the environment and tables its imports joined,
    is not kept, so that a theory its loader has released is not kept alive
    by every theory that imported it; nor is what only an import join reads
    of its own declarations, such as its locales' facts, which an importer
    that sees them holds through its imports. *)
and ancestor = {
  ancestor_key : string;  (** The theory's name, spelt once. *)
  ancestor_id : int;  (** The name interned ({!Ancestry_map.intern}). *)
  ancestor_declared : t;
  ancestor_contribution : t Weak.t;
  (** The theory's own declarations as it exports them ({!own}), held
      weakly: an importer to which they are visible holds them, so a
      contribution that has gone is visible to no live theory. *)
  ancestor_interpretations : interpretation list;
  (** The theory's interpretations, its ancestry's included. *)
  ancestor_parents : ancestor list;
  mutable ancestor_closure : ancestry option;
  (** Every ancestor this one reaches, itself included ({!closure}), once
      asked for. Domains that compute it at once compute the same contents,
      and either may stand. *)
  mutable ancestor_symbols : symbols;
  (** The theory's own declarations by symbol, each kind once asked for
      ({!hidden_symbols}). Domains that build a kind at once build the same
      table, and either may stand. *)
}

(** The ancestors an ancestry reaches, by name, with one check of each
    where it reaches several ({!Ancestry_map.S.union}), and the names, in
    increasing order, of the theories it reaches through two checks that
    differ ({!one_check}): none, except in a load that holds two checks of
    one theory. *)
and ancestry = {
  reaches : ancestor Ancestry_map.t;
  conflicts : string list;
}

(** A proof method that is a script of others. The script is read in the
    theory that declared it, as it stood before the declaration, so what it
    names is what that theory named and it cannot name itself. *)
and macro = {
  macro_name : Ident.t;
  macro_script : Proof_script.t;
  macro_definition : t;
  macro_origin : Source.range option;
}

(** What an import join gathers from the theories it imports, apart from
    their environments, classes, quotients and interpretations, as
    {!import} joins it. A theory's exports are gathered once, and every
    importer joins that, so that the importers of a theory regrouping many
    others share the regrouped maps rather than each building its own. *)
and gathered = {
  gathered_facts : stored Names.t;
  gathered_instance_reductions : instance_reduction Names.t;
  gathered_locales : locale_entry Names.t;
  gathered_bundles : bundle_entry Names.t;
  gathered_macros : macro Names.t;
  gathered_definitions : definition_view Names.t;
  gathered_documentation : Documentation.t Entities.t;
  gathered_keywords : string Entities.t;
  gathered_registrations : Registrations.t;
  gathered_crossed : Crossed.t;
}

type declaration =
  | Scope
  | Datatype of Datatype.group
  | Class of Type_class.t
  | Instance of Type_class.instance
  | Subtype of Subtype.t
  | Quotient of Quotient.t
  | Definition of Kernel.thm
  | Relation of Inductive.group

let name theory = theory.name

let signature theory = theory.state.syntax.signature

(* Every check of a theory allocates its kernel symbols afresh, so two checks
   of one theory, as when its source or an import changed between them,
   declare distinct constants, types and classes under the same names, and
   nothing either declares can be joined with the other's. A theory reached
   twice must therefore be one check of it, or a view of one sharing its
   signature. *)
let one_check (known : t) (declared : t) =
  known == declared || signature known == signature declared
  || Kernel.Signature.same_declarations (signature known) (signature declared)

(* Every live check of each theory, by its interned name: the theory as
   each ancestor of it declares it ({!ancestor}), held weakly, since an
   ancestor holds its own strongly and a check that no live ancestor holds
   is in no ancestry. The names of which two live checks are not one check
   are kept apart, as [differing]: only an ancestry that reaches one of them
   can hold two checks of a theory that differ. In a load that checks each
   theory once there are none. *)
module Checks = struct
  let lock = Mutex.create ()

  let live : (int, t Weak.t list) Hashtbl.t = Hashtbl.create 1024

  let differing : (int, unit) Hashtbl.t = Hashtbl.create 8

  let alive name = List.filter (fun check -> Weak.check check 0) (Option.value ~default:[] (Hashtbl.find_opt live name))

  (* Whether every two checks of a name agree: [one_check] is an
     equivalence, so each agrees with the first. *)
  let agree checks =
    match List.filter_map (fun check -> Weak.get check 0) checks with
    | [] -> true
    | first :: rest -> List.for_all (one_check first) rest

  let register name (declared : t) =
    Mutex.protect lock (fun () ->
        let checks = alive name in
        let held = Weak.create 1 in
        Weak.set held 0 (Some declared);
        let checks = held :: checks in
        Hashtbl.replace live name checks;
        if not (agree checks) then Hashtbl.replace differing name ())

  (* Whether some ancestry may hold two checks of a theory that differ:
     whether a name still has two live checks that are not one. *)
  let any_differ () =
    Mutex.protect lock (fun () ->
        Hashtbl.length differing > 0 && (
          Hashtbl.filter_map_inplace (fun name () ->
              let checks = alive name in
              Hashtbl.replace live name checks;
              if agree checks then None else Some ()) differing;
          Hashtbl.length differing > 0))
end

let record_entity theory entity =
  let count, entities = theory.journal in
  {theory with journal = (count + 1, entity :: entities)}

let declared_since before after =
  let count, entities = after.journal in
  let fresh = count - fst before.journal in
  if fresh < 0 then invalid_arg "Theory.declared_since: the later theory has declared less";
  (* The journal is newest first. Take only its fresh prefix, reversing it
     into declaration order without visiting the unchanged history. *)
  let rec take remaining result = function
    | _ when remaining = 0 -> result
    | entity :: rest -> take (remaining - 1) (entity :: result) rest
    | [] -> result in
  take fresh [] entities

let declared theory = List.rev (snd theory.journal)

let check_definition_name signature name value =
  let declared = Option.is_some (Kernel.constant_type_opt signature name) in
  if declared then match fst (Syntax.strip_applications value) with
    | Kernel.Constant (symbol, _) when Kernel.symbol_equal symbol (Kernel.constant_symbol signature name) -> ()
    | Kernel.Constant _ | Variable _ | Application _ | Abstraction _ ->
        Refusal.refuse ("definition view " ^ name ^ " conflicts with a declared constant")

let install_bundle ?(activate = true) environment items =
  let signature = Environment.signature environment in
  Environment.transaction environment (fun () ->
    (* The notations of the bundle enter the table together, in one pass
       over it, once every item has been admitted. *)
    let notations = List.filter_map (function
      | Registration {attributes; theorems; origin} ->
          if not (List.for_all (Kernel.Signature.admits signature) theorems) then
            Refusal.refuse "a declaration bundle requires a different signature";
          Environment.register ~unusable:(unusable_rules origin) environment attributes theorems;
          None
      | Syntax notation ->
          if not (List.for_all (Kernel.Signature.admits_term signature) (Mixfix.captures notation)) then
            Refusal.refuse ("notation " ^ Ident.to_string notation.name ^ " requires a different signature");
          let refuse condition = Refusal.refuse ("notation " ^ Ident.to_string notation.name ^ ": " ^ condition) in
          List.iter (fun name ->
              match Kernel.constant_type_opt signature name with
              | Some _ -> ()
              | None -> refuse ("constant " ^ name ^ " is not declared")) (Mixfix.constants notation);
          List.iter (fun (name, arity) ->
              match Kernel.type_arity signature name with
              | declared when declared = arity -> ()
              | declared -> refuse (Printf.sprintf "type constructor %s takes %d argument%s, not %d"
                                      name declared (if declared = 1 then "" else "s") arity)
              | exception Refusal.Refused _ -> refuse ("type constructor " ^ name ^ " is not declared"))
            (Mixfix.type_constructors notation);
          Some notation) items in
    match notations with
    | [] -> ()
    | _ -> Environment.add_mixfixes ~activate environment notations)

(* The states that bundles included lexically overlay, kept per domain and
   found by the identity of the persistent state and of the bundle items: both
   are immutable, so a hit is exact. Every elaboration, display and proof
   step asks for the syntax or environment, so rebuilding the overlay each
   time would repeat the installation of the whole bundle, and would hand each
   asker a fresh notation table, which none of the caches keyed by the
   identity of a table could then recognise. *)
let overlays : (Environment.snapshot * bundle_item list, Environment.snapshot) Identity_cache.t =
  Identity_cache.create ~capacity:8 ~same:(fun (state, lexical) (state', lexical') -> state == state' && lexical == lexical')

(** The persistent state with the bundles included in the enclosing
    namespaces activated on top. *)
let overlay theory =
  if theory.lexical = [] then theory.state else
  Identity_cache.find_or_compute overlays (theory.state, theory.lexical) (fun () ->
      let environment = Environment.create theory.state in
      install_bundle environment theory.lexical;
      Environment.snapshot environment)

(* The syntax of each recent theory, kept per domain and found by the
   identity of everything it is computed from: the persistent state and
   bundles, the definition views, the open locale, and the specification of
   each locale owning a view outside it. The locales themselves are not the
   key: each locale fact a theory declares replaces them with new templates,
   which leave the syntax as it was. Every
   elaboration, display and propagation step asks for it, and computing it
   adds every definition view to the term abbreviations again, handing each
   asker a fresh table that no identity cache could then recognise. Each
   entry is an ephemeron on the state and definition views, so a cached
   syntax never outlives the theory it was computed for: collection
   releases a dropped theory without clearing the domain's caches. *)
let syntaxes : (Environment.snapshot, definition_view Names.t,
                bundle_item list * (string * Locale.t) list * string option * Syntax_context.t) Ephemeron.K2.t list ref
    Domain.DLS.key =
  Domain.DLS.new_key (fun () -> ref [])

(* The syntax, with the specifications of the locales it read, once each. *)
let compute_syntax theory =
  let state = overlay theory in
  let read = ref [] in
  let specification owner =
    match List.assoc_opt owner !read with
    | Some specification -> specification
    | None ->
        let specification = (Names.find owner theory.locales).specification in
        read := (owner, specification) :: !read;
        specification in
  let aliases = Names.fold (fun name view aliases ->
      match view.owner with
      | Some owner when theory.target <> Some owner &&
          Option.is_some (Kernel.constant_type_opt (signature theory) name) -> aliases
      | _ ->
          let value = match view.owner with
            | Some owner when theory.target <> Some owner ->
                Syntax.make_abstractions (Locale.parameters (specification owner), view.value)
            | _ -> view.value in
          Term_alias.add (signature theory) (Ident.of_string name) value aliases)
      theory.definitions state.syntax.aliases in
  {state.syntax with aliases}, !read

let syntax theory =
  if Names.is_empty theory.definitions && theory.lexical = [] then theory.state.syntax else
  let cache = Domain.DLS.get syntaxes in
  match List.find_map (fun entry -> match Ephemeron.K2.query entry theory.state theory.definitions with
      | Some (lexical, read, target, syntax) when lexical == theory.lexical
                                                 && Option.equal String.equal target theory.target
                                                 && List.for_all (fun (owner, specification) ->
                                                     match Names.find_opt owner theory.locales with
                                                     | Some entry -> entry.specification == specification
                                                     | None -> false) read -> Some syntax
      | _ -> None) !cache with
  | Some syntax -> syntax
  | None ->
      let syntax, read = Work_budget.uncharged (fun () -> compute_syntax theory) in
      let entry = Ephemeron.K2.make theory.state theory.definitions (theory.lexical, read, theory.target, syntax) in
      cache := entry :: List.filteri (fun index _ -> index < 7) !cache;
      syntax

(* The elements a vacuous quantifier needs, among the classes in scope, as
   a syntax resolves their dictionaries. *)
let elements syntax = fun ~scope ty -> Dictionary.element syntax ~scope ty

(** The simplifier finds the elements a vacuous quantifier needs among the
    classes in scope, as the theory's syntax resolves their dictionaries. *)
let environment theory =
  let state = overlay theory and syntax = syntax theory in
  Environment.refine state ~aliases:syntax.aliases ~simplifier:(Simp.with_elements state.simplifier (elements syntax))

let forget_caches theories =
  ignore (List.fold_left (fun previous theory ->
      if not (Option.fold ~none:false ~some:(( == ) theory.state) previous) then Environment.forget_caches theory.state;
      Some theory.state) None theories)

let reflections theory = theory.state.reflections

let scope theory = theory.scope

let with_scope theory scope = { theory with scope }

let run_environment ?supporting theory f =
  let environment = Environment.create ?supporting theory.state in
  let result = f environment in
  Names.iter (fun name view -> check_definition_name (Environment.signature environment) name view.value) theory.definitions;
  ({ theory with state = Environment.snapshot environment }, result)

let fact_of_stored (stored : stored) =
  let content = Deferred.force stored.content in
  {name = stored.stored_name; theorems = content.content_theorems; values = content.content_values;
   origins = stored.stored_origins; written = stored.stored_written}

let stored_values (stored : stored) = (Deferred.force stored.content).content_values

let facts ?(distinctness = true) theory =
  List.filter_map (fun (_, stored) -> match stored.derivation with
      | Some (Distinctness _) when not distinctness -> None
      | Some (Distinctness _ | Transport _) | None -> Some (fact_of_stored stored))
    (Names.bindings theory.facts)

let is_rule_set_name theory name = List.mem_assoc name theory.state.rule_sets

let rule_sets_of sets =
  List.map (fun (name, theorems) ->
      {name; theorems; values = List.map Fact_value.make theorems; origins = []; written = None}) sets

let rule_sets theory = rule_sets_of theory.state.rule_sets

let fact_index theory =
  List.map (fun (_, (stored : stored)) -> stored.stored_name, stored.stored_origins) (Names.bindings theory.facts)

(* A scoped physical memo never compares the kernel objects its keys hold.
   Its caller supplies a bounded hash, unrelated to logical equality. *)
let memo_physical (type key) hash f =
  let module Entries = Hashtbl.Make (struct type t = key let equal = ( == ) let hash = hash end) in
  let entries = Entries.create 32 in
  fun key -> match Entries.find_opt entries key with
    | Some value -> value
    | None -> let value = f key in Entries.add entries key value; value

let map_list_shared f values =
  let mapped = List.map f values in
  if List.for_all2 ( == ) values mapped then values else mapped

(* Historical snapshots share metadata tree nodes. Mapping that DAG once
   preserves those subtrees instead of copying every accumulated map. The
   memo lives only as long as this batch's partial application. *)
let map_origins relocate =
  (* Syntax registries own their representation. Preserve their original
     identity when no range changed, including imported source tables. *)
  let retaining map value =
    let changed = ref false in
    let relocate range = let current = relocate range in if current != range then changed := true; current in
    let current = map relocate value in
    if !changed then current else value in
  let notation = memo_physical (Hashtbl.hash_param 10 32) (retaining Notation.map_origins) in
  let patterns = memo_physical (Hashtbl.hash_param 10 32) (retaining Pattern_alias.map_origins) in
  let type_aliases = memo_physical (Hashtbl.hash_param 10 32) (retaining Type_alias.map_origins) in
  let reflections = memo_physical Reflection_registry.reserved_bytes (Reflection_registry.map_origins relocate) in
  let snapshot = memo_physical (Hashtbl.hash_param 10 32) (fun (state : Environment.snapshot) ->
    let relocated = notation state.syntax.notation in
    let patterns = patterns state.syntax.patterns in
    let type_aliases = type_aliases state.syntax.type_aliases in
    let target_mappings = Target_mapping_registry.map_origins relocate state.target_mappings in
    let relocated_reflections = reflections state.reflections in
    if relocated == state.syntax.notation && patterns == state.syntax.patterns && type_aliases == state.syntax.type_aliases
       && target_mappings == state.target_mappings && relocated_reflections == state.reflections
    then state else
      let moved = Environment.relocate_syntax ~notation:relocated ~patterns ~type_aliases state in
      if target_mappings == state.target_mappings && relocated_reflections == state.reflections then moved
      else Environment.validated (Environment.with_registries ~target_mappings ~reflections:relocated_reflections moved)) in
  let items = map_list_shared (function
      | Syntax declaration as item ->
          (match declaration.Mixfix.origin with
           | Some origin ->
               let current = relocate origin in
               if current == origin then item else Syntax (Mixfix.locate current declaration)
           | None -> item)
      | Registration _ as item -> item) in
  let ranges origins =
    let current = map_list_shared relocate origins in
    if current == origins then origins else List.sort_uniq Source.compare_range current in
  let optional f = function
    | None -> None
    | Some value as original -> let current = f value in if current == value then original else Some current in
  let facts = Names.map_shared (fun (fact : stored) ->
        let origins = ranges fact.stored_origins and written = optional relocate fact.stored_written in
        if origins == fact.stored_origins && written == fact.stored_written then fact
        else {fact with stored_origins = origins; stored_written = written}) in
  let instance_reductions = Names.map_shared (fun (entry : instance_reduction) ->
      let declaration_origin = optional relocate entry.declaration_origin in
      if declaration_origin == entry.declaration_origin then entry else {entry with declaration_origin}) in
  let bundles = Names.map_shared (fun entry ->
      let items = items entry.items and origins = ranges entry.origins in
      if items == entry.items && origins == entry.origins then entry else {entry with items; origins}) in
  let rec reference relocate (fact : Fact_expression.t) =
    let transformation = function
      | Fact_expression.With facts -> Fact_expression.With (List.map (reference relocate) facts)
      | Of terms -> Of (List.map relocate terms)
      | Where bindings -> Where (List.map (fun (name, range) -> name, relocate range) bindings)
      | Simplified facts -> Simplified (List.map (reference relocate) facts)
      | (Case_names _ | Symmetric) as transformation -> transformation in
    {fact with literal = Option.map relocate fact.literal; site = relocate fact.site;
               transformations = List.map transformation fact.transformations;
               locations = List.map relocate fact.locations; range = relocate fact.range} in
  let rec script relocate (method_ : Proof_script.t) =
    let argument = function
      | Proof_script.Name (name, range) -> Proof_script.Name (name, relocate range)
      | Fact fact -> Fact (reference relocate fact)
      | Term range -> Term (relocate range)
      | Bare_term range -> Bare_term (relocate range)
      | Modifier modifier -> Modifier {modifier with
          facts = (reference relocate (fst modifier.facts), List.map (reference relocate) (snd modifier.facts));
          range = relocate modifier.range} in
    let node = match method_.node with
      | Proof_script.Call (name, arguments) -> Proof_script.Call (name, List.map argument arguments)
      | Then (left, right) -> Then (script relocate left, script relocate right)
      | Or_else (left, right) -> Or_else (script relocate left, script relocate right)
      | Try inner -> Try (script relocate inner)
      | Repeat inner -> Repeat (script relocate inner) in
    {Proof_script.node; range = relocate method_.range} in
  let documentation = Entities.map_shared (retaining Documentation.map_ranges) in
  let module Theories = Hashtbl.Make (struct
    type nonrec t = t
    let equal = ( == )
    let hash theory = Hashtbl.hash
        (Names.hash theory.facts, Names.hash theory.bundles, Names.hash theory.macros, Names.hash theory.instance_reductions,
         Entities.hash theory.documentation, Entities.hash theory.keywords,
         Hashtbl.hash_param 10 32 theory.scope, Hashtbl.hash_param 10 32 theory.state)
  end) in
  let module Ancestors = Hashtbl.Make (struct
    type t = ancestor
    let equal = ( == )
    let hash ancestor = Hashtbl.hash ancestor.ancestor_key
  end) in
  let relocated = Theories.create 32 and relocated_ancestors = Ancestors.create 32 in
  let rec map_ancestor ancestor = match Ancestors.find_opt relocated_ancestors ancestor with
    | Some current -> current
    | None ->
        let declared = map ancestor.ancestor_declared and parents = map_list_shared map_ancestor ancestor.ancestor_parents in
        let interpretations = map_list_shared interpretation ancestor.ancestor_interpretations in
        (* A live contribution is mapped as every importer's copy of it is,
           so that it stays visible exactly where it was. *)
        let contribution = Weak.get ancestor.ancestor_contribution 0 in
        let relocated_contribution = Option.map map contribution in
        let current =
          if declared == ancestor.ancestor_declared && parents == ancestor.ancestor_parents
             && interpretations == ancestor.ancestor_interpretations
             && Option.equal ( == ) contribution relocated_contribution then ancestor
          else
            let ancestor_contribution = Weak.create 1 in
            Weak.set ancestor_contribution 0 relocated_contribution;
            (if declared != ancestor.ancestor_declared then Checks.register ancestor.ancestor_id declared;
             {ancestor with ancestor_declared = declared; ancestor_parents = parents;
                            ancestor_interpretations = interpretations; ancestor_contribution;
                            ancestor_closure = None; ancestor_symbols = no_symbols}) in
        Ancestors.add relocated_ancestors ancestor current;
        current
  and interpretation interpretation =
    let origin = optional relocate interpretation.origin in
    if origin == interpretation.origin then interpretation else {interpretation with origin}
  and map theory = match Theories.find_opt relocated theory with
    | Some current -> current
    | None ->
        let parents = map_list_shared (fun frame ->
            let saved = optional snapshot frame.saved and frame_lexical = items frame.frame_lexical in
            if saved == frame.saved && frame_lexical == frame.frame_lexical then frame
            else {frame with saved; frame_lexical}) theory.parents in
        let facts = facts theory.facts and bundles = bundles theory.bundles in
        let instance_reductions = instance_reductions theory.instance_reductions in
        let macros = (Lazy.force macros) theory.macros and state = snapshot theory.state in
        let lexical = items theory.lexical and documentation = documentation theory.documentation in
        let interpretations = map_list_shared interpretation theory.interpretations in
        let ancestral = map_list_shared interpretation theory.ancestral in
        let joined = optional map theory.joined in
        let ancestors = map_list_shared map_ancestor theory.ancestors in
        let imported = map_list_shared (fun ((name, contributions) as original) ->
            let current = map_list_shared map contributions in
            if current == contributions then original else name, current) theory.imported in
        let current =
          if facts == theory.facts && bundles == theory.bundles && macros == theory.macros && state == theory.state
             && instance_reductions == theory.instance_reductions
             && parents == theory.parents && lexical == theory.lexical && documentation == theory.documentation
             && interpretations == theory.interpretations && ancestral == theory.ancestral && joined == theory.joined
             && ancestors == theory.ancestors && imported == theory.imported then theory
          else {theory with facts; bundles; macros; parents; state; lexical; interpretations; ancestral; documentation; instance_reductions;
                            joined; ancestors; imported; exported = Atomic.make None} in
        Theories.add relocated theory current;
        current
  (* A macro captures its context before its declaration, so captured contexts
     form an acyclic graph. The shared mapper relocates that context without
     changing its lexical names or making later declarations visible. *)
  and macros = lazy (Names.map_shared (fun macro ->
      let macro_origin = optional relocate macro.macro_origin in
      let macro_script = retaining script macro.macro_script in
      let macro_definition = map macro.macro_definition in
      if macro_origin == macro.macro_origin && macro_script == macro.macro_script
         && macro_definition == macro.macro_definition then macro
      else {macro with macro_origin; macro_script; macro_definition})) in
  map

let member name suffix = Ident.make (Ident.components name @ [suffix])

(* A fact's canonical name is free: no fact, and no rule set, which a
   citation reads as a fact, has it. *)
let fresh_fact theory canonical =
  if Names.mem canonical theory.facts then Refusal.refuse ("fact " ^ canonical ^ " is already declared");
  if Option.is_some (Environment.rule_set theory.state (Ident.of_string canonical)) then
    Refusal.refuse ("rule set " ^ canonical ^ " is already declared, and a fact cannot take its name")

let publish_raw ?origin ?written theory name ~cells values =
  let theorems = Fact_value.theorems values in
  let canonical = Ident.to_string name in
  fresh_fact theory canonical;
  if theorems = [] then Refusal.refuse ("fact " ^ canonical ^ " has no theorems");
  List.iter (fun theorem ->
      if not (Kernel.Signature.admits (signature theory) theorem) then
        Refusal.refuse ("fact " ^ canonical ^ " requires a different signature");
      let context, hypotheses, conclusion, _ = Kernel.destruct_theorem theorem in
      if context <> [] || hypotheses <> [] || Kernel.free_variables conclusion <> [] then
        Refusal.refuse ("fact " ^ canonical ^ " is not closed")) theorems;
  { theory with facts = Names.add canonical {stored_name = name; stored_origins = Option.to_list origin; stored_written = written;
                                              content = Deferred.ready {content_theorems = theorems; content_values = values}; cells;
                                              derivation = None; conclusions = None}
                        theory.facts }

(* The content of a fact whose values are not yet derived. What publication
   checks of them, against [signature], is checked when they are derived,
   perhaps in another theory, and a fact that cannot be derived is refused,
   with {!Refusal.Refused}, whenever it is asked for, saying which fact,
   carried from where, it is. *)
let deferred_content ?origin signature name values =
  let canonical = Ident.to_string name in
  let located message = match origin with
    | None -> Printf.sprintf "%s (deriving %s)" message canonical
    | Some (range : Source.range) ->
        let position = Source.position range.source range.start in
        Printf.sprintf "%s (deriving %s, carried by %s:%d:%d)" message canonical (Source.uri range.source)
          (position.line + 1) (position.character + 1) in
  Deferred.make (fun () ->
      try
        let values = List.map Deferred.force values in
        let theorems = Fact_value.theorems values in
        if theorems = [] then Refusal.refuse ("fact " ^ canonical ^ " has no theorems");
        List.iter (fun theorem ->
            if not (Kernel.Signature.admits signature theorem) then
              Refusal.refuse ("fact " ^ canonical ^ " requires a different signature");
            let context, hypotheses, conclusion, _ = Kernel.destruct_theorem theorem in
            if context <> [] || hypotheses <> [] || Kernel.free_variables conclusion <> [] then
              Refusal.refuse ("fact " ^ canonical ^ " is not closed")) theorems;
        {content_theorems = theorems; content_values = values}
      with Refusal.Refused {origin; reason = message} -> Refusal.refuse_as origin (located message))

let publish_deferred ?origin ?written ?derivation theory name values =
  let canonical = Ident.to_string name in
  fresh_fact theory canonical;
  let content = deferred_content ?origin (signature theory) name values in
  { theory with facts = Names.add canonical {stored_name = name; stored_origins = Option.to_list origin; stored_written = written; content;
                                              cells = values; derivation; conclusions = None}
                        theory.facts }

let locale_names theory = List.map (fun (name, _) -> Ident.of_string name) (Names.bindings theory.locales)

let resolve_locale theory name =
  Namespace.resolve theory.scope ~exists:(fun name -> Names.mem name theory.locales) name
  |> Option.map (fun name -> name, (Names.find (Ident.to_string name) theory.locales).specification)

let locale theory name =
  match resolve_locale theory name with
  | Some found -> found
  | None -> Refusal.refuse ("unknown locale " ^ Ident.to_string name)

let target theory = Option.map (fun name -> Ident.of_string name, (Names.find name theory.locales).specification) theory.target

let transport_with ?(normalise = Fun.id) ?pristine ~target (interpretation : interpretation) theorem =
  let theorem = Locale.transport interpretation.morphism theorem in
  let theorem = Option.fold ~none:theorem ~some:(fun source -> Locale.restore_binders source theorem) pristine in
  let theorem = normalise theorem |> Logic.generalise_list interpretation.generalised in
  match target with
  | None -> theorem
  | Some specification -> Locale.export specification theorem

let transport_theorem ?normalise ?pristine theory (interpretation : interpretation) theorem =
  transport_with ?normalise ?pristine
    ~target:(Option.map (fun target -> (Names.find target theory.locales).specification) interpretation.target) interpretation theorem

let install_registration state (attribute, theorem) =
  let environment = Environment.create state in
  Environment.register ~unusable:Ignore_unusable environment [attribute] [theorem];
  Environment.snapshot environment

(** Every edge of the propagation graph is traversed from a job that crossed
    fewer edges than there are interpretations: the graph is acyclic, so a
    longer path means a cycle escaped its check. A propagation adds no
    interpretation, so it counts them once. *)
let depth_check theory =
  let limit = List.length theory.interpretations + List.length theory.ancestral in
  fun depth -> if depth > limit then invalid_arg "locale propagation followed a cycle of sublocale interpretations"

(** The edges declarations cross: the theory's interpretations, then the
    sublocale interpretations of its ancestry that no import makes visible. *)
let propagation_edges theory = theory.interpretations @ theory.ancestral

(** The interpretations of each source locale, in the theory's order, each
    list found when first asked for. A propagation adds no interpretation, so
    one table serves it throughout. *)
let interpretations_of theory =
  let found = Hashtbl.create 16 in
  fun owner -> match Hashtbl.find_opt found owner with
    | Some interpretations -> interpretations
    | None ->
        let interpretations = List.filter (fun (interpretation : interpretation) -> interpretation.source = owner)
            (propagation_edges theory) in
        Hashtbl.add found owner interpretations;
        interpretations

(** By default a declaration reaches every interpretation of its owner;
    [through] lets a caller skip edges whose results are already present. *)
let everywhere _ _ _ = true

let transport_registration theory (interpretation : interpretation) (attribute, theorem) =
  (* Normalise the actual result before exporting the target's prefix, whose
     assumptions must remain syntactically exact. Lambda arguments otherwise
     leave unmatchable rule heads. *)
  interpretation.target, (attribute, transport_theorem ~normalise:Conversion.beta_rule theory interpretation theorem)

(** The registrations propagated so far, each with the locale it went to. *)
module Propagated = Stdlib.Set.Make (struct
  type t = string option * (Attribute.t * Kernel.thm)
  let compare (owner, registration) (owner', registration') =
    match Option.compare String.compare owner owner' with
    | 0 -> Registrations.compare registration registration'
    | order -> order
end)

(** Traverse the same acyclic graph as facts, retaining templates even when an
    instance no longer yields a useful search rule. Every active rule is still
    reconstructed by the certified interpretation and ordinary kernel rules. *)
let propagate_registrations ?(through = everywhere) theory pending =
  let seen = ref Propagated.empty in
  let check_depth = depth_check theory and interpretations_of = interpretations_of theory in
  let rec loop theory = function
    | [] -> theory
    | (depth, owner, ((attribute, theorem) as registration)) :: rest ->
        check_depth depth;
        if Propagated.mem (owner, registration) !seen then loop theory rest else (
          seen := Propagated.add (owner, registration) !seen;
          if not (Kernel.Signature.admits (signature theory) theorem)
             || Kernel.context theorem <> [] || Kernel.hypotheses theorem <> []
             || Kernel.free_variables (Kernel.conclusion theorem) <> [] then
            Refusal.refuse "a locale automation declaration must be a closed theorem in this signature";
          match owner with
          | None ->
              let theory = if Registrations.mem registration theory.global_registrations then theory else
                {theory with global_registrations = Registrations.add registration theory.global_registrations;
                  state = install_registration theory.state registration;
                  (* A late declaration may reach a global interpretation while
                     its source locale is open. Preserve it on context exit. *)
                  parents = List.map (fun frame ->
                      {frame with saved = Option.map (fun state -> install_registration state registration) frame.saved})
                      theory.parents} in
              loop theory rest
          | Some owner ->
              let entry = Names.find owner theory.locales in
              let theory = if Registrations.mem registration entry.registrations then theory else
                {theory with locales = Names.add owner
                    {entry with registrations = Registrations.add registration entry.registrations} theory.locales;
                  state = if theory.target = Some owner
                    then install_registration theory.state (attribute, Locale.localise entry.specification theorem)
                    else theory.state} in
              let crossing = List.filter (fun (interpretation : interpretation) ->
                  through owner registration interpretation) (interpretations_of owner) in
              let jobs = List.map (fun (interpretation : interpretation) ->
                  let target, registration = transport_registration theory interpretation registration in
                  depth + 1, target, registration) crossing in
              let crossed = List.fold_left (fun crossed (interpretation : interpretation) ->
                  Crossed.add (Ident.to_string interpretation.prefix, owner, registration) crossed) theory.crossed crossing in
              loop {theory with crossed} (List.rev_append jobs rest)) in
  loop theory pending

let relative owner name =
  let rec remove prefix path = match prefix, path with
    | [], rest when rest <> [] -> Ident.make rest
    | x :: xs, y :: ys when x = y -> remove xs ys
    | _ -> Refusal.refuse "a locale fact must be declared inside its locale namespace" in
  remove (Ident.components (Ident.of_string owner)) (Ident.components name)

(* The copies, in declaration order, of the unlabelled ancestors of what an
   interpretation interprets: each with the declaration it nests in, and the
   arguments it has in terms of the interpretation's target, which are what
   makes two copies of one locale the same declaration. *)
let nested_copies theory (interpretation : interpretation) =
  let edges source = List.rev (List.filter (fun (edge : interpretation) ->
      edge.inherited && edge.target = Some source) theory.interpretations) in
  let arguments (edge : interpretation) lift =
    match Names.find_opt edge.source theory.locales with
    | None -> None
    | Some entry ->
        (try Some (List.map (fun parameter -> lift (Locale.transport_term edge.morphism parameter))
                     (Locale.parameters entry.specification))
         with Refusal.Refused _ -> None) in
  let rec walk ~prefix ~source ~lift =
    List.concat_map (fun (edge : interpretation) ->
        match relative source edge.prefix with
        | exception Refusal.Refused _ -> []
        | within ->
            let child = Ident.make (Ident.components prefix @ Ident.components within) in
            let lift_child term = lift (Locale.transport_term edge.morphism term) in
            (prefix, child, edge.source, arguments edge lift)
            :: walk ~prefix:child ~source:edge.source ~lift:lift_child) (edges source) in
  walk ~prefix:interpretation.prefix ~source:interpretation.source
    ~lift:(Locale.transport_term interpretation.morphism)

(* The copy of [source] at [prefix] holds, as its own members, those of the
   copies of the unlabelled parents of [source], and they those of theirs:
   inheritance reaches through every depth of parents. A copy of a locale at
   the same arguments as one already nested, as a grandparent of two parents
   is, is the same declaration, and is left out: a bare name then has one
   candidate instead of two. [earlier] are the interpretations of the same
   target whose members that one's follow. *)
let nest_parents theory ~earlier (interpretation : interpretation) scope =
  let same (source, arguments) (other, others) = source = other && match arguments, others with
    | Some left, Some right -> List.length left = List.length right && List.for_all2 Kernel.alpha_equal left right
    | _ -> false in
  let known = ref [] in
  let nest registered ~record (parent, child, source, arguments) =
    let key = source, arguments in
    if List.exists (same key) !known then registered
    else begin
      known := key :: !known;
      if record then Namespace.nest_members parent child registered else registered
    end in
  List.iter (fun other -> ignore (List.fold_left (fun () copy -> ignore (nest scope ~record:false copy)) () (nested_copies theory other))) earlier;
  List.fold_left (fun scope copy -> nest scope ~record:true copy) scope (nested_copies theory interpretation)

(* The interpretations whose members a target's other interpretation shares. *)
let sibling_interpretations theory (interpretation : interpretation) =
  if not interpretation.inherited || Option.is_none interpretation.target then []
  else List.rev (List.filter (fun (other : interpretation) ->
      other.inherited && other.target = interpretation.target) theory.interpretations)

let same_view (left : definition_view) (right : definition_view) = left.owner = right.owner && Kernel.alpha_equal left.value right.value

(* An interpretation at the theory level generalises over the dictionaries
   of its [for α : {c}] constraints. What it transports that is used rather
   than proved, a definition's value or a notation's capture, keeps them free
   as generic dictionaries, resolved afresh at each use, where a fact
   quantifies over them. *)
let generic_dictionaries theory (interpretation : interpretation) =
  (* Classes are all that is read, and definition views do not change them. *)
  let context = (overlay theory).syntax in
  List.filter_map (fun v ->
      if Option.is_some (Dictionary.class_of context (Kernel.type_of v)) then Some (Dictionary.generalise v, Kernel.to_variable v) else None)
    (if Option.is_none interpretation.target then interpretation.generalised else [])

(* Free in a value an interpretation exports: the parameters of the locale it
   belongs to, or generic dictionaries. *)
let unbound theory parameters value =
  let context = (overlay theory).syntax in
  List.exists (fun v -> not (Syntax.term_member v parameters || Dictionary.generic context v)) (Kernel.free_variables value)

let transport_definition theory (interpretation : interpretation) owner name view =
  (* An operation with a class context of its own keeps its generic
     dictionaries across the interpretation, to be resolved where it is used:
     the transport sees them bound, and the view has them free again. *)
  let own = List.filter (Dictionary.generic theory.state.syntax) (Kernel.free_variables view.value) in
  let transported = Locale.transport_term interpretation.morphism (Syntax.make_abstractions (own, view.value)) in
  let value = List.fold_left (fun value dictionary ->
      let bound, body = Syntax.destruct_abstraction value in
      Kernel.substitute [dictionary, Kernel.to_variable bound] body) transported own in
  let generic = generic_dictionaries theory interpretation in
  let abstracted = List.filter (fun v -> not (List.exists (fun (_, d) -> Kernel.term_equal (Kernel.var_term d) v) generic)) interpretation.generalised in
  let value = Kernel.substitute generic (Syntax.make_abstractions (abstracted, value)) in
  Ident.qualify interpretation.prefix (relative owner name), {owner = interpretation.target; value}

let propagate_definitions ?(through = everywhere) theory pending =
  let seen = Hashtbl.create 32 in
  let check_depth = depth_check theory and interpretations_of = interpretations_of theory in
  let rec loop theory = function
    | [] -> theory
    | (depth, name, view) :: rest ->
        check_depth depth;
        let key = Ident.to_string name in
        let present = Names.find_opt key theory.definitions in
        (* A view the theory holds already was admitted where it was declared,
           by a signature this one extends, with no fewer classes to bind
           its dictionaries; a constant of that name may be new. *)
        (match present with
         | Some old when old == view -> ()
         | _ ->
             if not (Kernel.Signature.admits_term (signature theory) view.value) then
               Refusal.refuse ("definition view " ^ key ^ " belongs to a different signature"));
        check_definition_name (signature theory) key view.value;
        (match present with
         | Some old when old == view -> ()
         | _ ->
             let parameters = match view.owner with None -> []
               | Some owner -> Locale.parameters (Names.find owner theory.locales).specification in
             if unbound theory parameters view.value then
               Refusal.refuse ("definition view " ^ key ^ " has an unbound parameter"));
        let theory = match present with
          | Some old when not (same_view old view) -> Refusal.refuse ("conflicting definition view " ^ key)
          | Some _ -> theory
          | None -> {theory with definitions = Names.add key view theory.definitions} in
        if Hashtbl.mem seen key then loop theory rest else (
          Hashtbl.add seen key ();
          let jobs = match view.owner with
            | None -> []
            | Some owner ->
                List.filter_map (fun (interpretation : interpretation) ->
                    if not (through owner key interpretation) then None else
                    let name, view = transport_definition theory interpretation owner name view in
                    Some (depth + 1, name, view)) (interpretations_of owner) in
          loop theory (List.rev_append jobs rest)) in
  loop theory pending

let map_bundle_theorems f items = List.map (function
    | Registration registration -> Registration {registration with theorems = List.map f registration.theorems}
    | Syntax _ as item -> item) items

let same_theorems left right = List.length left = List.length right && List.for_all2 Locale.equivalent_theorems left right

let same_items left right =
  List.length left = List.length right && List.for_all2 (fun left right -> match left, right with
      | Registration a, Registration b -> a.attributes = b.attributes && a.origin = b.origin && same_theorems a.theorems b.theorems
      | Syntax a, Syntax b -> Mixfix.equal a b
      | Registration _, Syntax _ | Syntax _, Registration _ -> false) left right

(* The origins of two copies of one declaration, each sorted without
   repetition: the left's own list when the right adds none, so that a join
   of what an import already holds keeps the entry it has. *)
let union_origins left right =
  if left == right then left else
  let merged = List.sort_uniq Source.compare_range (left @ right) in
  if List.compare_lengths merged left = 0 then left else merged

let merge_bundle name left right =
  if left == right then left else
  if left.context <> right.context || not (same_items left.items right.items) then
    Refusal.refuse ("conflicting declaration bundle " ^ name)
  else
    let origins = union_origins left.origins right.origins in
    if origins == left.origins then left else {left with origins}

let transport_bundle theory (interpretation : interpretation) owner name entry =
  let items = List.map (function
      | Registration registration -> Registration {registration with origin = Transported;
          theorems = List.map (transport_theorem ~normalise:Conversion.beta_rule theory interpretation) registration.theorems}
      | Syntax notation ->
          (* Rigid templates keep their identity. Captured templates get a
             distinct identity per view, so competing instances remain
             separate productions. *)
          if Mixfix.captures notation = [] then Syntax notation else
          let generic = generic_dictionaries theory interpretation in
          let transported = Mixfix.map_captures (fun capture ->
              Kernel.substitute generic (Locale.transport_term interpretation.morphism capture)) notation in
          let short = try relative owner notation.name with Refusal.Refused _ -> notation.name in
          (* The copy is written where the source notation is: it keeps
             that declaration's origin, as an interpreted fact keeps the
             source's documentation. *)
          let copy = try
              Mixfix.make ~mode:transported.mode
                ~breaks:transported.breaks ~glued:transported.glued ~preferred:transported.preferred ~name:(Ident.qualify interpretation.prefix short)
                ~pattern:transported.pattern ~precedence:transported.precedence ~expansion:transported.expansion ()
            with Mixfix.Invalid {message; _} -> Refusal.refuse message in
          Syntax (Option.fold ~none:copy ~some:(fun origin -> Mixfix.locate origin copy) notation.origin)) entry.items in
  let context = match interpretation.target with None -> Global | Some owner -> Locale owner in
  Ident.qualify interpretation.prefix (relative owner name), {entry with context; items}

let propagate_bundles ?(through = everywhere) theory pending =
  let seen = Hashtbl.create 32 in
  let check_depth = depth_check theory and interpretations_of = interpretations_of theory in
  let rec loop theory = function
    | [] -> theory
    | (depth, name, entry) :: rest ->
        check_depth depth;
        let key = Ident.to_string name in
        if entry.context = Proof then Refusal.refuse "a proof-local bundle cannot be exported or imported";
        (* A bundle the theory holds already was admitted where it was
           declared, by a signature this one extends. *)
        let present = Names.find_opt key theory.bundles in
        let held = match present with Some old -> old == entry | None -> false in
        if not held then List.iter (function
            | Syntax notation ->
                let parameters = match entry.context with
                  | Locale owner -> Locale.parameters (Names.find owner theory.locales).specification
                  | Global | Proof -> [] in
                List.iter (fun value ->
                    if not (Kernel.Signature.admits_term (signature theory) value) then
                      Refusal.refuse ("notation " ^ Ident.to_string notation.name ^ " requires a different signature");
                    if unbound theory parameters value then
                      Refusal.refuse ("notation " ^ Ident.to_string notation.name
                        ^ " has an unbound parameter; interpret its captured parameters with closed terms or inside a locale that fixes them"))
                  (Mixfix.captures notation)
            | Registration {theorems; _} -> List.iter (fun theorem ->
                if not (Kernel.Signature.admits (signature theory) theorem)
                   || Kernel.context theorem <> [] || Kernel.hypotheses theorem <> []
                   || Kernel.free_variables (Kernel.conclusion theorem) <> [] then
                  Refusal.refuse ("bundle " ^ key ^ " has an unexported proof dependency");
                match entry.context with
                | Locale owner -> ignore (Locale.localise (Names.find owner theory.locales).specification theorem)
                | Global | Proof -> ()) theorems) entry.items;
        let theory = match present with
          | Some _ when held -> theory
          | Some old -> {theory with bundles = Names.add key (merge_bundle key old entry) theory.bundles}
          | None -> {theory with bundles = Names.add key entry theory.bundles} in
        if Hashtbl.mem seen key then loop theory rest else (
          Hashtbl.add seen key ();
          let jobs = match entry.context with
            | Global | Proof -> []
            | Locale owner ->
                List.filter_map (fun (interpretation : interpretation) ->
                    if not (through owner key interpretation) then None else
                    let name, entry = transport_bundle theory interpretation owner name entry in
                    Some (depth + 1, name, entry)) (interpretations_of owner) in
          loop theory (List.rev_append jobs rest)) in
  loop theory pending

let same_values left right =
  List.length left = List.length right && List.for_all2 (fun (a : Fact_value.t) (b : Fact_value.t) ->
      Locale.equivalent_theorems a.theorem b.theorem && a.cases = b.cases) left right

(* Whether the templates are the values, which are derived to find out unless
   they are the very ones. *)
let same_templates (templates : template list) values =
  List.length templates = List.length values
  && (List.for_all2 (fun (template : template) value -> template.value == value) templates values
      || same_values (List.map (fun (template : template) -> Deferred.force template.value) templates) (List.map Deferred.force values))

(* Forcing successive values of one locale often visits the same syntax.
   The per-domain memo belongs to that enumeration and is allocated only
   when it actually derives a value. *)
let local_sharer = Domain.DLS.new_key (fun () -> None)

let with_local_sharer work =
  match Domain.DLS.get local_sharer with
  | Some _ -> work ()
  | None ->
      Domain.DLS.set local_sharer (Some (lazy (Kernel.make_sharer ())));
      Fun.protect ~finally:(fun () -> Domain.DLS.set local_sharer None) work

(* A fact's value as a theory keeps it: its theorems made of the nodes
   shared by every theorem kept ({!Kernel.share}), so that the many facts
   stating something of one type hold one copy of what they have in
   common. *)
let shared_value (value : Fact_value.t) =
  Local_value_profile.measure "local-theorem-sharing" (fun () ->
      let share = match Domain.DLS.get local_sharer with
        | None -> Kernel.share
        | Some share -> Lazy.force share in
      Fact_value.restore ~theorem:(share value.theorem) ~cases:value.cases
        ~general:(Option.map share value.general) ~renamed:value.renamed)

let shared_deferred compute = Deferred.make (fun () -> shared_value (compute ()))

type derived = {
  opened_form : Fact_value.t Deferred.t;
  local_form : Fact_value.t Deferred.t option;
  transported_annotations : bool;
}
(** What a job carries to a template besides the value: the template opened
    in its receiver, and its localisation if that is in hand. *)

type job = {
  receiver : string option;
  (** The locale receiving the fact as a template, if any. *)
  fact : Ident.t;
  values : Fact_value.t Deferred.t list;
  pristine : Kernel.term list;
  (** One localised source conclusion for each value; see {!template}. *)
  derived : derived list;
  (** One for each value; none for a fact no locale receives, which is never
      transported further. *)
  job_origin : Source.range option;
  written : Source.range option;
  depth : int;
  job_derivation : derivation option;
  (** How the values were derived, if a theory image can record it. *)
}

type propagation_job = Carry of job | Unchanged_seed

(* What a transport derives depends only on the interpretation, the target
   locale and the source's values, never on the theory transporting it. A
   locale's fact and an interpretation of it meet again in every theory that
   joins both from imports that had only one: the derivations of the first
   meeting are found here, by the interpretation, and carried by each later
   one, so that every such theory shares them, derived at most once, rather
   than holding its own. The table is weak in the interpretation, which every
   derivation it holds names, so it is released with the theories holding the
   interpretation. *)
type transport_result = {
  result_values : Fact_value.t Deferred.t list;
  result_pristine : Kernel.term list;
  result_derived : derived list;
  (** An interpretation into no locale has no template forms. *)
}

type transport = {
  transported_target : Locale.t option;
  transported_values : Fact_value.t Deferred.t list;
  transported_openeds : Fact_value.t Deferred.t list;
  transported : transport_result;
}

module Transports = Ephemeron.K1.Make (struct
  type t = interpretation
  let equal = ( == )
  let hash (interpretation : interpretation) = Hashtbl.hash (Ident.to_string interpretation.prefix, interpretation.source)
end)

let transports : (string, transport list) Hashtbl.t Transports.t = Transports.create 64
let transports_lock = Mutex.create ()

(* At most this many derivations of one fact along one interpretation, for
   sources that differ as successive checks of a theory do. *)
let transports_per_fact = 4

let shared_transport (interpretation : interpretation) short target sources derive =
  let key = Ident.to_string short in
  let rec same_sources sources values pristine openeds =
    match sources, values, pristine, openeds with
    | [], [], [], [] -> true
    | (template : template) :: sources, value :: values, term :: pristine, opened :: openeds ->
        template.value == value && template.pristine == term && template.opened == opened
        && same_sources sources values pristine openeds
    | _ -> false in
  let same entry =
    Option.equal ( == ) entry.transported_target target
    && same_sources sources entry.transported_values entry.transported.result_pristine entry.transported_openeds in
  Mutex.protect transports_lock (fun () ->
      let table = match Transports.find_opt transports interpretation with
        | Some table -> table
        | None -> let table = Hashtbl.create 16 in Transports.replace transports interpretation table; table in
      let known = Option.value ~default:[] (Hashtbl.find_opt table key) in
      match List.find_opt same known with
      | Some entry -> entry.transported
      | None ->
          let transported = derive () in
          let entry = {transported_target = target;
                       transported_values = List.map (fun (template : template) -> template.value) sources;
                       transported_openeds = List.map (fun (template : template) -> template.opened) sources;
                       transported} in
          Hashtbl.replace table key (entry :: List.filteri (fun index _ -> index < transports_per_fact - 1) known);
          transported)

(* The values a fact of the source locale, whose templates are [sources], has
   across an interpretation, with what its target's template derives from
   each, in the [locales] holding the target. *)
let transport_values locales (interpretation : interpretation) short sources =
  let target = Option.map (fun owner -> (Names.find owner locales).specification) interpretation.target in
  (* Nothing is derived until it is asked for, and the derivation holds the
     interpretation and the source's values, never the theory. *)
  shared_transport interpretation short target sources @@ fun () ->
    let generalised = interpretation.generalised in
    let bridged = Locale.bridged ~generalised ~target interpretation.morphism in
    let derive_value ({value; pristine; opened; may_have_annotations; _} : template) =
      let prepare () =
        let opened = Local_value_profile.measure "local-source-opened" (fun () -> Deferred.force opened) in
        Local_value_profile.measure "local-bridge-prefix" (fun () ->
            Locale.prepare_transport ~pristine ~generalised ~target interpretation.morphism opened.Fact_value.theorem) in
      (* Only a locale receiving templates can ask for multiple stages.
         Retain a successful prefix without retaining a failure: each stage
         still handles refusals and cancellation as it did on its own. *)
      let prepared = match target with
        | Some _ when bridged ->
            let kept = Atomic.make None in
            (fun () -> match Atomic.get kept with
              | Some prefix -> prefix
              | None ->
                  let prefix = prepare () in
                  if Atomic.compare_and_set kept None (Some prefix) then prefix else Option.get (Atomic.get kept))
        | Some _ | None -> prepare in
      let plain_bridge = bridged && not may_have_annotations in
      let derive stage fallback = shared_deferred (fun () ->
          let source = lazy (Local_value_profile.measure "local-source-exported" (fun () -> Deferred.force value)) in
          if not plain_bridge then ignore (Lazy.force source);
          let theorem = if not bridged then None else
              try
                let prefix = prepared () in
                Some (Local_value_profile.measure "local-bridge" (fun () -> Locale.transport_prepared stage prefix))
              with Refusal.Refused _ -> None in
          match theorem with
          | Some theorem when plain_bridge ->
              (* This checked bridge used the opened theorem. The closed
                 export would supply no presentation information here. *)
              Fact_value.make theorem
          | Some theorem ->
              Local_value_profile.measure "local-transport-metadata" (fun () -> Fact_value.map (fun _ -> theorem) (Lazy.force source))
          | None ->
              let source = Lazy.force source in
              Local_value_profile.measure "local-transport-fallback" (fun () -> fallback source)) in
      let exported = derive Locale.Exported (fun value ->
          Fact_value.map (transport_with ~pristine ~target interpretation) value) in
      exported, derive in
    let result_pristine = List.map (fun (template : template) -> template.pristine) sources in
    match target with
    | None -> {result_values = List.map (fun template -> fst (derive_value template)) sources;
               result_pristine; result_derived = []}
    | Some specification ->
        let result_values, result_derived = List.split (List.map (fun (template : template) ->
            let exported, derive = derive_value template in
            let opened_form = derive Locale.Opened (fun _ ->
                Fact_value.map (Locale.opened specification) (Deferred.force exported)) in
            let local_form = Some (derive Locale.Localised (fun _ ->
                Fact_value.map (Locale.localise_opened specification) (Deferred.force opened_form))) in
            exported, {opened_form; local_form; transported_annotations = template.may_have_annotations}) sources) in
        {result_values; result_pristine; result_derived}

let transport_fact theory (interpretation : interpretation) short sources depth =
  let transported = transport_values theory.locales interpretation short sources in
  { receiver = interpretation.target; fact = Ident.qualify interpretation.prefix short;
    values = transported.result_values; pristine = transported.result_pristine;
    derived = transported.result_derived;
    job_origin = interpretation.origin; written = None; depth;
    job_derivation = Some (Transport {through = interpretation; short; sources}) }

(** Publish each fact and extend the templates of its owning locale, then
    carry it along every interpretation of that locale. Facts reached along
    several routes, or already present, must be {!same_values}: the same
    statements up to alpha-conversion, the same grades and the same case
    metadata. *)
let propagate ?control ?(through = everywhere) ?interpretations theory pending =
  let control = Search_control.resolve control in
  let seen = Hashtbl.create 32 in
  let check_depth = depth_check theory in
  let interpretations_of = match interpretations with
    | Some lookup -> lookup | None -> interpretations_of theory in
  let rec loop theory = function
    | [] -> theory
    | Unchanged_seed :: rest ->
        Search_control.poll control;
        check_depth 0;
        loop theory rest
    | Carry job :: rest ->
        Search_control.poll control;
        check_depth job.depth;
        let canonical = Ident.to_string job.fact in
        let theory = match Names.find_opt canonical theory.facts with
          | None ->
              let theory = if job.depth = 0
                then publish_raw ?origin:job.job_origin ?written:job.written theory job.fact ~cells:job.values
                    (List.map Deferred.force job.values)
                else publish_deferred ?origin:job.job_origin ?written:job.written ?derivation:job.job_derivation theory
                    job.fact job.values in
              if job.depth = 0 then record_entity theory {kind = Fact; name = job.fact} else theory
          | Some stored when same_cells stored.cells job.values
                             || same_values (stored_values stored) (List.map Deferred.force job.values) -> theory
          | Some _ -> Refusal.refuse ("conflicting interpreted fact " ^ canonical) in
        if Hashtbl.mem seen (job.receiver, canonical) then loop theory rest else (
        Hashtbl.add seen (job.receiver, canonical) ();
        match job.receiver with
         | None -> loop theory rest
         | Some owner ->
             let entry = Names.find owner theory.locales in
             let short = relative owner job.fact in
             let key = Ident.to_string short in
             (* The job's templates, which are carried onward: the owner's
                own when it has these already. *)
             let specification = entry.specification in
             let templates () = List.map2 (fun (value, pristine) derived ->
                 let local = match derived.local_form with
                   | Some local -> local
                   | None -> shared_deferred (fun () ->
                       Local_value_profile.measure "local-template-localisation" (fun () ->
                           Fact_value.map (Locale.localise_opened specification) (Deferred.force derived.opened_form))) in
                 {value; pristine; local; opened = derived.opened_form;
                  may_have_annotations = derived.transported_annotations}) (List.combine job.values job.pristine) job.derived in
             let theory, sources = match Names.find_opt key entry.templates with
               | Some existing when same_templates existing job.values ->
                   let held = List.compare_lengths existing job.derived = 0
                              && List.for_all2 (fun (template : template) value -> template.value == value) existing job.values
                              && List.for_all2 (fun (template : template) derived -> template.opened == derived.opened_form)
                                   existing job.derived
                              && List.for_all2 (fun (template : template) term -> template.pristine == term)
                                   existing job.pristine in
                   theory, if held then existing else templates ()
               | Some _ -> Refusal.refuse ("conflicting locale fact " ^ canonical)
               | None ->
                   let templates = templates () in
                   {theory with locales = Names.add owner {entry with templates = Names.add key templates entry.templates} theory.locales},
                   templates in
             let jobs = List.filter_map (fun (interpretation : interpretation) ->
                 if not (through owner key interpretation) then None
                 else Some (Carry (transport_fact theory interpretation short sources (job.depth + 1))))
                 (interpretations_of owner) in
             loop theory (List.rev_append jobs rest)) in
  loop theory pending

(** The interpretation whose prefix namespace contains a name, if any. *)
let reserving_in interpretations name =
  let components = Ident.components name in
  List.find_opt (fun (interpretation : interpretation) ->
      let prefix = Ident.components interpretation.prefix in
      List.length components > List.length prefix
      && List.filteri (fun index _ -> index < List.length prefix) components = prefix) interpretations

let reserving theory = reserving_in theory.interpretations

let publish_values ?origin ?written theory name values =
  let values = List.map shared_value values in
  let canonical = Ident.to_string name in
  fresh_fact theory canonical;
  Option.iter (fun (interpretation : interpretation) ->
      Refusal.refuse ("fact " ^ canonical ^ " lies in the namespace of interpretation " ^ Ident.to_string interpretation.prefix
                ^ ", which is reserved for the facts it transports")) (reserving theory name);
  let opened = Option.map (fun owner ->
      let specification = (Names.find owner theory.locales).specification in
      specification, List.map (fun (value : Fact_value.t) -> Fact_value.map (Locale.opened specification) value) values) theory.target in
  let pristine = match opened with
    | Some (specification, opened) ->
        List.map (fun (value : Fact_value.t) -> Kernel.share_term (Locale.consequent specification value.theorem)) opened
    | None -> List.map (fun (value : Fact_value.t) -> Kernel.conclusion value.theorem) values in
  let derived = match opened with
    | Some (_, opened) ->
        List.map2 (fun (source : Fact_value.t) value ->
            {opened_form = Deferred.ready (shared_value value); local_form = None;
             transported_annotations = Option.is_some source.cases || source.renamed <> []}) values opened
    | None -> [] in
  propagate theory [Carry {receiver = theory.target; fact = name; values = List.map Deferred.ready values; pristine; derived;
                           job_origin = origin; written; depth = 0; job_derivation = None}]

let publish ?origin theory name theorems =
  publish_values ?origin theory name (List.map Fact_value.make theorems)

(* The [count] values of the theorems [derive] gives, each derived where
   first asked for. *)
let derived_cells name ~count derive =
  let values = Deferred.make (fun () ->
      let theorems = derive () in
      if List.length theorems <> count then
        Internal_error.violated ("fact " ^ Ident.to_string name ^ " derives other than the theorems it promised");
      Array.of_list (List.map (fun theorem -> shared_value (Fact_value.make theorem)) theorems)) in
  List.init count (fun index -> Deferred.make (fun () -> (Deferred.force values).(index)))

(* The distinctness rules of the datatype of this name, from the datatypes
   registered in [environment], derived when the function returned is
   applied. *)
let distinctness_theorems environment datatype =
  let datatype = Datatype.datatype environment datatype in
  fun () -> Datatype.distinct datatype

(* The [count] distinctness rules of the datatype of this name, derived where
   the fact is first cited: a family as large as an indexed datatype's,
   which a procedure stands for among the simplifier's rules. A fact of a
   locale's context is derived at once, since its interpretations carry what
   it states. *)
let publish_distinctness ?origin theory name ~count datatype =
  let derivation = Distinctness datatype in
  let derive = distinctness_theorems (Environment.create theory.state) datatype in
  if Option.is_some theory.target then publish ?origin theory name (derive ())
  else begin
    Option.iter (fun (interpretation : interpretation) ->
        Refusal.refuse ("fact " ^ Ident.to_string name ^ " lies in the namespace of interpretation "
                  ^ Ident.to_string interpretation.prefix ^ ", which is reserved for the facts it transports"))
      (reserving theory name);
    let cells = derived_cells name ~count derive in
    record_entity (publish_deferred ?origin ~derivation theory name cells) {kind = Fact; name}
  end

(** Reject a name that cannot be a namespace, saying which component is at
    fault, rather than letting {!Ident.namespace} escape as an exception. *)
let check_namespace kind name =
  match List.find_opt (fun component -> not (Char.uppercase_ascii component.[0] = component.[0]
                                               && Char.lowercase_ascii component.[0] <> component.[0]))
          (Ident.components name) with
  | Some component ->
      Refusal.refuse (kind ^ " " ^ Ident.to_string name ^ " must be a namespace path, but its component " ^ component
                ^ " does not start with an uppercase letter")
  | None -> ignore (Ident.namespace name)

let define_locale theory name specification =
  ignore (Locale.make (signature theory) ~parameters:(Locale.parameters specification) ~assumptions:(Locale.assumptions specification));
  check_namespace "locale name" name;
  let short = match Ident.components name with [name] -> Some name | _ -> None in
  let name = Namespace.qualify theory.scope name in
  let key = Ident.to_string name in
  if Names.mem key theory.locales then Refusal.refuse ("locale " ^ key ^ " is already declared");
  let scope = Option.fold ~none:theory.scope ~some:(fun short -> Namespace.alias short name theory.scope) short in
  record_entity {theory with scope; locales = Names.add key {specification; templates = Names.empty; registrations = Registrations.empty} theory.locales}
    {kind = Locale; name}

let define_macro ?origin theory name script =
  let name = Namespace.qualify theory.scope name in
  let key = Ident.to_string name in
  if Names.mem key theory.macros then Refusal.refuse ("proof method " ^ key ^ " is already declared");
  record_entity
    {theory with macros = Names.add key {macro_name = name; macro_script = script; macro_definition = theory; macro_origin = origin} theory.macros}
    {kind = Method; name}

let find_macro theory name = Names.find_opt (Ident.to_string name) theory.macros

let macro_names theory = List.map (fun (name, _) -> Ident.of_string name) (Names.bindings theory.macros)

let frame theory saved = {frame_scope = theory.scope; frame_target = theory.target; saved; frame_lexical = theory.lexical}

let enter_locale theory name =
  let name, specification = locale theory name in
  if Option.is_some theory.target then Refusal.refuse "close the current locale context before opening another";
  let owner = Ident.to_string name in
  (* The body sees the lexical scope around the opening (its opens, aliases,
     notation and the prelude) from inside the locale's namespace, whose
     members shadow outer names. Interpretation prefixes are persistent
     members of the locale namespace: recreate their short aliases, which
     otherwise disappear with the original opening's lexical scope. Nested
     namespace aliases stay inside that scope. *)
  let scope = List.fold_left (fun scope (interpretation : interpretation) ->
      if interpretation.target <> Some owner then scope else
      let relative = try Some (relative owner interpretation.prefix) with Refusal.Refused _ -> None in
      match Option.map Ident.components relative with
      | Some [short] ->
          let scope = Namespace.alias short interpretation.prefix scope in
          if interpretation.inherited then Namespace.inherit_members interpretation.prefix scope else scope
      | _ -> scope) (Namespace.members name theory.scope) theory.interpretations in
  let mine = List.rev (List.filter (fun (interpretation : interpretation) -> interpretation.target = Some owner) theory.interpretations) in
  let scope, _ = List.fold_left (fun (scope, before) (interpretation : interpretation) ->
      let earlier = if interpretation.inherited then before else [] in
      nest_parents theory ~earlier interpretation scope, if interpretation.inherited then before @ [interpretation] else before)
      (scope, []) mine in
  let state = Registrations.fold (fun (attribute, theorem) state ->
      install_registration state (attribute, Locale.localise specification theorem))
      (Names.find (Ident.to_string name) theory.locales).registrations theory.state in
  {theory with scope; parents = frame theory (Some theory.state) :: theory.parents; target = Some owner; state}

(* What a theory's ancestry and imports determine, computed once for the
   last ancestry a domain asked about: every hint and support query of a
   theory's check asks again. The ancestry and imports key an ephemeron, as
   each of the identity caches below is keyed, so that the cache holds no
   theory alive by itself. *)
let by_ancestry key theory compute =
  match Option.bind (Domain.DLS.get key) (fun entry -> Ephemeron.K2.query entry theory.ancestors theory.imported) with
  | Some found -> found
  | None ->
      let found = Work_budget.uncharged compute in
      Domain.DLS.set key (Some (Ephemeron.K2.make theory.ancestors theory.imported found));
      found

(* The names an ancestry walk has visited, by their interned identifiers
   ({!field-ancestor_id}). *)
let unmarked () = ref (Bytes.make 256 '\000')

(* Whether the ancestor's name was unvisited, marking it visited. *)
let mark marks ancestor =
  let id = ancestor.ancestor_id in
  if id >= Bytes.length !marks then (
    let grown = Bytes.make (max (id + 1) (2 * Bytes.length !marks)) '\000' in
    Bytes.blit !marks 0 grown 0 (Bytes.length !marks);
    marks := grown);
  Bytes.get !marks id = '\000' && (Bytes.set !marks id '\001'; true)

(* The interpretations of the loaded ancestry, each prefix once, whether or
   not an import makes it visible here. *)
let ancestry_interpretations = Domain.DLS.new_key (fun () -> None)

(* The sublocale edges a locale's short names follow: the theory's own and
   those of its whole ancestry. A parent belongs to the locale it extends, so
   the names it lends, which only shorten names of facts the locale's entry
   holds, do not depend on importing the theory that declared it. Each edge
   comes with whether only the ancestry has it, no import making it
   visible. *)
let parent_edges theory =
  let ancestral = by_ancestry ancestry_interpretations theory (fun () ->
      let prefixes = Hashtbl.create 256 and visited = unmarked () in
      let rec visit found ancestor =
        if not (mark visited ancestor) then found else begin
          let found = List.fold_left (fun found (edge : interpretation) ->
              let prefix = Ident.to_string edge.prefix in
              if Hashtbl.mem prefixes prefix then found
              else (Hashtbl.add prefixes prefix (); edge :: found)) found ancestor.ancestor_interpretations in
          List.fold_left visit found ancestor.ancestor_parents
        end in
      List.rev (List.fold_left visit [] theory.ancestors)) in
  let own = Hashtbl.create 64 in
  List.iter (fun (edge : interpretation) -> Hashtbl.replace own (Ident.to_string edge.prefix) ()) theory.interpretations;
  List.map (fun edge -> edge, false) theory.interpretations
  @ List.filter_map (fun (edge : interpretation) ->
      if Hashtbl.mem own (Ident.to_string edge.prefix) then None else Some (edge, true)) ancestral

(* The canonical name a fact-like name denotes, among those [exists] admits. *)
let resolve_named theory ~exists name =
  (* A fact such as [c.def] belongs to the declaration its first component
     names, which resolves exactly as that constant or type would here,
     whatever its capitalisation. *)
  let declared name =
    let signature = signature theory in
    Option.is_some (Kernel.constant_type_opt signature name)
    || Option.is_some (Kernel.type_arity_opt signature name) in
  let candidates = match Ident.components name with
    | first :: (_ :: _ as rest) ->
        let owner = Option.to_list (Namespace.resolve theory.scope ~exists:declared (Ident.make [first])) in
        let relative = if first.[0] >= 'a' && first.[0] <= 'z'
          then [Namespace.qualify theory.scope (Ident.make [first])] else [] in
        List.map (fun root -> Ident.make (Ident.components root @ rest)) (owner @ relative) @ [name]
    | _ -> [name] in
  List.find_map (fun candidate -> Namespace.resolve theory.scope ~exists candidate) candidates

(* The names an open locale's facts and assumptions are also known by: a
   label [P.rest] of an unlabelled parent [P] is [rest] as well, as the
   parent's members are the locale's own, unless the locale has a fact
   [rest] or several such parents provide one. The parent's own members
   include those of its unlabelled parents, so a label [P.Q.rest] is also
   [Q.rest], [P.rest] and [rest], through any depth of parents; a labelled
   parent [L] keeps its label but lends the same shortenings, as [L.rest].
   The nearer parent provides a name that several do, and a fact that
   several routes provide, as a grandparent of two parents does, is one
   fact and keeps its short name, as are two facts that agree once their
   class coercions take the canonical routes. A short name that only edges
   no import makes visible lend fills a gap: it does not hide a theory fact
   that the imports make visible by that name, as an imported [mul_comm]
   about the naturals beside a carrier ring's [mul_comm]. Also the names
   several parents provide different facts by, for the diagnostic of citing
   one. Also the short names an imported fact keeps, which a theory-level
   citation of the locale reads as that fact too ({!resolve_fact}). *)
let compute_inherited_aliases theory owner entry =
  let edges = parent_edges theory in
  let parents = Hashtbl.create 8 in
  let parents locale = match Hashtbl.find_opt parents locale with
    | Some found -> found
    | None ->
        let found = List.filter_map (fun ((interpretation : interpretation), lent) ->
            if interpretation.target <> Some locale then None
            else Option.map (fun prefix -> Ident.to_string prefix, interpretation.source, interpretation.inherited, lent)
                (try Some (relative locale interpretation.prefix) with Refusal.Refused _ -> None))
            edges in
        Hashtbl.replace parents locale found;
        found in
  (* Whether [label], a name of [locale], is spelt as its declaration is: it
     begins with the prefix of a parent edge only the ancestry has, the
     namespace of the locale that declares the fact, and goes on with no
     prefix of an edge into that locale, which would spell an instance of the
     fact reached through it.  A spelling that keeps the prefix of an edge
     that an import makes visible first names the instance along it. *)
  let keeps_declared locale label =
    List.exists (fun (prefix, source, _, lent) ->
        let qualified = prefix ^ "." in
        lent && String.starts_with ~prefix:qualified label
        && (let rest = String.sub label (String.length qualified) (String.length label - String.length qualified) in
            not (List.exists (fun (inner, _, _, _) -> String.starts_with ~prefix:(inner ^ ".") rest) (parents source))))
      (parents locale) in
  (* Each name [label] of [locale] has apart from itself, with the number
     of parent prefixes it drops and whether it follows an edge only the
     ancestry has: what remains once the prefix of an unlabelled parent is
     dropped, however many of the parent's own prefixes are dropped in turn
     or kept.  A spelling as the declaration of the fact is spelt follows an
     edge only the ancestry has as well. *)
  let rec spellings locale label =
    List.concat_map (fun (prefix, source, inherited, lent) ->
        let qualified = prefix ^ "." in
        if not (String.starts_with ~prefix:qualified label) then [] else
        let rest = String.sub label (String.length qualified) (String.length label - String.length qualified) in
        let deeper = spellings source rest in
        (if inherited then (rest, 1, lent || keeps_declared source rest) :: List.map (fun (name, dropped, lent') -> name, dropped + 1, lent || lent') deeper
         else [])
        @ List.map (fun (name, dropped, lent') -> qualified ^ name, dropped, lent || lent') deeper) (parents locale) in
  let facts = Names.bindings entry.templates in
  let assumptions = Locale.assumptions entry.specification in
  let labels = List.map fst facts @ List.map fst assumptions in
  let own = Hashtbl.create (List.length labels) in
  List.iter (fun label -> Hashtbl.replace own label ()) labels;
  (* The providers of each short name, in the order the candidates come,
     and the short names in the order each first comes. *)
  let providers = Hashtbl.create 64 and visible = Hashtbl.create 64 in
  let own_name = String.starts_with ~prefix:(owner ^ ".") in
  let outside name = Names.mem name theory.facts && not (own_name name) in
  (* Few of a locale's many short names are the name of a fact outside it,
     and seeking one tries every open namespace. *)
  let may_resolve = lazy (Namespace.may_resolve theory.scope ~exists:outside (fun visit ->
      Names.iter (fun name _ -> if not (own_name name) then visit name) theory.facts)) in
  let imported short =
    let name = Ident.of_string short in
    Lazy.force may_resolve name && Option.is_some (Namespace.resolve theory.scope ~exists:outside name) in
  let shorts = List.fold_left (fun shorts label ->
      List.fold_left (fun shorts (short, dropped, lent) ->
          if Hashtbl.mem own short then shorts else begin
            if not lent then Hashtbl.replace visible short ();
            match Hashtbl.find_opt providers short with
            | Some earlier -> Hashtbl.replace providers short ((label, dropped) :: earlier); shorts
            | None -> Hashtbl.replace providers short [label, dropped]; short :: shorts
          end)
        shorts (List.sort_uniq compare (spellings owner label))) [] labels |> List.rev
    |> List.partition (fun short -> Hashtbl.mem visible short || not (imported short)) in
  let shorts, yielded = shorts in
  let table bindings =
    let table = Hashtbl.create (List.length bindings) in
    List.iter (fun (label, value) -> if not (Hashtbl.mem table label) then Hashtbl.add table label value) bindings;
    table in
  let facts = table facts and assumptions = table assumptions in
  (* A statement with each route of class coercions put in the canonical
     one the coherence laws lead to, as the elaborator writes it: two
     parents' assumptions can state one thing at two routes to the same
     instance, as the semimodule structure of a vector space and of an
     inner product space reach the semiring of the reals. *)
  let dictionaries = lazy (Rules.dictionaries (environment theory).reasoner) in
  let canonical term =
    match Dictionary_matching.canonical_dictionaries (Lazy.force dictionaries) term with
    | Some equation -> Syntax.right_side (Kernel.conclusion equation)
    | None -> term
    | exception Refusal.Refused _ -> term in
  let canonically_equal a b = Kernel.alpha_equal a b || Kernel.alpha_equal (canonical a) (canonical b) in
  let canonical_theorems (left : Fact_value.t) (right : Fact_value.t) =
    left.cases = right.cases
    && canonically_equal (Kernel.conclusion left.theorem) (Kernel.conclusion right.theorem)
    && List.length (Kernel.hypotheses left.theorem) = List.length (Kernel.hypotheses right.theorem)
    && List.for_all2 canonically_equal (Kernel.hypotheses left.theorem) (Kernel.hypotheses right.theorem) in
  let same_label left right =
    match Hashtbl.find_opt facts left, Hashtbl.find_opt facts right with
    | Some a, Some b ->
        same_templates a (List.map (fun (t : template) -> t.value) b)
        || (List.length a = List.length b
            && List.for_all2 (fun (x : template) (y : template) ->
                canonical_theorems (Deferred.force x.value) (Deferred.force y.value)) a b)
    | None, None -> (match Hashtbl.find_opt assumptions left, Hashtbl.find_opt assumptions right with
        | Some a, Some b -> canonically_equal a b
        | _ -> false)
    | _ -> false in
  (* Of several providers of one fact, one already at the canonical routes,
     so that the name stands for the same statement whatever their order. *)
  let at_canonical label =
    match Hashtbl.find_opt facts label, Hashtbl.find_opt assumptions label with
    | Some templates, _ -> List.for_all (fun (t : template) ->
        let value = Deferred.force t.value in
        let conclusion = Kernel.conclusion value.theorem in
        Kernel.alpha_equal conclusion (canonical conclusion)) templates
    | None, Some term -> Kernel.alpha_equal term (canonical term)
    | None, None -> false in
  List.fold_left (fun (aliases, ambiguous) short ->
      let providers = List.rev (Hashtbl.find providers short) in
      let nearest = List.fold_left (fun least (_, dropped) -> min least dropped) max_int providers in
      match List.map fst (List.filter (fun (_, dropped) -> dropped = nearest) providers) with
      | [ label ] -> (short, label) :: aliases, ambiguous
      | label :: others when List.for_all (same_label label) others ->
          let chosen = match List.find_opt at_canonical (label :: others) with Some found -> found | None -> label in
          (short, chosen) :: aliases, ambiguous
      | labels -> aliases, (short, labels) :: ambiguous) ([], []) shorts
  |> fun (aliases, ambiguous) -> (List.rev aliases, List.rev ambiguous, yielded)

(* The aliases of the open locale, computed once for each state of its
   entry and of the interpretations: every proof step in a locale asks for
   them, and a locale with many facts and parents has many spellings. *)
let inherited_alias_cache = Domain.DLS.new_key (fun () -> None)

let inherited_names theory = match theory.target with
  | None -> ([], [], [])
  | Some owner ->
      let entry = Names.find owner theory.locales in
      match Option.bind (Domain.DLS.get inherited_alias_cache) (fun cached ->
          Ephemeron.K2.query cached theory.interpretations entry) with
      | Some (cached_owner, names) when String.equal cached_owner owner -> names
      | _ ->
          let names = Work_budget.uncharged (fun () -> compute_inherited_aliases theory owner entry) in
          Domain.DLS.set inherited_alias_cache (Some (Ephemeron.K2.make theory.interpretations entry (owner, names)));
          names

(* The short names several parents provide different facts by, with the
   labels of those facts. *)
let ambiguous_aliases theory = let _, ambiguous, _ = inherited_names theory in ambiguous

(* The names the open locale's own namespaces shorten its labels to: a
   label [Q.rest] is [rest] as well where the scope opens the locale's
   namespace [Q], or is inside it, and reads [rest] as that label's fact,
   exactly as it reads a term under [Q] ({!Namespace.lookup}). A spelling
   the scope reads as another fact, such as an enclosing namespace's or
   one that several opened namespaces provide, is not given, nor one the
   locale's labels or the names [taken] by its parents already have. A
   name qualified by the locale itself is no such spelling, and names the
   exported fact. *)
let opened_aliases theory owner entry taken =
  match Namespace.visible_within (Ident.of_string owner) theory.scope with
  | [] -> []
  | visible ->
      let depth = List.length (Ident.components (Ident.of_string owner)) in
      let prefixes = List.map (fun path -> List.filteri (fun index _ -> index >= depth) (Ident.components path)) visible in
      let labels = List.map fst (Names.bindings entry.templates) @ List.map fst (Locale.assumptions entry.specification) in
      let local = Hashtbl.create (List.length labels) and spelt = Hashtbl.create (List.length labels) in
      List.iter (fun label -> Hashtbl.replace local (owner ^ "." ^ label) (); Hashtbl.replace spelt label ()) labels;
      List.iter (fun name -> Hashtbl.replace spelt name ()) taken;
      let exists name = Names.mem name theory.facts || Hashtbl.mem local name in
      let rec strip prefix components = match prefix, components with
        | [], rest -> Some rest
        | first :: prefix, component :: rest when String.equal first component -> strip prefix rest
        | _ :: _, _ -> None in
      List.concat_map (fun label ->
          let components = String.split_on_char '.' label in
          List.filter_map (fun prefix ->
              match strip prefix components with
              | Some (_ :: _ as rest) ->
                  let spelling = String.concat "." rest in
                  if Hashtbl.mem spelt spelling then None
                  else (match Option.bind (Ident.of_string_opt spelling) (resolve_named theory ~exists) with
                      | Some found when String.equal (Ident.to_string found) (owner ^ "." ^ label) ->
                          Hashtbl.replace spelt spelling (); Some (spelling, label)
                      | Some _ | None -> None
                      | exception Refusal.Refused _ -> None)
              | Some [] | None -> None) prefixes) labels

let label_aliases theory = match theory.target with
  | None -> []
  | Some owner ->
      let inherited, _, _ = inherited_names theory in
      inherited @ opened_aliases theory owner (Names.find owner theory.locales) (List.map fst inherited)

let locale_labels theory = match theory.target with
  | None -> []
  | Some owner ->
      let entry = Names.find owner theory.locales in
      List.sort_uniq String.compare
        (List.map fst (Locale.assumptions entry.specification) @ List.map fst (Names.bindings entry.templates)
         @ List.map fst (label_aliases theory))

(* The open locale's own copy of a fact one of its ancestor locales declares:
   the label that reaches, along the chain of parent edges it spells, the
   locale [S] that declares the fact [S.rest] under the rest of its name.
   Several prefixes of the fact's name may be locales, and several chains may
   lead to one; the walk stops at the first label the locale holds, and at a
   bounded number of edges, as it serves only a diagnostic. With the label,
   the locale that declares the fact. *)
let locale_copy_label theory owner entry generic =
  let edges = lazy (parent_edges theory) in
  let parents = Hashtbl.create 8 in
  let parents locale = match Hashtbl.find_opt parents locale with
    | Some found -> found
    | None ->
        let found = List.filter_map (fun ((interpretation : interpretation), _) ->
            if interpretation.target <> Some locale then None
            else Option.map (fun prefix -> Ident.to_string prefix ^ ".", interpretation.source)
                (try Some (relative locale interpretation.prefix) with Refusal.Refused _ -> None))
            (Lazy.force edges) in
        Hashtbl.replace parents locale found;
        found in
  let held label =
    Names.mem label entry.templates || List.mem_assoc label (Locale.assumptions entry.specification) in
  let components = Ident.components generic in
  let split count =
    String.concat "." (List.filteri (fun index _ -> index < count) components),
    String.concat "." (List.filteri (fun index _ -> index >= count) components) in
  let declaring = List.filter_map (fun count ->
      let locale, rest = split count in
      if Names.mem locale theory.locales && not (String.equal locale owner) then Some (locale, rest) else None)
      (List.init (max 0 (List.length components - 1)) succ) in
  let budget = ref 1000 in
  let rec walk chain locale target rest =
    List.find_map (fun (prefix, source) ->
        decr budget;
        if !budget < 0 then None
        else if String.equal source target then
          (if held (chain ^ prefix ^ rest) then Some (chain ^ prefix ^ rest, target) else None)
        else walk (chain ^ prefix) source target rest) (parents locale) in
  List.find_map (fun (target, rest) -> walk "" owner target rest) declaring

(* The open locale's copy of a fact an ancestor locale declares
   ({!locale_copy_label}): its shortest spelling, by the fewest components
   and then the fewest characters, among its label and the names the locale
   lends it by ({!label_aliases}), with the locale that declares the fact. *)
let locale_copy theory (fact : fact) = match theory.target with
  | None -> None
  | Some owner ->
      let generic = Ident.to_string fact.name in
      if String.starts_with ~prefix:(owner ^ ".") generic then None else
      let entry = Names.find owner theory.locales in
      Option.map (fun (label, declaring) ->
          let spellings = List.filter_map (fun (alias, aliased) ->
              if String.equal aliased label then Some alias else None) (label_aliases theory) in
          let size spelling = List.length (String.split_on_char '.' spelling), String.length spelling in
          let shortest = List.fold_left (fun best spelling ->
              if compare (size spelling) (size best) < 0 then spelling else best) label spellings in
          Ident.of_string shortest, declaring)
        (locale_copy_label theory owner entry fact.name)

(* A diagnostic's work, charged to no proof's budget, and with no copy
   named where the theory cannot say. *)
let copy_note theory written (fact : fact) =
  match Work_budget.uncharged (fun () -> locale_copy theory fact) with
  | exception Refusal.Refused _ -> None
  | copy ->
      Option.map (fun (spelling, declaring) ->
          Printf.sprintf "%s names %s of the locale %s, whose assumptions stay premises for the citation to discharge; \
                          the open locale's own copy, whose assumptions its context discharges, is cited as %s"
            (Ident.to_string written)
            (if Ident.equal fact.name written then "the generic fact" else "the generic fact " ^ Ident.to_string fact.name)
            declaring (Ident.to_string spelling),
          spelling) copy

(* Each template has a local form which is kept once it is forced. *)
let local_values_with_aliases theory read_aliases = match theory.target with
  | None -> []
  | Some name ->
      let entry = Names.find name theory.locales in
      let demanded = match theory.local_demand with
        | None -> fun _ -> true
        | Some wanted -> wanted in
      let values = with_local_sharer (fun () ->
          Names.bindings entry.templates |> List.filter_map (fun (short, templates) ->
              if not (demanded short) then None else
              Some (short, List.map (fun (template : template) -> Deferred.force template.local) templates))) in
      let labelled = Hashtbl.create (List.length values) in
      List.iter (fun (label, found) -> Hashtbl.replace labelled label found) values;
      values @ List.filter_map (fun (alias, label) ->
          Option.map (fun found -> alias, found) (Hashtbl.find_opt labelled label)) (read_aliases ())

(* Whether [word] occurs in [text]. *)
let mentions text word =
  let length = String.length word in
  let rec from start = match String.index_from_opt text start word.[0] with
    | None -> false
    | Some index -> index + length <= String.length text
                    && (String.equal (String.sub text index length) word || from (index + 1)) in
  length = 0 || from 0

let restrict_local_facts theory ~citing =
  if Option.is_none theory.target then theory else
  (* A fact is cited by its label, however the locale's namespaces and
     parents qualify it, which ends in the name it has in its locale; or by
     its statement between quotation marks, which names no fact. *)
  let cited label =
    let base = match String.rindex_opt label '.' with
      | Some dot -> String.sub label (dot + 1) (String.length label - dot - 1)
      | None -> label in
    mentions citing base in
  {theory with local_demand = if mentions citing "\u{2039}" then None else Some cited}

let local_fact_count theory = match theory.target with
  | None -> 0
  | Some owner ->
      Names.fold (fun _ templates count -> count + List.length templates) (Names.find owner theory.locales).templates 0

let unrestrict_local_facts theory =
  if Option.is_none theory.local_demand then theory else {theory with local_demand = None}

let local_values theory = local_values_with_aliases theory (fun () -> label_aliases theory)

let local_theorems values = List.map (fun (name, values) -> name, Fact_value.theorems values) values
let local_facts theory = local_theorems (local_values theory)

let prepare_local_facts theory =
  let aliases = label_aliases theory in
  aliases, (fun () -> local_theorems (local_values_with_aliases theory (fun () -> aliases)))

(** An interpretation prefix, relative to the current namespace however many
    components it has: inside a locale it names a member of that locale, and
    elsewhere a member of the enclosing theory or namespace. *)
let interpretation_prefix theory prefix =
  check_namespace "interpretation prefix" prefix;
  match Ident.components prefix with
  | first :: rest -> Ident.make (Ident.components (Namespace.qualify theory.scope (Ident.make [first])) @ rest)
  | [] -> invalid_arg "Theory.interpretation_prefix: empty prefix"

(** A cycle in the sublocale graph, as the interpretations along it. Edges
    point from a source locale to the target receiving its facts. *)
let find_cycle interpretations =
  (* Each locale's outgoing edges, in the order of the interpretations. *)
  let outgoing = Hashtbl.create 64 in
  List.iter (fun (edge : interpretation) ->
      if edge.target <> None then
        Hashtbl.replace outgoing edge.source (edge :: Option.value ~default:[] (Hashtbl.find_opt outgoing edge.source)))
    (List.rev interpretations);
  let edges name = Option.value ~default:[] (Hashtbl.find_opt outgoing name) in
  (* A depth-first search from each source in turn. The sources on its path
     are counted; a locale from which one search found no cycle reaches
     none, so no later search enters it again, and the first cycle found is
     the one a fresh search from each source would find first. *)
  let on_path = Hashtbl.create 64 and acyclic = Hashtbl.create 64 in
  let rec search path name =
    if Hashtbl.mem on_path name then
      let rec from = function
        | (edge : interpretation) :: rest -> if edge.source = name then edge :: rest else from rest
        | [] -> [] in
      Some (from (List.rev path))
    else if Hashtbl.mem acyclic name then None
    else (
      Hashtbl.add on_path name ();
      let found = List.fold_left (fun found (edge : interpretation) ->
          match found with
          | Some _ -> found
          | None -> search (edge :: path) (Option.get edge.target)) None (edges name) in
      Hashtbl.remove on_path name;
      if Option.is_none found then Hashtbl.replace acyclic name ();
      found) in
  List.fold_left (fun found (edge : interpretation) ->
      match found with Some _ -> found | None -> search [] edge.source) None interpretations

let describe_cycle cycle =
  String.concat ", " (List.map (fun (edge : interpretation) ->
      Ident.to_string edge.prefix ^ " interprets " ^ edge.source ^ " in " ^ Option.get edge.target) cycle)

let interpret_parent ?origin ~inherited theory ~prefix ~source ~arguments ~goal proof =
  let source, specification = locale theory source in
  let source = Ident.to_string source in
  let short = match Ident.components prefix with [name] -> Some name | _ -> None in
  let prefix = interpretation_prefix theory prefix in
  if List.exists (fun (old : interpretation) -> old.prefix = prefix) (propagation_edges theory) then
    Refusal.refuse ("interpretation " ^ Ident.to_string prefix ^ " is already declared");
  (* Edges point from a source locale to the target receiving its facts. Reject
     cycles before registering an interpretation, including reflexive edges. *)
  let rec reachable visited pending = match pending with
    | [] -> false
    | name :: _ when name = source -> true
    | name :: rest when List.mem name visited -> reachable visited rest
    | name :: rest ->
        let next = List.filter_map (fun (edge : interpretation) -> if edge.source = name then edge.target else None)
            (propagation_edges theory) in
        reachable (name :: visited) (List.rev_append next rest) in
  if Option.fold ~none:false ~some:(fun target -> reachable [] [target]) theory.target then
    Refusal.refuse "sublocale interpretation would create a propagation cycle";
  let instance = Locale.instantiate ~name:source specification arguments in
  let fixed, assumptions = match target theory with
    | None -> [], []
    | Some (_, target) -> Locale.parameters target, Locale.assumptions target in
  let ctx = Syntax.variable_set (fixed @ Kernel.free_variables_of_list arguments) in
  let assume = Kernel.assume ~context:(Kernel.Context.of_terms ctx) in
  let asl = List.map (fun (name, p) -> name, assume p) assumptions in
  let proof = List.fold_left (fun proof (_, fact) ->
      if List.exists (Kernel.alpha_equal (Kernel.conclusion fact)) (Kernel.hypotheses proof)
      then Conversion.cut_hypothesis fact proof else proof) proof goal.Tactics.asl in
  let proof = Tactics.finalise {goal with ctx; asl} proof in
  let morphism = Locale.certify (signature theory) {goal with ctx; asl} instance proof in
  let generalised = List.filter (fun v -> not (Syntax.term_member v fixed)) (Kernel.free_variables_of_list arguments) in
  let interpretation = {source; prefix; morphism; target = theory.target; generalised; origin; inherited} in
  let scope = Option.fold ~none:theory.scope ~some:(fun short -> Namespace.alias short prefix theory.scope) short in
  let scope = nest_parents theory ~earlier:(sibling_interpretations theory interpretation) interpretation scope in
  let theory = record_entity {theory with scope; interpretations = interpretation :: theory.interpretations}
      {kind = Interpretation; name = prefix} in
  (* Everything the source already has crosses the new edge once. Onward
     propagation from the target follows every edge, as for a new fact; no
     earlier interpretation of the source is traversed again. *)
  let entry = Names.find source theory.locales in
  let facts = Names.bindings entry.templates |> List.map (fun (short, templates) ->
      Carry (transport_fact theory interpretation (Ident.of_string short) templates 1)) in
  let theory = propagate theory facts in
  let owned owner = owner = Some source in
  let definitions = Names.bindings theory.definitions |> List.filter_map (fun (name, view) ->
      if not (owned view.owner) then None else
      let name, view = transport_definition theory interpretation source (Ident.of_string name) view in
      Some (1, name, view)) in
  let theory = propagate_definitions theory definitions in
  let bundles = Names.bindings theory.bundles |> List.filter_map (fun (name, entry) ->
      if entry.context <> Locale source then None else
      let name, entry = transport_bundle theory interpretation source (Ident.of_string name) entry in
      Some (1, name, entry)) in
  let theory = propagate_bundles theory bundles in
  let registrations = Registrations.elements entry.registrations |> List.map (fun registration ->
      let target, registration = transport_registration theory interpretation registration in
      1, target, registration) in
  propagate_registrations theory registrations

let interpret ?origin theory = interpret_parent ?origin ~inherited:false theory

(** What a theory declares itself: everything it has beyond the theory its
    imports were joined into. Classes stay whole, as the environment's do. A
    locale the theory's own interpretations, definition views or bundles
    name comes too, with only the templates and registrations the theory gave
    it, so that what is exported is closed. The theory's tables were built
    from the joined ones by adding to them, so each difference passes over
    what the two still share physically, and costs what the theory added
    rather than a lookup for every entry its imports brought. *)
let own theory =
  match theory.joined with
  | None -> theory
  | Some joined ->
      let absent known table = Names.difference table known in
      let entities known table = Entities.difference table known in
      let joined_prefixes = Hashtbl.create 64 in
      List.iter (fun (old : interpretation) -> Hashtbl.replace joined_prefixes old.prefix ()) joined.interpretations;
      let interpretations = List.filter (fun (interpretation : interpretation) ->
          not (Hashtbl.mem joined_prefixes interpretation.prefix)) theory.interpretations in
      let definitions = absent joined.definitions theory.definitions in
      let bundles = absent joined.bundles theory.bundles in
      (* A locale whose entry is physically the joined one gained nothing. *)
      let locales = Names.fold_changes (fun name entry old locales ->
          match entry, old with
          | None, _ -> locales
          | Some entry, None -> Names.add name entry locales
          | Some entry, Some old ->
              let templates = absent old.templates entry.templates in
              let registrations = Registrations.difference entry.registrations old.registrations in
              if Names.is_empty templates && Registrations.elements registrations = [] then locales
              else Names.add name {entry with templates; registrations} locales) theory.locales joined.locales Names.empty in
      let named = List.concat_map (fun (interpretation : interpretation) ->
          interpretation.source :: Option.to_list interpretation.target) interpretations
        @ List.filter_map (fun (_, view) -> view.owner) (Names.bindings definitions)
        @ List.filter_map (fun (_, entry) -> match entry.context with Locale owner -> Some owner | Global | Proof -> None)
            (Names.bindings bundles) in
      let locales = List.fold_left (fun locales owner ->
          if Names.mem owner locales then locales else
          let entry = Names.find owner theory.locales in
          Names.add owner {entry with templates = Names.empty; registrations = Registrations.empty} locales) locales named in
      {theory with state = Environment.difference theory.state joined.state;
                   facts = absent joined.facts theory.facts;
                   macros = absent joined.macros theory.macros;
                   instance_reductions = absent joined.instance_reductions theory.instance_reductions;
                   locales; definitions; bundles; interpretations; ancestral = [];
                   global_registrations = Registrations.difference theory.global_registrations joined.global_registrations;
                   crossed = Crossed.diff theory.crossed joined.crossed;
                   documentation = entities joined.documentation theory.documentation;
                   keywords = entities joined.keywords theory.keywords;
                   joined = None; imported = []; exported = Atomic.make None; ancestors = []}

(* A theory's own declarations as its importers keep them in their ancestry,
   for the readers of the theories no import makes visible ({!hidden}):
   support reads their facts and rules, the diagnostics their facts,
   journal, notation and container interfaces, a display their syntax,
   environment and documentation. A locale keeps its specification, which
   the syntax of a definition view it owns reads; its facts and
   registrations, the proof methods, bundles, instance reductions,
   registrations crossed and command keywords are read only by an import
   join, which takes them from the contribution itself. On a library whose
   locales carry many facts these are most of what the ancestry would
   otherwise hold. *)
let ancestral_view (own : t) =
  let locale entry =
    if Names.is_empty entry.templates && Registrations.elements entry.registrations = [] then entry
    else {entry with templates = Names.empty; registrations = Registrations.empty} in
  {own with locales = Names.map_shared locale own.locales; macros = Names.empty; bundles = Names.empty;
            instance_reductions = Names.empty; global_registrations = Registrations.empty; crossed = Crossed.empty;
            keywords = Entities.empty; exported = Atomic.make None}

let weakly (theory : t) =
  let pointer = Weak.create 1 in
  Weak.set pointer 0 (Some theory);
  pointer

(** What importing a theory brings: its own declarations, then, along its
    public imports, what each of those exports, transitively. Its private
    imports bring nothing. Each theory's own declarations are computed once
    per version, so that every importer joins the same values. *)
let cached_exports theory = function
  | None -> None
  | Some cached -> Ephemeron.K1.query cached theory

(* How an import join combines two entries of one name: identical entries
   are one, and entries that agree are joined, keeping the left's own
   fields where they may differ, such as where a fact was written, so that
   a join of what the left already holds keeps its entry. Each is
   associative, so a join may be grouped as convenient, and returns the
   left entry when both are one. *)
let join_fact name (left : stored) right =
  if left == right then Some left
  else if same_cells left.cells right.cells || same_values (stored_values left) (stored_values right) then
    let stored_origins = union_origins left.stored_origins right.stored_origins in
    let stored_written = match left.stored_written with Some _ -> left.stored_written | None -> right.stored_written in
    if stored_origins == left.stored_origins && stored_written == left.stored_written then Some left
    else Some {left with stored_origins; stored_written}
  else Refusal.refuse ("conflicting imported fact " ^ name)

let join_instance_reduction name (left : instance_reduction) right =
  if left == right then Some left
  else if Kernel.term_equal left.instance_constant right.instance_constant
     && List.length left.operation_constants = List.length right.operation_constants
     && List.for_all2 Kernel.term_equal left.operation_constants right.operation_constants
     && same_theorems left.computation_equations right.computation_equations then
    (match left.declaration_origin, right.declaration_origin with
     | None, (Some _ as declaration_origin) -> Some {left with declaration_origin}
     | (Some _ | None), _ -> Some left)
  else Refusal.refuse ("conflicting imported instance reductions " ^ name)

let join_locale name left right =
  if left == right then Some left else
  if not (Locale.equivalent left.specification right.specification) then Refusal.refuse ("conflicting imported locale " ^ name) else
  let templates = Names.union (fun fact a b ->
      if a == b || same_templates a (List.map (fun (t : template) -> t.value) b) then Some a
      else Refusal.refuse ("conflicting locale fact " ^ fact)) left.templates right.templates in
  let registrations = Registrations.union left.registrations right.registrations in
  if templates == left.templates && registrations == left.registrations then Some left
  else Some {left with templates; registrations}

let join_macro name left right =
  if left == right
     || (Source.slice left.macro_script.range = Source.slice right.macro_script.range
         && Theory_name.to_string left.macro_definition.name = Theory_name.to_string right.macro_definition.name)
  then Some left
  else Refusal.refuse ("conflicting imported proof method " ^ name)

let join_definition name left right =
  if left == right || same_view left right then Some left
  else Refusal.refuse ("conflicting imported definition view " ^ name)

let join_documentation (entity : Documentation.entity) left right =
  if left == right || Documentation.equal left right then Some left
  else Refusal.refuse ("conflicting imported documentation for the " ^ Documentation.kind_name entity.kind ^ " "
                 ^ Ident.to_string entity.name)

let gathered_of theory =
  {gathered_facts = theory.facts; gathered_instance_reductions = theory.instance_reductions;
   gathered_locales = theory.locales; gathered_bundles = theory.bundles; gathered_macros = theory.macros;
   gathered_definitions = theory.definitions; gathered_documentation = theory.documentation;
   gathered_keywords = theory.keywords; gathered_registrations = theory.global_registrations;
   gathered_crossed = theory.crossed}

(* A side that adds nothing leaves the other's maps as they are. *)
let gather left right =
  {gathered_facts = Names.union join_fact left.gathered_facts right.gathered_facts;
   gathered_instance_reductions =
     Names.union join_instance_reduction left.gathered_instance_reductions right.gathered_instance_reductions;
   gathered_locales = Names.union join_locale left.gathered_locales right.gathered_locales;
   gathered_bundles = Names.union (fun name left right -> Some (merge_bundle name left right))
       left.gathered_bundles right.gathered_bundles;
   gathered_macros = Names.union join_macro left.gathered_macros right.gathered_macros;
   gathered_definitions = Names.union join_definition left.gathered_definitions right.gathered_definitions;
   gathered_documentation = Entities.union join_documentation left.gathered_documentation right.gathered_documentation;
   gathered_keywords = Entities.union (fun _ left _ -> Some left) left.gathered_keywords right.gathered_keywords;
   gathered_registrations = Registrations.union left.gathered_registrations right.gathered_registrations;
   gathered_crossed = Crossed.union left.gathered_crossed right.gathered_crossed}

(* Contributions are joined in canonical theory order. *)
let by_name (theories : t list) =
  List.stable_sort (fun a b -> Theory_name.compare_spelling a.name b.name) theories

module Visited = Hashtbl.Make (struct
  type t = ancestor
  let equal = ( == )
  let hash ancestor = ancestor.ancestor_id
end)

(* The theories the ancestors reach, themselves included, by name, each
   with the first check of it a walk through them meets; [conflict] is
   told the name of each later check that is not the same ({!one_check}).
   The closures below replaced this walk, which checks them where
   validating. *)
let reached_by ?conflict ancestors =
  let reached = Hashtbl.create 256 and visited = Visited.create 256 in
  (* An ancestor reached along many paths is visited once: the lookups and
     checks a revisit would repeat found nothing the first time, so an
     ancestry costs a lookup for each theory rather than for each edge. *)
  let rec visit ancestor =
    if not (Visited.mem visited ancestor) then (Visited.add visited ancestor (); first_visit ancestor)
  and first_visit ancestor =
    let key = ancestor.ancestor_key and declared = ancestor.ancestor_declared in
    match Hashtbl.find_opt reached key with
    | Some known when known == declared -> ()
    | Some known ->
        Option.iter (fun conflict -> if not (one_check known declared) then conflict key) conflict;
        List.iter visit ancestor.ancestor_parents
    | None -> Hashtbl.add reached key declared; List.iter visit ancestor.ancestor_parents in
  List.iter visit ancestors;
  reached

module Closures = Ancestry_map.Make (struct type t = ancestor end)

(* Names in increasing order, each once. *)
let rec add_conflict name = function
  | [] -> [name]
  | first :: rest as names ->
      let order = String.compare name first in
      if order = 0 then names else if order < 0 then name :: names else first :: add_conflict name rest

let merge_conflicts left right = List.fold_left (fun names name -> add_conflict name names) left right

(* A union of closures that records the theories whose two checks it
   meets, where they differ, beside those already recorded. *)
let meeting conflicts known declared =
  let key = known.ancestor_key in
  if not (List.mem key !conflicts || one_check known.ancestor_declared declared.ancestor_declared) then
    conflicts := add_conflict key !conflicts

module Joined = Ephemeron.K1.Make (struct
  type t = ancestor list
  let equal = ( == )
  let hash = function [] -> 0 | first :: rest -> Hashtbl.hash (first.ancestor_id, List.length rest)
end)

(* Each list of ancestors joined, by the list itself: an import joins the
   ancestors that become its theory's, which that theory's own ancestor
   joins again as its parents, as its hints do. *)
let joined = Joined.create 256

let joined_lock = Mutex.create ()

(* The ancestors that a list of them reaches ({!ancestry}), joined from
   their closures, which each ancestor computes when first asked: by a
   hint, or by an import while some theory has two live checks that differ
   ({!Checks}). Two checks of one theory are compared only where two
   closures meet, each closure keeping one, but [one_check] is an
   equivalence, so the checks of a theory all agree exactly when every pair
   compared does, and the theories recorded as conflicts are exactly those
   the walk of {!reached_by} meets a check of that differs from the first
   it met. Which of two differing checks a closure keeps is never read.
   Ancestors with
   one check of a theory reach the same names: only a relocation
   ({!map_origins}) makes two ancestors of one check, and it maps their
   parents name for name. So the names reached are those the walk
   reaches, which never visits the parents of a second ancestor of the
   check it has met. *)
let rec join_ancestry ancestors =
  match Mutex.protect joined_lock (fun () -> Joined.find_opt joined ancestors) with
  | Some found -> found
  | None ->
      let conflicts = ref [] in
      (* The ancestor interned last first, whose closure is likely the
         largest, so that the others mostly meet what it holds. *)
      let latest = List.sort (fun left right -> Int.compare right.ancestor_id left.ancestor_id) ancestors in
      let reaches = List.fold_left (fun reaches ancestor ->
          let closure = closure ancestor in
          conflicts := merge_conflicts !conflicts closure.conflicts;
          Closures.union (meeting conflicts) reaches closure.reaches) Closures.empty latest in
      let found = {reaches; conflicts = !conflicts} in
      Mutex.protect joined_lock (fun () -> Joined.replace joined ancestors found);
      found

and closure ancestor =
  match ancestor.ancestor_closure with
  | Some found -> found
  | None ->
      let parents = join_ancestry ancestor.ancestor_parents in
      let conflicts = ref parents.conflicts in
      let reaches = Closures.union (meeting conflicts) (Closures.singleton ancestor.ancestor_id ancestor)
          parents.reaches in
      let found = {reaches; conflicts = !conflicts} in
      ancestor.ancestor_closure <- Some found;
      found

(* With GRADED_VALIDATE_ANCESTRY set, every use of the closures also walks
   the ancestry as before them and fails on any difference. *)
let validating = Option.is_some (Sys.getenv_opt "GRADED_VALIDATE_ANCESTRY")

let validate_reached what reached (ancestry : ancestry) =
  let differ detail = Internal_error.violated ("the ancestry closure of " ^ what ^ " differs from its walk: " ^ detail) in
  if Hashtbl.length reached <> Closures.cardinal ancestry.reaches then
    differ (Printf.sprintf "the walk reaches %d theories, the closure %d" (Hashtbl.length reached)
              (Closures.cardinal ancestry.reaches));
  Hashtbl.iter (fun key _ ->
      if not (Closures.mem (Ancestry_map.intern key) ancestry.reaches) then differ ("the closure lacks " ^ key)) reached

let exports_gathered theory =
  match cached_exports theory (Atomic.get theory.exported) with
  | Some cached -> cached
  | None ->
      let public = List.concat_map (fun (name, targets) ->
          if Theory_name.components name = Theory_name.components theory.name then targets else []) (Namespace.exports theory.scope) in
      let reexported = List.concat_map (fun target ->
          Option.value ~default:[] (List.assoc_opt (Theory_name.to_string target) theory.imported)) public in
      (* Each contribution once, physically, in the order first reached. *)
      let named = Hashtbl.create 64 in
      let fresh (contribution : t) =
        let key = Theory_name.to_string contribution.name in
        let known = Option.value ~default:[] (Hashtbl.find_opt named key) in
        not (List.memq contribution known) && (Hashtbl.replace named key (contribution :: known); true) in
      let exports = List.filter fresh (own theory :: reexported) in
      let gathered = match by_name exports with
        | first :: rest -> List.fold_left (fun gathered contribution -> gather gathered (gathered_of contribution))
                             (gathered_of first) rest
        | [] -> Internal_error.violated "a theory exports at least its own declarations" in
      (* Loader workers on several domains may compute these at once; every
         importer must join the same values, so the first to publish wins. *)
      let ancestor_key = Theory_name.to_string theory.name and declared = List.hd exports in
      let ancestor_id = Ancestry_map.intern ancestor_key and ancestor_declared = ancestral_view declared in
      Checks.register ancestor_id ancestor_declared;
      let ancestor = {ancestor_key; ancestor_id; ancestor_declared;
                      ancestor_contribution = weakly declared; ancestor_interpretations = theory.interpretations;
                      ancestor_parents = theory.ancestors; ancestor_closure = None;
                      ancestor_symbols = no_symbols} in
      let computed = exports, gathered, ancestor in
      let prepared = Some (Ephemeron.K1.make theory computed) in
      let rec publish () =
        let previous = Atomic.get theory.exported in
        match cached_exports theory previous with
        | Some published -> published
        | None -> if Atomic.compare_and_set theory.exported previous prepared then computed else publish () in
      publish ()

let exports theory = let exports, _, _ = exports_gathered theory in exports

let ancestor theory = let _, _, ancestor = exports_gathered theory in ancestor

(* What {!import} and {!join} read of a theory they import: its name and
   scope, its exports with their join and its ancestor ({!exports_gathered}),
   its interpretations and those of its ancestry, and the specifications of
   its locales, which an edge of the ancestry may join. Its exports are
   computed here, from the whole theory, and kept for the view, so that it
   never computes them again from what it no longer holds. Every field is
   written out, so that a field added to [t] is decided here rather than
   keeping the whole theory alive unnoticed. *)
let for_importers theory =
  let computed = exports_gathered theory in
  let exports, _, _ = computed in
  let own = List.hd exports in
  let locale entry =
    if Names.is_empty entry.templates && Registrations.elements entry.registrations = [] then entry
    else {entry with templates = Names.empty; registrations = Registrations.empty} in
  let view = {
    name = theory.name; state = own.state; scope = theory.scope; parents = theory.parents; lexical = theory.lexical;
    target = theory.target; locales = Names.map_shared locale theory.locales; definitions = Names.empty;
    interpretations = theory.interpretations; ancestral = theory.ancestral; global_registrations = Registrations.empty;
    crossed = Crossed.empty; facts = Names.empty; bundles = Names.empty; macros = Names.empty; classes = own.classes;
    quotients = own.quotients; instance_reductions = Names.empty; datatype = theory.datatype; codata = theory.codata;
    nesting = theory.nesting; type_class = theory.type_class; tuple = theory.tuple; journal = theory.journal;
    documentation = Entities.empty; keywords = Entities.empty; joined = None; imported = [];
    exported = Atomic.make None; ancestors = theory.ancestors; workspace = theory.workspace; local_demand = None} in
  Atomic.set view.exported (Some (Ephemeron.K1.make view computed));
  view

(* The names this theory holds beyond what its imports export: what it
   declares and what it transports, in the order of the theory's maps. *)
let newly_held theory =
  let own = List.hd (exports theory) in
  let names kind map = Names.fold (fun key _ found -> {Documentation.kind; name = Ident.of_string key} :: found) map [] in
  names Documentation.Fact own.facts @ names Documentation.Constant own.definitions @ names Documentation.Bundle own.bundles

(* Whether an import makes an ancestor's own declarations visible: the
   visible contributions by name, each name's compared physically. *)
let visibility theory =
  let visible = Hashtbl.create 256 in
  List.iter (fun (contribution : t) -> Hashtbl.add visible (Theory_name.to_string contribution.name) contribution)
    (List.concat_map snd theory.imported);
  fun {ancestor_key = key; ancestor_contribution; _} ->
    match Weak.get ancestor_contribution 0 with
    | Some contribution -> List.memq contribution (Hashtbl.find_all visible key)
    | None -> false

(** The theories of the loaded ancestry whose own declarations no import
    makes visible here, nearest first, each with those declarations. *)
let compute_hidden theory =
  let shown = visibility theory in
  (* Breadth first, nearest first: each ancestor's own ancestors wait behind
     every theory already waiting. A name waits once, as the first ancestor
     to reach it, which is the one taken first had every arrival waited.
     Names are told apart by their interned identifiers. *)
  let seen = unmarked () and pending = Queue.create () in
  let enqueue ancestor = if mark seen ancestor then Queue.add ancestor pending in
  List.iter enqueue theory.ancestors;
  let rec walk found =
    match Queue.take_opt pending with
    | None -> List.rev found
    | Some ({ancestor_declared = declared; ancestor_parents; _} as ancestor) ->
        let found = if shown ancestor then found else (declared.name, declared) :: found in
        List.iter enqueue ancestor_parents;
        walk found in
  walk []

(* The last ancestry's hidden theories, nearest first: what a diagnostic
   names, a likely source of what the text needs first. *)
let hidden_ancestry = Domain.DLS.new_key (fun () -> None)

let hidden theory = by_ancestry hidden_ancestry theory (fun () -> compute_hidden theory)

(* The same theories in the order of their names, read off the ancestry's
   closure ({!join_ancestry}) rather than walking it: what support, the
   algebra laws and the other readers that automation consults read, so
   that what they find depends on which theories are hidden and not on
   how the imports reach them. An accepted ancestry holds one check of each
   theory, and the closure keeps one ancestor of it. *)
let hidden_by_name_key = Domain.DLS.new_key (fun () -> None)

let hidden_by_name theory =
  by_ancestry hidden_by_name_key theory (fun () ->
      let shown = visibility theory in
      let found = Closures.fold (fun _ ancestor found ->
          if shown ancestor then found else (ancestor.ancestor_key, ancestor.ancestor_declared) :: found)
          (join_ancestry theory.ancestors).reaches [] in
      let found = List.map (fun (_, (declared : t)) -> declared.name, declared)
          (List.sort (fun (left, _) (right, _) -> String.compare left right) found) in
      if validating then (
        let names hidden = List.map (fun (name, _) -> Theory_name.to_string name) hidden in
        if names found <> List.sort String.compare (names (hidden theory)) then
          Internal_error.violated ("the hidden theories of " ^ Theory_name.to_string theory.name
                                   ^ " read off its ancestry's closure differ from those its walk finds"));
      found)

(* The hidden theories by name, each with its place in {!hidden}, nearest
   first, and the theory as that walk reaches it: what a diagnostic naming
   several theories orders them by. Computed once for each ancestry, and
   only where a diagnostic asks. *)
let nearest_key = Domain.DLS.new_key (fun () -> None)

let nearest theory =
  by_ancestry nearest_key theory (fun () ->
      let rank = Hashtbl.create 64 in
      List.iteri (fun index (name, declared) -> Hashtbl.replace rank (Theory_name.to_string name) (index, declared))
        (hidden theory);
      rank)

let distance theory owner =
  Option.fold ~none:max_int ~some:fst (Hashtbl.find_opt (nearest theory) (Theory_name.to_string owner))

(* What a diagnostic lists, found in the order of {!hidden_by_name}, with
   the theories its entries name nearest first, each theory's entries in
   the order found, and the first entry of each key: what the same reading
   of {!hidden} finds. Only a list naming two theories asks for their
   distances. *)
let nearest_first theory ~owner ~key found =
  match found with
  | [] | [_] -> found
  | first :: rest when List.for_all (fun entry -> Theory_name.equal (owner entry) (owner first)) rest -> found
  | _ ->
      let rank entry = distance theory (owner entry) in
      let seen = Hashtbl.create 16 in
      List.stable_sort (fun left right -> Int.compare (rank left) (rank right)) found
      |> List.filter (fun entry -> not (Hashtbl.mem seen (key entry)) && (Hashtbl.add seen (key entry) (); true))

(* The visibility test of the last ancestry asked about ({!visibility}). *)
let shown_key = Domain.DLS.new_key (fun () -> None)

let shown_here theory = by_ancestry shown_key theory (fun () -> visibility theory)

(* A kind of {!symbols}: where an ancestor keeps its table, how the table
   is built from the theory's own declarations, with the symbols it holds,
   and whether it holds one. *)
type 'table symbol_kind = {
  index : int;
  get : symbols -> 'table option;
  set : symbols -> 'table -> symbols;
  build : t -> 'table * string list;
  holds : 'table -> string -> bool;
}

(* For each kind and symbol, the interned names of the theories of this
   process whose own declarations an ancestor's table holds it under: each
   ancestor's symbols are added when its table is built. A name stays
   after every check of it has gone, or after a later check of it no longer
   declares the symbol: a reader takes each name only to look up the
   ancestor an ancestry reaches of it, whose own table decides. *)
module Symbol_owners = struct
  let lock = Mutex.create ()

  let tables : (string, int list) Hashtbl.t array = Array.init 6 (fun _ -> Hashtbl.create 1024)

  let add index id symbols =
    let table = tables.(index) in
    Mutex.protect lock (fun () ->
        List.iter (fun symbol ->
            let known = Option.value ~default:[] (Hashtbl.find_opt table symbol) in
            if not (List.mem id known) then Hashtbl.replace table symbol (id :: known)) symbols)

  let find index symbol = Mutex.protect lock (fun () -> Option.value ~default:[] (Hashtbl.find_opt tables.(index) symbol))
end

(* The ancestor's table of a kind, built and its symbols added to
   {!Symbol_owners} when first asked for. *)
let symbols_of kind ancestor =
  match kind.get ancestor.ancestor_symbols with
  | Some table -> table
  | None ->
      let table, symbols = Work_budget.uncharged (fun () -> kind.build ancestor.ancestor_declared) in
      Symbol_owners.add kind.index ancestor.ancestor_id symbols;
      ancestor.ancestor_symbols <- kind.set ancestor.ancestor_symbols table;
      table

(* Values in the order first added, each once. *)
let add_once equal key value table =
  let known = Option.value ~default:[] (Names.find_opt key table) in
  if List.exists (equal value) known then table else Names.add key (known @ [value]) table

let same_name left right = Ident.to_string left = Ident.to_string right

let table_symbols table = List.map fst (Names.bindings table)

(* The entities of a kind the theory's journal records, by basename, in the
   order declared, each once. *)
let journal_by_basename select (declared : t) =
  let table = List.fold_left (fun table (entity : Documentation.entity) ->
      if select entity then add_once same_name (Ident.basename entity.name) entity.name table else table)
      Names.empty (List.rev (snd declared.journal)) in
  table, table_symbols table

(* A fact's name after its last dot: what every name that a written name
   reaches by {!hidden_facts}' suffix rule ends with. *)
let last_component key = match String.rindex_opt key '.' with
  | Some dot -> String.sub key (dot + 1) (String.length key - dot - 1)
  | None -> key

(* The words a notation's literals are spelt with. *)
let notation_word spelling = spelling <> "" && String.for_all (fun c ->
    c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) spelling

(* The type constructors of the container interfaces registered in an
   environment, each once. *)
let container_heads (environment : Environment.snapshot) =
  let entries = Container_interface_registry.entries environment.container_interfaces in
  List.sort_uniq String.compare (List.map (fun (entry : Container_interface_registry.entry) ->
      fst (Syntax.destruct_type entry.value_type)) entries)

let constant_symbols = {
  index = 0; get = (fun symbols -> symbols.symbol_constants);
  set = (fun symbols table -> {symbols with symbol_constants = Some table});
  build = journal_by_basename (fun entity ->
      entity.kind = Constant && not (Generated_name.is_internal (Ident.to_string entity.name)));
  holds = (fun table symbol -> Names.mem symbol table)}

let type_symbols = {
  index = 1; get = (fun symbols -> symbols.symbol_types);
  set = (fun symbols table -> {symbols with symbol_types = Some table});
  build = journal_by_basename (fun entity -> entity.kind = Type);
  holds = (fun table symbol -> Names.mem symbol table)}

let fact_symbols = {
  index = 2; get = (fun symbols -> symbols.symbol_facts);
  set = (fun symbols table -> {symbols with symbol_facts = Some table});
  build = (fun declared ->
      let table = List.fold_right (fun (key, _) table ->
          let symbol = last_component key in
          Names.add symbol (key :: Option.value ~default:[] (Names.find_opt symbol table)) table)
          (Names.bindings declared.facts) Names.empty in
      table, table_symbols table);
  holds = (fun table symbol -> Names.mem symbol table)}

let notation_word_symbols = {
  index = 3; get = (fun symbols -> symbols.symbol_notation_words);
  set = (fun symbols table -> {symbols with symbol_notation_words = Some table});
  build = (fun declared ->
      let notation = (syntax declared).notation in
      let table = List.fold_left (fun table (entity : Documentation.entity) ->
          if entity.kind <> Notation then table else
          match Notation.find notation (Ident.to_string entity.name) with
          | Some mixfix ->
              List.fold_left (List.fold_left (fun table spelling ->
                  if notation_word spelling then add_once same_name spelling entity.name table else table))
                table (List.filter_map Mixfix.literal_spellings mixfix.pattern)
          | None -> table)
          Names.empty (List.rev (snd declared.journal)) in
      table, table_symbols table);
  holds = (fun table symbol -> Names.mem symbol table)}

let container_symbols = {
  index = 4; get = (fun symbols -> symbols.symbol_containers);
  set = (fun symbols table -> {symbols with symbol_containers = Some table});
  build = (fun declared ->
      let heads = container_heads (environment declared) in
      List.fold_left (fun table head -> Names.add head () table) Names.empty heads, heads);
  holds = (fun table symbol -> Names.mem symbol table)}

(* Only a class, a type or a constant is global, documented by a theory
   that no import makes visible ({!hidden_documentation}). *)
let documented_symbols = {
  index = 5; get = (fun symbols -> symbols.symbol_documented);
  set = (fun symbols table -> {symbols with symbol_documented = Some table});
  build = (fun declared ->
      let table = Entities.fold (fun (entity : Documentation.entity) _ table ->
          match entity.kind with
          | Class | Type | Constant ->
              let key = Ident.to_string entity.name in
              Names.add key (entity :: Option.value ~default:[] (Names.find_opt key table)) table
          | Theory | Fact | Notation | Bundle | Locale | Interpretation | Module | Method | Mapping | Derivation
          | Registration | Reflection | Rule_set -> table)
          declared.documentation Names.empty in
      table, table_symbols table);
  holds = (fun table symbol -> Names.mem symbol table)}

let registered_keys = Array.init 6 (fun _ -> Domain.DLS.new_key (fun () -> None))

(* The hidden theories whose own declarations hold a symbol of a kind, in
   the order of their names, as ancestors with their tables: the theories
   of {!hidden_by_name} whose table holds it, found by the symbol rather
   than by reading every hidden theory. Each hidden ancestor's table is
   built once in a process, the first time an ancestry holding it asks for
   the kind, and each ancestry checks that once. *)
let hidden_symbols kind theory symbol =
  let reaches = (join_ancestry theory.ancestors).reaches and shown = shown_here theory in
  by_ancestry registered_keys.(kind.index) theory (fun () ->
      Closures.fold (fun _ ancestor () ->
          if Option.is_none (kind.get ancestor.ancestor_symbols) && not (shown ancestor) then
            ignore (symbols_of kind ancestor)) reaches ());
  let found = List.filter_map (fun id -> match Closures.find_opt id reaches with
      | Some ancestor when not (shown ancestor) ->
          let table = symbols_of kind ancestor in
          if kind.holds table symbol then Some (ancestor, table) else None
      | Some _ | None -> None) (Symbol_owners.find kind.index symbol)
    |> List.sort (fun (left, _) (right, _) -> String.compare left.ancestor_key right.ancestor_key) in
  if validating then (
    let walked = Closures.fold (fun _ ancestor found ->
        if not (shown ancestor) && kind.holds (symbols_of kind ancestor) symbol then ancestor :: found else found)
        reaches [] in
    let keys found = List.sort String.compare (List.map (fun ancestor -> ancestor.ancestor_key) found) in
    if keys walked <> keys (List.map fst found) then
      Internal_error.violated ("the hidden theories of " ^ Theory_name.to_string theory.name ^ " holding " ^ symbol
                               ^ " found by symbol differ from those reading every hidden theory finds"));
  found

(* What each hidden theory of a lookup's answer contributes, the theories
   nearest first where it names two: as {!hidden} would order them. *)
let nearest_owners theory found =
  match found with
  | [] | [_] -> found
  | _ -> List.stable_sort (fun ((left : ancestor), _) ((right : ancestor), _) ->
      Int.compare (distance theory left.ancestor_declared.name) (distance theory right.ancestor_declared.name)) found

(* The hidden theories' rules and instances joined, and the theories
   themselves, whose facts are derived one at a time as a search reaches
   them ({!support}). Hidden theories that conflict with each other, as
   theories no import joins may, add nothing. Every
   contribution keeps its classes, known instances and dictionary-taking
   constants whole ({!own}), so this theory's registry holds the hidden
   theories' already: their registries are joined over no whole state, which
   joins the instances they hold of their own, and the join with this
   theory's registry in {!support_environment} restores the rest. Joining
   each whole would join the ancestry once for each of its theories. *)
type hidden_support = {
  hidden_rules : (Simp.simpset * Rules.ruleset * Class_registry.state) option;
  hidden_declared : t list;
}

let hidden_support_key = Domain.DLS.new_key (fun () -> None)

let hidden_support theory =
  by_ancestry hidden_support_key theory (fun () ->
      let declared = List.map snd (hidden_by_name theory) in
      let hidden_rules = match declared with
        | [] -> None
        | _ ->
            try Some (Simp.merge (List.map (fun (theory : t) -> theory.state.simplifier) declared),
                      Rules.merge (List.map (fun (theory : t) -> theory.state.reasoner) declared),
                      Class_registry.merge ~whole:[] (List.map (fun (theory : t) -> theory.state.syntax.classes) declared))
            with Context_merge.Conflict _ -> None in
      {hidden_rules; hidden_declared = declared})

(* Each registry of the last state asked about joined with the hidden
   theories', or [None] where they conflict, kept with that registry: a
   theory's successive states share most of their registries, and each join
   is the same for the same two registries. A registry joined with the same
   hidden theories' as the one before it is joined from that join by
   [rejoin] where one is given ({!Simp.rejoin}). The hidden registry keys
   an ephemeron, so that the cache keeps it alive for no one; it holds the
   last state's registry, until the domain asks about another or idles. *)
let support_simplifier = Domain.DLS.new_key (fun () -> None)
let support_reasoner = Domain.DLS.new_key (fun () -> None)
let support_classes = Domain.DLS.new_key (fun () -> None)

let joined_with_hidden key ?rejoin merge own hidden =
  let previous = Option.bind (Domain.DLS.get key) (fun entry -> Ephemeron.K1.query entry hidden) in
  match previous with
  | Some (before, joined) when before == own -> joined
  | Some _ | None ->
      let joined =
        try match previous, rejoin with
          | Some (before, Some joined), Some rejoin -> Some (rejoin ~before ~joined own hidden)
          | (Some _ | None), _ -> Some (merge [own; hidden])
        with Context_merge.Conflict _ -> None in
      Domain.DLS.set key (Some (Ephemeron.K1.make hidden (own, joined)));
      joined

(* With GRADED_VALIDATE_ANCESTRY set, a join of a registry with the hidden
   theories' that support reuses must be the one a fresh join makes. *)
let validate_join theory what disagreement merge own hidden joined =
  let fresh = try Some (merge [own; hidden]) with Context_merge.Conflict _ -> None in
  let differ detail = Internal_error.violated ("the support " ^ what ^ " of " ^ Theory_name.to_string theory.name
                                               ^ " differs from a fresh join of its hidden theories': " ^ detail) in
  match fresh, joined with
  | None, None -> ()
  | Some _, None -> differ "only the fresh join has no conflict"
  | None, Some _ -> differ "only the fresh join conflicts"
  | Some fresh, Some joined -> Option.iter differ (disagreement fresh joined)

let support_environment theory =
  let environment = environment theory in
  match (hidden_support theory).hidden_rules with
  | None -> environment
  | Some (simplifier, reasoner, classes) ->
      (* What the theory itself holds conflicts with no hidden theory, which
         its imports joined without conflict; a conflict here is one the
         theory resolved, and its own rules stand. *)
      let joined = joined_with_hidden support_reasoner ~rejoin:Rules.rejoin
          Rules.merge environment.reasoner reasoner in
      if validating then validate_join theory "rule set" Rules.disagreement Rules.merge environment.reasoner reasoner joined;
      match joined with
      | None -> environment
      | Some reasoner ->
          (* The environment's simpset is the state's given the elements
             of the syntax ({!environment}), a new record at every call:
             the join is of the state's, which the same state shares, and
             the elements are given to the join after, as a join takes the
             elements of the first simpset that has some. *)
          let state = (overlay theory).simplifier and elements = elements (syntax theory) in
          let joined = joined_with_hidden support_simplifier ~rejoin:Simp.rejoin
              Simp.merge state simplifier in
          let joined = Option.map (fun joined -> Simp.with_elements joined elements) joined in
          if validating then
            validate_join theory "simpset" Simp.disagreement Simp.merge (Simp.with_elements state elements) simplifier joined;
          match joined with
          | None -> environment
          | Some simplifier ->
              match joined_with_hidden support_classes (fun registries -> Class_registry.merge registries)
                      environment.syntax.classes classes with
              | None -> environment
              | Some classes -> Environment.refine environment ~classes ~simplifier ~reasoner

(* The theorems of [facts], in their order, each fact's derived only as the
   sequence reaches it: deriving every transported fact is the costliest
   part of a search, which stops at the first theorem that serves it. The
   order is the facts', never what earlier searches happened to derive, so a
   search finds the same theorem whatever ran before it. A fact whose
   theorems cannot be derived adds none. *)
let derived_theorems facts =
  Seq.flat_map (fun (_, stored) ->
      match fact_of_stored stored with
      | fact -> List.to_seq fact.theorems
      | exception Refusal.Refused _ -> Seq.empty) (List.to_seq (Names.bindings facts))

(* The theorems of the hidden theories' facts, the theories and each
   theory's facts by name ({!derived_theorems}). *)
let hidden_theorems theory =
  Seq.flat_map (fun (theory : t) -> derived_theorems theory.facts)
    (List.to_seq (hidden_support theory).hidden_declared)

(* The theory's own facts come first, by name, as {!facts} lists them, and
   are derived as the hidden theories' are: a case split that the support's
   rules decide reads none of them, and one that searches them derives only
   those it reaches. *)
let support theory =
  support_environment theory, Seq.append (derived_theorems theory.facts) (hidden_theorems theory)

(* The term a theorem's conclusion applies beneath its quantifiers and
   premises: [d] of [∀x. p x ⇒ d u]. *)
let concluded_head theorem =
  let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
  match snd (Syntax.strip_implications body) with
  | Kernel.Application (head, _, _) -> Some head
  | Kernel.Variable _ | Constant _ | Abstraction _ -> None

(* What a conclusion index files a head under: the name of the constant
   leading it, or the empty string for a head a variable or an abstraction
   leads. Two heads that are the same term up to bound names lead with the
   same constant. *)
let head_symbol head = match fst (Syntax.strip_applications head) with
  | Kernel.Constant ({name; _}, _) -> name
  | Kernel.Variable _ | Application _ | Abstraction _ -> ""

(* The symbol a conclusion index files each theorem under, in order: that
   of its {!concluded_head}, if it has one. *)
let conclusion_symbols theorems =
  List.map (fun theorem -> Option.map head_symbol (concluded_head theorem)) theorems

(* The symbols an image records for a fact it records by its transport, so
   that a conclusion index files the fact without deriving it: those of
   its theorems, derived here as the reader would derive them, or none for
   a fact whose theorems cannot be derived, which an index files nowhere. *)
let transported_conclusions (stored : stored) =
  match Deferred.force stored.content with
  | content -> conclusion_symbols content.content_theorems
  | exception Refusal.Refused _ -> []

(* The content of a fact an image recorded with these conclusion symbols,
   refused when it is derived if its theorems do not have them: an index
   filed the fact by them before it was derived. *)
let recorded_conclusions name conclusions content =
  Deferred.make (fun () ->
      let derived = Deferred.force content in
      if conclusion_symbols derived.content_theorems <> conclusions then
        Refusal.refuse ("fact " ^ Ident.to_string name ^ " was recorded with conclusions its theorems do not have");
      derived)

(* The theorems of these facts that conclude an application, by the head's
   symbol, each symbol's in the order of the facts and of each fact's
   theorems, each as its head and theorem when asked for, or [None] for a
   fact whose theorems cannot be derived, which adds none. A fact whose
   conclusions an image recorded is filed by them and derived only when a
   reader asks for one of its theorems; any other is derived here. *)
let conclusion_index (facts : stored list) =
  let add symbol entry index = Names.add symbol (entry :: Option.value ~default:[] (Names.find_opt symbol index)) index in
  let theorems stored = match fact_of_stored stored with
    | fact -> Some fact.theorems
    | exception Refusal.Refused _ -> None in
  List.fold_left (fun index (stored : stored) ->
      match stored.conclusions with
      | Some conclusions ->
          let entry position () =
            Option.bind (theorems stored) (fun theorems ->
                let theorem = List.nth theorems position in
                Option.map (fun head -> head, theorem) (concluded_head theorem)) in
          List.fold_left (fun index (position, symbol) -> match symbol with
              | Some symbol -> add symbol (entry position) index
              | None -> index)
            index (List.rev (List.mapi (fun position symbol -> position, symbol) conclusions))
      | None ->
          List.fold_left (fun index theorem -> match concluded_head theorem with
              | Some head -> let concluded = Some (head, theorem) in add (head_symbol head) (fun () -> concluded) index
              | None -> index)
            index (List.rev (Option.value ~default:[] (theorems stored))))
    Names.empty (List.rev facts)

(* The index of the facts the last theory asked about holds, the visible
   facts {!support} reads first, by the identity of their table: a search
   repeated in one state reads them once. It is built uncharged, as a hidden
   theory's is ({!hidden_conclusion_index}), and a fact whose theorems cannot
   be derived adds none. *)
let own_conclusions = Domain.DLS.new_key (fun () -> None)

let own_conclusion_index theory =
  match Option.bind (Domain.DLS.get own_conclusions) (fun entry -> Ephemeron.K1.query entry theory.facts) with
  | Some index -> index
  | None ->
      let index = Work_budget.uncharged (fun () -> conclusion_index (List.map snd (Names.bindings theory.facts))) in
      Domain.DLS.set own_conclusions (Some (Ephemeron.K1.make theory.facts index));
      index

(* Each hidden theory's index, by the identity of its table of facts, which
   every importer of the theory shares. A theory's facts are derived when a
   search first reaches them, as {!hidden_theorems} derives them, and a fact
   whose theorems cannot be derived adds none. The index is determined by
   the theory's declarations, so it is built uncharged: whether a search
   fits its budget does not depend on whether an earlier one built it. *)
module Conclusion_tables = Ephemeron.K1.Make (struct
  type t = stored Names.t
  let equal = ( == )
  let hash = Names.hash
end)

let conclusion_tables = Conclusion_tables.create 256

let conclusion_lock = Mutex.create ()

let hidden_conclusion_index (declared : t) =
  match Mutex.protect conclusion_lock (fun () -> Conclusion_tables.find_opt conclusion_tables declared.facts) with
  | Some index -> index
  | None ->
      let index = Work_budget.uncharged (fun () -> conclusion_index (List.map snd (Names.bindings declared.facts))) in
      Mutex.protect conclusion_lock (fun () -> Conclusion_tables.replace conclusion_tables declared.facts index);
      index

(* The theory's own facts are indexed when a search first reads the
   sequence, as a hidden theory's are when it first reaches that theory: a
   case split that the support's rules decide derives none of them. *)
let support_concluding theory =
  let hidden = (hidden_support theory).hidden_declared in
  let own = lazy (own_conclusion_index theory) in
  let environment = support_environment theory in
  let concluding head index () =
    (List.to_seq (Option.value ~default:[] (Names.find_opt (head_symbol head) (Lazy.force index)))
     |> Seq.filter_map (fun entry -> match entry () with
         | Some (concluded, theorem) when Kernel.alpha_equal concluded head -> Some theorem
         | Some _ | None -> None)) () in
  environment, fun head ->
    Seq.append (concluding head own)
      (Seq.flat_map (fun declared -> concluding head (lazy (hidden_conclusion_index declared))) (List.to_seq hidden))

let hidden_facts theory name =
  let name = Ident.to_string name in
  let suffix = "." ^ name and symbol = last_component name in
  let matches key = key = name
    || (String.length key > String.length suffix
        && String.sub key (String.length key - String.length suffix) (String.length suffix) = suffix) in
  List.filter_map (fun (ancestor, table) ->
      match List.filter matches (Option.value ~default:[] (Names.find_opt symbol table)) with
      | [] -> None
      | keys -> Some (ancestor, keys)) (hidden_symbols fact_symbols theory symbol)
  |> nearest_owners theory
  |> List.concat_map (fun (ancestor, keys) -> List.map (fun key -> Ident.of_string key, ancestor.ancestor_declared.name) keys)

let hidden_note theory name =
  match hidden_facts theory name with
  | [] -> ""
  | found ->
      let shown = List.filteri (fun index _ -> index < 3) found |> List.map (fun (fact, owner) ->
          Ident.to_string fact ^ " is declared in " ^ Theory_name.to_string owner) in
      "; " ^ String.concat ", " shown
      ^ ", which is not imported here: import it directly, or a theory that re-exports it publicly"

(* The constants the hidden theories declare, by basename
   ({!constant_symbols}): what a theory declares is read from its journal,
   which records every constant the signature gained under it. A constant a
   package generated only to build a declaration, such as
   [bool.internal.graph], belongs to no interface, so no text means it, and
   it is left out. *)
let hidden_constants theory written =
  match Ident.of_string_opt written with
  | None -> []
  | Some name ->
      (* Once its theory is imported, the written name reaches a constant
         that it spells at least to the theory: [index] reaches [T.index],
         but a member such as [T.bool.index] only as [bool.index]. *)
      let spelt = Ident.components name in
      let rec suffix_of path = List.length path >= List.length spelt
        && (path = spelt || match path with _ :: rest -> suffix_of rest | [] -> false) in
      let rec relative owner path = match owner, path with
        | [], rest -> Some rest
        | o :: owner, p :: path when o = p -> relative owner path
        | _ -> None in
      let means (constant, owner) =
        let path = Ident.components constant in
        match relative (Theory_name.components owner) path with
        | Some within -> suffix_of path && List.length within <= List.length spelt
        | None -> path = spelt in
      (* Two theories declaring one constant, which no signature joins,
         keep the nearest's; otherwise only those meant are ordered. *)
      let key (constant, _) = Ident.to_string constant in
      let basename = Ident.basename name in
      let entries = List.concat_map (fun (ancestor, table) ->
          List.map (fun constant -> constant, ancestor.ancestor_declared.name)
            (Option.value ~default:[] (Names.find_opt basename table)))
          (hidden_symbols constant_symbols theory basename) in
      let distinct = List.sort_uniq String.compare (List.map key entries) in
      let entries = if List.compare_lengths distinct entries = 0 then entries
        else nearest_first theory ~owner:snd ~key entries in
      nearest_first theory ~owner:snd ~key (List.filter means entries)

let hidden_constants_note theory terms =
  let found = ref [] in
  Term_nodes.visit (function[@warning "-4"]
      | Kernel.Constant (symbol, _) when not (List.mem_assoc symbol.name !found) ->
          (match List.find_opt (fun (constant, _) -> Ident.to_string constant = symbol.name)
                   (hidden_constants theory symbol.name) with
           | Some (_, owner) -> found := (symbol.name, owner) :: !found
           | None -> ())
      | _ -> ()) terms;
  match List.rev !found with
  | [] -> ""
  | found ->
      "; " ^ String.concat ", " (List.map (fun (name, owner) ->
          Printf.sprintf "%s is declared in %s" (Ident.basename (Ident.of_string name)) (Theory_name.to_string owner)) found)
      ^ ", which is not imported here: import it, or a theory that re-exports it publicly"

(* The container interfaces the hidden theories see, with which a visible
   registered interface is reconstructed as its own theory certified it
   ({!Environment.with_supporting_interfaces}). *)
let supporting_interfaces theory =
  List.concat_map (fun (_, (declared : t)) ->
      Container_interface_registry.entries declared.state.container_interfaces) (hidden_by_name theory)

(* A definition run here refusing a recursive call passed to a nested
   datatype's map or universal predicate that no visible container interface
   registers ({!Recursive_expression.Unregistered_map}) names the hidden
   theories that register one, as the import it needs. Every definition is
   run so, from here on. *)
let run theory f =
  run_environment ~supporting:(lazy (supporting_interfaces theory)) theory (fun builder ->
      try f builder with Recursive_expression.Unregistered_map {message; operation} ->
        let name = fst (Syntax.destruct_constant operation) in
        let registers (declared : t) =
          List.exists (fun (entry : Container_interface_registry.entry) ->
              List.exists (fun registered ->
                  let head, _ = Syntax.strip_applications registered in
                  Syntax.is_constant head && fst (Syntax.destruct_constant head) = name) [ entry.mapping; entry.every ])
            (Container_interface_registry.entries (environment declared).container_interfaces) in
        let owners = List.filter_map (fun (owner, declared) -> if registers declared then Some owner else None) (hidden theory) in
        Refusal.refuse (message ^ match List.filteri (fun index _ -> index < 3) owners with
          | [] -> "; import the theory that registers its container interface"
          | shown ->
              "; " ^ String.concat ", " (List.map Theory_name.to_string shown)
              ^ (if List.length shown = 1 then " registers it" else " register it")
              ^ ", which is not imported here: import it directly"))

(* The notations the hidden theories declare, by the spellings of their
   word literals ({!notation_word_symbols}): a word such as [notb], which
   only a notation reads, is a variable where the theory declaring the
   notation is not imported. *)
let hidden_notations theory written =
  nearest_first theory ~owner:snd ~key:(fun (notation, _) -> Ident.to_string notation)
    (List.concat_map (fun (ancestor, table) ->
         List.map (fun notation -> notation, ancestor.ancestor_declared.name)
           (Option.value ~default:[] (Names.find_opt written table)))
        (hidden_symbols notation_word_symbols theory written))

(* Compare the source-visible type, after automatic dictionary arguments,
   with the completed variable type. Renaming keeps a constant's polymorphic
   variables independent; the immutable unifier cannot constrain elaboration. *)
let constant_interface theory constant =
  let context = syntax theory and name = Ident.to_string constant in
  List.fold_left (fun ty _ -> snd (Syntax.destruct_function_type ty))
    (Kernel.constant_type (signature theory) name) (Dictionary.arguments context name)

(* A variable inferred at a bare type variable is used at no type in
   particular: the text neither applies it nor uses it as data of any type,
   so its use gives no evidence of a constant of a more particular type,
   though a flexible variable would unify with any. Only a constant whose
   own type is a bare type variable, which every such use fits, is
   compatible with it. *)
let compatible_interface ~ty ~flexible candidate =
  if Kernel.is_type_variable ty && not (Kernel.is_type_variable candidate) then false else
  let renaming = Syntax.rename_type_variables_apart ~avoid:(Kernel.type_variables ty)
      (Kernel.type_variables candidate) in
  let candidate = Kernel.substitute_types renaming candidate in
  try
    ignore (Syntax.type_unify (flexible @ List.map fst renaming) [] [ty, candidate]);
    true
  with Syntax.Type_clash _ -> false

let hidden_constant_compatible theory ~ty ~flexible constant =
  compatible_interface ~ty ~flexible (constant_interface theory constant)

(* A definition of the locale being extended, its own or one of an
   interpretation in it, that a qualified name reaches here, as
   [Left.related] does in a locale with a parent labelled [Left], whose last
   component the text wrote alone: the author most likely meant it. It is
   spelt as the shortest qualified name that reaches it. *)
let qualified_definition_hint ?ty ?(flexible = []) theory written =
  let suffix = "." ^ written in
  let exists name = Names.mem name theory.definitions in
  let spelling key =
    let components = Ident.components (Ident.of_string key) in
    let rec suffixes = function
      | [] | [_] -> []
      | _ :: rest as path -> Ident.make path :: suffixes rest in
    let reaches candidate =
      (try Namespace.resolve theory.scope ~exists candidate with Refusal.Refused _ -> None)
      = Some (Ident.of_string key) in
    List.rev (suffixes components) |> List.find_opt reaches in
  let compatible (view : definition_view) = match ty with
    | None -> true
    | Some ty -> compatible_interface ~ty ~flexible (Kernel.type_of view.value) in
  let found = match theory.target with
    | None -> []
    | Some _ -> Names.bindings theory.definitions |> List.filter_map (fun (key, (view : definition_view)) ->
        if view.owner <> theory.target || not (String.ends_with ~suffix key) || not (compatible view) then None
        else Option.map Ident.to_string (spelling key)) in
  match List.sort_uniq String.compare found with
  | [] -> None
  | found ->
      let shown = List.filteri (fun index _ -> index < 3) found |> List.map Syntax_error.quoted in
      Some (Syntax_error.quoted written ^ " is bound as a variable here; " ^ String.concat ", " shown
            ^ (if List.length found = 1 then " names a definition" else " name definitions")
            ^ " in scope: write the qualified name to use it")

(* The constants an imported theory declares under the written name that
   the name does not reach, because the theory is imported without being
   opened: those whose name within their theory resolves to nothing here,
   each with its theory and the shortest spelling that reaches it. A
   constant within a namespace of an opened theory, which a qualification
   by that namespace would reach, is not one: the theory's names are in
   scope, and the variable is more likely meant. Nor is a constant a package
   generated only to build a declaration, which no text means. *)
(* What the theories imported here declare, by basename, each with its
   theory, in the order of the imports and then of their journals: gathered
   once for the imports, as {!hidden_constants} gathers the ancestry's. *)
let imported_entity_table = Domain.DLS.new_key (fun () -> None)

let imported_entities theory written =
  let table = match Option.bind (Domain.DLS.get imported_entity_table) (fun entry ->
      Ephemeron.K1.query entry theory.imported) with
    | Some table -> table
    | None ->
        let named = Hashtbl.create 256 in
        let imported = List.filter (fun (declared : t) ->
            let key = Theory_name.to_string declared.name in
            let known = Hashtbl.find_all named key in
            not (List.memq declared known) && (Hashtbl.add named key declared; true))
            (List.concat_map snd theory.imported) in
        let table = Hashtbl.create 1024 in
        List.iter (fun (declared : t) ->
            List.iter (fun (entity : Documentation.entity) -> Hashtbl.add table (Ident.basename entity.name) (entity, declared))
              (snd declared.journal)) imported;
        Domain.DLS.set imported_entity_table (Some (Ephemeron.K1.make theory.imported table));
        table in
  List.rev (Hashtbl.find_all table written)

let unopened_entities ~kind ~exists theory written =
  let resolves name = try Namespace.resolve theory.scope ~exists name with Refusal.Refused _ | Invalid_argument _ -> None in
  List.filter_map (fun ((entity : Documentation.entity), (declared : t)) ->
      let owner = Theory_name.components declared.name in
      let components = Ident.components entity.name in
      let rec within prefix path = match prefix, path with
        | [], rest -> Some rest
        | p :: prefix, q :: path when p = q -> within prefix path
        | _ -> None in
      match within owner components with
      | Some (_ :: _ as relative) when entity.kind = kind
                                      && not (Generated_name.is_internal (Ident.to_string entity.name))
                                      && Option.is_none (resolves (Ident.make relative)) ->
          let spelt = Ident.to_string (Namespace.shorten theory.scope ~exists entity.name) in
          Some (entity.name, declared.name, spelt)
      | _ -> None) (imported_entities theory written)

let unopened_constants theory written =
  let signature = signature theory and aliases = (syntax theory).aliases in
  let exists key = Term_alias.mem key aliases
    || Option.is_some (Kernel.constant_type_opt signature key) in
  unopened_entities ~kind:Constant ~exists theory written

(* Whether a written name is the kind that names a constant or type of some
   theory nothing here reaches, rather than an ordinary variable: a compound
   name, written with an underscore, as [internal_pair_in] is. A workspace
   declares thousands of constants and types, and a single word such as [sum]
   or [size] is an ordinary variable name far more often than it means one of
   them, where a hidden theory of the loaded ancestry is a likelier source. *)
let compound_name written = String.contains written '_'

(* The names of the last ancestry asked about, which every hint of a
   theory's check shares. *)
let reached_ancestry = Domain.DLS.new_key (fun () -> None)

(* The theories this theory's ancestry contains, and itself: what the
   workspace's other theories are distinguished from. *)
let reached theory =
  let loaded = match Option.bind (Domain.DLS.get reached_ancestry) (fun entry ->
      Ephemeron.K1.query entry theory.ancestors) with
    | Some loaded -> loaded
    | None ->
        let loaded = Work_budget.uncharged (fun () ->
            let ancestry = join_ancestry theory.ancestors in
            if validating then validate_reached (Theory_name.to_string theory.name) (reached_by theory.ancestors) ancestry;
            ancestry.reaches) in
        Domain.DLS.set reached_ancestry (Some (Ephemeron.K1.make theory.ancestors loaded));
        loaded in
  let name = Theory_name.to_string theory.name in
  fun owner ->
    let owner = Theory_name.to_string owner in
    owner = name || Option.fold ~none:false ~some:(fun key -> Closures.mem key loaded) (Ancestry_map.interned owner)

(* The constants a theory of the workspace that this theory's ancestry does
   not contain declares under the written name, with their theories: the
   author most likely forgot to import a theory that was never loaded with
   this one. Only a constant whose type the variable's inferred type could
   specialise to is named, since a workspace has constants of every name and
   only the type tells a forgotten import from a variable that merely shares
   a name. A theory the ancestry contains is {!hidden_constants}' concern,
   and this theory itself is not named. Only a compound name is sought,
   unless [misread] says the use rules a variable out. *)
let workspace_constants ?(misread = false) theory ~ty ~flexible written =
  if not (misread || compound_name written) then [] else
  let reached = reached theory in
  List.filter_map (fun (constant, owner, candidate) ->
      if reached owner || not (compatible_interface ~ty ~flexible candidate) then None
      else Some (constant, owner))
    (theory.workspace.constants theory.name written)

(* The types a theory of the workspace outside the ancestry declares under
   the written name, which a type variable of that name most likely meant. *)
let workspace_types theory written =
  if not (compound_name written) then [] else
  let reached = reached theory in
  List.filter (fun (_, owner) -> not (reached owner)) (theory.workspace.types theory.name written)

let registered_containers theory = container_heads (environment (List.hd (exports theory)))

(* The theories that register a container interface for the type
   constructor [name] themselves and that no import makes visible here: those
   of the loaded ancestry, nearest first, else those of the workspace
   outside it. *)
let container_providers theory name =
  match List.map (fun ((ancestor : ancestor), _) -> ancestor.ancestor_declared.name)
          (nearest_owners theory (hidden_symbols container_symbols theory name)) with
  | _ :: _ as owners -> owners
  | [] ->
      let reached = reached theory in
      List.filter (fun owner -> not (reached owner)) (theory.workspace.containers theory.name name)

(* A lowercase Latin name read as a type variable where a type of that
   name is declared by a theory of the loaded ancestry that no import makes
   visible, or by an imported theory that is not opened: the author most
   likely meant the type, as [word bool] means the Booleans. A Greek type
   variable is deliberate, and a type no theory declares is no evidence. *)
let hidden_type_hint theory written =
  let latin = String.length written >= 2 && written.[0] >= 'a' && written.[0] <= 'z' in
  if not latin then None else
  let quoted = Syntax_error.quoted written in
  match nearest_owners theory (hidden_symbols type_symbols theory written) with
  | ((ancestor : ancestor), _) :: _ ->
      let owner = ancestor.ancestor_declared.name in
      Some (quoted ^ " is bound as a type variable here; " ^ Theory_name.to_string owner ^ " declares a type " ^ quoted
            ^ ": import it to use the type")
  | [] ->
      let signature = signature theory and aliases = (syntax theory).type_aliases in
      let exists key = Type_alias.mem key aliases
        || Option.is_some (Kernel.type_arity_opt signature key) in
      match unopened_entities ~kind:Type ~exists theory written with
      | (_, owner, spelt) :: _ ->
          Some (quoted ^ " is bound as a type variable here; " ^ Theory_name.to_string owner ^ " declares a type " ^ quoted
                ^ ", which is imported but not opened: open " ^ Theory_name.to_string owner ^ ", or write "
                ^ Syntax_error.quoted spelt ^ ", to use the type")
      | [] ->
          match workspace_types theory written with
          | (_, owner) :: _ ->
              Some (quoted ^ " is bound as a type variable here; " ^ Theory_name.to_string owner ^ " declares a type " ^ quoted
                    ^ ": import it to use the type")
          | [] -> None

let hidden_constant_hint ?ty ?(flexible = []) ?observed ?(misread = false) theory written =
  (* A name of fewer than three letters, as [xs] is, is a deliberate
     variable, as it is for a near miss of a constant in scope, unless the
     use rules a variable out. *)
  if not misread && Spelling.length written < 3 then None else
  let found = hidden_constants theory written in
  let found = match ty with
    | None -> found
    | Some ty -> List.filter (fun (constant, _) -> hidden_constant_compatible theory ~ty ~flexible constant) found in
  let unopened () =
    let found = unopened_constants theory written in
    let found = match ty with
      | None -> found
      | Some ty -> List.filter (fun (constant, _, _) -> hidden_constant_compatible theory ~ty ~flexible constant) found in
    match found with
    | [] -> None
    | found ->
        let shown = List.filteri (fun index _ -> index < 3) found |> List.map (fun (_, owner, spelt) ->
            Theory_name.to_string owner ^ " declares a constant " ^ Syntax_error.quoted written
            ^ ", which is imported but not opened: open " ^ Theory_name.to_string owner
            ^ ", or write " ^ Syntax_error.quoted spelt) in
        Some (Syntax_error.quoted written ^ " is bound as a variable here; " ^ String.concat "; and " shown
              ^ ", to use the constant") in
  let notation () = match hidden_notations theory written with
    | [] -> None
    | found ->
        let shown = List.filteri (fun index _ -> index < 3) found |> List.map (fun (notation, owner) ->
            Theory_name.to_string owner ^ " declares the notation " ^ Syntax_error.quoted (Ident.basename notation)
            ^ " that reads it") in
        Some (Syntax_error.quoted written ^ " is bound as a variable here; " ^ String.concat ", and " shown
              ^ ": import " ^ (if List.length found = 1 then "it" else "one of them") ^ " to use the notation") in
  let declared found =
    let shown = List.filteri (fun index _ -> index < 3) found |> List.map (fun (constant, owner) ->
        let spelt = Ident.to_string constant in
        let spelt = if spelt = Theory_name.to_string owner ^ "." ^ written then written else spelt in
        Theory_name.to_string owner ^ " declares a constant " ^ Syntax_error.quoted spelt) in
    Some (Syntax_error.quoted written ^ " is bound as a variable here; " ^ String.concat ", and " shown
          ^ ": import " ^ (if List.length found = 1 then "it" else "one of them") ^ " to use the constant") in
  match found with
  | [] ->
      (match unopened () with
       | Some hint -> Some hint
       | None -> match notation () with
         | Some hint -> Some hint
         | None -> match qualified_definition_hint ?ty ~flexible theory written with
           | Some hint -> Some hint
           | None -> match observed with
             | None -> None
             | Some (ty, flexible) -> match workspace_constants ~misread theory ~ty ~flexible written with
               | [] -> None
               | found -> declared found)
  | found -> declared found

(* Whether [spelling] occurs in [text] as a token: a word not inside a
   longer word, or a symbol anywhere. *)
let occurs_as_token text spelling =
  let word c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') in
  let length = String.length spelling and limit = String.length text in
  let worded = length > 0 && String.for_all word spelling in
  let rec from index =
    index + length <= limit
    && ((String.sub text index length = spelling
         && (not worded || ((index = 0 || not (word text.[index - 1]))
                            && (index + length = limit || not (word text.[index + length])))))
        || from (index + 1)) in
  length > 0 && from 0

let missing_notation ?found ?near theory text =
  let notation = (syntax theory).notation in
  let visible = Notation.mixfixes (Notation.in_scope theory.scope notation) in
  let shown (declaration : Mixfix.t) = List.exists (fun (other : Mixfix.t) -> Ident.to_string other.name = Ident.to_string declaration.name) visible in
  let literals (declaration : Mixfix.t) = List.filter_map Mixfix.literal_spellings declaration.pattern in
  (* A notation out of scope whose every literal the text writes, in one
     of its spellings, and which has several, a word among them, as [if]
     is: a lone symbol of one character says too little to name a notation
     by.  A symbol of several characters that no notation in scope writes,
     as [<?] is where its owner is not imported, says enough: the lexer
     reads it as shorter symbols, so that [x <? y] reads as [x < ?y], and
     the failure, wherever it falls, is far from what the text meant. *)
  let worded spellings = List.exists (fun spelling ->
      spelling <> "" && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_') spelling)
      spellings in
  let in_scope = List.concat_map (fun declaration -> List.concat (literals declaration)) visible in
  let characters spelling = String.fold_left (fun n c -> if Char.code c land 0xC0 = 0x80 then n else n + 1) 0 spelling in
  let split spellings = List.exists (fun spelling ->
      characters spelling >= 2 && not (worded [spelling]) && not (List.mem spelling in_scope)) spellings in
  let written (declaration : Mixfix.t) =
    let spelt = literals declaration in
    declaration.mode <> Mixfix.Output && not (shown declaration)
    && ((List.length spelt >= 2 && List.exists worded spelt) || List.exists split spelt)
    (* The failure's own lines first: they are short, the text may be a
       whole command. *)
    && Option.fold ~none:true ~some:(fun near -> List.exists (List.exists (occurs_as_token near)) spelt) near
    && List.for_all (List.exists (occurs_as_token text)) spelt
    && Option.fold ~none:true ~some:(fun token -> List.exists (List.mem token) spelt || List.exists split spelt) found in
  let namespace (declaration : Mixfix.t) = match List.rev (Ident.components declaration.name) with
    | _ :: (_ :: _ as path) -> String.concat "." (List.rev path)
    | _ -> Ident.to_string declaration.name in
  let opened = List.filter_map (fun declaration ->
      if written declaration then Some (declaration, "open " ^ namespace declaration) else None) (Notation.mixfixes notation) in
  let imported = List.concat_map (fun (owner, declared) ->
      List.filter_map (fun (declaration : Mixfix.t) ->
          if written declaration && Option.is_none (Notation.find notation (Ident.to_string declaration.name))
          then Some (declaration, "open import " ^ Theory_name.to_string owner) else None)
        (Notation.mixfixes (syntax declared).notation)) (hidden theory) in
  (* A notation of a theory outside the ancestry, found by the words the
     text writes, as [let], [in] and [else] are: no theory the check loaded
     declares it. *)
  let elsewhere () =
    let reached = reached theory and seen = Hashtbl.create 8 in
    let words = String.split_on_char ' ' (String.map (fun c ->
        if c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') then c else ' ') text) in
    List.concat_map (fun word ->
        if word = "" || Hashtbl.mem seen word then [] else (
          Hashtbl.add seen word ();
          List.filter_map (fun ((declaration : Mixfix.t), owner) ->
              if reached owner || not (written declaration) then None
              else Some (declaration, "open import " ^ Theory_name.to_string owner))
            (theory.workspace.notations theory.name word))) words in
  match (match opened @ imported with [] -> elsewhere () | found -> found) with
  | [] -> None
  | (declaration, remedy) :: _ ->
      let spelt = List.map (fun spellings -> "“" ^ Mixfix.spelling ~unicode:true spellings ^ "”") (literals declaration) in
      let rec listed = function
        | [] -> "" | [last] -> last | [one; two] -> one ^ " and " ^ two
        | first :: rest -> first ^ ", " ^ listed rest in
      let opening = match declaration.pattern with
        | first :: _ -> Option.value (Mixfix.literal_spellings first) ~default:[]
        | [] -> [] in
      Some (opening, Printf.sprintf "; the notation %s, written with %s, is not in scope here: %s"
              (Ident.to_string declaration.name) (listed spelt) remedy)

let notation_note ?found ?near theory text = Option.fold ~none:"" ~some:snd (missing_notation ?found ?near theory text)

(* A locale is no term: its name read in a term can only be a variable,
   which a statement then quantifies, so that what was written as the
   assumption that the locale holds of its arguments assumes nothing. *)
let locale_name_hint theory written =
  match resolve_locale theory (Ident.of_string written) with
  | Some (name, _) ->
      Some (Printf.sprintf "%s names the locale %s, which is not a term, so it is read as a variable: a statement \
                            cannot assume a locale's instance; state it in the locale's context, or declare a locale \
                            whose named parents are the instances, as in %s"
              (Syntax_error.quoted written) (Ident.to_string name)
              (Syntax_error.quoted ("locale Both = Source: " ^ written ^ " … + Target: " ^ written ^ " … + fixes …")))
  | None -> None
  | exception (Refusal.Refused _ | Invalid_argument _) -> None

(* A field selector is an ordinary constant, so a name in scope that spells
   one is read as that function wherever no binder gives the name to a
   variable, and its use at the type of a variable then fails for a reason
   that does not mention the clash. *)
let field_selector_hint theory resolved written =
  let selected (datatype, _) =
    match Datatype_registry.field_names (syntax theory).datatypes datatype with
    | None -> None
    | Some fields ->
        List.find_map (fun (_, selector) -> match selector with
            | Kernel.Constant ({Kernel.name; _}, _) when name = Ident.to_string resolved -> Some datatype
            | Kernel.Constant _ | Variable _ | Application _ | Abstraction _ -> None) fields.Datatype_registry.selectors in
  match List.find_map selected (Datatype_registry.datatypes (syntax theory).datatypes) with
  | Some datatype ->
      Some (Printf.sprintf "%s is the field selector %s of %s, a function in scope, and not a variable: \
                            declare a variable of that name with %s, or rename it"
              (Syntax_error.quoted written) (Syntax_error.quoted (Ident.to_string resolved))
              (Syntax_error.quoted (Ident.to_string datatype)) (Syntax_error.quoted ("fixes " ^ written ^ " : …")))
  | None -> None

let hidden_constant_note ?(locales = true) theory text =
  let signature = signature theory and aliases = (syntax theory).aliases in
  let exists key = Term_alias.mem key aliases
    || Option.is_some (Kernel.constant_type_opt signature key) in
  (* What a word names here. A word that is no name, or a spelling the scope
     refuses, is an error of its own, reported elsewhere: it is no hidden
     constant and no selector either. Any other exception is a defect, and
     propagates. *)
  let resolution word =
    match Namespace.resolve theory.scope ~exists (Ident.of_string word) with
    | resolved -> Ok resolved
    | exception Refusal.Refused _ -> Error () in
  let letter c = c = '_' || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let part c = letter c || (c >= '0' && c <= '9') || c = '\'' || c = '.' in
  let limit = String.length text in
  let rec words index found =
    if index >= limit then List.rev found
    else if letter text.[index] && (index = 0 || not (part text.[index - 1])) then
      let stop = ref index in
      while !stop < limit && part text.[!stop] do incr stop done;
      let word = String.sub text index (!stop - index) in
      let rec trimmed word = if String.ends_with ~suffix:"." word then trimmed (String.sub word 0 (String.length word - 1)) else word in
      let word = trimmed word in
      words !stop (if List.mem word found then found else word :: found)
    else words (index + 1) found in
  let hints = List.filter_map (fun word ->
      if List.mem word Keywords.reserved then None
      else match resolution word with
        | Error () -> None
        | Ok (Some constant) -> field_selector_hint theory constant word
        | Ok None ->
            match if locales then locale_name_hint theory word else None with
            | Some hint -> Some hint
            | None -> hidden_constant_hint theory word)
      (words 0 []) in
  match List.filteri (fun index _ -> index < 3) hints with
  | [] -> ""
  | hints -> "; " ^ String.concat "; " hints

let find_fact_in facts name = Option.map fact_of_stored (Names.find_opt (Ident.to_string name) facts)

let find_fact theory = find_fact_in theory.facts

let resolve_dictionary theory ~scope ty = Result.to_option (Dictionary.resolve (syntax theory) ~scope ty)

(* A constant's own equations, those of its [fun] or [def], its
   specification and, for an instance, its unfoldings, belong to the constant:
   the theory declaring them declares it, so they are in the ancestry of every
   theory whose terms mention it, imported or not. A computation reaching the
   constant through another's equations uses them as the constant's meaning,
   as the kernel's definitions are used wherever their constants are. Other
   rules about the constant are registrations, visible only where imported.
   [constant_equations theory name] looks such a fact up by its name. *)
let equation_lookup find =
  let remembered = Hashtbl.create 64 in
  fun name ->
    match Hashtbl.find_opt remembered name with
    | Some theorems -> theorems
    | None ->
        let theorems = match Ident.of_string name with
          | exception (Refusal.Refused _ | Invalid_argument _) -> []
          | id -> match find (Ident.to_string id) with
            | Some stored -> (fact_of_stored stored).theorems
            | None -> [] in
        Hashtbl.add remembered name theorems;
        theorems

let constant_equations theory =
  let declared key = List.find_map (fun (_, (owner : t)) -> Names.find_opt key owner.facts) (hidden_by_name theory) in
  let own = equation_lookup (fun key -> match Names.find_opt key theory.facts with
    | Some _ as visible -> visible
    | None -> declared key) in
  let state = overlay theory and signature = (syntax theory).signature in
  (* A constant's code equations, and its instance code equations, are
     its registry's, read under the names [c.code] and [c.instance_code]. *)
  let registered suffix read key =
    let name = String.sub key 0 (String.length key - String.length suffix) in
    match Kernel.constant_symbol_opt signature name with
    | Some symbol -> read symbol
    | None -> [] in
  fun key ->
    if String.ends_with ~suffix:".code" key then
      registered ".code" (fun symbol -> Option.to_list (Code_registry.code_equations state.code symbol)) key
    else if String.ends_with ~suffix:".instance_code" key then
      registered ".instance_code" (fun symbol -> List.map (fun (instance : Code_registry.instance) ->
          instance.instance_equations) (Code_registry.instances state.code symbol)) key
    else own key

(* The superclass equations of an instance, [∀ds. c (i ds) = t], among its
   unfoldings: they belong to the instance, as its other own equations do. *)
let superclass_equations theory =
  let equations = constant_equations theory and instances = syntax theory in
  let remembered = Hashtbl.create 16 in
  fun name ->
    match Hashtbl.find_opt remembered name with
    | Some theorems -> theorems
    | None ->
        let superclass theorem =
          Kernel.hypotheses theorem = []
          && match Syntax.as_equation (snd (Syntax.strip_forall (Kernel.conclusion theorem))) with
          | Some (left, _) -> Option.is_some (Dictionary.class_of instances (Kernel.type_of left))
          | None -> false in
        let theorems = List.filter superclass (List.concat_map Logic.conjuncts (equations (name ^ ".unfoldings"))) in
        Hashtbl.add remembered name theorems;
        theorems

(* Dictionaries settled by class inference and grounded by the instances'
   own superclass equations. *)
let with_instances theory dictionaries ~resolve =
  Dictionary_matching.with_unfoldings (Dictionary_matching.with_resolver dictionaries resolve) (superclass_equations theory)

let dictionaries theory =
  with_instances theory (Rules.dictionaries (environment theory).reasoner) ~resolve:(resolve_dictionary theory)

let fact_simplifier theory =
  let simplifier = (environment theory).simplifier in
  Simp.with_dictionaries simplifier
    (with_instances theory (Simp.dictionaries simplifier) ~resolve:(resolve_dictionary theory))

let ancestry_environment = support_environment

(* The hidden theories' algebra laws, the theories by name, each theory's
   in its own order, for the last ancestry asked about. A theory's
   environment has the laws of its state with its bundles active
   ({!overlay}), which is all of the environment they need. *)
let hidden_laws_key = Domain.DLS.new_key (fun () -> None)

let hidden_laws theory =
  by_ancestry hidden_laws_key theory (fun () ->
      List.concat_map (fun (_, declared) -> (overlay declared).algebra) (hidden_by_name theory))

(* The ancestry's classes, rules, simpset and algebra laws, joined once for
   each state of a theory, as {!support} joins the hidden theories once for
   each ancestry: every method invocation of a proof asks for them again. *)
let joined_ancestry = Domain.DLS.new_key (fun () -> None)

let ancestry_algebra theory =
  match Option.bind (Domain.DLS.get joined_ancestry) (fun entry -> Ephemeron.K2.query entry theory.state theory.ancestors) with
  | Some (imported, joined) when imported == theory.imported -> joined
  | _ ->
      let joined = Work_budget.uncharged (fun () ->
          let ancestry = ancestry_environment theory in
          let laws = (environment theory).algebra @ hidden_laws theory in
          ancestry.syntax.classes, ancestry.reasoner, ancestry.simplifier, laws) in
      Domain.DLS.set joined_ancestry (Some (Ephemeron.K2.make theory.state theory.ancestors (theory.imported, joined)));
      joined

(* With [support], the laws, simpset, instances and dictionary unfoldings of
   the whole ancestry: those a law's premises need are the concern of the theory that
   proved the law, not of the theory that uses it. *)
let rec algebra ?(support = false) theory ~control ~show =
  let snapshot = environment theory in
  let instances, reasoner, simplifier, laws =
    if support then
      let classes, reasoner, simplifier, laws = ancestry_algebra theory in
      { (syntax theory) with classes }, reasoner, simplifier, laws
    else syntax theory, snapshot.reasoner, snapshot.simplifier, snapshot.algebra in
  let resolve ~scope ty = Result.to_option (Dictionary.resolve instances ~scope ty) in
  { Algebra_laws.signature = signature theory;
    resolve;
    is_class = (fun ty -> Option.is_some (Dictionary.class_of instances ty));
    is_constructor = Syntax_context.is_constructor instances;
    (* A constant's own equations, such as a datatype's [case] equations or
       an instance's unfoldings, belong to the constant: the numeral
       evaluator reads them from the whole ancestry, as it reads its laws. *)
    facts = (if support then constant_equations theory
             else fun name -> match find_fact theory (Ident.of_string name) with
               | Some fact -> fact.theorems | None -> []);
    laws;
    simplifier;
    dictionaries = with_instances theory (Rules.dictionaries reasoner) ~resolve;
    show;
    show_type = Printer.string_of_type_in (Printer.options (syntax theory)) theory.scope;
    control;
    (* The laws established belong to the laws they were made with. *)
    established = (if support then Algebra_laws.ancestral snapshot.established else snapshot.established);
    (* The numeral evaluator reads the ancestry's laws, instances and
       simpset together: a law of ℕ itself, such as [Suc n = n + 1], is
       proved by the simp rules of the theory registering its operations,
       which need be no more visible than the laws are. *)
    ancestry = (if support then None else Some (lazy (algebra ~support:true theory ~control ~show)));
    (* A refusal names the hidden theory that has what is missing. *)
    hidden = (if support then (fun () -> [])
              else fun () -> List.map (fun (name, declared) -> Theory_name.to_string name, (environment declared).algebra)
                  (hidden theory));
    explain = (fun ~scope ty -> match Dictionary.resolve instances ~scope ty with Ok _ -> None | Error reason -> Some reason) }

(* The theory's simpset with the procedures of closed arithmetic, the
   successor view by which a numeral meets a function's own equations, and
   the expansion of bounded quantifiers, offered to be cited. *)
let arithmetic_simplifier theory ~control =
  let algebra = algebra theory ~control ~show:(Printer.string_of_term (Printer.options (syntax theory))) in
  let simplifier = (environment theory).simplifier in
  let simplifier = Simp.with_dictionaries simplifier
      (with_instances theory (Simp.dictionaries simplifier) ~resolve:(resolve_dictionary theory)) in
  let simplifier = Simp.add_proc ~rule:true ~early:true ~cited:true simplifier
      Evaluation.literal_comparison_name None (Evaluation.literal_comparison algebra) in
  let simplifier = Simp.add_proc ~rule:true ~early:true ~cited:true simplifier
      Evaluation.literal_arithmetic_name None (Evaluation.literal_arithmetic algebra) in
  let simplifier = Simp.add_proc ~rule:true ~cited:true simplifier
      Evaluation.numeral_successor_name None (Evaluation.numeral_successor algebra) in
  (* Offered only: an expansion into instances applies when a proof asks. *)
  Simp.add_proc ~rule:true ~early:true ~cited:true ~offered:true simplifier
    Bounded_expansion.name None (Bounded_expansion.procedure algebra)

(* A computation reads each constant by its own equations; a reflective
   checker reads only those the imports make visible. *)
let computation theory ~simplifier =
  let definitions = constant_equations theory in
  let visible_definitions = equation_lookup (fun key -> Names.find_opt key theory.facts) in
  let source_syntax = syntax theory in
  let constructor (constant : Kernel.constant Kernel.symbol) =
    match Kernel.constant_symbol_opt source_syntax.signature constant.name with
    | Some declared -> Kernel.symbol_equal constant declared && Syntax_context.is_constructor source_syntax constant.name
    | None -> false in
  (* The test at each type is resolved when an equation there is first met. *)
  let tests = ref [] in
  let equality_test ty =
    match List.find_opt (fun (seen, _) -> Kernel.type_equal seen ty) !tests with
    | Some (_, test) -> test
    | None ->
        let test = Literal_equality.find source_syntax ty |> Result.to_option in
        tests := (ty, test) :: !tests;
        test in
  fun algebra -> { Computation.algebra; definitions; visible_definitions; explicit = false; constructor; simplifier; equality_test }

(* The deciders of comparisons between literals, at each type with an
   equality test, made when first needed: with the laws of the whole
   ancestry, for the premises of a literal's law of injectivity, and
   [simplifier] for the leaves. *)
let literal_caches theory ~control ~simplifier =
  let syntax = syntax theory in
  let computation = lazy (computation theory ~simplifier
                            (algebra ~support:true theory ~control ~show:(Printer.string_of_term (Printer.options syntax)))) in
  let found = ref [] in
  fun ty ->
    match List.find_opt (fun (seen, _) -> Kernel.type_equal seen ty) !found with
    | Some (_, cache) -> cache
    | None ->
        let cache = Literal_equality.find syntax ty |> Result.to_option
                    |> Option.map (Literal_test.cache syntax (scope theory) (Lazy.force computation)
                                     ~hidden:(hidden_constants_note theory)) in
        found := (ty, cache) :: !found;
        cache

(* The deciders with which a definition by literal patterns states its
   equations by their literals. *)
let definition_literal_caches theory =
  let control = Search_control.resolve None in
  literal_caches theory ~control ~simplifier:(arithmetic_simplifier theory ~control)

let simplifier theory ~control =
  let arithmetic = arithmetic_simplifier theory ~control in
  let caches = literal_caches theory ~control ~simplifier:arithmetic in
  let simplifier = Simp.add_proc ~rule:true ~early:true ~cited:true arithmetic Literal_test.procedure_name (Some "=")
      (Literal_test.procedure caches) in
  match Literal_equality.method_ (syntax theory) with
  | None -> simplifier
  | Some method_ ->
      Simp.add_proc ~rule:true ~early:true ~cited:true simplifier Literal_test.test_procedure_name (Some method_)
        (Literal_test.test_procedure caches)


(* {2 Rule sets} *)

let resolve_rule_set theory name =
  resolve_named theory ~exists:(fun key -> Option.is_some (Environment.rule_set theory.state (Ident.of_string key))) name

let resolve_attributes theory attributes =
  List.map (fun[@warning "-4"] attribute -> match (attribute : Attribute.t) with
      | Set written ->
          (match resolve_rule_set theory written with
           | Some name -> Attribute.Set name
           | None -> Refusal.refuse ("unknown theorem attribute or rule set " ^ Ident.to_string written))
      | attribute -> attribute) attributes

(* A rule set read as a fact: its members, in the order of first
   registration. *)
let rule_set_fact theory name =
  Option.bind (resolve_rule_set theory name) (fun canonical ->
      List.find_opt (fun (fact : fact) -> Ident.equal fact.name canonical) (rule_sets theory))

let resolve_fact theory name =
  let resolved = resolve_named theory ~exists:(fun name -> Names.mem name theory.facts) name in
  (* A spelling under which an imported fact is declared, and which an open
     locale is not lent, reads that fact, not the instance of another fact
     that the locale has along edges no import makes visible. The instance
     keeps its own, qualified names. *)
  let declared owner resolved =
    let own_name = String.starts_with ~prefix:(owner ^ ".") in
    let written = Ident.to_string name in
    if not (own_name (Ident.to_string resolved)) then resolved
    else
      let _, _, yielded = inherited_names theory in
      if not (List.mem written yielded) then resolved
      else
        match resolve_named theory ~exists:(fun key -> Names.mem key theory.facts && not (own_name key)) name with
        | Some outside -> outside
        | None | (exception Refusal.Refused _) -> resolved in
  let resolved = match theory.target, resolved with
    | Some owner, Some resolved -> Some (declared owner resolved)
    | _ -> resolved in
  match resolved with
  | Some name -> Some (fact_of_stored (Names.find (Ident.to_string name) theory.facts))
  | None -> rule_set_fact theory name

let is_rule_set theory (fact : fact) = Option.is_some (Environment.rule_set theory.state fact.name)

let cite theory ~bound name =
  Option.map (fun (fact : fact) ->
      if not (is_rule_set theory fact) then fact, [] else
      let kept, omitted = List.partition (fun theorem -> World.leq (Tactics.support theorem) bound) fact.theorems in
      if omitted = [] then fact, []
      else {fact with theorems = kept; values = List.map Fact_value.make kept}, omitted) (resolve_fact theory name)


(* A rule set is declared at theory level, under a name no fact has and
   none of the words a citation reads beside a fact's name. *)
let declare_rule_set theory name =
  if Option.is_some theory.target then
    Refusal.refuse "a rule set is declared outside a locale; a fact a locale proves joins it as the locale's other registrations do";
  let written = Ident.to_string name in
  if List.mem written Proof_script.unnameable then
    Refusal.refuse (written ^ " is a word a citation reads beside a fact's name, as an attribute, a rule section or a fact \
                         transformation, and cannot name a rule set");
  let name = Namespace.qualify theory.scope name in
  let key = Ident.to_string name in
  if Names.mem key theory.facts then Refusal.refuse ("fact " ^ key ^ " is already declared, and a rule set cannot take its name");
  let theory, () = run theory (fun environment -> Environment.declare_rule_set environment name) in
  record_entity theory {kind = Rule_set; name}

let resolve_procedure theory name =
  let simplifier = (environment theory).simplifier in
  Option.map Ident.to_string (resolve_named theory ~exists:(Simp.citable_proc simplifier) name)

let unknown_fact theory name =
  match resolve_fact theory name, resolve_procedure theory name with
  | None, Some procedure ->
      Ident.to_string name ^ " names the simplification procedure " ^ procedure
      ^ ", which proves each of its rewrites when a term needs it and has no theorems to give here: \
         cite it in a simplifier section, as in simp add: " ^ Ident.to_string name
  | _ ->
      let ambiguous = match Ident.components name with
        | [ short ] -> (match List.assoc_opt short (ambiguous_aliases theory) with
            | Some labels ->
                Printf.sprintf "; the locale's parents provide different facts by that name, %s, \
                                which differ beyond the routes of their class dictionaries: cite one of them"
                  (String.concat " and " labels)
            | None -> "")
        | _ -> "" in
      "unknown fact " ^ Ident.to_string name ^ ambiguous ^ hidden_note theory name

let fact theory name =
  match resolve_fact theory name with
  | Some fact -> fact
  | None -> Refusal.refuse (unknown_fact theory name)

let declaration_origins theory name =
  List.find_map (fun suffix -> resolve_fact theory (member name suffix))
    ["def"; "spec"; "simps"; "cases"; "range"]
  |> Option.fold ~none:[] ~some:(fun (fact : fact) -> fact.origins)

(* What a declaration's name denotes: a fact local to the open locale, or a
   theory fact. *)
let registration theory name =
  (* A set's members are each registered where they are declared; a set
     named here would be its members as they are now, which a later
     registration in it would silently not reach. *)
  let fact theory name =
    let fact = fact theory name in
    if is_rule_set theory fact then
      Refusal.refuse (Ident.to_string fact.name ^ " is a rule set, whose members are registered one by one; \
                                              cite it where its members are wanted");
    fact in
  match target theory with
  | None -> `Fact (fact theory name)
  | Some (owner, specification) ->
      (* A local fact of the same name hides an assumption; the assumptions'
         own names are distinct, and [assms] gathers them all in order. *)
      let assume = Kernel.assume ~context:(Kernel.Context.of_terms (Locale.parameters specification)) in
      let facts = Lemma_presentation.assumption_facts (List.map (fun (label, proposition) ->
          label, assume proposition) (Locale.assumptions specification)) in
      let local = List.fold_left (fun local (label, theorem) ->
          let canonical = Ident.to_string (Ident.qualify owner (Ident.of_string label)) in
          match Names.find_opt canonical local with
          | Some (`Assumed theorems) -> Names.add canonical (`Assumed (theorems @ [theorem])) local
          | Some (`Local _) -> local
          | None -> Names.add canonical (`Assumed [theorem]) local)
          (Names.of_seq (List.to_seq (List.map (fun (short, theorems) ->
               Ident.to_string (Ident.qualify owner (Ident.of_string short)), `Local theorems) (local_facts theory))))
          facts in
      match Namespace.resolve theory.scope ~exists:(fun name -> Names.mem name local) name with
      | Some name -> (match Names.find (Ident.to_string name) local with `Assumed theorems | `Local theorems -> `Local theorems)
      | None -> `Fact (fact theory name)

let registration_theorems theory name =
  match registration theory name with `Local theorems -> theorems | `Fact fact -> fact.theorems

let registered_fact theory name =
  match registration theory name with
  | `Fact fact -> Some fact.name
  | `Local _ | exception Refusal.Refused _ -> None

type registration_refusal = Registration_limit | Registration_context_changed | Registration_ancestry_changed

let iter_registration_changes ?(max_items = 4096) ?(poll = ignore) ~origin theory visit =
  if max_items < 0 then invalid_arg "registration observation limit must be nonnegative";
  let remaining = ref max_items in
  let rec entries current =
    poll ();
    if current == origin.global_registrations.reversed then Ok ()
    else match current with
      | [] -> Error Registration_ancestry_changed
      | _ when !remaining = 0 -> Error Registration_limit
      | (attribute, theorem) :: rest -> decr remaining; visit attribute theorem; entries rest in
  poll ();
  if theory.locales != origin.locales then Error Registration_context_changed
  else entries theory.global_registrations.reversed

let registration_environment_unchanged ~origin (current : t) =
  (* Explicitly cover each persistent context root. Adding a theory field
     requires reviewing this projection, rather than silently treating a new
     registration/package subsystem as absent. Publication metadata and the
     recomputable export cache, and the restriction of one command's local
     facts, are intentionally outside this projection. *)
  let {name; state; scope; parents; lexical; target; locales; definitions; interpretations; ancestral;
       global_registrations; crossed; facts = _; bundles; macros; classes; quotients; instance_reductions;
       datatype; codata; nesting; type_class; tuple; journal = _; documentation = _; keywords = _;
       joined; imported; exported = _; ancestors; workspace; local_demand = _} = current in
  name == origin.name && state == origin.state && scope == origin.scope && parents == origin.parents
  && lexical == origin.lexical && target == origin.target && locales == origin.locales
  && definitions == origin.definitions && interpretations == origin.interpretations && ancestral == origin.ancestral
  && global_registrations == origin.global_registrations && crossed == origin.crossed
  && bundles == origin.bundles && macros == origin.macros && classes == origin.classes
  && quotients == origin.quotients && instance_reductions == origin.instance_reductions
  && datatype == origin.datatype && codata == origin.codata && nesting == origin.nesting
  && type_class == origin.type_class && tuple == origin.tuple && joined == origin.joined
  && imported == origin.imported && ancestors == origin.ancestors && workspace == origin.workspace
[@@warning "+9"] [@@warnerror "+9"]

let register ?unusable theory attributes theorems =
  (* Check declarations strictly where they are written. Transported search
     rules may later specialise to trivial or unindexable instances. *)
  ignore (run theory (fun environment -> Environment.register ?unusable environment attributes theorems));
  let exported = match target theory with
    | None -> theorems
    | Some (_, specification) -> List.map (Locale.export specification) theorems in
  let registrations = List.concat_map (fun attribute -> List.map (fun theorem -> attribute, theorem) exported) attributes in
  propagate_registrations theory (List.map (fun registration -> 0, theory.target, registration) registrations)

let bundle ~local theory name =
  match Namespace.resolve theory.scope ~exists:(fun name -> Names.mem name theory.bundles) name with
  | Some name ->
      let entry = Names.find (Ident.to_string name) theory.bundles in
      (match entry.context with
       | Global -> entry.items
       | Proof when local -> entry.items
       | Proof -> Refusal.refuse ("bundle " ^ Ident.to_string name ^ " is proof-local and cannot be included into a theory context")
       | Locale owner when theory.target = Some owner ->
           map_bundle_theorems (Locale.localise (Names.find owner theory.locales).specification) entry.items
       | Locale owner ->
           (* A bundle of a locale the open one extends, however distantly,
              was carried along each interpretation into it: include that
              copy, under the name each step gave it. *)
           let rec copies visited locale name =
             if Some locale = theory.target then
               Option.to_list (Names.find_opt (Ident.to_string name) theory.bundles)
             else if List.mem locale visited then []
             else List.concat_map (fun (edge : interpretation) -> match edge.target with
                 | Some next when edge.source = locale ->
                     (match relative locale name with
                      | short -> copies (locale :: visited) next (Ident.qualify edge.prefix short)
                      | exception Refusal.Refused _ -> [])
                 | _ -> []) theory.interpretations in
           let distinct = List.fold_left (fun kept (copy : bundle_entry) ->
               if List.exists (fun (other : bundle_entry) -> same_items other.items copy.items) kept then kept
               else kept @ [copy]) [] (copies [] owner name) in
           (match distinct, theory.target with
            | [copy], Some target when copy.context = Locale target ->
                map_bundle_theorems (Locale.localise (Names.find target theory.locales).specification) copy.items
            | _ :: _ :: _, Some target ->
                Refusal.refuse ("bundle " ^ Ident.to_string name ^ " reaches locale " ^ target
                  ^ " along several interpretations; include the copy of one of them by its prefix")
            | _ -> Refusal.refuse ("bundle " ^ Ident.to_string name ^ " requires locale " ^ owner
                ^ "; open that context or include a bundle from a checked interpretation")))
  | None -> Refusal.refuse ("unknown declaration bundle " ^ Ident.to_string name)

let include_bundles ?(local = false) theory names =
  let items = List.concat_map (bundle ~local theory) names in
  if local then fst (run theory (fun environment -> install_bundle environment items)) else
  match theory.parents with
  | {saved = None; _} :: _ ->
      (* Inside a namespace an inclusion is lexical, as it is in a proof: the
         bundle is validated now and overlays the environment until [end]. *)
      ignore (run {theory with state = overlay theory} (fun environment -> install_bundle environment items));
      {theory with lexical = theory.lexical @ items}
  | _ ->
  List.fold_left (fun theory -> function
      | Registration {attributes; theorems; origin} -> register ~unusable:(unusable_rules origin) theory attributes theorems
      | Syntax _ as item -> fst (run theory (fun environment -> install_bundle environment [item]))) theory items

let define_bundle ?origin ?(local = false) ?(resolve = fun _ -> None) theory name declarations =
  let name = Namespace.qualify theory.scope name in
  let key = Ident.to_string name in
  if Names.mem key theory.bundles then Refusal.refuse ("declaration bundle " ^ key ^ " already exists");
  (* A bundle admits these three commands and refuses every other. *)
  let[@warning "-4"] item = function
      | Command.Attributes {name; attributes} -> [Registration {attributes = resolve_attributes theory attributes; origin = Written;
          theorems = (match resolve name with Some ths -> ths | None -> registration_theorems theory name)}]
      | Command.Notation notation ->
          [Syntax (match notation.Mixfix.origin, origin with
               | None, Some origin -> Mixfix.locate origin notation
               | _ -> notation)]
      | Command.Include names -> List.concat_map (bundle ~local theory) names
      | _ -> Refusal.refuse "a bundle may only contain fact registrations, notation and included bundles" in
  let items = List.concat_map item declarations in
  if items = [] then Refusal.refuse "a declaration bundle cannot be empty";
  ignore (run theory (fun environment -> install_bundle environment items));
  let origins = Option.to_list origin in
  if local then {theory with bundles = Names.add key {context = Proof; items; origins} theory.bundles} else
  let entry = match target theory with
    | None -> {context = Global; items; origins}
    | Some (owner, specification) ->
        {context = Locale (Ident.to_string owner); items = map_bundle_theorems (Locale.export specification) items; origins} in
  record_entity (propagate_bundles theory [0, name, entry]) {kind = Bundle; name}

(** A class's package value, which the registry in {!Syntax_context.t} cannot
    hold: it reaches back through {!Environment} and would close a cycle. *)
let tuple theory = theory.tuple

let find_type_class theory name = Names.find_opt (Ident.to_string name) theory.classes

let type_class theory name =
  match find_type_class theory name with
  | Some class_ -> class_
  | None -> Refusal.refuse ("unknown class " ^ Ident.to_string name)

let quotients theory = List.map snd (Names.bindings theory.quotients)

let instance_reductions theory = List.map snd (Names.bindings theory.instance_reductions)

let obligation theory (spec : Instance_spec.t) =
  Type_class.obligation (type_class theory spec.type_class) spec

let create ?codata ?nesting ~datatype ~type_class ~tuple state ~name =
  let nesting = Option.map (fun fresh -> {fresh; resolution = fresh ()}) nesting in
  let theory = {
    name; state; lexical = [];
    scope = Namespace.enter (Theory_name.to_ident name) Namespace.empty; parents = []; target = None; locales = Names.empty; definitions = Names.empty; interpretations = []; ancestral = [];
    facts = Names.empty; bundles = Names.empty; macros = Names.empty; classes = Names.empty; quotients = Names.empty;
    instance_reductions = Names.empty; global_registrations = Registrations.empty; crossed = Crossed.empty; datatype; codata; nesting; type_class; tuple;
    journal = (0, []); documentation = Entities.empty; keywords = Entities.empty;
    joined = None; imported = []; exported = Atomic.make None; ancestors = [];
    workspace = no_workspace;
    local_demand = None;
  } in
  let theory = List.fold_left (fun theory (name, theorem) ->
      publish theory (Ident.make ["Foundation"; name]) [theorem]) theory
      (Kernel.axioms state.syntax.signature) in
  List.fold_left (fun theory (name, theorem) ->
      publish theory (member (Ident.of_string name) "def") [theorem]) theory
    (List.filter (fun (name, _) ->
         try ignore (Ident.of_string name); true with Refusal.Refused _ -> false)
       (Kernel.definitions state.syntax.signature))

(** Constants and types are declared by the kernel signature, whichever
    package extends it, so they are recorded from its growth since [before]. *)
let record_signature before next =
  let after = signature next in
  if after == before then next else
  let entities kind names = List.filter_map (fun name ->
      match Ident.of_string_opt name with
      | Some name -> Some {Documentation.kind; name}
      | None -> None) names in
  let types, constants = Kernel.Signature.declared_since ~origin:before after in
  List.fold_left record_entity next (entities Type types @ entities Constant constants)

let define_with ?origin theory (spec : Definition_spec.t) ~simp ~suffix construct =
  let locale = target theory |> Option.map snd in
  let parameters = Option.fold ~none:[] ~some:Locale.parameters locale in
  (* A constrained operation takes its dictionaries first, as it does
     outside a locale, and then the locale's parameters. *)
  let dictionaries = List.length spec.context in
  let leading (clause : Definition_spec.clause) =
    List.filteri (fun index _ -> index < dictionaries) clause.arguments |> List.map Definition_spec.pattern_term in
  if Option.is_some locale then
    List.iter (fun (clause : Definition_spec.clause) ->
        let count = dictionaries + List.length parameters in
        let prefix = List.filteri (fun index _ -> dictionaries <= index && index < count) clause.arguments
                     |> List.map Definition_spec.pattern_term in
        if not (List.equal Kernel.term_equal prefix parameters) then
          Refusal.refuse "a locale definition must abstract its parameters in declaration order") spec.clauses;
  let next, (theorem, extra) = run theory (fun environment ->
      let theorem, extra = construct environment in
      (* A constrained definition takes its dictionaries exactly as a
         method does, so it is recorded exactly as a method is: one
         registry answers both the elaborator asking what to insert and
         the printer asking what to suppress. *)
      if spec.context <> [] then
        Environment.register_dictionaries environment spec.name spec.context;
      theorem, extra) in
  let next, exported = match locale with
    | None -> next, theorem
    | Some locale ->
        (* The new constant is an ordinary conservative definition. Retain its
           signature, the dictionaries it takes and its unconditional
           computation equations when leaving the locale, without leaking any
           other local automation or notation. *)
        let signature = signature next in
        (* Keep only this definition's validated executable presentation. Its
           equations remain closed and retain their original kernel identity;
           none of the locale's other local registrations escape the scope. *)
        let symbol = Kernel.constant_symbol signature (Ident.to_string spec.name) in
        let code = Code_registry.find next.state.code symbol in
        let simp = if simp then Some theorem else None in
        let parents = List.map (fun frame ->
            let saved = Option.map (fun state ->
                Environment.retain state ~signature ~name:spec.name ~dictionaries:spec.context ~code ~simp) frame.saved in
            {frame with saved}) next.parents in
        (* Where the operation is used, its dictionaries are those of the
           type it is used at: generic in its view, resolved at each use. *)
        let own = match spec.clauses with clause :: _ -> leading clause | [] -> [] in
        let value = Syntax.make_applications (Kernel.make_constant_at_type signature (Ident.to_string spec.name, spec.signature),
                                              List.map Dictionary.generalise own @ parameters) in
        let next = propagate_definitions {next with parents} [0, spec.name, {owner = theory.target; value}] in
        let localised = Logic.conjuncts theorem
            |> List.map (fun conjunct -> Logic.generalise_list own (Logic.specialise_list (own @ parameters) conjunct))
            |> Logic.list_conj in
        next, Locale.export locale localised in
  (publish ?origin next (member spec.name suffix) [exported], exported, extra)

(** Run a definitional package, rejecting a definition that is not
    structurally recursive as any other failed definition is rejected. *)
let structural environment define =
  try define () with Definition.Not_structural {calls; unfolding_limit; _} ->
    Refusal.refuse (Definition.not_structural_message environment ~calls ~unfolding_limit)

let define ?origin ?oracle theory spec ~simp ~suffix =
  let theory, theorem, () = define_with ?origin theory spec ~simp ~suffix
      (fun environment -> structural environment (fun () -> Definition.define environment ~simp ?oracle spec), ()) in
  theory, theorem

(** Publish a declared instance: its reduction for the code generator, its
    definition [NAME.def], its unfoldings [NAME.unfoldings], with the
    equations of the local definitions [NAME.X.def] published before it, its
    superclass coercions as simplification rules, and the class's laws at
    it under their own names. *)
let publish_instance ?origin next (class_ : Type_class.t) (instance : Type_class.instance) =
  let name = instance.name in
  let reduction = {instance_name = name; instance_constant = instance.constant;
    operation_constants = List.map (fun (operation : Type_class.operation) -> operation.constant)
      (class_.superclasses @ class_.methods);
    computation_equations = instance.unfoldings; declaration_origin = origin} in
  let next = {next with instance_reductions = Names.add (Ident.to_string name) reduction next.instance_reductions} in
  let next = publish ?origin next (member name "def") [instance.defining] in
  (* Unfolding an instance includes the ordinary equations of its local
     implementations. Their individual facts remain available as well. *)
  let implementation_equations = Names.bindings next.facts |> List.concat_map (fun (fact_name, fact) ->
      let parts = Ident.components (Ident.of_string fact_name) in
      let prefix = Ident.components name in
      if List.length parts = List.length prefix + 2
         && List.filteri (fun index _ -> index < List.length prefix) parts = prefix
         && List.hd (List.rev parts) = "def"
      then (fact_of_stored fact).theorems else []) in
  let unfoldings = instance.unfoldings @ implementation_equations in
  let next = if unfoldings = [] then next
    else publish ?origin next (member name "unfoldings") unfoldings in
  (* A concrete subclass carries the supplied superclass dictionary.
     Normalize these coercions without unfolding the public methods;
     otherwise every use of an inherited law exposes generated instance
     names in source proofs. The proved equations retain their grades. *)
  let superclasses = List.filteri (fun index _ -> index < List.length class_.superclasses) instance.unfoldings in
  let next = if superclasses = [] then next else register next [Attribute.Simp] superclasses in
  (* The class's laws again at this instance, under the names the generic
     ones carry, so that a concrete goal has an unconditional rule to
     match where the generic one asks for a dictionary first. *)
  List.fold_left (fun theory (law, theorem) ->
      publish ?origin theory (member name (Ident.to_string law)) [theorem])
    next instance.laws

(* A standalone [deriving] is for a datatype declared elsewhere, for a
   derivation registered after the datatype, or for a derivation adopting
   an operation, which is defined after the datatype and so cannot be named
   in its declaration: a datatype declared here after a derivation it asks
   for otherwise says so in its own declaration. The layer of codata with
   constructors is declared by the codata, which has no clause for it, so
   its derivations are always written standalone. *)
let check_placement theory (request : Derivation_spec.request) =
  let entities = declared theory in
  let position entity =
    let rec find index = function
      | [] -> None
      | other :: rest -> if Documentation.compare_entity entity other = 0 then Some index else find (index + 1) rest in
    find 0 entities in
  let layer = List.exists (fun (_, (view : Codata_view.t)) -> Ident.to_string view.layer = Ident.to_string request.datatype)
      (Codata_view.entries theory.state.syntax.views) in
  match position {kind = Type; name = request.datatype} with
  | None -> ()
  | Some _ when layer -> ()
  | Some declared_at ->
      let adopted written =
        List.exists (fun (binding : Derivation_spec.binding) -> binding.role = Ident.to_string written)
          request.bindings in
      List.iter (fun (written, _) -> if not (adopted written) then
          let registry = theory.state.syntax.derivations in
          match Namespace.resolve theory.scope ~exists:(fun name ->
              Option.is_some (Derivation_registry.find registry (Ident.of_string name))) written with
          | Some name when (match position {kind = Derivation; name} with
              | Some registered_at -> registered_at > declared_at
              | None -> false) -> ()
          | Some _ ->
              Refusal.refuse (Printf.sprintf "deriving: %s is declared in this theory after %s is registered; write deriving %s at the end of its declaration"
                          (Ident.basename request.datatype) (Ident.to_string written) (Ident.to_string written))
          | None -> ()) request.derivations

(** A theory's resolution of nested arguments, whose refusals name the
    theories, not imported here, that register a container interface the
    nested argument lacks ({!container_providers}). *)
let explaining theory resolution =
  let module N = (val resolution : Datatype.Nesting) in
  (module struct
    let resolve ?providers:_ environment ~name ~hole ~sort body =
      N.resolve ~providers:(container_providers theory) environment ~name ~hole ~sort body
  end : Datatype.Nesting)

(** The invariance a [deriving] request at a comprehension type proves:
    its host's public map is resolved in a scratch copy of the theory's
    environment, which the obligation's statement alone survives. *)
let deriving_obligation theory (request : Derivation_spec.request) =
  match theory.nesting with
  | None -> Refusal.refuse "deriving: this theory resolves no containers, so a comprehension's obligation cannot be stated"
  | Some {resolution; _} ->
      let module N = (val explaining theory resolution : Datatype.Nesting) in
      let scratch = Environment.create (environment theory) in
      let name = Generated_name.internal "obligation" request.datatype in
      Deriving.obligation scratch ~scope:theory.scope ~resolve:(fun ~hole body ->
          (N.resolve scratch ~name ~hole ~sort:0 body).map) request

(** Make the derivations a request asks for, and publish what they make:
    their facts, under the attributes the handler gives them, and then each
    instance as a written one is published. *)
let derive ?origin ?invariance theory (request : Derivation_spec.request) =
  if Option.is_some theory.target then
    Refusal.refuse "deriving: derivations are made in a theory context; close the locale context first";
  if not request.clause then check_placement theory request;
  let facts = List.concat_map (fun (name, _) -> (fact theory name).theorems) request.facts in
  let register_container = Option.map (fun package -> let module Co = (val package : Codata.Package) in Co.register_container)
      theory.codata in
  let containers = Option.map (fun {resolution; _} ->
      let module N = (val explaining theory resolution : Datatype.Nesting) in
      fun environment ~name ~hole body -> N.resolve environment ~name ~hole ~sort:0 body) theory.nesting in
  let module C = (val theory.type_class) in
  let next, products = run theory (fun environment ->
      Deriving.derive ?invariance environment ~scope:theory.scope ~type_class:(type_class theory)
        ~define_instance:(C.define_instance environment) ~tuple:theory.tuple ~register_container ~containers ~facts
        request) in
  List.fold_left (fun next (_, (product : Derivation_handler.product)) ->
      let next = List.fold_left (fun next (name, theorems, attributes) ->
          let next = publish ?origin next name theorems in
          if attributes = [] then next else register next attributes theorems) next product.facts in
      List.fold_left (fun next (class_, instance) -> publish_instance ?origin next class_ instance)
        next product.instances) next products

(** Publish a function's induction and case rules, named by its equations. *)
let publish_rules ?origin theory next (spec : Definition_spec.t) ~induction ~cases ~case_names =
  let localise value = match target theory with
    | None -> value
    | Some (_, locale) -> Fact_value.map (Locale.export locale) value in
  let named rule = localise (Fact_value.name_cases case_names (Fact_value.make rule)) in
  let next = publish_values ?origin next (member spec.name "induct") [named induction] in
  publish_values ?origin next (member spec.name "cases") [named cases]

let recursion_fact theory name = match (fact theory (Ident.of_string name)).theorems with
  | [theorem] -> theorem
  | _ -> Refusal.refuse ("recursion: expected one theorem in " ^ name)

(** Publish a well-founded definition that [finish] makes: its checked
    equations, computation rules, induction and case rules, and uniqueness
    certificate. With [literals], for a definition by literal patterns, its
    equations are stated by their literals, as a structural definition's
    are, and join the simplifier in that form, so [finish] adds none. *)
let publish_recursion ?origin ?(simp = true) ?(literals = false) theory spec finish =
  let computational = Definition.patterned spec in
  let next, equations, (result : Well_founded_definition.result) = define_with ?origin theory spec ~simp:(simp && computational) ~suffix:"equations"
      (fun environment ->
         let result : Well_founded_definition.result = finish environment ~simp:(simp && not literals) in
         let result = if not literals then result else
             let restate = Literal_test.restate_all (definition_literal_caches theory) ~count:(List.length result.case_names) in
             let result = { result with equations = restate result.equations; simps = List.map restate result.simps } in
             if simp then Environment.add_simps environment result.simps;
             result in
         result.equations, result) in
  let next = record_signature (signature theory) next in
  let localise theorem = match target theory with
    | None -> theorem
    | Some (_, locale) -> Locale.export locale theorem in
  let next = if result.simps = [] then next
    else publish ?origin next (member spec.name "simps") [equations] in
  let next = publish_rules ?origin theory next spec ~induction:result.induction ~cases:result.cases
      ~case_names:result.case_names in
  publish ?origin next (member spec.name "unique") [localise result.unique], equations

let finish_recursion ?origin ?control ?(simp = true) ?literals theory spec ~bound prepared termination =
  publish_recursion ?origin ~simp ?literals theory spec (fun environment ~simp ->
      Well_founded_definition.finish environment ?control ~simp ~tuple:theory.tuple ~fact:(recursion_fact theory) ~bound
        prepared termination)

let locale_parameters theory = Option.fold ~none:[] ~some:(fun (_, locale) -> Locale.parameters locale) (target theory)

let containers theory environment ~name =
  Option.map (fun {resolution; _} ->
      let module N = (val explaining theory resolution : Datatype.Nesting) in
      (* Each container its own namespace, as each nested argument of a
         datatype has. *)
      let count = ref 0 in
      fun ~hole body ->
        incr count;
        N.resolve environment ~name:(Generated_name.internal ("container" ^ string_of_int !count) name) ~hole ~sort:0 body)
    theory.nesting

(** A recursive function that is not structurally recursive, defined along
    the subterms of its arguments in the order its call matrix gives, or
    refused, quoting the first of the structural [calls] and setting out
    the matrix. *)
let by_subterms ?origin ?literals theory spec ~simp ~calls ~unfolding_limit analyse =
  let theory, equations = publish_recursion ?origin ~simp ?literals theory spec (fun environment ~simp ->
      let analysis = analyse environment ~tuple:theory.tuple ~parameters:(locale_parameters theory) in
      match Subterm_recursion.define environment ~simp ~tuple:theory.tuple ~fact:(recursion_fact theory) analysis with
      | result -> result
      | exception Subterm_recursion.No_order matrix -> Refusal.refuse (Definition.not_structural_message environment ~matrix ~calls ~unfolding_limit)) in
  theory, Definition equations

(** Publish functions defined together: each one's completed equations,
    which join the simplifier unless [simp] is false, and its induction and
    case rules, under its own name, and the first one's joint induction
    rule as [mutual_induct]. *)
let publish_mutual ?origin theory (specs : Definition_spec.t list) ~simp define =
  if Option.is_some (target theory) then
    Refusal.refuse "fun: functions defined together are defined in a theory context; close the locale context first";
  let next, (group : Definition.group) = run theory (fun environment ->
      let (group : Definition.group) = define environment in
      if simp then Environment.add_simps environment (List.map (fun (result : Definition.function_) -> result.equations) group.functions);
      group) in
  let next = record_signature (signature theory) next in
  let next = List.fold_left2 (fun next (spec : Definition_spec.t) (result : Definition.function_) ->
      let next = publish ?origin next (member spec.name "simps") [ result.equations ] in
      publish_rules ?origin theory next spec ~induction:result.induction ~cases:result.cases ~case_names:result.case_names)
      next specs group.functions in
  let first = List.hd specs in
  let next = publish_values ?origin next (member first.name "mutual_induct")
      [ Fact_value.name_cases group.case_names (Fact_value.make group.induction) ] in
  next, Logic.list_conj (List.map (fun (result : Definition.function_) -> result.equations) group.functions)

(** Functions defined together: by structural recursion over a group of
    datatypes declared together where they recurse so, and otherwise by
    well-founded recursion, through one function computing all their
    results, along the subterms of their arguments in the order their
    calls give, or refused, quoting why they are not structural and
    setting out the call matrix. *)
let define_mutual_functions ?origin theory (specs : Definition_spec.t list) ~simp =
  let next, equations = publish_mutual ?origin theory specs ~simp (fun environment ->
      match Definition.define_mutual_functions environment specs with
      | group -> group
      | exception Definition.Not_structural_group reason ->
          match Mutual_definition.analyse environment ~tuple:theory.tuple specs with
          | exception Mutual_definition.Different_arguments _ -> Refusal.refuse reason
          | analysis ->
              match Mutual_definition.define environment ~tuple:theory.tuple ~fact:(recursion_fact theory) analysis with
              | group -> group
              | exception Subterm_recursion.No_order matrix ->
                  Refusal.refuse (reason ^ ", and no lexicographic order of the arguments decreases along their subterms in every call:\n"
                            ^ matrix ^ "\nFor well-founded recursion along another order, give a `termination` clause")) in
  next, Definition equations

(** Functions defined together along the order of a [termination] clause,
    the tupled function's analysis prepared at that order and its
    obligation proved. *)
let finish_mutual_recursion ?origin ?control ?(simp = true) theory specs ~bound analysis prepared termination =
  publish_mutual ?origin theory specs ~simp (fun environment ->
      Mutual_definition.complete environment ?control ~tuple:theory.tuple ~fact:(recursion_fact theory) ~bound analysis prepared termination)

(** A function by pattern matching: its completed equations compute, and
    its induction and case rules follow its equations. A function that is
    not structurally recursive is defined along the subterms of its
    arguments, {!by_subterms}. *)
let define_function ?origin theory (spec : Definition_spec.t) ~simp =
  let fixed = List.length (locale_parameters theory) in
  match define_with ?origin theory spec ~simp ~suffix:"simps" (fun environment ->
      let result = Definition.define_function environment ~definitions:(constant_equations theory) ~fixed spec in
      if simp then Environment.add_simps environment [result.equations];
      result.equations, result) with
  | next, theorem, (result : Definition.function_) ->
      let next = publish_rules ?origin theory next spec ~induction:result.induction ~cases:result.cases
          ~case_names:result.case_names in
      next, Definition theorem
  | exception Definition.Not_structural {calls; unfolding_limit; _} ->
      by_subterms ?origin theory spec ~simp ~calls ~unfolding_limit (fun environment ~tuple ~parameters ->
          Well_founded_definition.analyse environment ?resolve:(containers theory environment ~name:spec.name) ~tuple ~parameters spec)

let define_match_function ?origin theory (rich : Match_spec.t) ~simp =
  let spec = Match_spec.metadata rich in
  let fixed = List.length (locale_parameters theory) in
  match define_with ?origin theory spec ~simp ~suffix:"simps" (fun environment ->
      let result = Definition.define_match_function environment ~definitions:(constant_equations theory) ~fixed rich in
      let result = if Match_spec.has_literals rich then
          { result with equations = Literal_test.restate_all (definition_literal_caches theory)
                                        ~count:(List.length result.case_names) result.equations }
        else result in
      if simp then Environment.add_simps environment [result.equations];
      result.equations, result) with
  | next, theorem, (result : Definition.function_) ->
      let next = publish_rules ?origin theory next spec ~induction:result.induction ~cases:result.cases
          ~case_names:result.case_names in
      next, Definition theorem
  | exception Definition.Not_structural {calls; unfolding_limit; _} ->
      by_subterms ?origin ~literals:(Match_spec.has_literals rich) theory spec ~simp ~calls ~unfolding_limit (fun environment ~tuple ~parameters ->
          Well_founded_definition.analyse_match environment ?resolve:(containers theory environment ~name:spec.name) ~tuple ~parameters rich)

(** [⊢ ∀xs. c xs = body] from a definition [⊢ c = λxs. body]. *)
let applied_definition definition =
  let arguments, _ = Syntax.strip_abstractions (Syntax.right_side (Kernel.conclusion definition)) in
  Logic.generalise_list arguments (List.fold_left (fun equation argument ->
      Conversion.conversion_rule (Conversion.operand_conversion Conversion.beta_conversion)
        (Conversion.apply_to_theorem equation argument)) definition arguments)

(** A function by recursive equations that need not terminate: the graph
    they describe, with its closure, unfolding, induction and determinism;
    its domain [f.terminates]; the comprehension [f.terminating] of the
    arguments in it, represented by [f.argument]; and the function
    [f.result] on it, with its graph, equations and induction over the
    domain. Class dictionaries are fixed parameters: the elements of the
    comprehension carry them, and the laws state an element's argument as
    [f.call xs], whose dictionaries a use supplies. The equations of literal
    patterns are stated by their literals, as a [fun]'s are. *)
let define_partial ?origin theory (rich : Match_spec.t) =
  let spec = Match_spec.metadata rich in
  if Option.is_some theory.target then Refusal.refuse "partial fun: a partial function requires a theory context";
  (* The computation in the delay monad needs the prelude's delay monad,
     which the prelude's own theories do not see. *)
  let delayed = Option.is_some (resolve_fact theory (Ident.of_string "Prelude.Delay.delay.fixpoint_unfold")) in
  let next, ((graph : Partial_definition.t), (result : Partial_definition.result), computation) = run theory (fun environment ->
      let tuple = theory.tuple and fact = recursion_fact theory in
      let analysis = Well_founded_definition.analyse_match environment ~tuple rich in
      let graph = Partial_definition.define_graph environment ~tuple ~fact ~name:(member spec.name "graph") analysis in
      let result = Partial_definition.define_result environment ~tuple ~fact ~name:spec.name graph analysis in
      let computation = if delayed then
          Some (Partial_definition.define_computation environment ~tuple ~fact ~name:spec.name graph analysis)
        else None in
      (* The constants over the fixed parameters take the dictionaries as a
         constrained definition does; an element of the comprehension
         carries its own. *)
      if spec.context <> [] then begin
        List.iter (fun suffix -> Environment.register_dictionaries environment (member spec.name suffix) spec.context)
          ([ "graph"; "terminates"; "call" ] @ if delayed then [ "step" ] else []);
        if delayed then Environment.register_dictionaries environment spec.name spec.context
      end;
      graph, result, computation) in
  let equations = if Match_spec.has_literals rich then
      List.map (Literal_test.restate (definition_literal_caches theory)) result.equations
    else result.equations in
  let named = [ member (member spec.name "graph") "def", [ applied_definition graph.definition ];
                member (member spec.name "graph") "intro", [ graph.intro ];
                member (member spec.name "graph") "cases", [ graph.cases ];
                member (member spec.name "graph") "induct", [ result.induct ];
                member spec.name "deterministic", [ graph.deterministic ];
                member (member spec.name "terminates") "def", [ applied_definition result.terminates_definition ] ]
              @ Option.fold ~none:[] ~some:(fun call -> [ member (member spec.name "call") "def", [ applied_definition call ] ])
                  result.call
              @ [ member (member spec.name "terminating") "injective", [ result.terminating.injective ];
                member (member spec.name "terminating") "range", [ result.range ];
                member spec.name "result_graph", [ result.result_graph ];
                member spec.name "equations", equations;
                member spec.name "domain_induct", [ result.domain_induct ] ]
              @ Option.fold ~none:[] ~some:(fun (computation : Partial_definition.computation) ->
                  [ member (member spec.name "step") "def", [ applied_definition computation.step ];
                    member spec.name "def", [ applied_definition computation.definition ];
                    member spec.name "converges", [ computation.converges ];
                    member spec.name "unfold", [ computation.unfold ] ]) computation in
  let next = List.fold_left (fun next (name, theorems) -> publish ?origin next name theorems) next named in
  next, Definition (Logic.list_conj equations)

(** Documents the generated constant [name] by the Markdown [text]. *)
let document_generated theory name text =
  let block = Documentation.generated ~uri:("generated:" ^ Ident.to_string name) text in
  let documentation = fst (Documentation.analyse block ~resolve:(fun _ _ -> [])) in
  {theory with documentation = Entities.add {kind = Constant; name} documentation theory.documentation}

(** A recursive datatype's immediate-subterm relation, with its equations
    as simplification rules and its well-foundedness, documented as its
    eliminator is. *)
let publish_subterm ?origin theory datatype_name datatype =
  let fact name = match resolve_fact theory (Ident.of_string name) with
    | Some { theorems = [ theorem ]; _ } -> Some theorem
    | _ -> None in
  let next, subterm = run theory (fun environment ->
      let subterm = Subterm.define environment ~fact ~datatype:datatype_name datatype in
      Option.iter (fun (subterm : Subterm.t) -> Environment.add_simps environment subterm.equations) subterm;
      subterm) in
  match subterm with
  | None -> theory
  | Some subterm ->
      let name = Subterm.name datatype_name in
      let next = publish ?origin next (member name "simps") subterm.equations in
      let next = publish ?origin next (Subterm.well_founded_name datatype_name) [ subterm.well_founded ] in
      document_generated next name (Subterm.documentation ~datatype:datatype_name subterm)

let register_type_defaults theory constant defaults =
  fst (run theory (fun environment -> Environment.register_type_defaults environment constant defaults))

(** Define a constant by its specification and publish the theorem as the
    constant's [spec] fact. *)
let specify ?origin theory (spec : Specification_spec.t) proof =
  let next, theorem = run theory (fun environment -> Specification.define environment spec proof) in
  publish ?origin next (member spec.name "spec") [theorem], theorem

(** Declare a datatype group, publishing the facts of each of its types and
    the joint induction and recursion of the group. *)
let declare_datatype ?origin theory ~spec ~fields ~deriving =
  let module D = (val theory.datatype) in
  let nesting = Option.map (fun {resolution; _} -> explaining theory resolution) theory.nesting in
  let next, group = run theory (fun environment -> D.define_group environment ?nesting ~fields spec) in
  (* Each type of the group publishes its own facts, its constructors'
     named fields among them. *)
  let publish_sort (next, fields) (sort : Datatype_spec.sort) ((datatype : Datatype.t), inhabited) =
    let own = List.length sort.constructors in
    let fields, rest = List.filteri (fun index _ -> index < own) fields, List.filteri (fun index _ -> index >= own) fields in
    let type_name = sort.name in
    let add name theorems theory =
      if theorems = [] then theory else publish ?origin theory (member type_name name) theorems in
    let next = next |> add "inhabited" [inhabited] |> add "induct" [datatype.induct] |> add "cases" [datatype.cases]
      |> add "recursion" [datatype.recursion] |> add "injective" datatype.injective in
    (* An enumeration's distinctness is its procedure alone; an indexed
       datatype's is a fact too, derived where it is cited. *)
    let next = match datatype.shape with
      | Enumeration _ -> next
      | Indexed _ ->
          let count = List.length datatype.constructors in
          publish_distinctness ?origin next (member type_name "distinct") ~count:(count * (count - 1)) type_name
      | General _ -> add "distinct" (Datatype.distinct datatype) next in
    (* The eliminator is documented by the declaration that derives it,
       and its equations are stated with the names it gives them. *)
    let next = publish ?origin next (member (member type_name "case") "simps") datatype.eliminator.equations in
    let eliminator_name = Ident.of_string (fst (Syntax.destruct_constant datatype.eliminator.combinator)) in
    let next = document_generated next eliminator_name (Eliminator.documentation ~datatype:type_name datatype.eliminator) in
    let next = publish_subterm ?origin next type_name datatype in
    let next, selectors = run next (fun environment -> Selector.define environment ~scope:theory.scope ~name:type_name datatype ~names:fields) in
    let next = match selectors with
      | Some selectors ->
          let next = List.fold_left (fun next (field : Selector.field) ->
              let next = publish ?origin next (member field.name "simps") field.simps in
              publish ?origin next (member (Ident.of_string (fst (Syntax.destruct_constant field.update))) "simps") field.update_simps)
              next selectors.fields in
          let next = add "selectors" selectors.selectors next in
          (* Only a structure has an eta law, its one constructor's
             fields being all named, and it keeps the name [T.simps]
             its selector laws have always had. *)
          Option.fold ~none:next ~some:(fun eta -> add "simps" selectors.selectors (add "eta" [ eta ] next)) selectors.eta
      | None -> next in
    let next = match Datatype_registry.as_enumeration datatype with
      | Some enumeration ->
          publish ?origin (publish ?origin next (member (member type_name "index") "simps") enumeration.values)
            (member type_name "index_injective") [ enumeration.index_injective ]
      | None -> next in
    (* Expanding a quantifier into every constructor is expansive, so the
       laws are cited, never simplification rules by default. *)
    let next = match Datatype.quantifier_expansions datatype with
      | Some (every, some) -> next |> add "forall" [ every ] |> add "exists" [ some ]
      | None -> next in
    next, rest
  in
  let next, _ = List.fold_left2 publish_sort (next, fields) spec.sorts (List.combine group.datatypes group.inhabited) in
  (* The joint induction and recursion of a group are published under
     its first type. *)
  let next = match spec.sorts with
    | first :: _ :: _ ->
        let next = publish ?origin next (member first.name "mutual_induct") [ group.mutual_induct ] in
        publish ?origin next (member first.name "mutual_recursion") [ group.mutual_recursion ]
    | _ -> next in
  let next = Option.fold ~none:next ~some:(derive ?origin next) deriving in
  (next, group)

(* A corecursive function, defined by the theory's codata package over its
   own datatypes, unit and tuples. *)
let corec theory environment spec =
  match theory.codata with
  | Some package -> let module C = (val package) in C.corec environment spec
  | None -> Refusal.refuse "cofun: this theory context has no codata package"

let rec declare ?origin ?(bundled = false) theory command =
  match command with
  | Command.Defaulted {command; constant; defaults} ->
      let next, declaration = declare ?origin ~bundled theory command in
      (register_type_defaults next constant defaults, declaration)
  | Command.Native_mapping _ ->
      Refusal.refuse "native mapping: use checked source declaration processing to reconstruct its width evidence"
  | Command.Reflection _ ->
      Refusal.refuse "reflection: use checked source declaration processing to resolve and validate its evidence"
  | Command.Attributes {name; attributes} ->
      (register theory (resolve_attributes theory attributes) (registration_theorems theory name), Scope)
  | Command.Rule_set name -> declare_rule_set theory name, Scope
  | Command.Include names ->
      include_bundles theory names, Scope
  | Command.Include_scope names ->
      (* A frame without a saved state is lexical: what the bundles install
         overlays the environment until [end], and no name is qualified. *)
      include_bundles {theory with parents = frame theory None :: theory.parents} names, Scope
  | Command.Notation notation ->
      (* Juxtaposition already means application, so a notation of slots
         alone gives it another meaning only where a bundle is included. *)
      if Mixfix.juxtaposition notation && not bundled then
        Refusal.refuse ("notation " ^ Ident.to_string notation.name
                  ^ ": a juxtaposition of slots is declared in a bundle, and read only where the bundle is included");
      let notation = Option.fold ~none:notation ~some:(fun origin -> Mixfix.locate origin notation) origin in
      let next, () = run theory (fun environment -> install_bundle ~activate:false environment [Syntax notation]) in
      record_entity next {kind = Notation; name = notation.name}, Scope
  | Command.Import {path; alias; opened; public} ->
      ({theory with scope = Namespace.import ~opened ~public ?alias path theory.scope}, Scope)
  | Command.Open path ->
      (* Opening changes only lookup, so a misspelt namespace would surface
         later as unrelated unknown names. *)
      let prefix = Ident.to_string (Namespace.expand theory.scope path) in
      let within name = name = prefix || String.starts_with ~prefix:(prefix ^ ".") name in
      let signature = signature theory in
      let declared = within (Theory_name.to_string theory.name)
        || List.exists (fun (name, _) -> within name) theory.imported
        || Names.exists (fun name _ -> within name) theory.facts
        || Names.exists (fun name _ -> within name) theory.locales
        || Names.exists (fun name _ -> within name) theory.bundles
        || Kernel.exists_constant (fun name _ -> within name) signature
        || Kernel.exists_type (fun name _ -> within name) signature
        || List.exists (fun (name,_) -> within name) (Type_alias.bindings (syntax theory).type_aliases)
        || List.exists (fun (name,_) -> within name) (Pattern_alias.bindings (syntax theory).patterns)
        || List.exists (fun (notation : Mixfix.t) -> within (Ident.to_string notation.name))
             (Notation.mixfixes (syntax theory).notation) in
      if not declared then Refusal.refuse ("open: nothing is declared in a namespace " ^ prefix);
      ({ theory with scope = Namespace.open_namespace path theory.scope }, Scope)
  | Command.Hide_pattern name ->
      (match Namespace.resolve theory.scope ~exists:(fun name -> Pattern_alias.mem name (syntax theory).patterns) name with
       | Some canonical -> {theory with scope=Namespace.hide canonical theory.scope},Scope
       | None -> Refusal.refuse("hide pattern: no pattern " ^ Ident.to_string name ^ " is in scope"))
  | Command.Hide name ->
      let visible = Notation.mixfixes (Notation.in_scope theory.scope (syntax theory).notation) in
      let names = List.map (fun notation -> Ident.to_string notation.Mixfix.name) visible in
      (match Namespace.resolve theory.scope ~exists:(fun name -> List.mem name names) name with
       | Some canonical -> ({ theory with scope = Namespace.hide canonical theory.scope }, Scope)
       | None -> Refusal.refuse ("hide notation: no notation " ^ Ident.to_string name ^ " is in scope"))
  | Command.Namespace path ->
      let last = Ident.basename path in
      if not (last.[0] >= 'A' && last.[0] <= 'Z') then (
        let qualified = Ident.to_string (Namespace.qualify theory.scope path) in
        if Option.is_none (Kernel.type_arity_opt (signature theory) qualified) then
          Refusal.refuse ("namespace " ^ Ident.to_string path ^ ": a lowercase namespace is a type's, and no type "
                    ^ qualified ^ " is declared"));
      ({ theory with scope = Namespace.enter path theory.scope; parents = frame theory None :: theory.parents }, Scope)
  | Command.End ->
      (match theory.parents with
       | frame :: parents ->
           ({ theory with scope = Namespace.keep_nested ~from:theory.scope frame.frame_scope; target = frame.frame_target; parents; lexical = frame.frame_lexical;
                          state = Option.value ~default:theory.state frame.saved }, Scope)
       | [] -> Refusal.refuse "end: no namespace is open")
  (* Both commands introduce a constant from equations and differ only in what
     the equations are for. A function's compute, so they rewrite and are named
     for the simpset they join; a definition's fix a meaning, so they wait to be
     named. A theory that wants one to rewrite anyway says so with [declare]. *)
  | Command.Definition {spec; oracle} ->
      if oracle && Option.is_some theory.target then
        Refusal.refuse "def: an oracle is declared in a theory context, outside a locale";
      let next, theorem = define ?origin ~oracle theory spec ~simp:false ~suffix:"def" in
      (next, Definition theorem)
  | Command.Function {spec; simp} -> define_function ?origin theory spec ~simp
  | Command.Match_function {spec; simp} -> define_match_function ?origin theory spec ~simp
  | Command.Mutual_function {specs; simp} -> define_mutual_functions ?origin theory specs ~simp
  | Command.Partial_function spec -> define_partial ?origin theory spec
  | Command.Corec _ when Option.is_some theory.target ->
      Refusal.refuse "cofun: corecursive definitions currently require a theory context"
  (* Equations in constructor form are defined by the observations they are
     carried to, which are the function's [simps]; the equations as written
     follow, and are its [equations]. *)
  | Command.Corec spec ->
      let next, (equations, stated) = run theory (fun environment ->
          let observed, view = match Corec_view.observe (Environment.syntax environment) spec with
            | Some (observed, view) -> observed, Some view
            | None -> spec, None in
          let equations = corec theory environment observed in
          let computations = Corec.computation_rules (Environment.syntax environment) observed equations in
          Environment.add_simps environment computations;
          equations, Option.map (fun view -> Corec_view.restate (Environment.syntax environment) view equations) view) in
      let next = publish ?origin next (member spec.name "simps") equations in
      let next = Option.fold ~none:next ~some:(publish ?origin next (member spec.name "equations")) stated in
      (next, Definition (Logic.list_conj equations))
  | Command.Type_alias _ when Option.is_some theory.target ->
      Refusal.refuse "type aliases require a theory context; close the locale context first"
  | Command.Type_alias entry ->
      let next, () = run theory (fun environment -> Environment.register_type_alias environment entry) in
      record_entity next {kind=Type;name=entry.name}, Scope
  | Command.Pattern entry ->
      let next,()=run theory (fun environment -> Environment.register_pattern environment entry) in
      record_entity next {kind=Notation;name=entry.name},Scope
  | Command.Type {spec; fields; deriving} ->
      let next, group = declare_datatype ?origin theory ~spec ~fields ~deriving in
      (next, Datatype group)
  | Command.Codata spec -> (fst (declare_codata ?origin theory spec), Scope)
  | Command.Codata_view spec -> (declare_view ?origin theory spec, Scope)
  | Command.Class spec ->
      let module C = (val theory.type_class) in
      let superclasses = List.map (fun (s : Type_class_spec.superclass) -> type_class theory s.name) spec.superclasses in
      let next, class_ = run theory (fun environment -> C.define environment ~superclasses spec) in
      let next = record_entity { next with classes = Names.add (Ident.to_string spec.name) class_ next.classes }
          {kind = Class; name = spec.name} in
      let next = publish ?origin next (member spec.name "dictionary_intro") [C.dictionary_intro class_] in
      (* The methods' defining equations exist,
         but unfolding one exposes the operations record in every goal that
         mentions the method, which is why they are not rewrites either. *)
      let next = List.fold_left (fun theory (name, theorem) ->
          publish ?origin theory (member spec.name (Ident.to_string name)) [theorem])
          next class_.Type_class.laws in
      let next = register next [Attribute.Simp] class_.Type_class.coherence in
      (next, Class class_)
  | Command.Instance (spec, proof) ->
      let module C = (val theory.type_class) in
      let class_ = type_class theory spec.type_class in
      let next, instance = run theory (fun environment -> C.define_instance environment class_ spec proof) in
      (publish_instance ?origin next class_ instance, Instance instance)
  | Command.Derivation _ when Option.is_some theory.target ->
      Refusal.refuse "derivation: a derivation is registered in a theory context; close the locale context first"
  | Command.Derivation spec ->
      let facts = List.concat_map (fun (name, _) -> (fact theory name).theorems) spec.facts in
      let class_ = Option.map (type_class theory) spec.type_class in
      let next, _ = run theory (fun environment -> Deriving.register environment ~scope:theory.scope ~type_class:class_ spec ~facts) in
      (record_entity next {kind = Derivation; name = spec.name}, Scope)
  | Command.Registration spec ->
      let facts = List.concat_map (fun (name, _) -> registration_theorems theory name) spec.facts in
      let locale = Option.map snd (target theory) in
      let parameters, assumptions = match locale with
        | None -> [], []
        | Some locale -> Locale.parameters locale, List.map snd (Locale.assumptions locale) in
      let next, registration = run theory (fun environment ->
          Registration.register environment ~scope:theory.scope ~parameters ~assumptions spec ~facts) in
      (* Stated over every instance, the registration outlives the locale
         context: the theory the context returns to records it too. *)
      let next = match next.parents with
        | ({saved = Some saved; _} as frame) :: rest when Option.is_some locale ->
            let environment = Environment.create saved in
            Environment.register_derivation environment registration;
            {next with parents = {frame with saved = Some (Environment.snapshot environment)} :: rest}
        | _ -> next in
      (record_entity next {kind = Registration; name = registration.name}, Scope)
  | Command.Deriving {request; invariance} -> (derive ?origin ?invariance theory request, Scope)
  | Command.Specification (spec, proof) ->
      let next, theorem = specify ?origin theory spec proof in
      (next, Definition theorem)
  | Command.Subtype spec ->
      let next, subtype = run theory (fun environment ->
          Environment.declare environment (fun signature -> Subtype.define signature spec)) in
      let next = publish ?origin next (member spec.name "injective") [subtype.injective] in
      let next = publish ?origin next (member spec.name "range") [subtype.range] in
      (next, Subtype subtype)
  (* A quotient publishes its laws under the type's name, where [induct] and
     [cases] look for a type's principles and the [(quotient)] method for
     the laws it lifts through. *)
  | Command.Quotient (spec, proof) ->
      let next, quotient = run theory (fun environment -> Quotient.define environment spec proof) in
      let next = List.fold_left (fun theory (suffix, theorem) ->
          publish ?origin theory (member spec.name suffix) [theorem]) next
          ["eq_iff", quotient.Quotient.eq_iff; "represented", quotient.Quotient.represented;
           "cases", quotient.Quotient.cases; "induct", quotient.Quotient.induct; "lift", quotient.Quotient.lift] in
      let next = {next with quotients = Names.add (Ident.to_string spec.name) quotient next.quotients} in
      (next, Quotient quotient)
  (* Each relation of a group publishes its own rules, cases and principle,
     and a group of several also its joint principle, under the first. *)
  | Command.Relation spec ->
      let next, group = run theory (fun environment -> Inductive.define environment spec) in
      let principle = match spec.kind with Relation_spec.Inductive -> "induct" | Relation_spec.Coinductive -> "coinduct" in
      let next = List.fold_left (fun next (relation : Inductive.t) ->
          let export th = Logic.generalise_list relation.params th in
          let next = publish ?origin next (member relation.name "intros") (List.map export relation.rules) in
          let next = List.fold_left (fun next (label, rule) ->
              publish ?origin next (member relation.name label) [export rule]) next relation.named_rules in
          let next = publish ?origin next (member relation.name "cases") [export relation.cases] in
          let next = publish ?origin next (member relation.name principle) [export relation.induct] in
          (* Strong rule induction, whose recursive premises also state membership. *)
          Option.fold ~none:next ~some:(fun strong -> publish ?origin next (member relation.name "strong_induct") [export strong])
            relation.strong_induct) next group.relations in
      let next = match group.relations with
        | first :: _ :: _ ->
            publish ?origin next (member first.name ("mutual_" ^ principle)) [Logic.generalise_list first.params group.mutual_induct]
        | _ -> next in
      (next, Relation group)

and declare_codata ?origin theory (spec : Codata_spec.t) =
  let package = match theory.codata with Some package -> package
    | None -> Refusal.refuse "codata: this theory context has no codata package" in
  let module C = (val package) in
  let next, codata = run theory (fun environment -> C.define environment spec) in
  let next = publish ?origin next (member spec.name "coinduct") [codata.coinduct] in
  let next = publish ?origin next (member spec.name "inhabited") [codata.inhabited] in
  let next = publish ?origin next (member spec.name "unfold") codata.unfold_simps in
  (next, codata)

(* [codata T α = C₁ … | C₂ …] is ordinary declarations: the layer datatype
   [T.layer α σ], the codata [T α] observed by [T.view] into the layer at
   [T α], each constructor as a corecursive function and the case analysis
   [T.case] as a definition. What matching on the constructors needs is then
   proved from those, so nothing is postulated. *)
and declare_view ?origin theory (spec : Codata_spec.view) =
  let rec fresh name = if List.mem name spec.parameters then fresh (name ^ "'") else name in
  let continuation = Kernel.make_type_variable (fresh "σ") and result = Kernel.make_type_variable (fresh "ρ") in
  let layer_name = member spec.name "layer" in
  let layer_spec = { Datatype_spec.parameters = spec.parameters @ [ Syntax.destruct_type_variable continuation ];
    sorts = [ { name = layer_name; constructors = List.map (fun (alternative : Codata_spec.alternative) ->
        { Datatype_spec.name = member layer_name (Ident.basename alternative.constructor);
          arguments = List.map (function
              | Codata_spec.Field ty -> Datatype_spec.Field ty
              | Self -> Field continuation) alternative.fields }) spec.alternatives } ] } in
  let next, layer = match declare_datatype ?origin theory ~spec:layer_spec ~deriving:None
      ~fields:(List.map (fun (alternative : Codata_spec.alternative) -> List.map (fun _ -> None) alternative.fields)
          spec.alternatives) with
    | next, { Datatype.datatypes = [ layer ]; _ } -> next, layer
    | _ -> Refusal.refuse "codata: its layer did not declare one type" in
  let observation_name = member spec.name "view" in
  let next, codata = declare_codata ?origin next { name = spec.name; parameters = spec.parameters;
    observations = [ { name = observation_name; result = Nested { parameter = continuation; body = layer.ty } } ] } in
  let observation = (List.hd codata.observations).constant and ty = codata.ty in
  let at_codata = Datatype.instantiate [ ty, Kernel.to_type_variable continuation ] layer in
  let field_types (alternative : Codata_spec.alternative) =
    List.map (function Codata_spec.Field ty -> ty | Self -> ty) alternative.fields in
  let variables base types = List.mapi (fun index ty -> Kernel.make_variable (base ^ string_of_int (index + 1), ty)) types in
  let functions ty types = List.fold_right (fun domain range -> Syntax.make_function_type (domain, range)) types ty in
  let next, view_constructors = List.fold_left2 (fun (theory, equations) (alternative : Codata_spec.alternative)
      (constructor : Datatype.constructor) ->
      let types = field_types alternative in
      let signature = functions ty types and xs = variables "x" types in
      let value = Syntax.make_applications (Kernel.make_variable (Ident.to_string alternative.constructor, signature), xs) in
      let clause = { Corec_spec.left = Kernel.make_application (observation, value);
        right = Syntax.make_applications (constructor.constant, xs);
        patterns = List.map (fun x -> Match_spec.Variable (Syntax.destruct_variable x)) xs; guard = None } in
      let next, defined = run theory (fun environment -> corec theory
          environment { name = alternative.constructor; signature; clauses = [ clause ] }) in
      let equation = match defined with
        | [ equation ] -> if Kernel.free_variables (Kernel.conclusion equation) = [] then equation else Logic.generalise_list xs equation
        | _ -> Refusal.refuse "codata: a constructor was not defined by one equation" in
      (next, equation :: equations)) (next, []) spec.alternatives at_codata.constructors in
  let view_constructors = List.rev view_constructors in
  let constructors = List.map (fun equation ->
      let left, _ = Syntax.destruct_equation (snd (Syntax.strip_forall (Kernel.conclusion equation))) in
      fst (Syntax.strip_applications (snd (Syntax.destruct_application left)))) view_constructors in
  let eliminator = layer.eliminator.combinator in
  let fs = List.mapi (fun index alternative ->
      Kernel.make_variable ("f" ^ string_of_int (index + 1), functions result (field_types alternative))) spec.alternatives in
  let s = Kernel.make_variable ("s", ty) in
  let signature = functions result (List.map Kernel.type_of fs @ [ ty ]) in
  let analysis = Syntax.at_type eliminator (functions result (List.map Kernel.type_of fs @ [ at_codata.ty ])) in
  let case_name = member spec.name "case" in
  let next, case_definition = define ?origin next ~simp:false ~suffix:"def" {
      Definition_spec.name = case_name; signature; context = [];
      clauses = [ { quantified = []; arguments = List.map (fun v -> Definition_spec.Variable (Syntax.destruct_variable v)) (fs @ [ s ]);
                    body = Syntax.make_applications (analysis, fs @ [ Kernel.make_application (observation, s) ]) } ] } in
  let case = fst (Syntax.strip_applications (fst (Syntax.destruct_equation
      (snd (Syntax.strip_forall (Kernel.conclusion case_definition)))))) in
  let next, view = run next (fun environment ->
      let view = Codata_constructors.prove ~codata:spec.name ~ty ~observation ~coinduct:codata.coinduct
          ~layer:at_codata ~constructors ~view_constructors ~case ~case_definition in
      Environment.register_view environment view;
      (* A case analysis over the constructors prints as a case expression,
         as a datatype's does. *)
      Environment.add_mixfixes environment
        [Mixfix.make ~name:(member spec.name "case_analysis") ~pattern:[] ~precedence:0
           ~expansion:(Mixfix.Cases (fst (Syntax.destruct_constant view.case), Codata_view.constructor_names view)) ()];
      view) in
  let next = publish ?origin next (member spec.name "view_constructors") view_constructors in
  let next = publish ?origin next (member spec.name "extensional") [ view.extensional ] in
  let next = publish ?origin next (member spec.name "cases") [ view.exhaust ] in
  let next = if view.distinct = [] then next else publish ?origin next (member spec.name "distinct") view.distinct in
  let next = if view.injective = [] then next else publish ?origin next (member spec.name "injective") view.injective in
  let next = publish ?origin next (member case_name "simps") view.case_simps in
  register next [ Attribute.Simp ] (view_constructors @ view.distinct @ view.injective @ view.case_simps)

let apply ?origin ?bundled theory command =
  let next, declaration = declare ?origin ?bundled theory command in
  record_signature (signature theory) next, declaration

let apply_specification ?origin ?defaults theory spec proof =
  let next, theorem = specify ?origin theory spec proof in
  let next = match defaults with
    | Some (constant, defaults) -> register_type_defaults next constant defaults
    | None -> next in
  record_signature (signature theory) next, theorem

let execute theory source =
  let fixed = target theory |> Option.fold ~none:[] ~some:(fun (_, locale) -> Locale.parameters locale) in
  let command = Parser.parse_command (syntax theory) ~scope:theory.scope ~fixed source in
  apply theory command

let parse_term theory source = Parser.parse_term (syntax theory) ~scope:theory.scope source

let parse_statement theory source = Parser.parse_statement (syntax theory) ~scope:theory.scope source

(** Omitted source bounds are constructive. Stronger worlds require an
    explicit bound. *)
let allowance = World.intuitionistic

type locale_parent = {
  prefix : Ident.t;
  labelled : bool;
  source : Ident.t;
  type_arguments : (string * Kernel.simple_type) list;
  arguments : Kernel.term list;
  origin : Source.range option;
}

(** A term as a goal prints it: with the notation in scope, and the
    dictionaries of the fixed variables hidden. *)
let show_term ?(fixed = []) theory term =
  Printer.string_of_term_in {(Printer.options (syntax theory)) with fixed} theory.scope term

let show_type theory ty = Printer.string_of_type_in (Printer.options (syntax theory)) theory.scope ty

(* The class dictionaries of a locale's [fixes α : {c}] are implicit: the
   instantiation supplies its term parameters, whose types determine the
   classed types, supplemented by explicit named type arguments. Each
   dictionary is resolved at its type as a method's
   would be, from the instances declared and the dictionaries of the
   variables in scope. *)
let locale_arguments theory ~fixed ~name ~type_arguments specification terms =
  let syntax = syntax theory in
  let described = "locale " ^ Ident.to_string name in
  let parameters = Locale.parameters specification in
  let dictionary parameter = Option.is_some (Dictionary.class_of syntax (Kernel.type_of parameter)) in
  let explicit = List.filter (fun parameter -> not (dictionary parameter)) parameters in
  let expected = List.length explicit and given = List.length terms in
  if given <> expected then
    Refusal.refuse (Printf.sprintf "%s takes %d argument%s, but %d %s given" described
      expected (if expected = 1 then "" else "s") given (if given = 1 then "was" else "were"));
  let scope = Syntax.variable_set (fixed @ Kernel.free_variables_of_list terms) in
  let show_term = show_term ~fixed:scope theory and show_type = show_type theory in
  (* The types of the variables in scope are rigid.  The locale's own type
     variables and those an argument leaves open, as [λx. x] does, are
     flexible, each renamed apart from every other, so that an argument is
     at the parameter's type whatever the names its open types were read
     with, and none is taken for a type in scope that shares its name. *)
  let context_types = List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) scope in
  let rigid = context_types @ List.concat_map (fun (_, ty) -> Kernel.type_variables ty) type_arguments in
  let taken = ref (rigid @ List.concat_map Kernel.term_type_variables (parameters @ terms)) in
  let rec fresh name =
    let ty = Kernel.make_type_variable name in
    if Syntax.type_member ty !taken then fresh (name ^ "'") else (taken := ty :: !taken; ty) in
  let apart variables = List.map (fun ty -> fresh (Syntax.destruct_type_variable ty), Kernel.to_type_variable ty) variables in
  let own = apart (List.sort_uniq Kernel.type_compare (List.concat_map (fun v -> Kernel.type_variables (Kernel.type_of v)) parameters)) in
  (* An explicit right-hand type is rigid, but must not capture an
     independently inferred argument type with the same printed name. *)
  let opened = List.map (fun term ->
      apart (List.filter (fun ty -> not (Syntax.type_member ty context_types)) (List.sort_uniq Kernel.type_compare (Kernel.term_type_variables term))))
      terms in
  let flexible = List.map fst (own @ List.concat opened) in
  let initial, _ = List.fold_left (fun (substitution, seen) (parameter, ty) ->
      if List.mem parameter seen then Refusal.refuse ("duplicate locale type argument " ^ parameter);
      let variable = List.find_opt (fun (_, variable) -> String.equal (Syntax.destruct_type_variable (variable : Kernel.type_variable :> Kernel.simple_type)) parameter) own in
      match variable with
      | None -> Refusal.refuse ("unknown type parameter " ^ parameter ^ " of " ^ described)
      | Some (renamed, _) ->
          Syntax.type_unify flexible substitution [renamed, ty], parameter :: seen)
      ([], []) type_arguments in
  let substitution = List.fold_left2 (fun substitution (parameter, argument) renaming ->
      let parameter_name, ty = Syntax.destruct_variable parameter in
      let pair = [Kernel.substitute_types own ty, Kernel.substitute_types renaming (Kernel.type_of argument)] in
      try Syntax.type_unify flexible substitution pair
      with Syntax.Type_clash _ ->
        match Syntax.type_unify flexible [] pair with
        | _ -> Refusal.refuse ("the argument " ^ show_term argument ^ " : " ^ show_type (Kernel.type_of argument)
                         ^ " for parameter " ^ parameter_name ^ " of " ^ described
                         ^ (if type_arguments = [] then " instantiates the parameter types inconsistently with the earlier arguments"
                            else " instantiates the parameter types inconsistently with the explicit type arguments or earlier arguments"))
        | exception Syntax.Type_clash _ ->
            Refusal.refuse ("the argument " ^ show_term argument ^ " has type " ^ show_type (Kernel.type_of argument)
                      ^ ", but parameter " ^ parameter_name ^ " of " ^ described ^ " has type " ^ show_type ty))
      initial (List.combine explicit terms) opened in
  let terms = List.map2 (fun term renaming -> Kernel.instantiate substitution (Kernel.instantiate renaming term)) terms opened in
  (* Each of the locale's type variables at the type the arguments give it;
     one they leave alone is undetermined. *)
  let types = List.filter_map (fun (renamed, variable) ->
      let ty = Kernel.substitute_types substitution renamed in
      if Kernel.type_equal ty renamed then None else Some (ty, variable)) own in
  let resolve parameter =
    let ty = Kernel.type_of parameter in
    (match List.find_opt (fun variable -> not (List.exists (fun (_, v) -> Kernel.type_equal (v : Kernel.type_variable :> Kernel.simple_type) variable) types))
             (Kernel.type_variables ty) with
     | Some variable ->
         Refusal.refuse ("the arguments of " ^ described ^ " do not determine its type " ^ show_type variable
                   ^ ", whose " ^ show_type ty ^ " dictionary is implicit")
     | None -> ());
    let ty = Kernel.substitute_types types ty in
    match Dictionary.resolve syntax ~scope:(List.map Syntax.destruct_variable scope) ty with
    | Ok value -> value
    | Error reason -> Refusal.refuse ("the instantiation of " ^ described ^ " needs an implicit dictionary: " ^ reason) in
  let rec complete parameters terms = match parameters, terms with
    | parameter :: parameters, _ when dictionary parameter -> resolve parameter :: complete parameters terms
    | _ :: parameters, term :: terms -> term :: complete parameters terms
    | [], _ | _ :: _, [] -> [] in
  complete parameters terms

let check_locale_parent theory ~parameters (parent : locale_parent) =
  check_namespace "locale prefix" parent.prefix;
  let source, specification = locale theory parent.source in
  List.iter (fun argument ->
      match List.find_opt (fun v -> not (Syntax.term_member v parameters)) (Kernel.free_variables argument) with
      | Some variable ->
          Refusal.refuse ("the argument " ^ show_term ~fixed:parameters theory argument ^ " of parent locale " ^ Ident.to_string source
                    ^ " uses the unfixed variable " ^ fst (Syntax.destruct_variable variable) ^ "; declare it with fixes")
      | None -> ()) parent.arguments;
  let arguments = locale_arguments theory ~fixed:parameters ~name:source ~type_arguments:parent.type_arguments specification parent.arguments in
  source, Locale.instantiate ~name:(Ident.to_string source) specification arguments

let obligation_explanation theory ~fixed instance =
  "The interpretation must prove each assumption of the locale:\n"
  ^ String.concat "\n" (List.map (fun (label, proposition) -> "  " ^ label ^ ": " ^ show_term ~fixed theory proposition)
                          (Locale.instance_assumptions instance))

let compose_locale ?(opening = false) theory name ~parameters ~assumptions parents =
  if parents <> [] && Option.is_some theory.target then
    Refusal.refuse "locale composition requires a theory context; close the current locale first";
  let instances = List.map (fun (parent : locale_parent) ->
      let source, instance = check_locale_parent theory ~parameters parent in
      parent, source, instance) parents in
  let inherited = List.concat_map (fun ((parent : locale_parent), _, instance) ->
      List.map (fun (label, proposition) -> Ident.to_string parent.prefix ^ "." ^ label, proposition)
        (Locale.instance_assumptions instance)) instances in
  let specification = Locale.make (signature theory) ~parameters ~assumptions:(inherited @ assumptions) in
  let theory = define_locale theory name specification in
  if instances = [] then (if opening then enter_locale theory name else theory) else
  let theory = enter_locale theory name in
  let assume = Kernel.assume ~context:(Kernel.Context.of_terms parameters) in
  let asl = Lemma_presentation.assumption_facts (List.map (fun (label, proposition) -> label, assume proposition)
      (Locale.assumptions specification)) in
  let theory = List.fold_left (fun theory ((parent : locale_parent), source, instance) ->
      (* The inherited assumptions are actual hypotheses of this context. Build
         their conjunction and use the ordinary checked interpretation path;
         composition does not assert a parent obligation in the outer theory.
         Its grade is the support of the terms those assumptions mention, as
         a classically defined type number has: they are this locale's own
         assumptions, so composition neither raises nor hides that grade.
         The parent's arguments are this locale's own terms too, whether or
         not its assumptions mention them, so their support is allowed as
         well; the facts carried across mention them and keep it. *)
      let proof = Locale.instance_assumptions instance
          |> List.map (fun (_, proposition) -> assume proposition) |> Logic.list_conj in
      let bound = World.join allowance
          (World.join (Kernel.term_support (Locale.obligation instance)) (Locale.support instance)) in
      let goal = Tactics.{ctx = parameters; asl; ambient = []; w = Locale.obligation instance; bound} in
      let theory = interpret_parent ?origin:parent.origin ~inherited:(not parent.labelled) theory ~prefix:parent.prefix ~source
          ~arguments:(Locale.arguments instance) ~goal proof in
      (* The body that follows sees the parent's members as its own. *)
      if parent.labelled then theory
      else {theory with scope = Namespace.inherit_members (interpretation_prefix theory parent.prefix) theory.scope})
      theory instances in
  if opening then theory else fst (apply theory Command.End)

let execute_source theory source =
  let range = Source.whole source in
  let fixed = target theory |> Option.fold ~none:[] ~some:(fun (_, locale) -> Locale.parameters locale) in
  match Parser.parse_command_range (syntax theory) ~scope:theory.scope ~fixed range with
  | Error diagnostic -> Error diagnostic
  | Ok command ->
      Diagnostic.protect ~code:Diagnostic.Declaration_failed ~phase:Diagnostic.Declaration range
        (fun () -> apply ~origin:range theory command)

let same_class (left : Type_class.t) (right : Type_class.t) =
  left == right
  || (Ident.to_string left.name = Ident.to_string right.name && Kernel.type_equal left.ty right.ty
      && List.length left.laws = List.length right.laws
      && List.for_all2 (fun (a, x) (b, y) -> Ident.to_string a = Ident.to_string b && Locale.equivalent_theorems x y)
           left.laws right.laws)

let same_quotient (left : Quotient.t) (right : Quotient.t) =
  left == right
  || (Ident.to_string left.name = Ident.to_string right.name
      && Kernel.type_equal left.ty right.ty
      && Kernel.term_equal left.rep right.rep
      && Kernel.term_equal left.projection right.projection
      && Kernel.term_equal left.relation right.relation
      && same_theorems [left.eq_iff; left.represented; left.cases; left.induct; left.lift]
           [right.eq_iff; right.represented; right.cases; right.induct; right.lift])

let same_interpretation (left : interpretation) (right : interpretation) =
  left.source = right.source && left.prefix = right.prefix && left.target = right.target
  && List.equal Kernel.term_equal left.generalised right.generalised
  && Locale.equivalent_interpretations left.morphism right.morphism

(* A theory reached twice is one check of it ({!one_check}). Where no
   theory has two live checks that differ, no ancestry holds two, and
   nothing is refused; otherwise the closures decide, and an ancestry
   reaching several theories through two checks that differ is refused
   naming the least of them, whatever the order of the imports. *)
let one_check_each base ancestors =
  let differ = Checks.any_differ () in
  if validating then (
    let ancestry = join_ancestry ancestors and walked = ref [] in
    let what = "an import of " ^ Theory_name.to_string base.name in
    validate_reached what (reached_by ~conflict:(fun key -> walked := add_conflict key !walked) ancestors) ancestry;
    if !walked <> ancestry.conflicts then
      Internal_error.violated ("the ancestry closure of " ^ what ^ " differs from its walk in the theories reached \
                                through two checks that differ");
    if !walked <> [] && not differ then
      Internal_error.violated ("the walk of " ^ what ^ " meets two checks of a theory that differ, which the live \
                                checks say agree"));
  if differ then
    match (join_ancestry ancestors).conflicts with
    | [] -> ()
    | least :: _ ->
        Refusal.refuse ("theory " ^ least ^ " is reached through two separate checks of it, whose declarations are \
                         distinct: join only theories loaded together, from the current sources")

(* What an import join takes of the theories it imports before it joins
   their facts and registrations or transports anything: the theories in
   canonical order, the ancestry, what each exports, the distinct
   contributions, the snapshots joined whole, the classes and quotients, the
   interpretations and the sublocale edges of the ancestry. [join] joins the
   snapshots: those joined whole, then the base's and the contributions'. *)
type import_frame = {
  frame_theories : t list;
  frame_ancestors : ancestor list;
  frame_imported : (string * t list) list;
  frame_imports : t list;
  frame_state : Environment.snapshot;
  frame_classes : Type_class.t Names.t;
  frame_quotients : Quotient.t Names.t;
  frame_interpretations : interpretation list;
  frame_ancestral : interpretation list;
}

let frame_imports ~join base theories =
  let theories = by_name theories in
  let ancestors = List.fold_left (fun ancestors theory ->
      let ancestor = ancestor theory in
      if List.memq ancestor ancestors then ancestors else ancestor :: ancestors) base.ancestors theories in
  one_check_each base ancestors;
  (* Everything joined below is what each import exports. The kernel signature
     alone comes whole from each, through the snapshots, since the theorems
     joined mention constants of theories that are not visible here. *)
  let imported = List.map (fun theory -> Theory_name.to_string theory.name, exports theory) theories in
  (* Distinct contributions, physically: two of one name are compared only
     with each other. *)
  let named = Hashtbl.create 256 in
  let imports = List.fold_left (fun imports (_, exports) ->
      List.fold_left (fun imports contribution ->
          let key = Theory_name.to_string contribution.name in
          let known = Option.value ~default:[] (Hashtbl.find_opt named key) in
          if List.memq contribution known then imports
          else (Hashtbl.replace named key (contribution :: known); contribution :: imports)) imports exports) [] imported
    |> List.rev |> List.stable_sort (fun a b -> Theory_name.compare_spelling a.name b.name) in
  (* What an import exports first is its own declarations, whose signature,
     datatypes, codata, views, type defaults, type aliases and code are its
     whole state's: they contain those of every contribution it re-exports,
     which it imported, so they alone are joined whole. *)
  let whole = base.state :: List.map (fun (_, exports) -> (List.hd exports).state) imported in
  let state = join whole (base.state :: List.map (fun theory -> theory.state) imports) in
  (* Classes and quotients stay whole in each contribution ({!own}), so the
     direct imports' contain all the others'. A conflict is refused as
     joining every contribution refuses it. *)
  let direct = List.map (fun (_, exports) -> List.hd exports) imported in
  let joined_whole join = try join direct with Refusal.Refused _ -> join imports in
  let classes = joined_whole (List.fold_left (fun classes theory ->
      Names.union (fun name left right ->
          if same_class left right then Some left
          else Refusal.refuse ("conflicting imported class " ^ name)) classes theory.classes)
      base.classes) in
  let quotients = joined_whole (List.fold_left (fun quotients theory ->
      Names.union (fun name left right ->
          if same_quotient left right then Some left
          else Refusal.refuse ("conflicting imported quotient " ^ name)) quotients theory.quotients)
      base.quotients) in
  (* Each prefix once, the first joined; the base's are distinct already. *)
  let prefixes = Hashtbl.create 64 in
  List.iter (fun (interpretation : interpretation) ->
      if not (Hashtbl.mem prefixes interpretation.prefix) then Hashtbl.add prefixes interpretation.prefix interpretation)
    base.interpretations;
  let interpretations = List.fold_left (fun interpretations theory ->
      List.fold_left (fun interpretations (interpretation : interpretation) ->
          match Hashtbl.find_opt prefixes interpretation.prefix with
          | None -> Hashtbl.add prefixes interpretation.prefix interpretation; interpretation :: interpretations
          | Some old when same_interpretation old interpretation -> interpretations
          | Some _ -> Refusal.refuse ("conflicting imported interpretation " ^ Ident.to_string interpretation.prefix)) interpretations theory.interpretations)
      base.interpretations imports in
  (* The sublocale edges the imported theories follow that no contribution
     declares: those of the ancestry, each prefix once. Each imported theory
     already holds those of its own ancestry, so its imports need not be
     walked. *)
  let ancestral = List.fold_left (fun ancestral (theory : t) ->
      List.fold_left (fun ancestral (edge : interpretation) ->
          if Option.is_none edge.target || Hashtbl.mem prefixes edge.prefix then ancestral
          else (Hashtbl.add prefixes edge.prefix edge; edge :: ancestral))
        ancestral (theory.interpretations @ theory.ancestral)) [] (base :: theories) |> List.rev in
  (* Each theory checked its own sublocale graph; their union may still close
     a cycle, along which propagation would never end. *)
  Option.iter (fun cycle -> Refusal.refuse ("imported sublocale interpretations form a cycle: " ^ describe_cycle cycle))
    (find_cycle (interpretations @ ancestral));
  {frame_theories = theories; frame_ancestors = ancestors; frame_imported = imported; frame_imports = imports;
   frame_state = state; frame_classes = classes; frame_quotients = quotients; frame_interpretations = interpretations;
   frame_ancestral = ancestral}

(* The locales the sublocale edges of the ancestry join, which the
   contributions need not name, added to [locales] as an imported theory has
   them but without its facts and registrations: what crosses them here is
   what meets them for the first time. *)
let edge_locales base frame locales =
  List.fold_left (fun locales (edge : interpretation) ->
      List.fold_left (fun locales owner ->
          if Names.mem owner locales then locales else
          match List.find_map (fun (theory : t) -> Names.find_opt owner theory.locales) (base :: frame.frame_theories) with
          | Some entry -> Names.add owner {entry with templates = Names.empty; registrations = Registrations.empty} locales
          | None -> Internal_error.violated ("an imported sublocale edge joins the undeclared locale " ^ owner))
        locales (edge.source :: Option.to_list edge.target)) locales frame.frame_ancestral

(* The theory the frame's theories join into, with [state] and the tables
   given, before anything is transported. *)
let framed ?workspace ~name base frame ~state ~facts ~locales ~bundles ~macros ~instance_reductions ~definitions
    ~registrations ~documentation ~keywords ~crossed =
  { name; state; facts; bundles; macros; classes = frame.frame_classes; quotients = frame.frame_quotients;
    instance_reductions; locales; definitions; interpretations = frame.frame_interpretations;
    ancestral = frame.frame_ancestral; global_registrations = registrations; crossed; target = None;
    datatype = base.datatype; codata = base.codata; type_class = base.type_class; tuple = base.tuple; lexical = [];
    (* The theory starts with its own resolution of nested arguments. *)
    nesting = Option.map (fun {fresh; _} -> {fresh; resolution = fresh ()}) base.nesting;
    scope = Namespace.enter (Theory_name.to_ident name)
        (Namespace.inherit_exports (List.map (fun theory -> theory.scope) (base :: frame.frame_theories)) Namespace.empty)
            |> Namespace.pervade name; parents = []; journal = (0, []); documentation;
    keywords; joined = None; exported = Atomic.make None;
    ancestors = frame.frame_ancestors;
    imported = List.fold_left (fun imported (name, exports) -> (name, exports) :: List.remove_assoc name imported)
        base.imported frame.frame_imported;
    workspace = Option.value workspace ~default:base.workspace; local_demand = None }

let import ?control ?workspace ~name base theories =
  let frame = frame_imports ~join:(fun whole snapshots -> Environment.merge ~whole snapshots) base theories in
  let theories = frame.frame_theories and imports = frame.frame_imports and state = frame.frame_state in
  (* What the imports export, each import's gathered once ({!gathered}),
     joined in canonical order over the base's. *)
  let gathered = List.fold_left (fun gathered theory -> let _, exported, _ = exports_gathered theory in gather gathered exported)
      (gathered_of base) theories in
  let facts = gathered.gathered_facts in
  let ancestral = frame.frame_ancestral in
  let locales = edge_locales base frame gathered.gathered_locales in
  let bundles = gathered.gathered_bundles and definitions = gathered.gathered_definitions
  and crossed = gathered.gathered_crossed in
  let theory = framed ?workspace ~name base frame ~state ~facts ~locales ~bundles ~macros:gathered.gathered_macros
      ~instance_reductions:gathered.gathered_instance_reductions ~definitions
      ~registrations:gathered.gathered_registrations ~documentation:gathered.gathered_documentation
      ~keywords:gathered.gathered_keywords ~crossed in
  (* A declaration crossed an interpretation already if some joined theory had
     both; that theory published the result, and joined it here. Only the
     pairs that meet for the first time are transported. *)
  (* The contributions that have each interpretation, by its prefix. An edge
     of the ancestry has none. An imported theory that follows one may have
     made an instance along it that it does not export, as when its own
     imports brought the declaration and its private imports the edge, so
     only the instances joined here, by name, count as made. *)
  let holding = Hashtbl.create 64 in
  let hold source (interpretation : interpretation) =
    match Hashtbl.find_opt holding interpretation.prefix with
    | Some (known :: _) when known == source -> ()
    | known -> Hashtbl.replace holding interpretation.prefix (source :: Option.value ~default:[] known) in
  List.iter (fun source -> List.iter (hold source) source.interpretations) (base :: imports);
  (* Nothing crosses an edge of the ancestry from which no path of them
     leads to a locale joined here: its instances would all be of hidden
     locales. The sublocale graph is acyclic, as checked above. *)
  let leading = Hashtbl.create 64 in
  let rec leads owner = match Hashtbl.find_opt leading owner with
    | Some known -> known
    | None ->
        let known = Names.mem owner gathered.gathered_locales
          || List.exists (fun (edge : interpretation) -> edge.source = owner && Option.exists leads edge.target) ancestral in
        Hashtbl.add leading owner known; known in
  let idle = Hashtbl.create 64 in
  List.iter (fun (edge : interpretation) ->
      if not (Option.exists leads edge.target) then Hashtbl.replace idle edge.prefix ()) ancestral;
  let joined member (interpretation : interpretation) =
    Hashtbl.mem idle interpretation.prefix
    || List.exists member (Option.value ~default:[] (Hashtbl.find_opt holding interpretation.prefix)) in
  let in_locale owner test source = match Names.find_opt owner source.locales with
    | Some entry -> test entry | None -> false in
  (* A fact in an interpretation's namespace was transported along it: one
     already joined from some import need not be transported again. *)
  let facts_through owner key (interpretation : interpretation) =
    not (Names.mem (Ident.to_string (Ident.qualify interpretation.prefix (Ident.of_string key))) facts
         || joined (in_locale owner (fun entry -> Names.mem key entry.templates)) interpretation) in
  (* If every interpretation came with the exact template table of its
     source, those crossings have already been joined. In that case a seed
     with the same stored cells only needs to poll. No later job can need
     its [seen] entry: [facts_through] refuses to queue a transport to any
     name in [facts]. In a locale with a new crossing, leave the per-fact
     checks to propagation. *)
  let interpretations_of = interpretations_of theory in
  let jobs = Names.bindings locales |> List.concat_map (fun (owner, entry) ->
      let owner_name = Ident.of_string owner in
      let crossings_present = List.for_all
          (joined (in_locale owner (fun source -> source.templates == entry.templates)))
          (interpretations_of owner) in
      Names.bindings entry.templates |> List.map (fun (short, templates) ->
          let fact = Ident.qualify owner_name (Ident.of_string short) in
          let same = crossings_present && match Names.find_opt (Ident.to_string fact) facts with
            | Some {cells = (_ :: _ as cells); _} ->
                List.compare_lengths cells templates = 0
                && List.for_all2 (fun cell (template : template) -> cell == template.value) cells templates
            | Some _ | None -> false in
          if same then Unchanged_seed
          else Carry {receiver = Some owner; fact;
                      values = List.map (fun (t : template) -> t.value) templates;
                      pristine = List.map (fun (t : template) -> t.pristine) templates;
                      derived = List.map (fun (t : template) ->
                          {opened_form = t.opened; local_form = Some t.local; transported_annotations = t.may_have_annotations}) templates;
                      job_origin = None; written = None; depth = 0; job_derivation = None})) in
  let theory = propagate ?control ~through:facts_through ~interpretations:interpretations_of theory jobs in
  (* What crossed an interpretation in some import is there under the name
     the transport gives it, as a fact is. *)
  let transported owner key (interpretation : interpretation) present =
    match relative owner (Ident.of_string key) with
    | short -> Names.mem (Ident.to_string (Ident.qualify interpretation.prefix short)) present
    | exception Refusal.Refused _ -> false in
  let definitions_through owner key (interpretation : interpretation) =
    not (transported owner key interpretation definitions
         || joined (fun source -> Names.mem key source.definitions) interpretation) in
  let theory = propagate_definitions ~through:definitions_through theory
      (Names.bindings theory.definitions |> List.map (fun (name, view) -> 0, Ident.of_string name, view)) in
  let bundles_through owner key (interpretation : interpretation) =
    not (transported owner key interpretation bundles
         || joined (fun source -> Names.mem key source.bundles) interpretation) in
  let theory = propagate_bundles ~through:bundles_through theory
      (Names.bindings theory.bundles |> List.map (fun (name, entry) -> 0, Ident.of_string name, entry)) in
  let registrations_through owner registration (interpretation : interpretation) =
    not (Crossed.mem (Ident.to_string interpretation.prefix, owner, registration) crossed
         || joined (in_locale owner (fun entry -> Registrations.mem registration entry.registrations)) interpretation) in
  let theory = propagate_registrations ~through:registrations_through theory
    (Names.bindings theory.locales |> List.concat_map (fun (owner, entry) ->
         Registrations.elements entry.registrations |> List.map (fun registration -> 0, Some owner, registration))) in
  (* Joining re-publishes what the imports declared; none of it is new here. *)
  let theory = {theory with journal = (0, [])} in
  {theory with joined = Some theory}

(* The snapshot with what {!Environment.difference} keeps whole and no
   registrations, once for each snapshot a load holds. *)
module Skeletons = Ephemeron.K1.Make (struct
  type t = Environment.snapshot
  let equal = ( == )
  let hash (snapshot : t) = Kernel.Signature.declarations snapshot.syntax.signature
end)

let skeletons = Skeletons.create 256
let skeletons_lock = Mutex.create ()

let skeleton state =
  match Mutex.protect skeletons_lock (fun () -> Skeletons.find_opt skeletons state) with
  | Some skeleton -> skeleton
  | None ->
      let skeleton = Environment.difference state state in
      Mutex.protect skeletons_lock (fun () -> Skeletons.replace skeletons state skeleton);
      skeleton

let export_join ?workspace ~name base theories =
  (* The snapshots are joined as {!import} joins them, without their
     registrations: what the simplifier and the reasoner keep whole of
     class dictionaries is joined over every contribution, in order. *)
  let join whole snapshots = Environment.merge ~whole:(List.map skeleton whole) (List.map skeleton snapshots) in
  let frame = frame_imports ~join base theories in
  let strip entry =
    if Names.is_empty entry.templates && Registrations.elements entry.registrations = [] then entry
    else {entry with templates = Names.empty; registrations = Registrations.empty} in
  (* Each locale as the first contribution that declares it has it, in the
     order {!gather} meets them: the base's, then each theory's exports. *)
  let add locales (contribution : t) =
    Names.union (fun name left right ->
        if left == right || Locale.equivalent left.specification right.specification then Some left
        else Refusal.refuse ("conflicting imported locale " ^ name)) locales (Names.map_shared strip contribution.locales) in
  let locales = List.fold_left (fun locales theory -> List.fold_left add locales (by_name (exports theory)))
      (Names.map_shared strip base.locales) frame.frame_theories in
  let view = framed ?workspace ~name base frame ~state:frame.frame_state ~facts:Names.empty
      ~locales:(edge_locales base frame locales) ~bundles:Names.empty ~macros:Names.empty
      ~instance_reductions:Names.empty ~definitions:Names.empty ~registrations:Registrations.empty
      ~documentation:Entities.empty ~keywords:Entities.empty ~crossed:Crossed.empty in
  {view with joined = Some view}

let view_alike (made : t) (view : t) =
  let keys table = List.map fst (Names.bindings table) in
  let edges = List.equal (fun (a : interpretation) (b : interpretation) ->
      Ident.equal a.prefix b.prefix && String.equal a.source b.source && a.target = b.target) in
  let checks = [
    "what stays whole", Option.is_none (Environment.whole_difference made.state view.state);
    "registrations", Environment.same_registrations made.state view.state;
    "classes", List.equal String.equal (keys made.classes) (keys view.classes);
    "quotients", List.equal String.equal (keys made.quotients) (keys view.quotients);
    "interpretations", edges made.interpretations view.interpretations;
    "sublocale edges", edges made.ancestral view.ancestral;
    "locales", List.equal (fun (key, a) (key', b) ->
        String.equal key key' && Locale.equivalent a.specification b.specification
        && Names.is_empty a.templates && Names.is_empty b.templates)
        (Names.bindings made.locales) (Names.bindings view.locales);
    "imports", List.equal (fun (name, exports) (name', exports') ->
        String.equal name name'
        && List.equal (fun (a : t) (b : t) -> Theory_name.to_string a.name = Theory_name.to_string b.name) exports exports')
        made.imported view.imported;
    "ancestors", List.equal (fun a b -> String.equal a.ancestor_key b.ancestor_key) made.ancestors view.ancestors;
    "facts", Names.is_empty made.facts && Names.is_empty view.facts;
  ] in
  match List.find_opt (fun (_, alike) -> not alike) checks with
  | None -> Ok ()
  | Some ("what stays whole", _) ->
      Error ("what stays whole: " ^ Option.get (Environment.whole_difference made.state view.state))
  | Some (what, _) -> Error what

let join ?control theory imports =
  if Option.is_some theory.target || List.exists (fun frame -> Option.is_some frame.saved) theory.parents then
    Refusal.refuse "imports cannot be joined inside an open locale context; close it first";
  let joined = import ?control ~name:theory.name theory imports in
  let exports scope = Namespace.inherit_exports (List.map (fun (theory : t) -> theory.scope) imports) scope
                      |> Namespace.pervade theory.name in
  {joined with scope = exports theory.scope; lexical = theory.lexical; journal = theory.journal;
               parents = List.map (fun frame -> {frame with frame_scope = exports frame.frame_scope}) theory.parents}

(* {2 Theory images}

   What a theory has beyond the theory its imports joined: its scope, the
   registrations its environment logged, and the entries of each of its
   tables that are new or not physically the joined ones'. *)

module C = Image_codec

(* The entries of [final] that [joined] does not have, physically, in key
   order. [final] was built from [joined], so what the two share is passed
   over rather than looked up. *)
let changed_names what joined final =
  Names.fold_changes (fun key value _ changed -> match value with
      | Some value -> (key, value) :: changed
      | None -> C.unsupported (what ^ " withdrawn")) final joined [] |> List.rev

let changed_entities what joined final =
  Entities.fold_changes (fun key value _ changed -> match value with
      | Some value -> (key, value) :: changed
      | None -> C.unsupported (what ^ " withdrawn")) final joined [] |> List.rev

let image_hash_value (value : Fact_value.t) = Kernel.term_hash (Kernel.conclusion value.theorem)

let write_locale writer locale =
  C.list C.term writer (Locale.parameters locale);
  C.list (C.pair C.string C.term) writer (Locale.assumptions locale)

let read_locale reader =
  let parameters = C.read_list C.read_term reader in
  Locale.make (C.signature reader) ~parameters ~assumptions:(C.read_list (C.read_pair C.read_string C.read_term) reader)

(* What an interpretation is certified from, and where it was made. *)
let write_interpretation writer (interpretation : interpretation) =
  C.string writer interpretation.source; C.ident writer interpretation.prefix;
  let parts = Locale.parts interpretation.morphism in
  write_locale writer parts.locale; C.list C.term writer parts.arguments; C.list C.thm writer parts.premises;
  C.list C.term writer parts.variables; C.list C.term writer parts.assumed;
  C.option C.string writer interpretation.target; C.list C.term writer interpretation.generalised;
  C.option C.range writer interpretation.origin; C.bool writer interpretation.inherited

let read_interpretation reader : interpretation =
  let source = C.read_string reader in
  let prefix = C.read_ident reader in
  let morphism =
    let locale = read_locale reader in
    let arguments = C.read_list C.read_term reader in
    let premises = C.read_list C.read_thm reader in
    let variables = C.read_list C.read_term reader in
    let assumed = C.read_list C.read_term reader in
    Locale.of_parts {locale; arguments; premises; variables; assumed} in
  let target = C.read_option C.read_string reader in
  let generalised = C.read_list C.read_term reader in
  let origin = C.read_option C.read_range reader in
  {source; prefix; morphism; target; generalised; origin; inherited = C.read_bool reader}

(* The interpretation prefix and source name by which an image records a fact
   an interpretation transported, if it can: its reader finds the
   interpretation by its prefix, as the first in the theory with it, and the
   sources by the source locale's templates of that name, and these must be
   what the transport took. *)
let recorded_transport theory (stored : stored) = match stored.derivation with
  | Some (Transport {through; short; sources}) ->
      let current = List.find_opt (fun (interpretation : interpretation) ->
          Ident.equal interpretation.prefix through.prefix) (propagation_edges theory) in
      let templates = Option.bind (Names.find_opt through.source theory.locales) (fun entry ->
          Names.find_opt (Ident.to_string short) entry.templates) in
      (match current, templates with
       | Some current, Some templates
         when current.source = through.source && current.morphism == through.morphism
              && current.target = through.target && List.equal ( == ) current.generalised through.generalised
              && List.compare_lengths templates sources = 0 && List.compare_lengths stored.cells sources = 0
              && List.for_all2 (fun (template : template) (source : template) ->
                  template.value == source.value && template.pristine == source.pristine
                  && template.opened == source.opened) templates sources ->
           Some (through.prefix, short)
       | _ -> None)
  | Some (Distinctness _) | None -> None

let rec write_image writer theory =
  let joined = match theory.joined with
    | Some joined -> joined
    | None -> C.unsupported "a theory with no joined imports" in
  if theory.parents <> [] || theory.lexical <> [] || Option.is_some theory.target then
    C.unsupported "a theory that ends inside a namespace or locale";
  (* The registrations made since the imports were joined. *)
  let logged = Environment.log theory.state and before = Environment.log joined.state in
  let rec beyond prefix operations = match prefix, operations with
    | [], rest -> rest
    | expected :: prefix, operation :: rest when expected == operation -> beyond prefix rest
    | _ -> C.unsupported "an environment that does not extend its imports' join" in
  let operations = beyond before logged in
  (* The interpretations made here, newest first, ahead of the imports'. *)
  let rec fresh = function
    | interpretations when interpretations == joined.interpretations -> []
    | interpretation :: rest -> interpretation :: fresh rest
    | [] -> C.unsupported "an interpretation withdrawn" in
  let interpretations = fresh theory.interpretations in
  if not (Crossed.subset joined.crossed theory.crossed) then C.unsupported "a crossed registration withdrawn";
  Namespace.write writer theory.scope;
  C.list Registry_codec.operation writer operations;
  let values = C.table ~hash:image_hash_value in
  let cells = C.table ~hash:(fun cell -> image_hash_value (Deferred.force cell)) in
  C.list (fun writer (key, (stored : stored)) ->
      C.string writer key; C.ident writer stored.stored_name;
      C.list C.range writer stored.stored_origins; C.option C.range writer stored.stored_written;
      (* A derived fact is recorded by its derivation, whether or not it has
         been derived, so that the image is the same either way. An image,
         not an interface digest, records a fact recorded by its transport
         with the symbols its theorems conclude, derived here, so that a
         search of the theorems concluding a term, such as a case split's
         for a decision, derives none of the reader's transported facts but
         those it files under the term. *)
      match stored.derivation, recorded_transport theory stored with
      | Some (Distinctness datatype), _ ->
          C.int writer 1; C.ident writer datatype; C.int writer (List.length stored.cells)
      | _, Some (prefix, short) ->
          C.int writer 2; C.ident writer prefix; C.ident writer short; C.int writer (List.length stored.cells);
          (* What the transport concludes is a function of what the
             interface digest records of it, which derives nothing. *)
          if C.encoding writer then C.list (C.option C.string) writer (transported_conclusions stored)
      | (Some (Transport _) | None), None ->
          C.int writer 0;
          let content = Deferred.force stored.content in
          C.list C.thm writer content.content_theorems;
          C.list (C.option C.string) writer (conclusion_symbols content.content_theorems);
          C.list (C.shared values Registry_codec.fact_value) writer content.content_values;
          C.list (C.shared cells (fun writer cell -> Registry_codec.fact_value writer (Deferred.force cell))) writer stored.cells)
    writer (changed_names "a fact" joined.facts theory.facts);
  C.list (fun writer (key, view) ->
      C.string writer key; C.option C.string writer view.owner; C.term writer view.value)
    writer (changed_names "a definition" joined.definitions theory.definitions);
  C.list (fun writer (attribute, theorem) -> Registry_codec.attribute writer attribute; C.thm writer theorem) writer
    (Registrations.elements (Registrations.difference theory.global_registrations joined.global_registrations));
  C.list (fun writer (key, entry) ->
      C.string writer key;
      (match entry.context with
       | Global -> C.int writer 0
       | Locale owner -> C.int writer 1; C.string writer owner
       | Proof -> C.int writer 2);
      C.list (fun writer -> function
          | Registration {attributes; theorems; origin} ->
              C.int writer 0; C.list Registry_codec.attribute writer attributes; C.list C.thm writer theorems;
              C.bool writer (origin = Written)
          | Syntax notation -> C.int writer 1; Registry_codec.mixfix writer notation) writer entry.items;
      C.list C.range writer entry.origins)
    writer (changed_names "a bundle" joined.bundles theory.bundles);
  C.list (fun writer (key, reduction) ->
      C.string writer key; C.ident writer reduction.instance_name; C.term writer reduction.instance_constant;
      C.list C.term writer reduction.operation_constants; C.list C.thm writer reduction.computation_equations;
      C.option C.range writer reduction.declaration_origin)
    writer (changed_names "an instance reduction" joined.instance_reductions theory.instance_reductions);
  C.list (C.pair C.string Registry_codec.type_class) writer (changed_names "a type class" joined.classes theory.classes);
  C.list (C.pair C.string Registry_codec.quotient) writer (changed_names "a quotient" joined.quotients theory.quotients);
  C.list write_interpretation writer interpretations;
  C.list (fun writer (prefix, owner, (attribute, theorem)) ->
      C.string writer prefix; C.string writer owner; Registry_codec.attribute writer attribute; C.thm writer theorem)
    writer (Crossed.elements (Crossed.diff theory.crossed joined.crossed));
  (* A locale declared here whole; one imported, with the templates and
     registrations it gained here. A template an interpretation into the
     locale transported here is recorded by the fact it is, which the image
     records by its transport. *)
  let cell writer cell = C.shared cells (fun writer cell -> Registry_codec.fact_value writer (Deferred.force cell)) writer cell in
  let transported owner key templates =
    let fact = Ident.to_string (Ident.qualify (Ident.of_string owner) (Ident.of_string key)) in
    match Names.find_opt fact theory.facts with
    | Some stored when not (Option.exists (fun old -> old == stored) (Names.find_opt fact joined.facts))
                       && same_cells stored.cells (List.map (fun (template : template) -> template.value) templates) ->
        (match stored.derivation, recorded_transport theory stored with
         | Some (Transport {through; _}), Some _ when through.target = Some owner -> Some fact
         | (Some (Transport _ | Distinctness _) | None), _ -> None)
    | _ -> None in
  let templates writer owner changed =
    C.list (fun writer (key, templates) ->
        C.string writer key;
        match transported owner key templates with
        | Some fact ->
            C.int writer 1; C.string writer fact;
            C.list C.term writer (List.map (fun (template : template) -> template.pristine) templates)
        | None ->
            C.int writer 0;
            C.list (fun writer (template : template) ->
                cell writer template.value; cell writer template.local; C.term writer template.pristine;
                cell writer template.opened) writer templates) writer changed in
  let registrations writer added =
    C.list (fun writer (attribute, theorem) -> Registry_codec.attribute writer attribute; C.thm writer theorem) writer
      (Registrations.elements added) in
  C.list (fun writer (key, entry) ->
      C.string writer key;
      match Names.find_opt key joined.locales with
      | None ->
          C.int writer 0; write_locale writer entry.specification;
          templates writer key (Names.bindings entry.templates); registrations writer entry.registrations
      | Some old ->
          if old.specification != entry.specification then C.unsupported "a locale specified again";
          C.int writer 1; templates writer key (changed_names "a locale fact" old.templates entry.templates);
          registrations writer (Registrations.difference entry.registrations old.registrations))
    writer (changed_names "a locale" joined.locales theory.locales);
  (* A proof method, with the theory it was defined in, recorded as this
     one is, and its script by its source, which is parsed again. *)
  C.list (fun writer (key, macro) ->
      (match macro.macro_definition.joined with
       | Some defined when defined == joined -> ()
       | _ -> C.unsupported "a proof method defined over other imports");
      C.string writer key; C.ident writer macro.macro_name; C.range writer macro.macro_script.range;
      C.option C.range writer macro.macro_origin;
      C.int writer (C.declared ~origin:(signature joined) (signature macro.macro_definition));
      write_image writer macro.macro_definition)
    writer (changed_names "a proof method" joined.macros theory.macros);
  let count, entities = theory.journal in
  C.int writer count; C.list Documentation.write_entity writer entities;
  C.list (fun writer (entity, documentation) -> Documentation.write_entity writer entity; Documentation.write writer documentation)
    writer (changed_entities "documentation" joined.documentation theory.documentation);
  C.list (fun writer (entity, keyword) -> Documentation.write_entity writer entity; C.string writer keyword)
    writer (changed_entities "a keyword" joined.keywords theory.keywords)

(* A described procedure, computed again from what its description names. *)
let resolve environment : Environment.procedure -> _ = function
  | Distinctness name -> Datatype.distinctness_procedure environment name
  | Field_selection {datatype; fields; eta; field; overwrite} ->
      Selector.procedure environment ~datatype fields ~eta ~field ~overwrite
  | Structure_selection {construct; fields; field; overwrite} -> Structure.procedure ~construct fields ~field ~overwrite
  | Enumeration_equality {constructors; equations} -> Equality_derivation.comparison_procedure environment ~constructors ~equations

(* A fact an image records by its transport, read before the interpretation
   and the locales it is transported from: its cells, and those of the
   templates it is, stand for what the transport derives, which is in the
   slot once they are read. *)
type restored_transport = {
  restored_values : Fact_value.t Deferred.t array;
  restored_derived : derived array;
}

type awaited = {
  awaited_prefix : Ident.t;
  awaited_short : Ident.t;
  awaited_cells : Fact_value.t Deferred.t list;
  awaited_slot : restored_transport option Atomic.t;
}

let awaiting slot select = Deferred.make (fun () ->
    match Atomic.get slot with
    | Some transported -> Deferred.force (select transported)
    | None -> Internal_error.violated "a transported fact is cited before its theory's image is read")

let rec read_delta reader ~signature (joined : t) =
  let scope = Namespace.read reader in
  let operations = C.read_list Registry_codec.read_operation reader in
  let state = joined.state in
  let environment = Environment.create (Environment.validated (Environment.with_signature signature state)) in
  Environment.replay ~resolve environment operations;
  let values = C.read_table () and cells = C.read_table () in
  let awaited = Hashtbl.create 16 and received = Hashtbl.create 16 in
  let facts = List.fold_left (fun facts (key, stored) -> Names.add key stored facts) joined.facts
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           let stored_name = C.read_ident reader in
           let stored_origins = C.read_list C.read_range reader in
           let stored_written = C.read_option C.read_range reader in
           match C.read_int reader with
           | 0 ->
               (* The kernel admits its theorems when the fact is first
                  read, not here: most facts an import brings are never
                  read. Theorems shared with what is read here are
                  admitted once, as the reader admits each. *)
               let theorems = C.read_list C.read_thm_deferred reader in
               let conclusions = C.read_list (C.read_option C.read_string) reader in
               if List.compare_lengths conclusions theorems <> 0 then C.malformed "fact conclusions";
               let values = C.read_list (C.read_shared values (fun reader ->
                   Deferred.make (Registry_codec.read_fact_value_deferred reader))) reader in
               let cells = C.read_list (C.read_shared cells (fun reader ->
                   Deferred.make (Registry_codec.read_fact_value_deferred reader))) reader in
               let content = Deferred.make (fun () ->
                   let content_theorems = List.map (fun theorem -> theorem ()) theorems in
                   if conclusion_symbols content_theorems <> conclusions then
                     Refusal.refuse ("fact " ^ Ident.to_string stored_name
                                     ^ " was recorded with conclusions its theorems do not have");
                   {content_theorems; content_values = List.map Deferred.force values}) in
               key, {stored_name; stored_origins; stored_written; content; cells; derivation = None;
                     conclusions = Some conclusions}
           | 1 ->
               let datatype = C.read_ident reader in
               let derivation = Distinctness datatype in
               let count = C.read_int reader in
               let derive = match distinctness_theorems environment datatype with
                 | derive -> derive
                 | exception Refusal.Refused _ -> C.malformed "derived fact" in
               let cells = derived_cells stored_name ~count derive in
               key, {stored_name; stored_origins; stored_written; cells; derivation = Some derivation; conclusions = None;
                     content = deferred_content ?origin:(List.nth_opt stored_origins 0) signature stored_name cells}
           | 2 ->
               let awaited_prefix = C.read_ident reader in
               let awaited_short = C.read_ident reader in
               let count = C.read_int reader in
               if count <= 0 || Hashtbl.mem awaited key then C.malformed "transported fact";
               let awaited_slot = Atomic.make None in
               let cells = List.init count (fun index ->
                   awaiting awaited_slot (fun transported -> transported.restored_values.(index))) in
               Hashtbl.replace awaited key {awaited_prefix; awaited_short; awaited_cells = cells; awaited_slot};
               let conclusions = C.read_list (C.read_option C.read_string) reader in
               (* Its derivation is recorded once what it names is read. *)
               key, {stored_name; stored_origins; stored_written; cells; derivation = None; conclusions = Some conclusions;
                     content = recorded_conclusions stored_name conclusions
                         (deferred_content ?origin:(List.nth_opt stored_origins 0) signature stored_name cells)}
           | _ -> C.malformed "fact")
          reader) in
  let definitions = List.fold_left (fun definitions (key, view) -> Names.add key view definitions) joined.definitions
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           let owner = C.read_option C.read_string reader in
           key, {owner; value = C.read_term reader}) reader) in
  let global_registrations = List.fold_left (fun registrations registration -> Registrations.add registration registrations)
      joined.global_registrations
      (C.read_list (C.read_pair Registry_codec.read_attribute C.read_thm) reader) in
  let bundles = List.fold_left (fun bundles (key, entry) -> Names.add key entry bundles) joined.bundles
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           let context = match C.read_int reader with
             | 0 -> Global
             | 1 -> Locale (C.read_string reader)
             | 2 -> Proof
             | _ -> C.malformed "bundle context" in
           let items = C.read_list (fun reader -> match C.read_int reader with
               | 0 ->
                   let attributes = C.read_list Registry_codec.read_attribute reader in
                   let theorems = C.read_list C.read_thm reader in
                   Registration {attributes; theorems; origin = if C.read_bool reader then Written else Transported}
               | 1 -> Syntax (Registry_codec.read_mixfix reader)
               | _ -> C.malformed "bundle item") reader in
           key, {context; items; origins = C.read_list C.read_range reader}) reader) in
  let instance_reductions = List.fold_left (fun reductions (key, reduction) -> Names.add key reduction reductions)
      joined.instance_reductions
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           let instance_name = C.read_ident reader in
           let instance_constant = C.read_term reader in
           let operation_constants = C.read_list C.read_term reader in
           let computation_equations = C.read_list C.read_thm reader in
           key, {instance_name; instance_constant; operation_constants; computation_equations;
                 declaration_origin = C.read_option C.read_range reader}) reader) in
  let classes = List.fold_left (fun classes (key, class_) -> Names.add key class_ classes) joined.classes
      (C.read_list (C.read_pair C.read_string Registry_codec.read_type_class) reader) in
  let quotients = List.fold_left (fun quotients (key, quotient) -> Names.add key quotient quotients) joined.quotients
      (C.read_list (C.read_pair C.read_string Registry_codec.read_quotient) reader) in
  let interpretations = C.read_list read_interpretation reader @ joined.interpretations in
  let crossed = List.fold_left (fun crossed element -> Crossed.add element crossed) joined.crossed
      (C.read_list (fun reader ->
           let prefix = C.read_string reader in
           let owner = C.read_string reader in
           let attribute = Registry_codec.read_attribute reader in
           prefix, owner, (attribute, C.read_thm reader)) reader) in
  let cell reader = C.read_shared cells (fun reader -> Deferred.ready (Registry_codec.read_fact_value reader)) reader in
  let templates owner reader = C.read_list (fun reader ->
      let key = C.read_string reader in
      key, match C.read_int reader with
      | 0 ->
          C.read_list (fun reader ->
              let value = cell reader in
              let local = cell reader in
              let pristine = C.read_term reader in
              {value; local; pristine; opened = cell reader; may_have_annotations = true}) reader
      | 1 ->
          let fact = C.read_string reader in
          let pristine = C.read_list C.read_term reader in
          let transported = match Hashtbl.find_opt awaited fact with
            | Some transported when List.compare_lengths pristine transported.awaited_cells = 0
                                    && not (Hashtbl.mem received fact) -> transported
            | Some _ | None -> C.malformed "transported template" in
          Hashtbl.replace received fact owner;
          let slot = transported.awaited_slot in
          List.mapi (fun index (value, pristine) ->
              {value; pristine;
               local = awaiting slot (fun transported -> Option.get transported.restored_derived.(index).local_form);
               opened = awaiting slot (fun transported -> transported.restored_derived.(index).opened_form);
               may_have_annotations = true})
            (List.combine transported.awaited_cells pristine)
      | _ -> C.malformed "locale fact") reader in
  let registrations reader = C.read_list (C.read_pair Registry_codec.read_attribute C.read_thm) reader in
  let add_templates = List.fold_left (fun templates (key, entry) -> Names.add key entry templates) in
  let add_registrations = List.fold_left (fun registrations registration -> Registrations.add registration registrations) in
  let locales = List.fold_left (fun locales (key, entry) -> Names.add key entry locales) joined.locales
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           key, match C.read_int reader with
           | 0 ->
               let specification = read_locale reader in
               let templates = add_templates Names.empty (templates key reader) in
               {specification; templates; registrations = add_registrations Registrations.empty (registrations reader)}
           | 1 ->
               let old = match Names.find_opt key joined.locales with
                 | Some old -> old
                 | None -> C.malformed "a locale its imports do not declare" in
               let templates = add_templates old.templates (templates key reader) in
               {old with templates; registrations = add_registrations old.registrations (registrations reader)}
           | _ -> C.malformed "locale") reader) in
  (* What a fact recorded by its transport stands for, now that the
     interpretation and the source's templates are read, found as its writer
     found them; a template it is lies in the interpretation's target. *)
  let facts = Hashtbl.fold (fun key transported facts ->
      let named (interpretation : interpretation) = Ident.equal interpretation.prefix transported.awaited_prefix in
      let through = match List.find_opt named interpretations with
        | Some through -> through
        | None ->
            match List.find_opt named joined.ancestral with
            | Some through -> through
            | None -> C.malformed "a transported fact's interpretation" in
      let short = transported.awaited_short in
      let templates = match Option.bind (Names.find_opt through.source locales) (fun entry ->
          Names.find_opt (Ident.to_string short) entry.templates) with
        | Some templates when List.compare_lengths templates transported.awaited_cells = 0 -> templates
        | Some _ | None -> C.malformed "a transported fact's source" in
      if Option.exists (fun owner -> not (Names.mem owner locales)) through.target
      || Option.exists (fun owner -> through.target <> Some owner) (Hashtbl.find_opt received key) then
        C.malformed "a transported fact's target";
      let forms = transport_values locales through short templates in
      Atomic.set transported.awaited_slot
        (Some {restored_values = Array.of_list forms.result_values; restored_derived = Array.of_list forms.result_derived});
      let stored = Names.find key facts in
      Names.add key {stored with derivation = Some (Transport {through; short; sources = templates})} facts)
      awaited facts in
  let macros = List.fold_left (fun macros (key, macro) -> Names.add key macro macros) joined.macros
      (C.read_list (fun reader ->
           let key = C.read_string reader in
           let macro_name = C.read_ident reader in
           let macro_script = match Proof_script.parse (C.read_range reader) with
             | Ok script -> script
             | Error _ -> C.malformed "proof method script" in
           let macro_origin = C.read_option C.read_range reader in
           (* The theory it was defined in, in the signature it had. *)
           let signature = C.stage reader (C.read_int reader) in
           key, {macro_name; macro_script; macro_origin; macro_definition = read_delta reader ~signature joined}) reader) in
  let count = C.read_int reader in
  let journal = count, C.read_list Documentation.read_entity reader in
  let documentation = List.fold_left (fun documentation (entity, value) -> Entities.add entity value documentation)
      joined.documentation
      (C.read_list (C.read_pair Documentation.read_entity Documentation.read) reader) in
  let keywords = List.fold_left (fun keywords (entity, keyword) -> Entities.add entity keyword keywords) joined.keywords
      (C.read_list (C.read_pair Documentation.read_entity C.read_string) reader) in
  {joined with state = Environment.snapshot environment; scope; facts; definitions; global_registrations; bundles;
               instance_reductions; classes; quotients; interpretations; crossed; locales; macros; journal; documentation;
               keywords; exported = Atomic.make None}

let read_image reader joined = read_delta reader ~signature:(C.signature reader) joined

let export_view joined =
  let strip entry = {entry with templates = Names.empty; registrations = Registrations.empty} in
  let view = {joined with state = Environment.difference joined.state joined.state; facts = Names.empty;
                          locales = Names.map_shared strip joined.locales; definitions = Names.empty;
                          bundles = Names.empty; macros = Names.empty; instance_reductions = Names.empty;
                          global_registrations = Registrations.empty; crossed = Crossed.empty;
                          documentation = Entities.empty; keywords = Entities.empty; exported = Atomic.make None} in
  {view with joined = Some view}

(* Whether two theories hold alike tables, or else the first that differs:
   [methods] says whether their proof methods are alike. *)
let alike ~methods mine read =
  let keys table = List.map fst (Names.bindings table) in
  let entity_keys table = List.map fst (Entities.bindings table) in
  let same_thm a b = Syntax.compare_thm a b = 0 in
  let registrations table = List.map snd (Registrations.elements table) in
  let checks = [
    "proof methods", methods mine.macros read.macros;
    "registrations", Environment.same_registrations mine.state read.state;
    "facts", List.equal (fun (key, (a : stored)) (key', (b : stored)) ->
        String.equal key key' && Ident.equal a.stored_name b.stored_name
        && List.compare_lengths a.cells b.cells = 0
        && (match a.derivation, b.derivation with
            | Some (Distinctness x), Some (Distinctness y) -> Ident.equal x y
            | Some (Distinctness _), _ | _, Some (Distinctness _) -> false
            | (Some (Transport _) | None), (Some (Transport _) | None) -> true))
        (Names.bindings mine.facts) (Names.bindings read.facts);
    "definitions", List.equal (fun (key, a) (key', b) ->
        String.equal key key' && a.owner = b.owner && Kernel.alpha_equal a.value b.value)
        (Names.bindings mine.definitions) (Names.bindings read.definitions);
    "attribute registrations", List.equal same_thm (registrations mine.global_registrations)
      (registrations read.global_registrations);
    "bundles", List.equal String.equal (keys mine.bundles) (keys read.bundles);
    "instance reductions", List.equal String.equal (keys mine.instance_reductions) (keys read.instance_reductions);
    "classes", List.equal String.equal (keys mine.classes) (keys read.classes);
    "quotients", List.equal String.equal (keys mine.quotients) (keys read.quotients);
    "interpretations", List.equal (fun (a : interpretation) (b : interpretation) ->
        Ident.equal a.prefix b.prefix && String.equal a.source b.source && a.target = b.target)
        mine.interpretations read.interpretations;
    "crossed registrations", Crossed.cardinal mine.crossed = Crossed.cardinal read.crossed;
    "locales", List.equal (fun (key, a) (key', b) ->
        String.equal key key' && List.equal String.equal (keys a.templates) (keys b.templates)
        && List.equal same_thm (registrations a.registrations) (registrations b.registrations))
        (Names.bindings mine.locales) (Names.bindings read.locales);
    "documentation", List.equal ( = ) (entity_keys mine.documentation) (entity_keys read.documentation);
    "keywords", List.equal ( = ) (entity_keys mine.keywords) (entity_keys read.keywords);
  ] in
  match List.find_opt (fun (_, alike) -> not alike) checks with
  | None -> Ok ()
  | Some (what, _) -> Error what

let exported_alike theory ~view rebuilt =
  (* The theory's own declarations as its importers take them, once. *)
  alike ~methods:(fun mine read -> Names.is_empty mine && Names.is_empty read)
    (List.hd (exports theory)) (own {rebuilt with joined = Some view})

let join_alike (made : t) (real : t) =
  let keys table = List.map fst (Names.bindings table) in
  let edges = List.equal (fun (a : interpretation) (b : interpretation) ->
      Ident.equal a.prefix b.prefix && String.equal a.source b.source && a.target = b.target) in
  match Environment.whole_difference made.state real.state with
  | Some what -> Error ("what stays whole: " ^ what)
  | None ->
      match alike ~methods:(fun mine read -> List.equal String.equal (keys mine) (keys read)) made real with
      | Error _ as differing -> differing
      | Ok () ->
          let checks = [
            "sublocale edges", edges made.ancestral real.ancestral;
            "imports", List.equal (fun (name, exports) (name', exports') ->
                String.equal name name'
                && List.equal (fun (a : t) (b : t) -> Theory_name.to_string a.name = Theory_name.to_string b.name)
                  exports exports') made.imported real.imported;
            "ancestors", List.equal (fun a b -> String.equal a.ancestor_key b.ancestor_key) made.ancestors real.ancestors;
          ] in
          match List.find_opt (fun (_, alike) -> not alike) checks with
          | None -> Ok ()
          | Some (what, _) -> Error what

type bundle_scope = Global_bundle | Locale_bundle of Ident.t | Proof_bundle
type bundle_info = {
  bundle_name : Ident.t;
  bundle_scope : bundle_scope;
  registrations : (Attribute.t list * Kernel.thm list) list;
  notations : Ident.t list;
  notation_declarations : Mixfix.t list;
  bundle_origins : Source.range list;
}

let bundle_names theory = Names.bindings theory.bundles |> List.filter_map (fun (name, entry) ->
    match entry.context with
    | Locale owner when theory.target <> Some owner -> None
    | Global | Locale _ | Proof -> Some (Ident.of_string name))

let bundle_notations_of bundles =
  Names.fold (fun _ entry found ->
      List.fold_left (fun found -> function Syntax notation -> notation :: found | Registration _ -> found) found entry.items)
    bundles []

let bundle_notations theory = bundle_notations_of theory.bundles

let find_bundle theory name =
  match Namespace.resolve theory.scope ~exists:(fun key -> Names.mem key theory.bundles) name with
  | None -> None
  | Some name ->
      let entry = Names.find (Ident.to_string name) theory.bundles in
      let scope, items = match entry.context with
        | Global -> Global_bundle, entry.items
        | Proof -> Proof_bundle, entry.items
        | Locale owner ->
            let items = if theory.target = Some owner then
                map_bundle_theorems (Locale.localise (Names.find owner theory.locales).specification) entry.items else entry.items in
            Locale_bundle (Ident.of_string owner), items in
      Some {bundle_name = name; bundle_scope = scope; bundle_origins = entry.origins;
        registrations = List.filter_map (function Registration {attributes; theorems; _} -> Some (attributes, theorems) | Syntax _ -> None) items;
        notations = List.filter_map (function Syntax notation -> Some notation.Mixfix.name | Registration _ -> None) items;
        notation_declarations = List.filter_map (function Syntax notation -> Some notation | Registration _ -> None) items}

let declared_by theory entity keyword =
  {theory with keywords = Entities.add entity keyword theory.keywords}

let keyword theory entity = Entities.find_opt entity theory.keywords

let document theory entity documentation =
  match Entities.find_opt entity theory.documentation with
  | Some previous when Documentation.equal previous documentation -> theory
  | _ -> {theory with documentation = Entities.add entity documentation theory.documentation}

(* A fact an interpretation transported has no documentation of its own: it
   is the source locale's fact, whose documentation it shares. *)
let rec documentation_in documents interpretations (entity : Documentation.entity) =
  match Entities.find_opt entity documents with
  | Some documentation -> Some documentation
  | None when entity.kind = Fact ->
      Option.bind (reserving_in interpretations entity.name) (fun interpretation ->
          let components = Ident.components entity.name in
          let inner = List.filteri (fun index _ -> index >= List.length (Ident.components interpretation.prefix)) components in
          documentation_in documents interpretations
            {entity with name = Ident.make (Ident.components (Ident.of_string interpretation.source) @ inner)})
  | None -> None

let documentation theory = documentation_in theory.documentation (propagation_edges theory)

let hidden_documentation theory (entity : Documentation.entity) =
  match entity.kind with
  | Class | Type | Constant ->
      let key = Ident.to_string entity.name in
      let documents (_, table) = List.exists (fun other -> Documentation.compare_entity other entity = 0)
          (Option.value ~default:[] (Names.find_opt key table)) in
      (match nearest_owners theory (List.filter documents (hidden_symbols documented_symbols theory key)) with
       | [] -> None
       | ((ancestor : ancestor), _) :: _ ->
           (* As the walk reaches the theory: another view of the same check
              may place the documentation elsewhere. *)
           let declared = Option.fold ~none:ancestor.ancestor_declared ~some:snd
               (Hashtbl.find_opt (nearest theory) ancestor.ancestor_key) in
           documentation declared entity)
  | Theory | Fact | Notation | Bundle | Locale | Interpretation | Module | Method | Mapping | Derivation
  | Registration | Reflection | Rule_set -> None

module Presentation = struct
  type theory = t

  type t = {
    name : Theory_name.t;
    signature : Kernel.Signature.t;
    syntax : Syntax_context.t;
    scope : Namespace.t;
    facts : stored Names.t;
    documents : Documentation.t Entities.t;
    interpretations : interpretation list;
    keywords : string Entities.t;
    bundles : bundle_entry Names.t;
    rule_sets : (Ident.t * Kernel.thm list) list;
  }

  let of_theory (theory : theory) =
    {name = theory.name; signature = signature theory; syntax = syntax theory;
     scope = theory.scope; facts = theory.facts; documents = theory.documentation;
     interpretations = propagation_edges theory; keywords = theory.keywords;
     bundles = theory.bundles; rule_sets = theory.state.rule_sets}

  let only_facts keep view =
    let facts = Names.filter (fun name _ -> keep (Ident.of_string name)) view.facts in
    if facts == view.facts then view else {view with facts}

  let with_facts_of view other =
    let facts = Names.union (fun _ kept _ -> Some kept) view.facts other.facts in
    if facts == view.facts then view else {view with facts}

  let name view = view.name
  let signature view = view.signature
  let syntax view = view.syntax
  let scope view = view.scope
  let find_fact view = find_fact_in view.facts
  let keyword view entity = Entities.find_opt entity view.keywords
  let documentation view = documentation_in view.documents view.interpretations
  let bundle_notations view = bundle_notations_of view.bundles
  let is_rule_set_name view name = List.mem_assoc name view.rule_sets
  let rule_sets view = rule_sets_of view.rule_sets
end

let transported theory (entity : Documentation.entity) =
  entity.kind = Fact && Option.is_some (reserving theory entity.name)

(* The notation names in the last scopes that documentation references were
   resolved against: every reference of a theory's documentation asks for
   them again. *)
let resolution_notations = Domain.DLS.new_key (fun () -> [])

let resolve_entities theory kind name =
  let signature = signature theory in
  let syntax = syntax theory in
  (* Each command's references are resolved in the scope it left. *)
  let notations = lazy (
    let known = Domain.DLS.get resolution_notations in
    match List.find_map (fun entry -> Ephemeron.K2.query entry theory.scope syntax.notation) known with
    | Some names -> names
    | None ->
        let names = Hashtbl.create 256 in
        List.iter (fun notation -> Hashtbl.replace names (Ident.to_string notation.Mixfix.name) ())
          (Notation.mixfixes (Notation.in_scope theory.scope syntax.notation));
        Domain.DLS.set resolution_notations
          (Ephemeron.K2.make theory.scope syntax.notation names :: List.filteri (fun index _ -> index < 3) known);
        names) in
  let documented kind key = Entities.mem {kind; name = Ident.of_string key} theory.documentation in
  let exists (kind : Documentation.kind) key = match kind with
    | Constant -> Option.is_some (Kernel.constant_symbol_opt signature key) || Term_alias.mem key syntax.aliases
    | Type -> Type_alias.mem key syntax.type_aliases || Option.is_some (Kernel.type_arity_opt signature key)
    | Class -> Names.mem key theory.classes
    | Fact -> Names.mem key theory.facts
    | Notation -> Hashtbl.mem (Lazy.force notations) key || Pattern_alias.mem key syntax.patterns
    | Bundle -> Names.mem key theory.bundles
    | Locale -> Names.mem key theory.locales
    | Interpretation -> List.exists (fun (interpretation : interpretation) -> Ident.to_string interpretation.prefix = key)
                          theory.interpretations
    | Theory -> key = Theory_name.to_string theory.name || documented Theory key
    | Module -> documented kind key
    | Method -> documented kind key || Names.mem key theory.macros
    | Mapping -> Option.is_some (Target_mapping_registry.find theory.state.target_mappings (Ident.of_string key))
    | Derivation | Registration -> Option.is_some (Derivation_registry.find theory.state.syntax.derivations (Ident.of_string key))
    | Reflection -> Option.is_some (Reflection_registry.find theory.state.reflections (Ident.of_string key))
    | Rule_set -> Option.is_some (Environment.rule_set theory.state (Ident.of_string key)) in
  let kinds : Documentation.kind list = match kind with
    | Some kind -> [kind]
    | None -> [Theory; Constant; Type; Class; Fact; Notation; Bundle; Locale; Interpretation; Module; Method; Mapping; Derivation; Reflection;
               Rule_set] in
  let found_in theory = List.filter_map (fun (kind : Documentation.kind) ->
      let exists key = try exists kind key with Refusal.Refused _ -> false in
      (* A fact is found as a proof finds it, through the declaration its
         first component names, as [eq.reflects] is. A name that is no fact
         is passed over without the diagnostic {!fact} would build, which
         walks every hidden theory's facts. *)
      if kind = Documentation.Fact then
        (match resolve_fact theory name with
         | Some (fact : fact) -> Some {Documentation.kind; name = fact.name}
         | None | (exception Refusal.Refused _) -> None)
      else
        match (try Namespace.resolve theory.scope ~exists name with Refusal.Refused _ -> None) with
        | Some name -> Some {Documentation.kind; name}
        | None -> None) kinds in
  (* A name of any kind found without the prelude shadows the prelude's,
     as it would were both of one kind. *)
  let found = match found_in {theory with scope = Namespace.explicit theory.scope} with
    | [] -> found_in theory
    | found -> found in
  (* A class is also the type of its dictionaries; the name means the class. *)
  List.filter (fun (entity : Documentation.entity) -> entity.kind <> Type || not (List.exists (fun (other : Documentation.entity) ->
      other.kind = Class && Ident.to_string other.name = Ident.to_string entity.name) found)) found

(* Idle workers must not pin the last request through recomputable caches. *)
let () = Domain_cache.register (fun () ->
    Kernel.forget_caches ();
    Domain.DLS.set syntaxes (ref []);
    Domain.DLS.set reached_ancestry None;
    Domain.DLS.set imported_entity_table None;
    Domain.DLS.set resolution_notations [];
    Domain.DLS.set inherited_alias_cache (None);
    Domain.DLS.set hidden_support_key (None);
    Domain.DLS.set joined_ancestry (None);
    Domain.DLS.set hidden_laws_key None;
    Domain.DLS.set support_simplifier None;
    Domain.DLS.set support_reasoner None;
    Domain.DLS.set support_classes None;
    Domain.DLS.set hidden_ancestry None;
    Domain.DLS.set hidden_by_name_key None;
    Domain.DLS.set own_conclusions None;
    Domain.DLS.set nearest_key None;
    Domain.DLS.set shown_key None;
    Array.iter (fun key -> Domain.DLS.set key None) registered_keys)
