[@@@warning "+4"]

open Graded
open Kernel
open Syntax
type subject = Representation of simple_type | Operation of term | Presentation of simple_type
type origins = {declaration : Source.range option; selection : Source.range option}
type evidence = {label : string; theorem : thm; origin : Source.range option}
type protection = {types : simple_type list; terms : term list}
type context = {control : Search_control.t; theory : Theory.t; world : World.t;
                original_selection : Source_selection.t option}
let context ?control ?(world=World.intuitionistic) ?original_selection theory =
  {control=Search_control.resolve control;theory;world;original_selection}
type 'a provider = {identity : 'a Stdlib.Type.Id.t; name : string; subject : 'a -> subject;
                    validate : context -> 'a -> (unit,Problem.t list) result;
                    evidence : 'a -> evidence list; protection : 'a -> protection;
                    metadata : 'a -> Graded_wire.Json.t}
(* [checked] records the last request control, theory and world an entry
   was validated against. A payload is immutable, so a repeated validation
   of the same unchanged entry against the same inputs within one request,
   as each stage of an export asks for, has the same outcome: it compares
   the snapshots again but neither repeats the provider's admission nor
   charges again for what the entry retains. A new request validates and
   charges for it afresh. *)
type t = Entry : {provider : 'a provider; payload : 'a; origins : origins;
                  subject : subject; evidence : evidence list; protection : protection;
                  checked : (Search_control.t * Theory.t * World.t) option Atomic.t} -> t
let provider_with_metadata ~name ~subject ~validate ~evidence ~protection ~metadata =
  if String.trim name="" || String.length name>200 then invalid_arg "mapping provider name must contain 1 to 200 characters";
  {identity=Stdlib.Type.Id.make ();name;subject;validate;evidence;protection;metadata}
let provider ~name ~subject ~validate ~evidence ~protection =
  provider_with_metadata ~name ~subject ~validate ~evidence ~protection ~metadata:(fun _ -> Graded_wire.Json.Null)
let pack ?declaration ?selection provider payload =
  let subject = provider.subject payload and evidence = provider.evidence payload in
  let extra = provider.protection payload in
  let protection = match subject with
    | Representation ty -> {extra with types=ty::extra.types}
    | Operation term -> {extra with terms=term::extra.terms}
    | Presentation _ -> extra in
  Entry {provider;payload;origins={declaration;selection};subject;evidence;protection;checked=Atomic.make None}
let project (type a) (provider:a provider) (Entry entry) : a option =
  match Stdlib.Type.Id.provably_equal provider.identity entry.provider.identity with
  | Some Stdlib.Type.Equal -> Some entry.payload | None -> None
let provider_name (Entry entry) = entry.provider.name
let subject (Entry entry) = entry.subject
let origins (Entry entry) = entry.origins
let evidence (Entry entry) = entry.evidence
let protection (Entry entry) = entry.protection
let metadata (Entry entry) = entry.provider.metadata entry.payload
(* Entries of different kinds differ. *)
let same_subject left right = match left,right with
  | Representation left,Representation right | Presentation left,Presentation right -> type_equal left right
  | Operation left,Operation right -> term_equal left right
  | (Representation _ | Operation _ | Presentation _),_ -> false
let same_origin = Option.equal (fun left right -> Source.compare_range left right=0)
let same_evidence left right = left.label=right.label && compare_thm left.theorem right.theorem=0
  && same_origin left.origin right.origin
let same_protection left right = List.equal type_equal left.types right.types && List.equal term_equal left.terms right.terms
let bounded control entries =
  List.iter (fun entry ->
      let protected = protection entry in
      let types, terms = match subject entry with
        | Representation kind | Presentation kind -> [kind], []
        | Operation value -> [], [value] in
      Retained_size.charge control ~types:(types @ protected.types) (terms @ protected.terms);
      Retained_size.charge_theorems control (List.map (fun (item : evidence) -> item.theorem) (evidence entry)))
    entries
let check_bounds ?control entry =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> bounded control [entry])
let validate context entry =
  Search_control.observe context.control @@ fun () ->
  let Entry current = entry in
  let unchanged other = same_subject (subject entry) (subject other)
    && List.equal same_evidence (evidence entry) (evidence other)
    && same_protection (protection entry) (protection other) in
  let refreshed = pack current.provider current.payload in
  let same (control, theory, world) =
    control == context.control && theory == context.theory && World.equal world context.world in
  if Option.fold ~none:false ~some:same (Atomic.get current.checked) && unchanged refreshed then
    (Search_control.step context.control; Ok ()) else
  let signature = Theory.signature context.theory and bound = context.world in
  let site = origins entry in
  let primary = match site.selection with Some _ as source -> source | None -> site.declaration in
  let errors = ref [] in
  let refuse ?source message = errors := Problem.make ?primary:(match source with Some _ -> source | None -> primary)
      Problem.MappingEvidence (provider_name entry ^ ": " ^ message) :: !errors in
  let check_type ty =
    Search_control.step context.control;
    if not (Signature.admits_type signature ty && World.leq (type_support ty) bound) then
      refuse "source type is foreign or unavailable in the selected world" in
  let check_term term =
    Search_control.step context.control;
    if not (Signature.admits_term signature term && free_variables term=[] && World.leq (term_support term) bound) then
      refuse "source term is foreign, open or unavailable in the selected world" in
  bounded context.control [entry;refreshed];
  if not (unchanged refreshed) then
    refuse "provider subject, witnesses or protections changed after packing";
  (match subject entry with Representation ty | Presentation ty -> check_type ty | Operation term -> check_term term);
  let protected = protection entry in
  List.iter check_type protected.types; List.iter check_term protected.terms;
  List.iter (fun (item:evidence) ->
      Search_control.step context.control;
      if not (Signature.admits signature item.theorem && hypotheses item.theorem=[] && Kernel.context item.theorem=[]
              && World.leq (grade item.theorem) bound) then
        refuse ?source:item.origin ("retained witness " ^ item.label ^ " is foreign, open or exceeds the selected world")) (evidence entry);
  if !errors<>[] then Error (List.rev !errors) else
  match current.provider.validate context current.payload with
  | Error problems -> Error problems
  | Ok () ->
      let after = pack current.provider current.payload in
      bounded context.control [after];
      if unchanged after then
        (Atomic.set current.checked (Some (context.control, context.theory, context.world)); Ok ())
      else Error [Problem.make ?primary Problem.MappingEvidence
          (provider_name entry ^ ": provider subject, witnesses or protections changed during validation")]
type family = {family_name : string; label : string; pattern : simple_type; family_origins : origins;
               check : context -> (unit, Problem.t list) result;
               instance : context -> contexts:Theory.t list -> simple_type -> (t, Problem.t list) result;
               measure : (term * term) option}
let family ?declaration ?selection ?measure ~name ~label ~pattern ~validate ~instantiate () =
  if String.trim name="" || String.length name>200 then invalid_arg "mapping family provider name must contain 1 to 200 characters";
  Option.iter (fun (dictionary, value) ->
      if not (is_variable dictionary) || not (type_equal (type_of value) Syntax.nat_type)
         || List.exists (fun free -> not (term_equal free dictionary)) (free_variables value) then
        invalid_arg "a family measure is a natural term whose only free variable is its dictionary") measure;
  {family_name=name;label;pattern;family_origins={declaration;selection};check=validate;instance=instantiate;measure}
let family_measure family = family.measure
let family_provider_name family = family.family_name
let family_label family = family.label
let family_pattern family = family.pattern
let family_origins family = family.family_origins
let matches family ty = Option.is_some (type_match_opt family.pattern ty [])
let covers family ty = type_variables ty = [] && matches family ty
let validate_family context family =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  if not (Signature.admits_type (Theory.signature context.theory) family.pattern) then
    Error [Problem.make ?primary:(match family.family_origins.selection with Some _ as source -> source
        | None -> family.family_origins.declaration) Problem.MappingEvidence
        (family.family_name ^ ": family source type is foreign to the current signature")]
  else family.check context
let instantiate_family context ~contexts family ty =
  Search_control.observe context.control @@ fun () ->
  Search_control.step context.control;
  match family.instance context ~contexts ty with
  | Error problems -> Error problems
  | Ok entry ->
      (* A family instance must represent the expected type. *)
      match subject entry with
      | Representation actual when type_equal actual ty ->
          Result.map (fun () -> entry) (validate context entry)
      | Representation _ | Operation _ | Presentation _ -> Error [Problem.make ?primary:family.family_origins.declaration Problem.MappingEvidence
          (family.family_name ^ ": a family instance must represent exactly the requested source type")]
