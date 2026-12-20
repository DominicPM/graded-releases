[@@@warning "+4"]

open Kernel
open Syntax
type narrowing = Exact | Mask
type request = Native_mapping_spec.request = {backend : string; containers : int list; origin : Source.range option}
type target = {backend : string; storage_bits : int; narrowing : narrowing; origin : Source.range option}
type evidence = Native_natural_model.evidence = {fact : Ident.t; theorem : thm; origin : Source.range option}
type entry = {name : Ident.t; source_type : simple_type; width : int; encode : term; decode : term;
              model : Native_natural_model.t; certificate : evidence; width_equality : thm;
              representation_definition : thm; representation_laws : thm;
              requests : request list; origin : Source.range option}
type family = {family_name : Ident.t; schematic_type : simple_type; dictionaries : term list;
               schematic_width : term; schematic_encode : term; schematic_decode : term;
               family_model : Native_natural_model.t; family_certificate : evidence;
               family_requests : request list; family_origin : Source.range option}
let refuse message = Refusal.refuse ("native mapping: " ^ message)
let width_numeral ?control width =
  let control = Search_control.resolve control in
  if width < 1 || width > 4096 then refuse "logical width must be between 1 and 4096";
  let result = ref zero_term in
  for _ = 1 to width do Search_control.step control; result := make_successor !result done;
  !result
let narrowing ~width ~storage_bits = if width = storage_bits then Exact else Mask
let validate_requests control ?width requests =
  if requests = [] then refuse "a package requires at least one target storage request";
  let backends = ref [] in
  List.iter (fun (request : request) ->
      Search_control.step control;
      if request.backend = "" || String.length request.backend > 200 || List.mem request.backend !backends then
        refuse "target backend identifiers must be nonempty and distinct";
      backends := request.backend :: !backends;
      if request.containers = [] || List.length request.containers > 64 then
        refuse "a target storage request lists between 1 and 64 containers";
      ignore (List.fold_left (fun previous bits ->
          if bits < 1 || bits > 4096 then refuse "target containers must be between 1 and 4096 bits";
          if bits <= previous then refuse "target containers must be listed once each, in strictly ascending order";
          bits) 0 request.containers);
      Option.iter (fun width ->
          if List.for_all (fun bits -> bits < width) request.containers then
            refuse (Printf.sprintf "logical width %d exceeds every container requested for backend %s"
                width request.backend)) width) requests
(* The certificate's arguments: the arithmetic model, the width and the two maps. *)
let certificate_arguments theorem =
  match snd (strip_applications (conclusion theorem)) with
  | [addition; powers; remainder; width; encode; decode] -> addition, powers, remainder, width, encode, decode
  | _ -> refuse "expected an arithmetic-model representation certificate"
let check_representation ?fixed control signature model ~certificate ~width ~encode ~decode =
  let addition, powers, remainder, source_width, source_encode, source_decode = certificate_arguments certificate in
  if not (List.equal alpha_equal [Native_natural_model.addition model; Native_natural_model.powers_of_two model;
      Native_natural_model.remainder model; width; encode; decode]
      [addition; powers; remainder; source_width; source_encode; source_decode]) then
    refuse "source certificate does not bind this actual source type, width, projection and abstraction";
  let definition, laws = Native_natural_model.expand ~control ?fixed signature certificate in
  let expected = Native_natural_model.representation model ~width ~encode ~decode in
  let expected = right_side (conclusion (Native_natural_model.beta_normalise ~control expected)) in
  if not (alpha_equal expected (conclusion laws)) then
    refuse "source model does not prove the actual range and both roundtrip laws";
  definition, laws
let validate ?control signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Native_natural_model.validate ~control signature entry.model;
  let width = width_numeral ~control entry.width in
  if not (Signature.admits_type signature entry.source_type) || type_variables entry.source_type <> [] then
    refuse "source type must be a ground nominal type in the current signature";
  let projection_type = make_function_type (entry.source_type, nat_type)
  and abstraction_type = make_function_type (nat_type, entry.source_type) in
  List.iter (fun (operation, expected) ->
      Search_control.step control;
      if not (Signature.admits_term signature operation && free_variables operation = []
              && term_type_variables operation = []
              && type_equal (type_of operation) expected) then
        refuse "projection or abstraction has foreign identity, free variables or the wrong actual type")
    [entry.encode, projection_type; entry.decode, abstraction_type];
  List.iter (fun theorem ->
      Search_control.step control;
      if not (Signature.admits signature theorem && context theorem = [] && hypotheses theorem = []) then
        refuse "source and width certificates must be closed checked theorems in the current signature")
    [entry.certificate.theorem; entry.width_equality; entry.representation_definition; entry.representation_laws];
  let source_width, counted = match as_equation (conclusion entry.width_equality) with
    Some matched -> matched
    | None -> refuse "width certificate must equate the actual source width to a successor numeral" in
  if not (type_equal (type_of source_width) nat_type && free_variables source_width = []
          && term_type_variables source_width = [] && term_equal counted width) then
    refuse "width certificate does not prove the requested static logical width";
  let definition, laws = check_representation control signature entry.model ~certificate:entry.certificate.theorem
      ~width:source_width ~encode:entry.encode ~decode:entry.decode in
  if not (compare_thm definition entry.representation_definition = 0 && compare_thm laws entry.representation_laws = 0) then
    refuse "source model does not prove the actual range and both roundtrip laws";
  validate_requests control ~width:entry.width entry.requests
let make ?control signature ~name ~source_type ~width ~encode ~decode ~model ~certificate ~width_equality ~requests ~origin =
  let representation_definition,representation_laws = Native_natural_model.expand ?control signature certificate.theorem in
  let entry = {name; source_type; width; encode; decode; model; certificate; width_equality;
    representation_definition;representation_laws; requests; origin} in
  validate ?control signature entry; entry
let admit ?control ~bound signature entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  validate ~control signature entry;
  Native_natural_model.admit ~control ~bound signature entry.model;
  Search_control.step control;
  if not (World.leq (type_support entry.source_type) bound
          && World.leq (term_support entry.encode) bound && World.leq (term_support entry.decode) bound) then
    refuse "source type, projection or abstraction exceeds the selected world or has unresolved identities";
  List.iter (fun theorem -> if not (World.leq (grade theorem) bound) then
      refuse "a source or width certificate exceeds the selected world or has unresolved identities")
    [entry.certificate.theorem; entry.width_equality; entry.representation_definition; entry.representation_laws]

(* A family's certificate quantifies its class dictionaries outermost, as a
   statement fixing constrained type variables does. *)
let specialised_certificate family =
  try Logic.specialise_list family.dictionaries family.family_certificate.theorem
  with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "a family certificate must quantify exactly the declared class dictionaries, outermost and in order"
let validate_family ?control signature family =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Native_natural_model.validate ~control signature family.family_model;
  let parameters = type_variables family.schematic_type in
  if not (Signature.admits_type signature family.schematic_type) || parameters = [] then
    refuse "a family's source type must be a nominal type of the current signature with type parameters";
  let within ty = List.for_all (fun variable -> List.exists (type_equal variable) parameters) (type_variables ty) in
  let rec distinct = function
    | [] -> true
    | variable :: rest -> not (List.exists (term_equal variable) rest) && distinct rest in
  if not (List.for_all (fun dictionary -> is_variable dictionary && within (type_of dictionary)) family.dictionaries
          && distinct family.dictionaries) then
    refuse "family dictionaries must be distinct variables at the source type's parameters";
  List.iter (fun (term, expected) ->
      Search_control.step control;
      if not (Signature.admits_term signature term && type_equal (type_of term) expected
              && List.for_all (fun variable -> List.exists (term_equal variable) family.dictionaries) (free_variables term)
              && List.for_all within (term_type_variables term)) then
        refuse "family width, projection or abstraction has foreign identity, other free variables or the wrong type")
    [family.schematic_width, nat_type;
     family.schematic_encode, make_function_type (family.schematic_type, nat_type);
     family.schematic_decode, make_function_type (nat_type, family.schematic_type)];
  let theorem = family.family_certificate.theorem in
  if not (Signature.admits signature theorem && context theorem = [] && hypotheses theorem = []
          && free_variables (conclusion theorem) = []) then
    refuse "a family certificate must be a closed checked theorem of the current signature";
  ignore (check_representation ~fixed:family.dictionaries control signature family.family_model
      ~certificate:(specialised_certificate family)
      ~width:family.schematic_width ~encode:family.schematic_encode ~decode:family.schematic_decode);
  validate_requests control family.family_requests
let make_family ?control signature ~name ~source_type ~dictionaries ~width ~encode ~decode ~model ~certificate ~requests ~origin =
  let family = {family_name = name; schematic_type = source_type; dictionaries; schematic_width = width;
                schematic_encode = encode; schematic_decode = decode; family_model = model;
                family_certificate = certificate; family_requests = requests; family_origin = origin} in
  validate_family ?control signature family; family
let admit_family ?control ~bound signature family =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  validate_family ~control signature family;
  Native_natural_model.admit ~control ~bound signature family.family_model;
  if not (World.leq (type_support family.schematic_type) bound && World.leq (grade family.family_certificate.theorem) bound
          && List.for_all (fun term -> World.leq (term_support term) bound)
              [family.schematic_width; family.schematic_encode; family.schematic_decode]) then
    refuse "family source type, maps or certificate exceed the selected world or have unresolved identities"
let family_name family = family.family_name
let family_type family = family.schematic_type
let family_dictionaries family = family.dictionaries
let family_width family = family.schematic_width
let family_encode family = family.schematic_encode
let family_decode family = family.schematic_decode
let family_model family = family.family_model
let family_certificate family = family.family_certificate
let family_requests family = family.family_requests
let family_origin family = family.family_origin
let instance family ~source_type =
  match type_match_opt family.schematic_type source_type [] with
  | Some substitution when type_equal (substitute_types substitution family.schematic_type) source_type
                           && type_variables source_type = [] ->
      Some (substitution, List.map (fun dictionary -> substitute_types substitution (type_of dictionary)) family.dictionaries)
  | Some _ | None -> None
let instance_width family ~source_type ~dictionaries =
  match instance family ~source_type with
  | None -> refuse "the source type is not a ground instance of the family's source type"
  | Some (substitution, expected) ->
      if not (List.length dictionaries = List.length expected
              && List.for_all2 (fun actual ty -> type_equal (type_of actual) ty && free_variables actual = []) dictionaries expected) then
        refuse "instance dictionaries must be closed terms of the family's class types at the actual source type";
      substitute (List.combine dictionaries (List.map (fun dictionary -> to_variable (instantiate substitution dictionary)) family.dictionaries))
        (instantiate substitution family.schematic_width)
let instantiate ?control signature family ~source_type ~dictionaries ~width ~width_equality =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  validate_family ~control signature family;
  let substitution = match instance family ~source_type with
    | Some (substitution, _) -> substitution
    | None -> refuse "the source type is not a ground instance of the family's source type" in
  ignore (instance_width family ~source_type ~dictionaries);
  let theorem = try Logic.specialise_list dictionaries (instantiate_type_variables substitution family.family_certificate.theorem)
    with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "the family certificate does not specialise to the instance dictionaries" in
  let _, _, _, _, encode, decode = certificate_arguments theorem in
  make ~control signature ~name:family.family_name ~source_type ~width ~encode ~decode ~model:family.family_model
    ~certificate:{family.family_certificate with theorem} ~width_equality ~requests:family.family_requests
    ~origin:family.family_origin
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
let relocated relocate = function
  | None -> None
  | Some source as original -> let source' = relocate source in if source == source' then original else Some source'
let map_requests control relocate requests =
  let mapped = List.map (fun (request : request) ->
      Search_control.step control;
      let origin = relocated relocate request.origin in
      if origin == request.origin then request else {request with origin}) requests in
  if List.for_all2 (fun a b -> a == b) mapped requests then requests else mapped
let map_entry_origins ?control relocate entry =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let origin = relocated relocate entry.origin and certificate_origin = relocated relocate entry.certificate.origin in
  let model = Native_natural_model.map_origins relocate entry.model in
  let requests = map_requests control relocate entry.requests in
  if origin == entry.origin && certificate_origin == entry.certificate.origin && requests == entry.requests && model == entry.model then entry
  else {entry with origin; model; certificate = {entry.certificate with origin = certificate_origin}; requests}
let map_family_origins ?control relocate family =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.step control;
  let origin = relocated relocate family.family_origin
  and certificate_origin = relocated relocate family.family_certificate.origin in
  let model = Native_natural_model.map_origins relocate family.family_model in
  let requests = map_requests control relocate family.family_requests in
  if origin == family.family_origin && certificate_origin == family.family_certificate.origin
     && requests == family.family_requests && model == family.family_model then family
  else {family with family_origin = origin; family_model = model; family_requests = requests;
                    family_certificate = {family.family_certificate with origin = certificate_origin}}
let request entry ~backend = List.find_opt (fun (request : request) -> request.backend = backend) entry.requests
let target ?(capacity = fun ~storage_bits -> Some storage_bits) entry ~backend =
  match request entry ~backend with
  | None -> refuse ("package " ^ Ident.to_string entry.name ^ " has no storage request for backend " ^ backend)
  | Some request ->
      match List.find_opt (fun storage_bits ->
          match capacity ~storage_bits with Some held -> entry.width <= held | None -> false) request.containers with
      | Some storage_bits ->
          {backend; storage_bits; narrowing = narrowing ~width:entry.width ~storage_bits; origin = request.origin}
      | None -> refuse (Printf.sprintf "no container requested for backend %s holds the logical width %d of %s"
          backend entry.width (Ident.to_string entry.name))
let admits_target entry (target : target) =
  match request entry ~backend:target.backend with
  | None -> false
  | Some request ->
      List.mem target.storage_bits request.containers && entry.width <= target.storage_bits
      && target.narrowing = narrowing ~width:entry.width ~storage_bits:target.storage_bits
      && Option.equal (fun left right -> Source.compare_range left right = 0) target.origin request.origin
let select ?control ?capacity ~bound signature ~backend entries =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let seen = ref Types.empty in
  List.map (fun entry ->
      Search_control.step control;
      admit ~control ~bound signature entry;
      let target = target ?capacity entry ~backend in
      (match Types.find_opt entry.source_type !seen with
       | None -> seen := Types.add entry.source_type entry.name !seen
       | Some previous -> refuse ("selected packages " ^ Ident.to_string previous ^ " and " ^ Ident.to_string entry.name ^
           " conflict for the same actual source type on backend " ^ backend));
      entry, target) entries
