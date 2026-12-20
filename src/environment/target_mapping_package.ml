[@@@warning "+4"]

open Kernel

type evidence = {label : string; theorem : thm; origin : Source.range option}
type description = {name : Ident.t; origin : Source.range option;
                    types : simple_type list; terms : term list; evidence : evidence list}
type context = {control : Search_control.t; signature : signature; bound : World.t option}
type 'a provider = {identity : 'a Stdlib.Type.Id.t; name : string; describe : 'a -> description;
                    validate : context -> 'a -> unit; same : Search_control.t -> 'a -> 'a -> bool;
                    map_origins : Search_control.t -> (Source.range -> Source.range) -> 'a -> 'a}
type t = Package : {provider : 'a provider; payload : 'a; description : description} -> t
let refuse message = Refusal.refuse ("target mapping package: " ^ message)
let provider ~name ~describe ~validate ~same ~map_origins =
  if String.trim name="" || String.length name>200 then invalid_arg "target mapping provider name must contain 1 to 200 characters";
  {identity=Stdlib.Type.Id.make ();name;describe;validate;same;map_origins}
let pack provider payload = Package {provider;payload;description=provider.describe payload}
let project (type a) (provider:a provider) (Package package) : a option =
  match Stdlib.Type.Id.provably_equal provider.identity package.provider.identity with
  | Some Stdlib.Type.Equal -> Some package.payload | None -> None
let provider_name (Package package) = package.provider.name
let description (Package package) = package.description
let same_source (left:description) (right:description) =
  left.name=right.name && List.equal type_equal left.types right.types && List.equal term_equal left.terms right.terms
  && List.equal (fun (a:evidence) b -> a.label=b.label && Syntax.compare_thm a.theorem b.theorem=0) left.evidence right.evidence
let same_origin = Option.equal (fun a b -> Source.compare_range a b=0)
let same_snapshot left right = same_source left right && same_origin left.origin right.origin
  && List.equal (fun (a:evidence) b -> same_origin a.origin b.origin) left.evidence right.evidence
let bounded control (description:description) =
  let nodes = ref 0 in
  let step depth = Search_control.step control; incr nodes;
    if depth>128 || !nodes>100_000 then raise (Search_control.Resource_limit "target mapping package exceeds 100000 nodes or depth 128") in
  let rec ty depth = function
    | Type_variable _ -> step depth
    | Type_application (_,arguments, _) -> step depth; List.iter (ty (depth+1)) arguments in
  let rec term depth = function
    | Variable { var_ty = kind; _ } | Constant (_,kind) -> step depth; ty (depth+1) kind
    | Application (a,b,_) -> step depth; term (depth+1) a; term (depth+1) b
    | Abstraction (a,b,_) -> step depth; term (depth+1) (var_term a); term (depth+1) b in
  step 0;
  if String.length (Ident.to_string description.name)>4096 then refuse "package name exceeds 4096 bytes";
  List.iter (ty 0) description.types; List.iter (term 0) description.terms;
  List.iter (fun item -> List.iter (term 0) (conclusion item.theorem::hypotheses item.theorem);
      List.iter (term 0) (Kernel.context item.theorem)) description.evidence
let check ?control ?bound signature (Package package) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let description = package.description and fresh = package.provider.describe package.payload in
  bounded control description; bounded control fresh;
  if not (same_snapshot description fresh) then refuse "description changed after packing";
  let allowed support = Option.fold ~none:true ~some:(fun bound -> World.leq support bound) bound in
  List.iter (fun ty -> Search_control.step control;
      if not (Signature.admits_type signature ty && allowed (type_support ty)) then refuse "foreign or unavailable source type") description.types;
  List.iter (fun term -> Search_control.step control;
      if not (Signature.admits_term signature term && free_variables term=[] && allowed (term_support term)) then
        refuse "foreign, open or unavailable source term") description.terms;
  List.iter (fun item -> Search_control.step control;
      if not (Signature.admits signature item.theorem && hypotheses item.theorem=[] && Kernel.context item.theorem=[]
              && allowed (grade item.theorem)) then refuse "foreign, open or unavailable source witness") description.evidence;
  package.provider.validate {control;signature;bound} package.payload;
  let after = package.provider.describe package.payload in
  bounded control after;
  if not (same_snapshot description after) then refuse "description changed during validation"
let check_bounds ?control package =
  let control = Search_control.resolve control in
  Search_control.observe control (fun () -> bounded control (description package))
let validate ?control signature package = check ?control signature package
let admit ?control ~bound signature package = check ?control ~bound signature package
let same ?control (Package left) (Package right) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  bounded control left.description; bounded control right.description;
  match Stdlib.Type.Id.provably_equal left.provider.identity right.provider.identity with
  | Some Stdlib.Type.Equal -> same_source left.description right.description && left.provider.same control left.payload right.payload
  | None -> false
let map_origins ?control relocate (Package package) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  bounded control package.description;
  let payload = package.provider.map_origins control relocate package.payload in
  let mapped = pack package.provider payload in
  bounded control (description mapped);
  if not (same_source package.description (description mapped)
          && package.provider.same control package.payload payload) then
    refuse "relocation changed source identities or provider semantics";
  if same_snapshot package.description (description mapped) && package.payload == payload
  then Package package else mapped
