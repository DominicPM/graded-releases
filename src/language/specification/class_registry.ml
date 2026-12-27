[@@@warning "+4"]

(** The class package's metadata, which parsing, printing and the other
    declaration packages read. Only the class package constructs entries; the
    elaborator and the printer read them, through the one resolver they share. *)

open Kernel

type t = {
  name : Ident.t;
  parameter : simple_type;
  ty : simple_type;
  superclasses : (Ident.t * Ident.t) list;
  methods : Ident.t list;
}

type instance = { name : Ident.t; type_class : Ident.t; head : string option; ty : simple_type; unfoldings : thm list }

let make ~name ~parameter ~ty ~superclasses ~methods =
  let internal message = invalid_arg ("internal: class registry: " ^ Ident.to_string name ^ " " ^ message) in
  if not (is_type_variable parameter) then internal "has a parameter that is not a type variable";
  (* Only a type constructor applied to the parameter is a class type. *)
  (match[@warning "-4"] ty with
   | Type_application (_, [ argument ], _) when type_equal argument parameter -> ()
   | _ -> internal "is not a type constructor applied to its parameter");
  let distinct names =
    let names = List.map Ident.to_string names in
    List.length (List.sort_uniq String.compare names) = List.length names in
  if not (distinct (List.map fst superclasses)) then internal "names a superclass twice";
  if not (distinct (List.map snd superclasses)) then internal "names a superclass coercion twice";
  if not (distinct methods) then internal "names a method twice";
  { name; parameter; ty; superclasses; methods }

module Names = Shared_map.Make (String)

(** [by_instance] holds the instances visible here; [known] every instance
    declared anywhere in the loaded ancestry, visible or not. Coherence is a
    property of that whole ancestry: one class and head has one instance even
    when a private import hides it. *)
type state = {
  by_name : t Names.t;
  by_instance : instance Names.t;
  known : instance Names.t;
  by_constant : Ident.t list Names.t;
}

let empty = { by_name = Names.empty; by_instance = Names.empty; known = Names.empty; by_constant = Names.empty }

let classes (state : state) =
  Names.bindings state.by_name |> List.map (fun (name, class_) -> (Ident.of_string name, class_))

let find (state : state) name = Names.find_opt (Ident.to_string name) state.by_name

let find_spelt (state : state) spelling = Names.find_opt spelling state.by_name

let type_class state name =
  match find state name with
  | Some class_ -> class_
  | None -> Refusal.refuse ("no class " ^ Ident.to_string name)

(** Constructor instances have one canonical dictionary per class and head.
    Generic conversions retain their declared identity: different class
    prerequisites may offer competing dictionaries and must not silently
    overwrite one another. *)
let key ~type_class ~head = Ident.to_string type_class ^ " at " ^ head

(** A closed type built by a constructor from arguments, as the type numeral
    [double_successor (double unit)] is. *)
let closed ty = match ty with
  | Type_application (_, _ :: _, _) -> type_variables ty = []
  | Type_application (_, [], _) | Type_variable _ -> false

(** A closed type, spelled by its constructors' kernel names, so that two
    closed types have one key exactly when they are equal. Constructor names
    contain no parentheses, so no closed key is a constructor's. *)
let rec spelled ty = match ty with
  | Type_application ({ name; _ }, [], _) -> name
  | Type_application ({ name; _ }, arguments, _) -> name ^ "(" ^ String.concat ", " (List.map spelled arguments) ^ ")"
  | Type_variable name -> name

let closed_key ~type_class ty = key ~type_class ~head:(spelled ty)

(** The carrier of a constructor instance: the type its class is applied to,
    after the dictionaries of its context. *)
let carrier (instance : instance) =
  (* Only a function type has a result to descend into. *)
  let[@warning "-4"] rec result ty = match ty with
    | Type_application (symbol, [ _; rest ], _) when symbol_equal symbol Syntax.function_symbol -> result rest
    | Type_application (_, [ carrier ], _) -> Some carrier
    | _ -> None in
  result instance.ty

let is_closed instance = instance.head <> None && Option.fold ~none:false ~some:closed (carrier instance)

let instances (state : state) = Names.bindings state.by_instance

let find_instance state ~type_class ~head = Names.find_opt (key ~type_class ~head) state.by_instance

let known_instances (state : state) = Names.bindings state.known

(** The instance at a constructor-headed type: one declared at that closed
    type, or else one declared at its head constructor. The two never
    coexist for one class, so the order decides nothing. *)
let instance_at (index : instance Names.t) ~type_class ty =
  let at_head () = match ty with
    | Type_application ({ name; _ }, _, _) -> Names.find_opt (key ~type_class ~head:name) index
    | Type_variable _ -> None in
  if closed ty then
    match Names.find_opt (closed_key ~type_class ty) index with
    | Some instance -> Some instance
    | None -> at_head ()
  else at_head ()

let find_at (state : state) ~type_class ty = instance_at state.by_instance ~type_class ty

let hidden_at (state : state) ~type_class ty =
  match find_at state ~type_class ty with
  | Some _ -> None
  | None -> instance_at state.known ~type_class ty

let closed_at_head (state : state) ~type_class ~head =
  (* A closed key spells its type's head constructor and then, in
     parentheses, its arguments ({!spelled}); the head's own key has none. *)
  let prefix = key ~type_class ~head ^ "(" in
  match Names.find_first_opt (fun name -> String.compare name prefix >= 0) state.known with
  | Some (name, _) -> String.starts_with ~prefix name
  | None -> false

let generic_instances state ~type_class =
  instances state |> List.filter_map (fun (_, instance) ->
      if instance.head = None && instance.type_class = type_class then Some instance else None)

let dictionaries (state : state) name = Option.value ~default:[] (Names.find_opt name state.by_constant)

let rec reach (state : state) seen name =
  if List.exists (fun other -> Ident.to_string other = Ident.to_string name) seen then seen
  else
    let seen = name :: seen in
    match find state name with
    | None -> seen
    | Some class_ -> List.fold_left (fun seen (super, _) -> reach state seen super) seen class_.superclasses

let superclass_closure state sort =
  List.fold_left (reach state) [] sort
  |> List.sort_uniq (fun a b -> String.compare (Ident.to_string a) (Ident.to_string b))

type coercion = Unreachable | Unique of Ident.t list

(** The class package proves that paths to a shared ancestor agree. Choose
    a stable representative, independent of parent declaration order.
    Memoising each ancestor avoids enumerating exponentially many paths. *)
let compare_routes left right =
  let length = Int.compare (List.length left) (List.length right) in
  if length <> 0 then length else
    List.compare (fun a b -> String.compare (Ident.to_string a) (Ident.to_string b)) left right

let coercion (state : state) ~from ~into =
  let memo = ref Names.empty in
  let rec search visiting name =
    Work_budget.step ();
    let key = Ident.to_string name in
    if key = Ident.to_string into then Unique []
    else if List.mem key visiting then Refusal.refuse "class: cyclic superclass hierarchy"
    else match Names.find_opt key !memo with
    | Some result -> result
    | None ->
        let combine found (super, constant) =
          match search (key :: visiting) super with
          | Unreachable -> found
          | Unique route ->
              let route = constant :: route in
              match found with
              | Unreachable -> Unique route
              | Unique previous ->
                  Unique (if compare_routes previous route <= 0 then previous else route) in
        let result = match find state name with
          | None -> Unreachable
          | Some class_ -> List.fold_left combine Unreachable class_.superclasses in
        memo := Names.add key result !memo;
        result
  in
  search [] from

let register (state : state) (class_ : t) =
  let name = Ident.to_string class_.name in
  if Names.mem name state.by_name then Refusal.refuse ("class " ^ name ^ " is already registered");
  { state with by_name = Names.add name class_ state.by_name }

let is_dictionary (class_ : t) ty =
  (* Only two applications can have the same head. *)
  match[@warning "-4"] class_.ty, ty with
  | Type_application (own, _, _), Type_application (other, [ _ ], _) -> symbol_equal own other
  | _ -> false

(** Whether a type is the dictionary type of some class in [state]. *)
let is_class_type state ty =
  (* Only a type constructor of one argument can be a class. *)
  match[@warning "-4"] ty with
  | Type_application (symbol, [ _ ], _) ->
      (match find state (Ident.of_string symbol.name) with Some class_ -> is_dictionary class_ ty | None -> false)
  | _ -> false

(** An instance at a closed compound type and one at its head constructor
    would both give a dictionary there, and a term elaborated at the head's
    variables and then instantiated would disagree with one elaborated at
    the closed type; so a class has one or the other at each constructor. *)
let overlap (known : instance Names.t) (instance : instance) =
  let class_name = Ident.to_string instance.type_class in
  match instance.head with
  | None -> None
  | Some head when is_closed instance -> Names.find_opt (key ~type_class:instance.type_class ~head) known
  | Some head ->
      Names.fold (fun _ (other : instance) found -> match found with
          | Some _ -> found
          | None when Ident.to_string other.type_class = class_name && other.head = Some head && is_closed other -> Some other
          | None -> None) known None

let describe (instance : instance) =
  let at = match carrier instance with
    | Some carrier when is_closed instance -> spelled carrier
    | _ -> Option.value ~default:"any carrier" instance.head in
  Ident.to_string instance.name ^ " (" ^ Ident.to_string instance.type_class ^ " at " ^ at ^ ")"

let overlapping (instance : instance) (other : instance) =
  "instance " ^ describe instance ^ " overlaps " ^ describe other
  ^ ": a class has instances at closed types or at their head constructor, not both"

let register_instance (state : state) (instance : instance) =
  let key = match instance.head with
    | Some _ when is_closed instance ->
        closed_key ~type_class:instance.type_class (Internal_error.expected "the carrier" (carrier instance))
    | Some head -> key ~type_class:instance.type_class ~head
    | None ->
        (* Only a function type has domains to strip. *)
        let[@warning "-4"] rec strip ty = match ty with
          | Type_application (symbol, [domain; result], _) when symbol_equal symbol Syntax.function_symbol ->
              let domains, final = strip result in domain :: domains, final
          | _ -> [], ty in
        let domains, result = strip instance.ty in
        if List.is_empty domains then Refusal.refuse "instance: a generic instance requires class dictionaries";
        (* A generic result must be its class on a variable head. *)
        let[@warning "-4"] head = match result with
          | Type_application (_, [head], _) when is_type_variable head
              && Option.fold ~none:false ~some:(fun class_ -> is_dictionary class_ result) (find state instance.type_class) -> head
          | _ -> Refusal.refuse "instance: a generic result must be its class at a type variable" in
        (* A generic context must constrain the head. *)
        List.iter (function[@warning "-4"]
            | Type_application (_, [carrier], _) as ty when is_class_type state ty && type_equal carrier head -> ()
            | _ -> Refusal.refuse "instance: a generic context must constrain its result carrier")
          domains;
        Ident.to_string instance.type_class ^ " generically by " ^ Ident.to_string instance.name in
  (match Names.find_opt key state.known with
   | Some existing when Names.mem key state.by_instance ->
       Refusal.refuse ("there is already an instance of " ^ key ^ ": " ^ Ident.to_string existing.name)
   | Some existing ->
       Refusal.refuse ("there is already an instance of " ^ key ^ ": " ^ Ident.to_string existing.name
                 ^ ", declared in a theory that this one reaches only through a private import")
   | None -> ());
  Option.iter (fun other -> Refusal.refuse (overlapping instance other)) (overlap state.known instance);
  { state with by_instance = Names.add key instance state.by_instance; known = Names.add key instance state.known }

let register_dictionaries (state : state) name classes =
  { state with by_constant = Names.add (Ident.to_string name) classes state.by_constant }

let same_name a b = String.equal (Ident.to_string a) (Ident.to_string b)

let same_class (a : t) (b : t) =
  same_name a.name b.name && Kernel.type_equal a.parameter b.parameter && Kernel.type_equal a.ty b.ty
  && List.equal (fun (c, d) (c', d') -> same_name c c' && same_name d d') a.superclasses b.superclasses
  && List.equal same_name a.methods b.methods

let same_instance (a : instance) (b : instance) =
  same_name a.name b.name && same_name a.type_class b.type_class && Option.equal String.equal a.head b.head && Kernel.type_equal a.ty b.ty
  && List.equal (fun x y -> Kernel.alpha_equal (Kernel.conclusion x) (Kernel.conclusion y)) a.unfoldings b.unfoldings

let difference left right =
  if left == right then {left with by_instance = Names.empty} else
  { left with by_instance = Names.filter (fun key _ -> not (Names.mem key right.by_instance)) left.by_instance }

let same_whole left right =
  let keys table = List.map fst (Names.bindings table) in
  List.equal String.equal (keys left.by_name) (keys right.by_name)
  && List.equal String.equal (keys left.known) (keys right.known)
  && List.equal String.equal (keys left.by_constant) (keys right.by_constant)

let same_instances left right =
  List.equal (fun (key, (a : instance)) (key', (b : instance)) ->
      String.equal key key' && Ident.equal a.name b.name && Ident.equal a.type_class b.type_class && a.head = b.head
      && Kernel.type_equal a.ty b.ty && List.equal (fun a b -> Syntax.compare_thm a b = 0) a.unfoldings b.unfoldings)
    (Names.bindings left.by_instance) (Names.bindings right.by_instance)

let conflict key (a : instance) (b : instance) = key ^ ": " ^ Ident.to_string a.name ^ " and " ^ Ident.to_string b.name

(* Each index is joined as a map, so that the registries of imports that
   contain one another join to the largest, shared whole. *)
let merge ?whole states =
  let whole = Option.value whole ~default:states in
  let coalesce ?conflict ?(from = states) kind equal part =
    Context_merge.named_maps ?conflict ~kind ~empty:Names.empty ~union:Names.union ~for_all:Names.for_all
      ~find_opt:Names.find_opt ~equal (List.map part from) in
  let by_name = coalesce ~from:whole "class" same_class (fun state -> state.by_name) in
  let by_instance = coalesce ~conflict "instance" same_instance (fun state -> state.by_instance) in
  let known = coalesce ~from:whole ~conflict "instance" same_instance (fun state -> state.known) in
  let by_constant = coalesce ~from:whole "dictionary-taking constant" (List.equal same_name)
      (fun state -> state.by_constant) in
  (* Two imports may each declare one side of an overlap; the instances of
     one import's are known not to overlap. *)
  if not (List.exists (fun state -> state.known == known) whole) then
    Names.iter (fun _ instance -> if is_closed instance then
        Option.iter (fun other -> raise (Context_merge.Conflict (overlapping instance other))) (overlap known instance)) known;
  { by_name; by_instance; known; by_constant }
