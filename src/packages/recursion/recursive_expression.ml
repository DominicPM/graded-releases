[@@@warning "+4"]

(** Relational evaluation of expressions for well-founded definitions.

    The intermediate language keeps case branches lazy and abstracts recursive
    calls as relations. It therefore never asks for an arbitrary element of
    the result type. Every binder is fresh with respect to the presentation. *)
open Kernel
open Syntax
open Conversion

type t =
  | Return of term
  | Call of term * simple_type
  | Bind of term * t * t
  | Lambda of term * t
  | Cases of term * string * simple_type * (term list * t) list
  | Map of map
  | Let of local

and map = {
  element : term;
  value : term;
  body : t;
  nesting : Datatype_registry.nesting;
  membership : term;
  naturality : thm list;
  readings : thm list;
}

and local = { combinator : term; definition : thm; variable : term; bound : term; within : t }

let beta_normal term = right_side (conclusion (beta_normalise_conversion term))

(** The public map of a nesting from [source] to [target]. *)
let public_map (nesting : Datatype_registry.nesting) source target =
  Kernel.instantiate [ source, to_type_variable nesting.hole; target, to_type_variable nesting.target ] nesting.map

(** Result type, including unapplied function results. *)
let rec result_type = function
  | Return term -> type_of term
  | Call (_, result) -> result
  | Bind (_, _, body) -> result_type body
  | Lambda (variable, body) -> make_function_type (type_of variable, result_type body)
  | Cases (_, _, result, _) -> result
  | Map map -> substitute_types [ result_type map.body, to_type_variable map.nesting.hole ] map.nesting.body
  | Let local -> result_type local.within

(** All variables, including bound ones, reserved when introducing proof binders. *)
let variables expression =
  let pending = ref [expression] and found = ref [] in
  let add term = found := free_variables term @ !found in
  while !pending <> [] do
    match !pending with
    | [] -> ()
    | expression :: rest ->
        pending := rest;
        match expression with
        | Return term | Call (term, _) -> add term
        | Bind (variable, first, body) -> add variable; pending := first :: body :: !pending
        | Lambda (variable, body) -> add variable; pending := body :: !pending
        | Cases (scrutinee, _, _, branches) ->
            add scrutinee;
            List.iter (fun (fields, body) -> List.iter add fields; pending := body :: !pending) branches
        | Map map -> add map.element; add map.value; add map.membership; pending := map.body :: !pending
        | Let local -> add local.variable; add local.bound; pending := local.within :: !pending
  done;
  variable_set !found

(** The relation a map node lifts: each stored value is related to the
    results of the body at it. *)
let lifted relate map =
  let image = variant (variables map.body @ [ map.element; map.value ]) (make_variable ("image", result_type map.body)) in
  make_abstractions ([ map.element; image ], relate map.body image)

(** Build a constant application at types inferred from its arguments. *)
let apply_constant signature name arguments result =
  let ty = List.fold_right (fun value ty -> make_function_type (type_of value, ty)) arguments result in
  make_applications (make_constant_at_type signature (name, ty), arguments)

(** [c v (λx. body)] for the local definition's combinator [c] at the
    body's type. *)
let local_definition signature local body =
  apply_constant signature (fst (destruct_constant local.combinator))
    [ local.bound; make_abstraction (local.variable, body) ] (type_of body)

(** Relational interpretation with predecessor graph [previous]. *)
let rec relation signature previous expression output =
  match expression with
  | Return value -> make_equation (output, value)
  | Call (argument, _) -> make_application (make_application (previous, argument), output)
  | Bind (variable, first, body) ->
      make_exists (variable, make_conjunction (relation signature previous first variable,
                                   relation signature previous body output))
  | Lambda (variable, body) ->
      make_forall (variable, relation signature previous body (make_application (output, variable)))
  | Cases (scrutinee, operator, _, branches) ->
      let branches = List.map (fun (variables, body) ->
          make_abstractions (variables, relation signature previous body output)) branches in
      apply_constant signature operator (branches @ [scrutinee]) prop_type
  | Map map ->
      let relate body image = relation signature previous body image in
      beta_normal (Datatype_registry.related map.nesting ~element:(type_of map.element) (lifted relate map) map.value output)
  | Let local -> local_definition signature local (relation signature previous local.within output)

(** Interpret calls by an ordinary function. *)
let rec value signature function_ = function
  | Return value -> value
  | Call (argument, _) -> make_application (function_, argument)
  | Bind (variable, first, body) ->
      substitute [value signature function_ first, to_variable variable] (value signature function_ body)
  | Lambda (variable, body) -> make_abstraction (variable, value signature function_ body)
  | Cases (scrutinee, operator, result, branches) ->
      apply_constant signature operator
        (List.map (fun (variables, body) -> make_abstractions (variables, value signature function_ body)) branches @ [scrutinee]) result
  | Map map ->
      beta_normal (make_applications (public_map map.nesting (type_of map.element) (result_type map.body),
                                      [ make_abstraction (map.element, value signature function_ map.body); map.value ]))
  | Let local -> local_definition signature local (value signature function_ local.within)

(** {1 Names} *)

(** A readable name for a value of a type without a better suggestion. *)
let type_hint ty = match ty with
  | Type_application (symbol, _, _) ->
      let base = Ident.basename (Ident.of_string symbol.name) in
      if base <> "" && (match base.[0] with 'a'..'z' | 'A'..'Z' -> true | _ -> false)
      then String.make 1 (Char.lowercase_ascii base.[0]) else "x"
  | Type_variable _ -> "x"

(** A variable named apart from every one in [avoid] by its name alone, so
    that no statement shows two different variables alike. *)
let apart avoid name ty =
  let taken name = List.exists (fun v -> fst (destruct_variable v) = name) avoid in
  let rec go name = if taken name then go (name ^ "'") else name in
  make_variable (go name, ty)

let rec field_types count ty =
  if count = 0 then [] else
  let domain, result = destruct_function_type ty in
  domain :: field_types (count - 1) result

(** The case analyses in scope, by combinator, with their constructors. *)
let case_operators environment =
  Notation.mixfixes (Environment.syntax environment).notation
  |> List.filter_map (fun notation -> Mixfix.case_constructors notation)

(** The registry's declaration of a constructor, by its canonical name. *)
let declaration environment name =
  let datatype = Datatype_registry.datatype_of_constructor (Environment.datatypes environment) (Ident.of_string name) in
  datatype, List.find (fun (item : Datatype_registry.constructor) -> Ident.to_string item.name = name) datatype.constructors

let arity_of environment constructor =
  List.length (snd (declaration environment (fst (destruct_constant constructor)))).arguments

(** Constructor fields are recovered from the registered case syntax. *)
let constructors environment operator scrutinee =
  let names = match List.assoc_opt operator (case_operators environment) with
    | Some names -> names
    | None -> Internal_error.violated (operator ^ " is not a registered case analysis") in
  List.map (fun name ->
      let datatype, constructor = declaration environment name in
      let substitution = type_match datatype.ty (type_of scrutinee) [] in
      (* Registry parameters have been renamed back to the datatype's source
         parameters. Instantiate its recorded constructor at those parameters,
         rather than applying them to the signature's canonical scheme. *)
      instantiate substitution constructor.constant, instantiate_type_variables substitution datatype.cases) names

(** {1 Recursive calls in source terms} *)

(** A term as a rejection quotes it, its free variables printed as written. *)
let show environment term =
  Printer.string_of_term { (Printer.options (Environment.syntax environment)) with fixed = free_variables term } term

let call_arguments environment ~package ~function_ ~arity ~parameters term =
  let head, arguments = strip_applications term in
  if not (term_equal head function_) then None
  else begin
    let name = match Ident.of_string_opt (fst (destruct_variable function_)) with
      | Some name -> Ident.basename name
      | None -> fst (destruct_variable function_) in
    (* Quoted under the name the equations give the function. *)
    let call = make_applications (make_variable (name, type_of function_), arguments) in
    (* Every reader takes a reference short of its arguments as its
       eta-expansion first ({!expansion}). *)
    if List.length arguments < arity then Internal_error.violated "a recursive reference short of its arguments";
    List.iteri (fun index parameter ->
        let argument = Internal_error.nth arguments index in
        if not (term_equal argument parameter) then
          Refusal.refuse (package ^ ": the recursive call " ^ show environment call ^ " changes the fixed parameter "
                    ^ show environment parameter ^ " to " ^ show environment argument
                    ^ "; fixed parameters are the same in every call")) parameters;
    Some (List.filteri (fun index _ -> index < arity) arguments, List.filteri (fun index _ -> index >= arity) arguments)
  end

(** A reference to one of the [functions], each given with its arity,
    applied to fewer arguments than it takes, as its eta-expansion over
    binders named apart from [avoid], from each other and from the
    reference's free variables: [λy z. f x y z] for [f x] when [f] takes
    three. The expansion equals the reference by eta, so every reader takes
    it in the reference's place, and the calls it makes are read as any
    others are: [List.map f ts] for a two-argument [f] has the call
    [f t y] under [member t ts]. [None] for any other term. *)
let expansion functions ~avoid term =
  let head, arguments = strip_applications term in
  match List.find_opt (fun (function_, _) -> term_equal head function_) functions with
  | Some (_, arity) when List.length arguments < arity ->
      let avoid = free_variables term @ avoid in
      let binders = List.fold_left (fun binders ty -> binders @ [ apart (binders @ avoid) (type_hint ty) ty ]) []
          (field_types (arity - List.length arguments) (type_of term)) in
      Some (make_abstractions (binders, make_applications (term, binders)))
  | Some _ | None -> None

(** {1 Congruences} *)

type congruence = {
  prefix : term list;
  function_ : term;
  value : term;
  rest : term list;  (** The arguments after the value, as [ys] in [equal_by r xs ys]. *)
  member : term;
  value_type : simple_type;  (** The interface's value type, at its own parameter. *)
  parameter : simple_type;
}

(** The registered operations whose constant is [name] and which apply
    their function only to the values their container argument stores: a
    container interface's map, universal predicate and relation lift, and
    its [equal_by] and [compare_by] where it records them. Each comes with
    the position of its function argument, the container value following
    it, and its entry. *)
let operations environment name =
  List.concat_map (fun (entry : Container_interface_registry.entry) ->
      let optional = List.filter_map (fun kind ->
          Option.map (fun (operation : Container_interface_registry.operation) -> operation.constant)
            (Container_interface_registry.optional entry kind)) Container_interface_registry.[ Equal_by; Compare_by ] in
      List.filter_map (fun operation ->
          let head, leading = strip_applications operation in
          if is_constant head && fst (destruct_constant head) = name then Some (operation, List.length leading, entry)
          else None) ([ entry.mapping; entry.every; entry.lifting ] @ optional))
    (Container_interface_registry.entries (Environment.container_interfaces environment))

let congruence environment term =
  let head, arguments = strip_applications term in
  if not (is_constant head) then None
  else
    List.find_map (fun (operation, position, (entry : Container_interface_registry.entry)) ->
        if List.length arguments < position + 2 then None
        else
          let prefix = List.filteri (fun index _ -> index < position) arguments in
          let applied = make_applications (head, prefix) in
          match type_match_opt (type_of operation) (type_of applied) [] with
          | None -> None
          | Some substitution ->
              if not (alpha_equal (Kernel.instantiate substitution operation) applied) then None
              else Some { prefix; function_ = Internal_error.nth arguments position;
                          value = Internal_error.nth arguments (position + 1);
                          rest = List.filteri (fun index _ -> index > position + 1) arguments;
                          member = Kernel.instantiate substitution entry.member;
                          value_type = entry.value_type; parameter = entry.parameter })
      (operations environment (fst (destruct_constant head)))

let membership congruence element = beta_normal (make_applications (congruence.member, [ element; congruence.value ]))

(** [every (λx. body) v] for a bounded quantifier [∀x. member x v ⇒ body],
    where [member] is the membership of a registered container interface,
    whose universal predicate is [every], and [v] does not mention [x]:
    the two are equal by the interface's [every_member] law, so the calls
    of [body] are guarded by [member x v] as those of the predicate's
    function are. [None] for any other term. *)
let bounded environment term =
  if not (is_forall term) then None else
  let variable, body = destruct_forall term in
  if not (is_implication body) then None else
  let antecedent, consequent = destruct_implication body in
  match[@warning "-4"] antecedent with
  | Application (Application (member, element, _), value, _)
    when term_equal element variable && not (is_free_in variable value) && not (is_free_in variable member) ->
      List.find_map (fun (entry : Container_interface_registry.entry) ->
          match type_match_opt (type_of entry.member) (type_of member) [] with
          | Some substitution when alpha_equal (Kernel.instantiate substitution entry.member) member ->
              let every = Kernel.instantiate substitution entry.every in
              Some (beta_normal (make_applications (every, [ make_abstraction (variable, consequent); value ])))
          | Some _ | None -> None)
        (Container_interface_registry.entries (Environment.container_interfaces environment))
  | _ -> None

exception Unregistered_map of { message : string; operation : term }

(* The constants that are the public maps and universal predicates of the
   nested arguments of the registered datatypes. *)
let nesting_operations environment =
  List.concat_map (fun (_, (datatype : Datatype_registry.t)) ->
      List.concat_map (fun (constructor : Datatype_registry.constructor) ->
          List.concat_map (function
              | Datatype_registry.Nested nesting -> [ nesting.map; nesting.every ]
              | Rec | Field _ -> []) constructor.arguments) datatype.constructors)
    (Datatype_registry.datatypes (Environment.datatypes environment))
  |> List.filter_map (fun operation -> if is_constant operation then Some (fst (destruct_constant operation)) else None)

(* The rejection of [op F v], whose [F] passes calls of the [functions],
   quoted under the names the equations give them, through [op]. *)
let unregistered_map environment ~package ~functions term =
  let head, arguments = strip_applications term in
  let name = fst (destruct_constant head) in
  let written = List.map (fun f ->
      let name, ty = destruct_variable f in
      let shown = match Ident.of_string_opt name with
        | Some name -> Ident.basename name
        | None -> name in
      make_variable (shown, ty), to_variable f) functions in
  Unregistered_map {
    message = package ^ ": the recursive calls of " ^ show environment (substitute written (Internal_error.head arguments))
              ^ " are passed to " ^ name ^ ", but no container interface visible here makes " ^ name
              ^ " a congruence for recursive calls";
    operation = head }

let require_congruence environment ~package ~functions term =
  (* Only a constant operation has a container interface to register. *)
  if is_constant (fst (strip_applications term)) && Option.is_none (congruence environment term) then
    raise (unregistered_map environment ~package ~functions term)

(* A function passed with too few arguments for a call, as in
   [List.map (f t) ts], is read only through a container interface making
   the operation a congruence ({!congruence}). Where the operation is a
   nested datatype's public map or universal predicate and no interface
   visible registers it, an import is missing; the call is not wrong. *)
let unregistered environment ~package ~functions nestings term =
  let head, arguments = strip_applications term in
  match arguments with
  | [ function_; _ ] when is_constant head ->
      let called, given = strip_applications function_ in
      let name = fst (destruct_constant head) in
      if List.exists (fun (f, arity) -> term_equal called f && List.length given < arity) functions
         && operations environment name = [] && List.mem name (Lazy.force nestings) then
        raise (unregistered_map environment ~package ~functions:(List.map fst functions) term)
  | _ -> ()

(** The constant at the head of a term, by name, if it is one. *)
let head_name term =
  let head = fst (strip_applications term) in
  if is_constant head then Some (fst (destruct_constant head)) else None

(** The names of the constants of a term. *)
let constant_names term =
  let rec go found term = match term with
    | Constant (symbol, _) -> if List.mem symbol.name found then found else symbol.name :: found
    | Variable _ -> found
    | Application (f, x, _) -> go (go found f) x
    | Abstraction (_, body, _) -> go found body in
  go [] term

(** [⊢ c = λxs. t] for each constant [c] of [term] that is a pure
    combinator, defined by a body [t] that mentions no constant, as
    [compose] is: rewriting by these unfolds it wherever it occurs, applied
    or not. *)
let combinators signature term =
  List.filter_map (fun name ->
      match Kernel.definition signature name with
      | None -> None
      | Some definition ->
          let variables, body = strip_forall (conclusion definition) in
          if not (is_equation body) then None else
          let left, right = destruct_equation body in
          let head, arguments = strip_applications left in
          if not (is_constant head) || fst (destruct_constant head) <> name || constant_names right <> []
             || not (List.equal term_equal arguments variables) then None
          else
            let pointwise = Logic.specialise_list variables definition in
            let abstracted = List.fold_right abstraction_congruence variables pointwise in
            let reduced = try Matching.eta_conversion (left_side (conclusion abstracted)) with Refusal.Refused _ -> reflexive head in
            if not (alpha_equal (right_side (conclusion reduced)) head) then None
            else Some (transitivity (sym reduced) abstracted)) (constant_names term)

(** The reading of a registered naturality law, [⊢ ∀⋯. op ⋯ G ⋯ (map f v)
    ⋯ = op ⋯ E ⋯ v ⋯]: the positions of the image and of [G] among the
    operation's arguments, and the shape of [E] once its combinators are
    unfolded and it is eta-expanded, [λy₁ … yₙ. G t₁ … tₙ], one [tⱼ] being
    [f yₚ] and the others the other binders, each once: [element] is [p],
    and [order] gives, for each [tⱼ], the binder it passes, [None] for
    [f yₚ]. *)
type registered = {
  law : thm;
  unfoldings : thm list;
  operation : string;
  map_name : string;
  image : int;
  position : int;
  arity : int;
  element : int;
  order : int option list;
}

let registered_reading signature law =
  let _, body = strip_forall (conclusion law) in
  if not (is_equation body) then None else
  let left, right = destruct_equation body in
  let head, before = strip_applications left and _, after = strip_applications right in
  if not (is_constant head) || List.length before <> List.length after then None else
  let indexed = List.mapi (fun index (a, b) -> index, a, b) (List.combine before after) in
  let differing = List.filter (fun (_, a, b) -> not (alpha_equal a b)) indexed in
  let image = List.find_opt (fun (_, a, b) -> match strip_applications a with
      | map, [ _; stored ] -> is_constant map && alpha_equal stored b
      | _ -> false) differing in
  let variable = List.find_opt (fun (_, a, _) -> is_variable a) differing in
  match image, variable with
  | Some (image, mapped, _), Some (position, g, composite) when List.length differing = 2 ->
      let map, function_ = match strip_applications mapped with
        | map, [ function_; _ ] -> map, function_
        | _ -> Internal_error.violated "an image is a map's application" in
      let unfoldings = combinators signature composite in
      let rec arguments ty = match as_function_type ty with
        | Some (domain, result) -> domain :: arguments result
        | None -> [] in
      let domains = arguments (type_of composite) in
      let binders = List.mapi (fun index ty -> variant (free_variables composite) (make_variable ("y" ^ string_of_int index, ty))) domains in
      let expanded = make_abstractions (binders, make_applications (composite, binders)) in
      let unfolded = right_side (conclusion (then_conversion (Rewrite.pure_rewrite_conversion unfoldings) beta_normalise_conversion expanded)) in
      let ys, inner = strip_abstractions unfolded in
      let applied, ts = strip_applications inner in
      let index y = List.find_index (term_equal y) ys in
      let reads = List.map (fun t -> match strip_applications t with
          | f, [ y ] when term_equal f function_ -> `Element (index y)
          | _ -> `Binder (index t)) ts in
      let elements = List.filter_map (function `Element (Some p) -> Some p | `Element None | `Binder _ -> None) reads in
      let passed = List.filter_map (function `Binder (Some q) -> Some q | `Binder None | `Element _ -> None) reads in
      (match elements with
       | [ element ] when term_equal applied g && List.length ts = List.length ys
                          && List.length passed = List.length ts - 1
                          && List.sort_uniq compare (element :: passed) = List.init (List.length ys) Fun.id ->
           Some { law; unfoldings; operation = fst (destruct_constant head); map_name = fst (destruct_constant map);
                  image; position; arity = List.length ys; element;
                  order = List.map (function `Element _ -> None | `Binder q -> q) reads }
       | _ -> None)
  | _ -> None

(** A registered naturality law's operation applied to a function that
    [mentions] calls, at the law's position, and to a container value that
    does not, at its image's: the reading {!compile} makes, with the law's
    reading, the operation's arguments, the function, the value, the types
    of the function's arguments and the membership of the value's elements,
    through the container interface whose map the law names. *)
let registered_operation environment readings ~mentions term =
  match head_name term with
  | None -> None
  | Some name ->
      let arguments = snd (strip_applications term) in
      List.find_map (fun (reading : registered) ->
          if reading.operation <> name || List.length arguments <= max reading.image reading.position then None else
          let function_term = Internal_error.nth arguments reading.position
          and value = Internal_error.nth arguments reading.image in
          if not (mentions function_term) || mentions value then None else
          let rec domains count ty = if count = 0 then [] else
              match as_function_type ty with
              | Some (domain, result) -> domain :: domains (count - 1) result
              | None -> [] in
          let types = domains reading.arity (type_of function_term) in
          if List.length types <> reading.arity then None else
          let element_type = Internal_error.nth types reading.element in
          List.find_map (fun (entry : Container_interface_registry.entry) ->
              if head_name entry.mapping <> Some reading.map_name then None else
              match type_match_opt entry.value_type (type_of value) [] with
              | None -> None
              | Some instance ->
                  if not (type_equal (substitute_types instance entry.parameter) element_type) then None
                  else Some (reading, arguments, function_term, value, types, Kernel.instantiate instance entry.member))
            (Container_interface_registry.entries (Environment.container_interfaces environment)))
        readings

(** The name of a function's [index]th argument as a binder: its own
    abstraction's there, when it has one, else [otherwise]. *)
let argument_name function_ index otherwise =
  match List.nth_opt (fst (strip_abstractions function_)) index with
  | Some variable -> fst (destruct_variable variable)
  | None -> otherwise

(** The function of a congruence as a binder names its argument. *)
let element avoid congruence =
  let domain = fst (destruct_function_type (type_of congruence.function_)) in
  (* Only an abstraction has a name to reuse. *)
  let[@warning "-4"] name = match congruence.function_ with
    | Abstraction (v, _, _) -> v.var_name
    | _ -> type_hint domain in
  apart avoid name domain

type site = { binders : term list; guards : term list; arguments : term list }

(** The guards a call keeps: every case guard, and an element's guard, a
    map's membership or a local definition's equation, when its element
    occurs in the call's arguments or in another kept guard. *)
let relevant guards arguments =
  let always = List.filter_map (fun (guard, element) -> if Option.is_none element then Some guard else None) guards in
  let needed = ref (free_variables_of_list (arguments @ always)) and changing = ref true in
  while !changing do
    changing := false;
    List.iter (fun (guard, element) -> match element with
        | Some element when term_member element !needed
                            && not (List.for_all (fun v -> term_member v !needed) (free_variables guard)) ->
            needed := free_variables guard @ !needed;
            changing := true
        | _ -> ()) guards
  done;
  List.filter_map (fun (guard, element) -> match element with
      | Some element when not (term_member element !needed) -> None
      | _ -> Some guard) guards

let group_sites environment ~package ~functions ~parameters ?(avoid = []) body =
  let operators = case_operators environment in
  let fixed = List.length parameters in
  let found = ref [] in
  let mentioned term = List.exists (fun (function_, _) -> is_free_in function_ term) functions in
  let nestings = lazy (nesting_operations environment) in
  let readings = lazy (List.filter_map (registered_reading (Environment.signature environment))
                         (Environment.recursion_laws environment)) in
  let rec go avoid binders guards term =
    if mentioned term then
      match expansion functions ~avoid term with
      | Some expanded -> go avoid binders guards expanded
      | None ->
      match List.find_map (fun (index, (function_, arity)) ->
          Option.map (fun call -> index, call) (call_arguments environment ~package ~function_ ~arity ~parameters term))
          (List.mapi (fun index function_ -> index, function_) functions) with
      | Some (index, (explicit, trailing)) ->
          List.iter (go avoid binders guards) explicit;
          let arguments = List.filteri (fun index _ -> index >= fixed) explicit in
          found := (index, {binders; guards = relevant guards arguments; arguments}) :: !found;
          List.iter (go avoid binders guards) trailing
      | None ->
          let head, arguments = strip_applications term in
          let operator = if is_constant head then Some (fst (destruct_constant head)) else None in
          match Option.bind operator (fun operator -> List.assoc_opt operator operators) with
          | Some names when List.length arguments = List.length names + 1 ->
              let scrutinee = Internal_error.nth arguments (List.length names) in
              go avoid binders guards scrutinee;
              List.iteri (fun j (constructor, _) ->
                  let branch = Internal_error.nth arguments j in
                  let names = List.map (fun v -> fst (destruct_variable v)) (fst (strip_abstractions branch)) in
                  let fields = List.fold_left (fun fields (i, ty) ->
                      let name = match List.nth_opt names i with Some name -> name | None -> type_hint ty in
                      fields @ [apart (fields @ avoid) name ty]) []
                      (List.mapi (fun i ty -> i, ty) (field_types (arity_of environment constructor) (type_of constructor))) in
                  let body = right_side (conclusion (beta_normalise_conversion (make_applications (branch, fields)))) in
                  go (fields @ avoid) (binders @ fields)
                    (guards @ [make_equation (scrutinee, make_applications (constructor, fields)), None]) body)
                (constructors environment (Internal_error.expected "the operator" operator) scrutinee)
          | _ ->
              (* A bounded quantifier over a container's members is read
                 as the container's universal predicate. *)
              let term = match bounded environment term with
                | Some predicate when Option.is_some (congruence environment predicate) -> predicate
                | Some _ | None -> term in
              match congruence environment term with
              | Some congruence when mentioned congruence.function_ ->
                  (* A registered map or universal predicate applies its
                     function only to the members of its value. *)
                  List.iter (go avoid binders guards) congruence.prefix;
                  let element = element avoid congruence in
                  go (element :: avoid) (binders @ [element]) (guards @ [membership congruence element, Some element])
                    (beta_normal (make_application (congruence.function_, element)));
                  go avoid binders guards congruence.value;
                  List.iter (go avoid binders guards) congruence.rest
              | _ ->
              match registered_operation environment (Lazy.force readings) ~mentions:mentioned term with
              | Some (reading, arguments, function_, value, types, member) ->
                  (* An operation with a registered naturality law passes the
                     element of its function's arguments only from the members
                     of its value, as {!compile} reads it: those calls first,
                     then those of its other arguments. *)
                  let fresh = List.fold_left (fun fresh (index, ty) ->
                      let fallback = if index = reading.element then "element" else type_hint ty in
                      fresh @ [ apart (fresh @ avoid) (argument_name function_ index fallback) ty ]) []
                      (List.mapi (fun index ty -> index, ty) types) in
                  let element = Internal_error.nth fresh reading.element in
                  let others = List.filteri (fun index _ -> index <> reading.element) fresh in
                  let membership = beta_normal (make_applications (member, [ element; value ])) in
                  go (element :: avoid) (binders @ [element]) (guards @ [membership, Some element])
                    (beta_normal (make_abstractions (others, make_applications (function_, fresh))));
                  List.iteri (fun index argument ->
                      if index <> reading.position && index <> reading.image then go avoid binders guards argument) arguments
              | None ->
                  unregistered environment ~package ~functions nestings term;
                  match Local_definition.recognise (Environment.signature environment) term with
                  | Some local ->
                      (* A local definition [let x = v in b] reaches the calls
                         of [b] with [x] bound to [v]: the equation [x = v]
                         guards them, as {!calls} reads it. *)
                      go avoid binders guards local.value;
                      let v = local.variable in
                      let v' = apart avoid (fst (destruct_variable v)) (type_of v) in
                      go (v' :: avoid) (binders @ [v']) (guards @ [make_equation (v', local.value), Some v'])
                        (substitute [v', to_variable v] local.body)
                  | None ->
                  (* Only an abstraction binds a variable. *)
                  match[@warning "-4"] term with
                  | Abstraction (v, b, _) ->
                      let v' = apart avoid v.var_name v.var_ty in
                      go (v' :: avoid) (binders @ [v']) guards (substitute [v', v] b)
                  | Application (g, x, _) -> go avoid binders guards g; go avoid binders guards x
                  | _ -> ()
  in
  let body = right_side (conclusion (beta_normalise_conversion body)) in
  go (List.map fst functions @ free_variables body @ avoid) [] [] body;
  List.rev !found

let sites environment ~package ~function_ ~arity ~parameters ?avoid body =
  List.map snd (group_sites environment ~package ~functions:[ function_, arity ] ~parameters ?avoid body)

let rewrite_calls environment ?(partial = false) ~package ~function_ ~arity ~parameters rewrite term =
  let short term =
    let head, arguments = strip_applications term in
    term_equal head function_ && List.length arguments < arity in
  let nestings = lazy (nesting_operations environment) in
  let rec go bound term =
    if not (is_free_in function_ term) then term
    else if partial && short term then
      let head, arguments = strip_applications term in
      make_applications (head, List.map (go bound) arguments)
    else
      match expansion [ function_, arity ] ~avoid:bound term with
      | Some expanded -> go bound expanded
      | None ->
      match call_arguments environment ~package ~function_ ~arity ~parameters term with
      | Some (explicit, trailing) -> rewrite bound (List.map (go bound) explicit) (List.map (go bound) trailing)
      | None ->
          unregistered environment ~package ~functions:[ function_, arity ] nestings term;
          (* Only an application has subterms to rewrite. *)
          match[@warning "-4"] term with
          | Application (g, x, _) -> make_application (go bound g, go bound x)
          | Abstraction (v, b, _) -> let binder = var_term v in make_abstraction (binder, go (binder :: bound) b)
          | _ -> term
  in
  go [] term

(** {1 Naturality} *)

(** [⊢ ∀P f v. every P (map f v) = every (λx. P (f x)) v] for the public
    universal predicate and map of a nesting, at its hole and target: the
    predicate of an image is the predicate of the composite. Both sides are
    read through [every_member], the image's members through [member_map]:
    a member [f x] of the image is witnessed by [x], and a member [y] of it
    is [f x] for a stored [x]. *)
let every_naturality (nesting : Datatype_registry.nesting) =
  let predicate = make_variable ("P", make_function_type (nesting.target, prop_type))
  and function_ = make_variable ("f", make_function_type (nesting.hole, nesting.target))
  and value = make_variable ("v", nesting.body) in
  let image = beta_normal (make_applications (nesting.map, [ function_; value ])) in
  let composite =
    let element = variant [ predicate; function_; value ] (make_variable ("x", nesting.hole)) in
    make_abstraction (element, make_application (predicate, make_application (function_, element))) in
  let at_target = instantiate_type_variables [ nesting.target, to_type_variable nesting.hole ] nesting.every_member in
  let left = beta_rule (Logic.specialise_list [ predicate; image ] at_target) in
  let right = beta_rule (Logic.specialise_list [ composite; value ] nesting.every_member) in
  let image_member y = beta_rule (Logic.specialise_list [ function_; y; value ] nesting.member_map) in
  let images = right_side (conclusion left) and stored = right_side (conclusion right) in
  (* Every image's member satisfies [P], so each stored [x] has [P (f x)]. *)
  let forward =
    let assumed = assumption images in
    let x, body = destruct_forall stored in
    let held, _ = destruct_implication body in
    let fx = make_application (function_, x) in
    let law = image_member fx in
    let witness = Logic.exists (right_side (conclusion law)) x (Logic.conj (assumption held) (reflexive fx)) in
    let holds = Logic.modus_ponens (Logic.specialise fx assumed) (equality_modus_ponens (sym law) witness) in
    Logic.discharge images (Logic.generalise x (Logic.discharge held holds)) in
  (* A member [y] of the image is [f x] for a stored [x], which has [P]. *)
  let backward =
    let assumed = assumption stored in
    let y, body = destruct_forall images in
    let held, _ = destruct_implication body in
    let law = image_member y in
    let found = equality_modus_ponens law (assumption held) in
    let x, chosen = destruct_exists (conclusion found) in
    let pair = assumption chosen in
    let fx = Logic.modus_ponens (Logic.specialise x assumed) (Logic.left_conjunct pair) in
    let holds = equality_modus_ponens (application_congruence (reflexive predicate) (sym (Logic.right_conjunct pair))) fx in
    Logic.discharge stored (Logic.generalise y (Logic.discharge held (Logic.choose x found holds))) in
  Logic.generalise_list [ predicate; function_; value ]
    (transitivity left (transitivity (Logic.implication_antisymmetry_rule forward backward) (sym right)))

(** The law by which the operation [name] of a nesting other than its map,
    whose function argument is at [position] and container argument after
    it, reads an image of the public map: [op G (map f v) ⋯ = op (λx ⋯.
    G (f x) ⋯) v ⋯]. For the universal predicate it is {!every_naturality};
    for the relation lift, its [related_map_left]; for [equal_by] and
    [compare_by], the law among the operation's recorded ones whose left
    side applies it to a public map's image there, as [equal_by_map]
    does. [None] for another operation, or where the nesting records no
    such law. *)
let naturality (nesting : Datatype_registry.nesting) ~position name =
  let named term = head_name term = Some name in
  let map_name = head_name nesting.map in
  let recorded (operation : Container_interface_registry.operation) =
    if not (named operation.constant) || Option.is_none map_name then None
    else
      List.find_opt (fun law ->
          let _, body = strip_forall (conclusion law) in
          is_equation body && named (left_side body)
          && (match List.nth_opt (snd (strip_applications (left_side body))) (position + 1) with
              | Some argument -> head_name argument = map_name
              | None -> false)) operation.laws in
  if is_constant nesting.every && named nesting.every then Some (every_naturality nesting)
  else match nesting.relation with
    | Ok relation when named relation.related && is_constant (fst (strip_applications relation.related)) ->
        Some relation.related_map_left
    | Ok _ | Error _ -> List.find_map (fun operation -> Option.bind operation recorded) [ nesting.equal_by; nesting.compare_by ]

let naturality_laws expression =
  let rec laws part = function
    | Return _ | Call _ -> []
    | Bind (_, first, body) -> laws part first @ laws part body
    | Lambda (_, body) -> laws part body
    | Cases (_, _, _, branches) -> List.concat_map (fun (_, body) -> laws part body) branches
    | Map map -> part map @ laws part map.body
    | Let local -> laws part local.within in
  (* Every naturality law comes before every reading, so that an image is
     read through its map before the operation is read as written. *)
  laws (fun map -> map.naturality) expression @ laws (fun map -> map.readings) expression

(** {1 Translation} *)

(** Fresh names are shared across the whole translation, so lifting a call
    cannot capture a variable introduced in another branch. *)
type supply = { mutable avoid : term list }

let fresh supply name ty =
  (* Apart by name, not only by type, so that a displayed obligation never
     shows two different variables alike. *)
  let taken name = List.exists (fun v -> fst (destruct_variable v) = name) supply.avoid in
  let rec apart name = if taken name then apart (name ^ "'") else name in
  let variable = make_variable (apart name, ty) in
  supply.avoid <- variable :: supply.avoid;
  variable

(** Translate a typed body. Recursive calls must be monomorphic and fully
    applied; fixed leading arguments cannot change between calls.  A call
    passes the tuple of its explicit arguments. *)
let compile environment ?resolve ~control ~tuple:(module T : Tuple.S) ~function_ ~arity ~parameters body =
  let package = "recursion" in
  let pending = ref [body, 0] in
  while !pending <> [] do
    Search_control.step control;
    match !pending with
    | [] -> ()
    | (term, depth) :: rest ->
        if depth > 512 then Search_control.exceeded "recursive expression depth exceeds 512";
        pending := rest;
        (* Only an application has children to visit. *)
        (match[@warning "-4"] term with
         | Application (function_, argument, _) -> pending := (function_, depth + 1) :: (argument, depth + 1) :: !pending
         | Abstraction (_, body, _) -> pending := (body, depth + 1) :: !pending
         | _ -> ())
  done;
  let supply = {avoid = function_ :: parameters @ free_variables body} in
  let case_operators = case_operators environment in
  let nestings = lazy (nesting_operations environment) in
  (* The fields of the case analyses taken so far that are nested
     arguments, with their nestings at the analysed type. *)
  let nested = ref [] in
  (* The container of each registered interface whose map has been met,
     certified at its own parameter by [resolve], by the interface's value
     type. *)
  let containers = ref [] in
  let resolved ~value_type ~parameter =
    match resolve with
    | None -> None
    | Some resolve ->
        match List.find_opt (fun (ty, _) -> type_equal ty value_type) !containers with
        | Some (_, nesting) -> nesting
        | None ->
            (* A container that cannot be certified leaves the map's calls
               unguarded, as any abstraction's. *)
            let nesting = try Some (resolve ~hole:parameter value_type) with Refusal.Refused _ -> None in
            containers := (value_type, nesting) :: !containers;
            nesting in
  let container (congruence : congruence) =
    resolved ~value_type:congruence.value_type ~parameter:congruence.parameter in
  (* A registered map applied to a function of calls: the function is then
     needed only at the values the map's value stores. The value is read
     through its nesting, when it is a nested field and the map its public
     map at the hole, and otherwise through its container's own, so that
     the calls of a function at the elements of a composite nesting, such
     as the pairs of [list (ρ × string)], or of an inner container's map,
     are guarded by their elements' memberships. A function passed without
     its last arguments is read as calls at the elements. *)
  let map_of term =
    match congruence environment term with
    | Some congruence when is_free_in function_ congruence.function_ && congruence.prefix = [] ->
        let element, result = destruct_function_type (type_of congruence.function_) in
        let read (nesting : Datatype_registry.nesting) =
          match type_match_opt nesting.body (type_of congruence.value) [] with
          | None -> None
          | Some types ->
              let nesting = Datatype_registry.instantiate_nesting types nesting in
              (* A map over an outer layer of a composite nesting, as [List.map]
                 over a list of pairs, takes elements that are not the stored
                 values, so it is not the nesting's public map. *)
              if not (type_equal (substitute_types types nesting.hole) element) then None else
              let mapped = beta_normal (make_applications (public_map nesting element result,
                                                           [ congruence.function_; congruence.value ])) in
              (* Only an abstraction has a name to reuse. *)
              let variable = fresh supply (match[@warning "-4"] congruence.function_ with
                  | Abstraction (v, _, _) -> v.var_name
                  | _ -> type_hint element) element in
              let membership = membership congruence variable in
              let own = beta_normal (make_applications (Kernel.instantiate [ element, to_type_variable nesting.hole ] nesting.member,
                                                        [ variable; congruence.value ])) in
              if Matching.eta_equal mapped term && alpha_equal own membership then Some (congruence, nesting, variable, membership)
              else None in
        (match Option.bind (assoc_term congruence.value !nested) read with
         | Some found -> Some found
         | None -> Option.bind (container congruence) read)
    | _ -> None in
  (* Another registered operation applied to a function of calls, which
     applies it only to the values its container argument stores, as
     [List.all F v] or [equal_by F v w] does: it is natural in them,
     [op G (map f v) ⋯ = op (λx ⋯. G (f x) ⋯) v ⋯], so [op F v ⋯] is
     [op (λg. g) (map F v) ⋯], read as the public map of [F] over the value,
     its calls guarded by their elements' memberships, and the operation at
     the identity on the image. The value is read through its nesting as a
     map's is. *)
  let factored term =
    match congruence environment term with
    | Some congruence when is_free_in function_ congruence.function_ && congruence.prefix = []
                           && not (is_free_in function_ congruence.value) ->
        let element = fst (destruct_function_type (type_of congruence.function_)) in
        let name = Internal_error.expected "the operation" (head_name term) in
        let read (nesting : Datatype_registry.nesting) =
          match type_match_opt nesting.body (type_of congruence.value) [] with
          | None -> None
          | Some types ->
              let nesting = Datatype_registry.instantiate_nesting types nesting in
              if not (type_equal (substitute_types types nesting.hole) element) then None else
              Option.map (fun law -> congruence, nesting, law) (naturality nesting ~position:0 name) in
        (match Option.bind (assoc_term congruence.value !nested) read with
         | Some found -> Some found
         | None -> Option.bind (container congruence) read)
    | _ -> None in
  (* An operation outside the interfaces with a registered naturality law
     ({!registered_reading}), applied to a function of calls at the law's
     position and to a container value at its image's, read as [factored]
     reads an interface's: the function [F] is the composite of the law's
     right side for [f := λyₚ ⋯. F y₁ ⋯ yₙ], the other binders kept as
     arguments of the image's values, and [G] passing them on. *)
  let readings = lazy (List.filter_map (registered_reading (Environment.signature environment))
                         (Environment.recursion_laws environment)) in
  let registered term =
    let arguments = snd (strip_applications term) in
    match head_name term with
    | None -> None
    | Some name ->
        List.find_map (fun (reading : registered) ->
            if reading.operation <> name || List.length arguments <= max reading.image reading.position then None else
            let function_term = Internal_error.nth arguments reading.position
            and value = Internal_error.nth arguments reading.image in
            if not (is_free_in function_ function_term) || is_free_in function_ value then None else
            let rec domains count ty = if count = 0 then [] else
                match as_function_type ty with
                | Some (domain, result) -> domain :: domains (count - 1) result
                | None -> [] in
            let types = domains reading.arity (type_of function_term) in
            if List.length types <> reading.arity then None else
            let element_type = Internal_error.nth types reading.element in
            let entries = Container_interface_registry.entries (Environment.container_interfaces environment) in
            let read (nesting : Datatype_registry.nesting) =
              match type_match_opt nesting.body (type_of value) [] with
              | None -> None
              | Some instance ->
                  let nesting = Datatype_registry.instantiate_nesting instance nesting in
                  if type_equal (substitute_types instance nesting.hole) element_type && head_name nesting.map = Some reading.map_name
                  then Some (reading, arguments, function_term, value, types, nesting) else None in
            match Option.bind (assoc_term value !nested) read with
            | Some found -> Some found
            | None ->
                List.find_map (fun (entry : Container_interface_registry.entry) ->
                    if head_name entry.mapping <> Some reading.map_name then None
                    else Option.bind (resolved ~value_type:entry.value_type ~parameter:entry.parameter) read) entries)
          (Lazy.force readings) in
  (* A local definition whose body calls the function, when they are read
     as such. *)
  let local term =
    if is_free_in function_ term then
      Local_definition.recognise (Environment.signature environment) term
    else None in
  (* [op F v ⋯] read through the map of [F] over [v], which [factored]
     found, as the operation at the identity on the image; [readings] read
     the operation back as written. *)
  let rec factor term ((congruence : congruence), (nesting : Datatype_registry.nesting), law) ~readings =
    let domain = fst (destruct_function_type (type_of congruence.function_)) in
    (* Only an abstraction has a name to reuse. *)
    let element = fresh supply (match[@warning "-4"] congruence.function_ with
        | Abstraction (v, _, _) -> v.var_name
        | _ -> type_hint domain) domain in
    let membership = beta_normal (make_applications
        (Kernel.instantiate [ domain, to_type_variable nesting.hole ] nesting.member, [ element; congruence.value ])) in
    let body = translate (beta_normal (make_application (congruence.function_, element))) in
    let map = Map { element; value = congruence.value; body; nesting; membership; naturality = [ law ]; readings } in
    let image = fresh supply "image" (result_type map) in
    let identity = let value = fresh supply "value" (result_type body) in make_abstraction (value, value) in
    Bind (image, map, bind_arguments congruence.rest (fun rest ->
        Return (apply_constant (Environment.signature environment)
                  (Internal_error.expected "the operation" (head_name term))
                  ([ identity; image ] @ rest) (type_of term))))
  and translate term =
    Search_control.step control;
    if not (is_free_in function_ term) then Return term
    else
      match expansion [ function_, arity ] ~avoid:supply.avoid term with
      | Some expanded -> translate expanded
      | None ->
      let head, arguments = strip_applications term in
      match call_arguments environment ~package ~function_ ~arity ~parameters term with
      | Some (arguments, trailing) ->
        let explicit = List.filteri (fun index _ -> index >= List.length parameters) arguments in
        let result = type_of (make_applications (function_, arguments)) in
        let call = bind_arguments explicit (fun arguments -> Call (T.tuple arguments, result)) in
        if trailing = [] then call
        else
          let variable = fresh supply "function_result" result in
          Bind (variable, call, bind_arguments trailing (fun values -> Return (make_applications (variable, values))))
      | None ->
        let case = if is_constant head then List.assoc_opt (fst (destruct_constant head)) case_operators else None in
        match case with
        | Some constructors when List.length arguments = List.length constructors + 1 ->
            let scrutinee = Internal_error.head (List.rev arguments) in
            bind scrutinee (fun scrutinee ->
                let branches = List.map2 (fun constructor branch ->
                    let datatype, declaration = declaration environment constructor in
                    let names = List.map (fun v -> fst (destruct_variable v)) (fst (strip_abstractions branch)) in
                    let rec fields count ty acc =
                      if count = 0 then List.rev acc
                      else let domain, result = destruct_function_type ty in
                        let name = Option.value ~default:"field" (List.nth_opt names (List.length acc)) in
                        fields (count - 1) result (fresh supply name domain :: acc) in
                    let variables = fields (List.length declaration.arguments) (type_of branch) [] in
                    let types = type_match datatype.ty (type_of scrutinee) [] in
                    List.iter2 (fun argument variable -> match argument with
                        | Datatype_registry.Nested nesting ->
                            nested := (variable, Datatype_registry.instantiate_nesting types nesting) :: !nested
                        | Rec | Field _ -> ()) declaration.arguments variables;
                    let applied = right_side (conclusion (beta_normalise_conversion (make_applications (branch, variables)))) in
                    variables, translate applied)
                  constructors (List.filteri (fun index _ -> index < List.length constructors) arguments) in
                Cases (scrutinee, fst (destruct_constant head), type_of term, branches))
        | _ ->
            match map_of term with
            | Some (congruence, nesting, element, membership) ->
                let body = translate (beta_normal (make_application (congruence.function_, element))) in
                Map { element; value = congruence.value; body; nesting; membership; naturality = []; readings = [] }
            | None ->
            match factored term with
            | Some found -> factor term found ~readings:[]
            | None ->
            match Option.bind (bounded environment term) (fun predicate ->
                Option.map (fun found -> predicate, found) (factored predicate)) with
            | Some (predicate, ((_, (nesting : Datatype_registry.nesting), _) as found)) ->
                (* A bounded quantifier is its universal predicate, read
                   back as written by [every_member]. *)
                factor predicate found ~readings:[ nesting.every_member ]
            | None ->
            match registered term with
            | Some (reading, arguments, function_term, value, types, nesting) ->
                let binders = List.mapi (fun index ty ->
                    let fallback = if index = reading.element then "element" else type_hint ty in
                    fresh supply (argument_name function_term index fallback) ty) types in
                let element = Internal_error.nth binders reading.element in
                let others = List.filteri (fun index _ -> index <> reading.element) binders in
                let membership = beta_normal (make_applications
                    (Kernel.instantiate [ type_of element, to_type_variable nesting.hole ] nesting.member, [ element; value ])) in
                (* The image's value at an element: [F] awaiting its other arguments. *)
                let body = translate (beta_normal (make_abstractions (others, make_applications (function_term, binders)))) in
                let map = Map { element; value; body; nesting; membership; naturality = reading.law :: reading.unfoldings; readings = [] } in
                let image = fresh supply "image" (result_type map) in
                let passed = List.map (fun variable -> fresh supply (fst (destruct_variable variable)) (type_of variable)) others in
                let stored = fresh supply "stored" (result_type body) in
                let parameters = List.map (function
                    | None -> stored
                    | Some q -> Internal_error.nth passed (if q < reading.element then q else q - 1)) reading.order in
                let step = make_abstractions (parameters, make_applications (stored, passed)) in
                let rest = List.filteri (fun index _ -> index <> reading.position && index <> reading.image) arguments in
                Bind (image, map, bind_arguments rest (fun values ->
                    let values = ref values in
                    let next () = match !values with
                      | value :: later -> values := later; value
                      | [] -> Internal_error.violated "an operation's arguments" in
                    let arguments = List.mapi (fun index _ ->
                        if index = reading.position then step else if index = reading.image then image else next ()) arguments in
                    Return (apply_constant (Environment.signature environment) reading.operation arguments (type_of term))))
            | None ->
            match local term with
            | Some (local : Local_definition.t) ->
                let variable = fresh supply (fst (destruct_variable local.variable)) (type_of local.variable) in
                let body = translate (substitute [ variable, to_variable local.variable ] local.body) in
                bind local.value (fun bound ->
                    Let { combinator = local.combinator; definition = local.definition; variable; bound; within = body })
            | None ->
            unregistered environment ~package ~functions:[ function_, arity ] nestings term;
            (* Anything else is a reference outside the recursion. *)
            match[@warning "-4"] term with
            | Abstraction (variable, body, _) ->
                let replacement = fresh supply variable.var_name variable.var_ty in
                Lambda (replacement, translate (substitute [replacement, variable] body))
            | Application (function_, argument, _) ->
                bind function_ (fun function_ -> bind argument (fun argument -> Return (make_application (function_, argument))))
            | _ -> Internal_error.violated "a recursive reference outside a call"
  and bind term continuation =
    (* Only a pure translation goes straight to the continuation. *)
    match[@warning "-4"] translate term with
    | Return value -> continuation value
    | expression ->
        let variable = fresh supply "result" (type_of term) in
        Bind (variable, expression, continuation variable)
  and bind_arguments arguments continuation =
    match arguments with
    | [] -> continuation []
    | argument :: rest -> bind argument (fun value -> bind_arguments rest (fun values -> continuation (value :: values)))
  in
  translate (right_side (conclusion (beta_normalise_conversion body)))

(** One call site, quantified over the enclosing input and expression binders.
    Guards are constructor equations from the branches actually taken. *)
type call = { argument : term; variables : term list; guards : term list }

let same_call a b =
  term_equal a.argument b.argument && List.equal term_equal a.variables b.variables
  && List.equal term_equal a.guards b.guards

(** Collect only the calls reached within each case branch. *)
let calls environment expression =
  let pending = ref [expression, [], []] and found = ref [] in
  while !pending <> [] do
    match !pending with
    | [] -> ()
    | (expression, variables, guards) :: rest ->
        pending := rest;
        match expression with
        | Return _ -> ()
        | Call (argument, _) -> found := {argument; variables; guards = relevant guards [argument]} :: !found
        | Bind (variable, first, body) ->
            pending := (first, variables, guards) :: (body, variables @ [variable], guards) :: !pending
        | Lambda (variable, body) -> pending := (body, variables @ [variable], guards) :: !pending
        | Cases (scrutinee, operator, _, branches) ->
            let branches = List.map2 (fun (constructor, _) (fields, body) ->
                body, variables @ fields,
                guards @ [make_equation (scrutinee, make_applications (constructor, fields)), None])
                (constructors environment operator scrutinee) branches in
            pending := branches @ !pending
        | Map map ->
            pending := (map.body, variables @ [map.element], guards @ [map.membership, Some map.element]) :: !pending
        | Let local ->
            pending := (local.within, variables @ [local.variable],
                        guards @ [make_equation (local.variable, local.bound), Some local.variable]) :: !pending
  done;
  List.rev !found
