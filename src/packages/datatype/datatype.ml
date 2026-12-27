[@@@warning "+4"]

(** Datatypes, derived by conservative
   extension.

   A value of a datatype is represented by the labelled paths of its tree.
   A path is a finite sequence of steps, represented as a relation
   [nat -> σ -> prop] between positions and steps, for a step type [σ]; a
   first-order datatype steps by child indices, [σ = nat].  For each
   constructor there is one component relation, between paths and the tuple
   of the constructor's non-recursive fields: a tree has the pair (p, v) in
   component i exactly when its node at path p is built by constructor i
   with fields v.  The carrier is the tuple of these components.  Raw
   constructors are term definitions on the carrier; the datatype is the
   comprehension type of the least set of raw trees closed under them, an
   inductive definition; and its constructors, induction, cases and
   recursion theorems are all derived.  Datatypes declared together share
   one carrier, built from the raw constructors of every sort: the raw
   trees of the sorts are defined together, as an inductive group, and each
   sort is the comprehension type of its own trees. *)

open Kernel
open Syntax
open Conversion
open Logic
open Rewrite

type arg = Datatype_registry.arg = Field of simple_type | Rec | Nested of Datatype_registry.nesting

type constructor = Datatype_registry.constructor = private {
  name : Ident.t;
  constant : term;
  arguments : arg list;
}

type t = Datatype_registry.t = private {
  ty : simple_type;
  constructors : constructor list;
  shape : Datatype_registry.shape;
  injective : thm list;
  induct : thm;
  cases : thm;
  recursion : thm;
  result_ty : simple_type;
  eliminator : Datatype_registry.eliminator;
  group : Datatype_registry.group option;
}

let argument_type = Datatype_registry.argument_type

module type Nesting = sig
  val resolve : ?providers:(string -> Theory_name.t list) -> Environment.t -> name:Ident.t -> hole:simple_type ->
    sort:int -> simple_type -> Datatype_registry.nesting
end

type group = { datatypes : t list; inhabited : thm list; mutual_induct : thm; mutual_recursion : thm }

module type Package = sig
  val define_group : Environment.t -> ?nesting:(module Nesting) -> ?fields:Ident.t option list list -> Datatype_spec.t -> group
  val define_types : Environment.t -> ?nesting:(module Nesting) -> ?fields:Ident.t option list list -> Datatype_spec.t -> t list
end

let instantiate substitution (datatype : t) =
  let parameters = type_variables datatype.ty in
  let substitution = List.filter (fun (_, parameter) -> type_member (parameter : type_variable :> simple_type) parameters) substitution in
  let ty = substitute_types substitution datatype.ty in
  (* The recursion result is quantified independently of the datatype's
     parameters. An actual parameter may use its old name, so rename that
     auxiliary variable before substituting the parameters. *)
  let renaming =
    if type_member datatype.result_ty (type_variables ty) then
      rename_type_variables_apart
        ~avoid:(type_variables ty @ term_type_variables (conclusion datatype.recursion)) [datatype.result_ty]
    else [] in
  let argument = function
    | Field ty -> Field (substitute_types substitution ty)
    | Rec -> Rec
    | Nested nesting -> Nested (Datatype_registry.instantiate_nesting substitution nesting) in
  Datatype_registry.make ~ty
    ~constructors:(List.map (fun (constructor : constructor) ->
      Datatype_registry.constructor ~name:constructor.name ~constant:(instantiate substitution constructor.constant)
        ~arguments:(List.map argument constructor.arguments)) datatype.constructors)
    ~shape:(Datatype_registry.map_distinct (instantiate_type_variables substitution) datatype)
    ~injective:(List.map (instantiate_type_variables substitution) datatype.injective)
    ~induct:(instantiate_type_variables substitution datatype.induct) ~cases:(instantiate_type_variables substitution datatype.cases)
    ~recursion:(instantiate_type_variables substitution (instantiate_type_variables renaming datatype.recursion))
    ~result_ty:(substitute_types renaming datatype.result_ty)
    ~eliminator:(
        let at theorem = instantiate_type_variables substitution (instantiate_type_variables renaming theorem) in
        Datatype_registry.eliminator
          ~combinator:(instantiate substitution (instantiate renaming datatype.eliminator.combinator))
          ~equations:(List.map at datatype.eliminator.equations))
    ?group:(Option.map (fun (group : Datatype_registry.group) ->
        (* The joint recursion's result types are renamed apart from the
           actual parameters, as the datatype's own result type is. *)
        let results = List.filter (fun ty -> not (type_member ty parameters))
            (term_type_variables (conclusion group.mutual_recursion)) in
        let renaming = rename_type_variables_apart
            ~avoid:(type_variables ty @ term_type_variables (conclusion group.mutual_recursion)) results in
        Datatype_registry.group ~sorts:(List.map (substitute_types substitution) group.sorts) ~sort:group.sort
          ~mutual_induct:(instantiate_type_variables substitution group.mutual_induct)
          ~mutual_recursion:(instantiate_type_variables substitution
                               (instantiate_type_variables renaming group.mutual_recursion)))
        datatype.group) ()

(** The name of a constant that builds the declaration [name] in the given
    role: [list.internal.tree] for the trees of [list], in the namespace
    {!Generated_name} reserves, so no constructor or later declaration of
    the theory can collide with it. *)
let generated role name = Ident.to_string (Generated_name.internal role (Ident.of_string name))

(** The procedure [T.distinct] of a datatype whose distinctness is derived
    from an index: [(C_i xs = C_j ys) = ⊥] for constructions by two of its
    distinct constructors, at any instance of its type, and nothing for any
    other term. *)
let distinctness_conversion basis =
  let constructed = Constructor_distinctness.constructed basis and differ = Constructor_distinctness.differ basis in
  let constants = Array.of_list basis.Constructor_distinctness.constructors in
  fun (_ : Simp.simpset) term ->
    match as_equation term with
    | None -> raise Simp.Not_applicable
    | Some (left, right) -> match constructed left, constructed right with
      | Some (i, xs), Some (j, ys) when i <> j ->
          let instance = type_match (type_of constants.(i)) (type_of (fst (strip_applications left))) [] in
          (* A basis whose laws do not compute its numbers proves nothing. *)
          let rule = try differ i j with Refusal.Refused _ -> raise Simp.Not_applicable in
          specialise_list (xs @ ys) (instantiate_type_variables instance rule)
      | Some _, Some _ | Some _, None | None, Some _ | None, None -> raise Simp.Not_applicable

let with_distinctness ss (basis : Constructor_distinctness.t) =
  let operand = fst (destruct_type (fst (destruct_function_type (type_of basis.index)))) in
  Simp.add_proc ~rule:true ~operand ss (Ident.to_string (Generated_name.member "distinct" (Ident.of_string operand)))
    (Some "=") (distinctness_conversion basis)

(** The procedure of the datatype registered under [name], computed again
    from the basis of its distinctness in its registry entry. *)
let distinctness_procedure environment name =
  let datatype = Datatype_registry.datatype (Environment.datatypes environment) name in
  match datatype.shape with
  | Enumeration { basis; _ } | Indexed { basis; _ } -> distinctness_conversion basis
  | General _ -> Refusal.refuse ("datatype " ^ Ident.to_string name ^ " states its distinctness rules")

(** [theorem] with each variable it binds for a named field of a
    constructor in [named] renamed to that field, so that a proof taking a
    value apart, by cases or by induction, names its parts as the
    declaration does.  A variable binds a field when it is that argument of
    the constructor somewhere in its scope.  Renaming bound variables is
    alpha-conversion. *)
let name_fields named theorem =
  let field_names head =
    List.find_map (fun (constant, names) ->
        if fst (destruct_constant constant) = fst (destruct_constant head) then Some names else None) named in
  let rec field_of v term = match term with
    | Variable _ | Constant _ -> None
    | Abstraction (bound, body, _) -> if term_equal (var_term bound) v then None else field_of v body
    | Application (operator, operand, _) ->
        let head, arguments = strip_applications term in
        (* Only a constant head can be a constructor. *)
        let[@warning "-4"] here = match head with
          | Constant _ ->
              (match field_names head with
               | Some names when List.length names = List.length arguments ->
                   List.find_map (fun (argument, name) -> if term_equal argument v then name else None)
                     (List.combine arguments names)
               | _ -> None)
          | _ -> None in
        (match here with
         | Some _ -> here
         | None -> (match field_of v operator with Some _ as found -> found | None -> field_of v operand)) in
  let rec rename term = match term with
    | Variable _ | Constant _ -> term
    | Application (operator, operand, _) -> make_application (rename operator, rename operand)
    | Abstraction (v, body, _) ->
        let body = rename body in
        (match field_of (var_term v) body with
         | Some name when Ident.basename name <> v.var_name ->
             let others = List.filter (fun free -> not (term_equal free (var_term v))) (free_variables body) in
             let field = variant others (make_variable (Ident.basename name, v.var_ty)) in
             make_abstraction (field, substitute [ (field, v) ] body)
         | _ -> make_abstraction (var_term v, body)) in
  let renamed = rename (conclusion theorem) in
  equality_modus_ponens (alpha (conclusion theorem) renamed) theorem

let inhabited environment (datatype : t) =
  let syntax = Environment.syntax environment and parameters = type_variables datatype.ty in
  match datatype.constructors with
  | [ { arguments = _ :: _ as arguments; constant; _ } ]
    when List.for_all (function Field _ -> true | Rec | Nested _ -> false) arguments ->
      (* A record is the comprehension of its fields' tuple, which needs no
         witness, so it is as inhabited as its fields. *)
      Inhabitance.constructed syntax ~parameters constant datatype.ty
  | constructors ->
      (* Otherwise the search's, or conditional on the fields of the
         chosen constructor when it finds no value, as its declaration
         gave it. *)
      let sorts = match datatype.group with Some group -> group.sorts | None -> [ datatype.ty ] in
      Inhabitance.prove ~constructors:(List.map (fun (constructor : constructor) -> constructor.constant) constructors)
        ?chosen:(Inhabitance.chosen ~sorts constructors) ~sorts syntax ~parameters datatype.ty

module Make (E : Environment.S) (Nat : Nat_representation.S) (Unit : Unit_representation.S) (Tuple : Tuple.S) = struct
  module Paths = struct
    let environment = E.environment

    (** {2 Paths} *)

    (** The names of the path constants, in the prelude's namespace for
        datatypes, which no theory declares. *)
    let path_nil_name = "Prelude.Datatype.path_nil" and path_cons_name = "Prelude.Datatype.path_cons"

    (** The step type variable of the path constants, which every
        datatype instantiates with its own step type. *)
    let step_variable = to_type_variable alpha_type

    (** The type [nat → σ → prop] of paths over the step type [σ]:
        relations from positions to steps. *)
    let path_ty step = make_function_type (nat_type, make_function_type (step, prop_type))

    (** [⊢ path_nil = λi j. ⊥], the empty path. *)
    let path_nil_def =
      let i = make_variable ("i", nat_type) and j = make_variable ("j", alpha_type) in
      Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable (path_nil_name, path_ty alpha_type), make_abstractions ([i; j], falsity_term))))

    (** [⊢ path_cons = λk p i j. (i = Zero ∧ j = k) ∨ (∃i'. i = Suc i' ∧ p i' j)]: the path [p] after the step [k]. *)
    let path_cons_def =
      let k = make_variable ("k", alpha_type) and p = make_variable ("p", path_ty alpha_type) in
      let i = make_variable ("i", nat_type) and j = make_variable ("j", alpha_type) in
      let previous = make_variable ("i'", nat_type) in
      let body = make_disjunction (
          make_conjunction (make_equation (i, zero_term), make_equation (j, k)),
          make_exists (previous, make_conjunction (make_equation (i, make_successor previous), make_applications (p, [previous; j])))) in
      let rhs = make_abstractions ([k; p; i; j], body) in
      Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable (path_cons_name, type_of rhs), rhs)))

    (** The path definitions with the Peano rewrites, for unfolding. *)
    let path_defs = [ path_nil_def; path_cons_def ] @ Nat.peano_rewrites

    (** The generic path constructor, over steps of type [α]. *)
    let generic_path_cons = make_constant (Environment.signature environment) (path_cons_name, [])

    (** [⊢ ∀k p. (path_cons k p = path_nil) = ⊥] and its converse, over
        steps of type [α]. *)
    let generic_path_ne_eqs =
      let k = make_variable ("k", alpha_type) and p = make_variable ("p", path_ty alpha_type) in
      let path_nil = make_constant (Environment.signature environment) (path_nil_name, []) in
      let cons_kp = make_applications (generic_path_cons, [ k; p ]) in
      let h = assumption (make_equation (cons_kp, path_nil)) in
      let falsity = rewrite_rule path_defs (apply_to_theorem (apply_to_theorem h zero_term) k) in
      let ne = not_intro (discharge (conclusion h) falsity) in
      let ne' =
        let h' = make_equation (path_nil, cons_kp) in
        not_intro (discharge h' (modus_ponens (not_elim ne) (sym (assumption h'))))
      in
      generalise_list [ k; p ] (to_equals_falsity ne), generalise_list [ k; p ] (to_equals_falsity ne')

    (** [⊢ ∀k p k' p'. (path_cons k p = path_cons k' p') = (k = k' ∧ p = p')],
        over steps of type [α]. *)
    let generic_path_inj_eq =
      let k = make_variable ("k", alpha_type) and p = make_variable ("p", path_ty alpha_type) in
      let k' = make_variable ("k'", alpha_type) and p' = make_variable ("p'", path_ty alpha_type) in
      let i = make_variable ("i", nat_type) and j = make_variable ("j", alpha_type) in
      let cons k p = make_applications (generic_path_cons, [ k; p ]) in
      let eq = make_equation (cons k p, cons k' p') in
      let h = assumption eq in
      let k_eq = rewrite_rule path_defs (apply_to_theorem (apply_to_theorem h zero_term) k) in
      let pij = rewrite_rule path_defs (apply_to_theorem (apply_to_theorem h (make_successor i)) j) in
      let p_eq = pure_rewrite_rule [ Schemas.eta_ax ] (abstraction_congruence i (abstraction_congruence j pij)) in
      let back =
        let c = assumption (make_conjunction (make_equation (k, k'), make_equation (p, p'))) in
        let ek, ep = conjunct_pair c in
        application_congruence (apply_to_term generic_path_cons ek) ep
      in
      generalise_list [ k; p; k'; p' ] (implication_antisymmetry_rule (discharge eq (conj k_eq p_eq)) (discharge (Internal_error.head (hypotheses back)) back))

    (** A step type: the type [σ] of steps, the step [child i j] to the
        [j]th recursive child of constructor [i], the step [nested i j
        position] to a position of its [j]th nested argument, and the
        rewrites deciding equality of steps. *)
    type steps = {
      ty : simple_type;
      child : int -> int -> term;
      nested : int -> int -> term -> term;
      rewrites : thm list;
    }

    (** The steps of a first-order datatype: child indices, numerals
        decided by the Peano rewrites. *)
    let numeral_steps = {
      ty = nat_type; child = (fun _ j -> Nat.mk_numeral j);
      nested = (fun _ _ _ -> Internal_error.violated "datatype: a first-order datatype has no nested arguments");
      rewrites = Nat.peano_rewrites }

    (** The path constants and laws at a step type. *)
    let step_instance steps = [ (steps.ty, step_variable) ]

    (** The path laws at one step type. *)
    type path_laws = {
      nil_not_cons : thm;  (** [⊢ ∀k p. (path_nil = path_cons k p) = ⊥] *)
      rewrites : thm list;  (** Decide equality between paths built from the steps. *)
    }

    (** The generic path laws at the given steps. *)
    let path_laws steps =
      let at_steps = instantiate_type_variables (step_instance steps) in
      let cons_not_nil, nil_not_cons = generic_path_ne_eqs in
      let cons_not_nil = at_steps cons_not_nil and nil_not_cons = at_steps nil_not_cons
      and cons_injective = at_steps generic_path_inj_eq in
      { nil_not_cons; rewrites = cons_injective :: cons_not_nil :: nil_not_cons :: steps.rewrites }

  end

  module Construction (E : Environment.S) = struct

  open Paths

  let environment = E.environment

  (** The empty path over the given steps, whose type may be declared in
      this construction's signature only. *)
  let path_nil steps = make_constant (Environment.signature environment) (path_nil_name, step_instance steps)

  (** [path_cons k p] over the given steps. *)
  let mk_path_cons steps (k, p) =
    make_applications (make_constant (Environment.signature environment) (path_cons_name, step_instance steps), [ k; p ])

  (** {2 Tuples}

      Fields are kept in tuples; a constructor without fields has the unit
      as its tuple. *)
  module Fields = struct
    (** The tuple type of a list of field types. *)
    let tuple_ty = function [] -> Unit.unit_ty | types -> Tuple.tuple_type types

    (** The tuple of a list of fields. *)
    let tuple = function [] -> Unit.unit_tm | fields -> Tuple.tuple fields

    (** From [|- x_i = y_i] derive [|- tuple xs = tuple ys]. *)
    let tuple_congr = function [] -> reflexive Unit.unit_tm | equations -> Tuple.tuple_congr equations
  end

  open Fields

  (** {2 Specifications} *)


  (** Variables [base1 ... basen] of the given types. *)
  let fresh_vars base tys = List.mapi (fun i ty -> make_variable (base ^ string_of_int (i + 1), ty)) tys

  (** The types of a constructor's non-recursive arguments. *)
  let field_tys args = List.filter_map (function Field ty -> Some ty | Rec | Nested _ -> None) args

  (** The number of a constructor's recursive arguments. *)
  let rec_count args = List.length (List.filter (fun a -> a = Rec) args)

  (** The containers of a constructor's nested arguments, in declared order. *)
  let nestings args = List.filter_map (function Nested nesting -> Some nesting | Field _ | Rec -> None) args

  (** A constructor's arguments as sort [s] of its group sees them: a
      recursive argument of a sibling sort, whose sorts [sorts] lists in
      order, is a field of that sort's type in [types]. *)
  let seen_by types sorts s args =
    let sorts = ref sorts in
    List.map (function
        | Rec -> (match !sorts with
            | s' :: rest -> sorts := rest; if s' = s then Rec else Field types.(s')
            | [] -> Internal_error.violated "datatype: a sort for every recursive argument")
        | Field _ | Nested _ as argument -> argument) args

  (* The container laws apply a presentation's operations as their
     instances do, without reducing them, so their statements are reconciled
     with the package's up to beta and eta conversion. *)
  open Container_proof
  open Conversion_proof

  module Raw = struct
    (** {2 Raw trees} *)

    (** A raw constructor: its field types, the number of its recursive
        children, the certified containers of its nested arguments at the
        carrier and their presentations, its label types, the field types
        followed by the shape type of each nested argument, and its
        definition and constant. *)
    type component = {
      field_types : simple_type list;
      children : int;
      certificates : Container.t list;
      nested : Container.presentation list;
      label_types : simple_type list;
      definition : thm;
      constant : term;
    }

    (** What a component says of a raw constructor at a path below the root,
        over variables for what the component holds: the label type
        [label], the proposition [own] of the root, the relations
        [children] at the children, [stored] and [held] at the nested
        arguments, the path [path] and label [at] of the statement, the
        position [position] of a nested target, and the law. *)
    type descent = {
      label_variable : simple_type;
      own : term;
      held_children : term list;
      stored : term list;
      held_nested : term list;
      path : term;
      at : term;
      position : term option;
      law : thm;
    }

    (** Descent laws by the steps to the children and nested arguments,
        whether the root is a disjunct, and the target's index: the steps
        are terms, compared by the kernel's equality and hash. *)
    module Descents = Hashtbl.Make (struct
        type t = term list * bool * int
        let equal (steps, root, index) (steps', root', index') =
          Bool.equal root root' && Int.equal index index' && List.equal term_equal steps steps'
        let hash (steps, root, index) = Hashtbl.hash (List.map term_hash steps, root, index)
      end)

    type raw = {
      steps : steps;
      laws : path_laws;
      reduce : thm -> thm;  (** Rewrite by the tuple and path laws; the rewrite net is built once. *)
      carrier : simple_type;
      components : component array;
      projections : thm array Lazy.t array;
      extension : (term * thm) Lazy.t;
          (** A variable [c] of the carrier, with
              [⊢ (proj k 0 c, …, proj k (k-1) c) = c]. *)
      descents : descent Descents.t;
          (** The laws [descent_law] has proved. *)
    }
    (** [projections.(i).(j)] is [⊢ proj k j (raw_i xs cs vs) = λp v. body], at
        the variables of {!raw_vars} with no suffix. *)

    let fst_law = top_rewrite_conversion Tuple.Product.fst_pair and snd_law = top_rewrite_conversion Tuple.Product.snd_pair

    (** The label of a node built by a raw constructor: its fields and the
        shapes of its nested arguments. *)
    let label (nested : Container.presentation list) xs vs =
      tuple (xs @ List.map2 (fun (container : Container.presentation) v -> make_application (container.shape, v)) nested vs)

    (** Define the raw constructors on the carrier of path-labelled trees.
        [ctors] gives each constructor's arguments, whose nested containers
        are instantiated at the carrier here. *)
    let rec make_raw steps name ctors =
      let k = List.length ctors in
      let path_ty = path_ty steps.ty in
      let shapes args = List.map (fun (nesting : Datatype_registry.nesting) -> nesting.container.presentation.shape_type) (nestings args) in
      let labels = List.map (fun (_, args) -> field_tys args @ shapes args) ctors in
      let comp_ty labels = make_function_type (path_ty, make_function_type (tuple_ty labels, prop_type)) in
      let carrier = tuple_ty (List.map comp_ty labels) in
      let at_carrier (nesting : Datatype_registry.nesting) =
        Container.instantiate [ carrier, to_type_variable nesting.hole ] nesting.container in
      let define i (_, args) =
        let certificates = List.map at_carrier (nestings args) in
        let nested = List.map (fun (certificate : Container.t) -> certificate.presentation) certificates in
        let xs = fresh_vars "x" (field_tys args) in
        let cs = fresh_vars "c" (List.init (rec_count args) (fun _ -> carrier)) in
        let vs = fresh_vars "v" (List.map (fun (container : Container.presentation) -> container.value_type) nested) in
        let comp i' =
          let p = make_variable ("p", path_ty) and q = make_variable ("q", path_ty) in
          let v = make_variable ("l", tuple_ty (Internal_error.nth labels i')) in
          let base = if i' = i then [ make_conjunction (make_equation (p, path_nil steps), make_equation (v, label nested xs vs)) ] else [] in
          let kid j c =
            make_exists (q, make_conjunction (make_equation (p, mk_path_cons steps (steps.child i j, q)), make_applications (Tuple.project k i' c, [ q; v ])))
          in
          let nest j (container : Container.presentation) value =
            let position = make_variable ("position", container.position_type) and d = make_variable ("d", carrier) in
            make_iterated_exists ([ position; q; d ], make_conjunctions [
                make_equation (p, mk_path_cons steps (steps.nested i j position, q));
                make_applications (container.contents, [ value; position; d ]);
                make_applications (Tuple.project k i' d, [ q; v ]) ])
          in
          let body = match base @ List.mapi kid cs @ List.concat (List.mapi (fun j (container, value) -> [ nest j container value ])
                                                                       (List.combine nested vs)) with
            | [] -> falsity_term | ds -> make_disjunctions ds in
          make_abstractions ([ p; v ], body)
        in
        let raw = make_abstractions (xs @ cs @ vs, tuple (List.init k comp)) in
        let definition = Environment.declare environment (fun signature ->
            new_basic_definition signature (make_equation (make_variable (generated ("raw_" ^ string_of_int i) name, type_of raw), raw))) in
        { field_types = field_tys args; children = rec_count args; certificates; nested; label_types = Internal_error.nth labels i; definition;
          constant = left_side (conclusion definition) }
      in
      let laws = path_laws steps in
      let extension = lazy (let c = make_variable ("c", carrier) in c, Tuple.tuple_eta k c) in
      let r = { steps; laws; reduce = rewrite_rule (Tuple.rewrites @ laws.rewrites); carrier; projections = [||];
                extension; descents = Descents.create 8; components = Array.of_list (List.mapi define ctors) } in
      { r with projections = Array.init k (fun i -> lazy (projections r i)) }

    (** Variables for the fields, children and nested arguments of raw constructor [i]. *)
    and raw_vars r i suffix =
      let component = r.components.(i) in
      (fresh_vars ("x" ^ suffix) component.field_types, fresh_vars ("c" ^ suffix) (List.init component.children (fun _ -> r.carrier)),
       fresh_vars ("v" ^ suffix) (List.map (fun (container : Container.presentation) -> container.value_type) component.nested))

    (** A raw constructor applied to fields, children and nested arguments. *)
    and raw_app r i xs cs vs = make_applications (r.components.(i).constant, xs @ cs @ vs)

    (** Every component of raw constructor [i], by one walk down the spine of
        its tuple: the [j]th step projects the rest left by the one before, so
        no component is unfolded or visited more than once. *)
    and projections r i =
      let k = Array.length r.components in
      let xs, cs, vs = raw_vars r i "" in
      let applied = List.fold_left apply_to_theorem r.components.(i).definition (xs @ cs @ vs) in
      let unfolded = if xs = [] && cs = [] && vs = [] then applied else conversion_rule (operand_conversion list_beta_conversion) applied in
      let rec walk j rest acc =
        let selected = left_side (conclusion rest) in
        if j = k - 1 then List.rev (rest :: acc)
        else
          let first = Tuple.mk_fst selected and second = Tuple.mk_snd selected in
          let project projection law = transitivity (apply_to_term (operator projection) rest) (law (make_application (operator projection, right_side (conclusion rest)))) in
          walk (j + 1) (project second snd_law) (project first fst_law :: acc)
      in
      Array.of_list (walk 0 unfolded [])

    (** The function selecting component [i] of the carrier. *)
    let component r i =
      let c = make_variable ("c", r.carrier) in
      make_abstraction (c, Tuple.project (Array.length r.components) i c)

    (** Evaluate [component r j (raw_i zs es ws) p v], the membership of [(p, v)]
        in component [j] of a raw tree, down to the body of that component.
        The cost is that of component [j], not of the whole tuple. *)
    let component_conversion r j i (zs, es, ws) tm =
      let xs, cs, vs = raw_vars r i "" in
      let lemma = (Lazy.force r.projections.(i)).(j) in
      let lemma = if List.equal term_equal (zs @ es @ ws) (xs @ cs @ vs) then lemma
        else instantiate_theorem (List.combine (zs @ es @ ws) (List.map to_variable (xs @ cs @ vs))) lemma in
      let selected = operator_conversion (operator_conversion (then_conversion beta_conversion (fun _ -> lemma))) tm in
      transitivity selected (list_beta_conversion (right_side (conclusion selected)))

    (** [th : ⊢ component r j (raw_i ..) p v = component r j (raw_i' ..) p v],
        with both sides evaluated to the bodies of their components. *)
    let evaluate_components r j (i, xs, cs, vs) (i', ys, ds, ws) th =
      conversion_rule (then_conversion (left_operand_conversion (component_conversion r j i (xs, cs, vs)))
                   (operand_conversion (component_conversion r j i' (ys, ds, ws)))) th

    (** The same, then reduced by the tuple and path laws. *)
    let compare_components r j own other th = r.reduce (evaluate_components r j own other th)

    (** [⊢ body] for the body of a constructor's own component at the root
        path and its own label: [(nil = nil ∧ v = v) ∨ children]. *)
    let root_label body =
      let own = if is_disjunction body then fst (destruct_disjunction body) else body in
      let at_root, fields = destruct_conjunction own in
      let proof = conj (reflexive (left_side at_root)) (reflexive (left_side fields)) in
      if is_disjunction body then left_disjunction proof (snd (destruct_disjunction body)) else proof

    (** From [Γ ⊢ ∃ȳ. p = path_cons k q ∧ rest] at a path [p] that is not
        built by [path_cons], derive [Γ ⊢ ⊥] by the given refutation of the
        equation. *)
    let rec refute_below refute th =
      let body = conclusion th in
      if is_exists body then
        let bound, inner = destruct_exists body in
        choose bound th (refute_below refute (assumption inner))
      else refute (left_conjunct th)

    (** From [Γ ⊢ body], for the body of another constructor's component at
        the root path, derive [Γ ⊢ ⊥]: it holds only below the root, at
        [path_cons j q], and no such path is [path_nil]. *)
    let rec refute_at_root r th =
      let body = conclusion th in
      if alpha_equal body falsity_term then th
      else if is_disjunction body then
        let left, right = destruct_disjunction body in
        disj_cases th (refute_at_root r (assumption left)) (refute_at_root r (assumption right))
      else
        refute_below (fun at_root ->
            let differs = specialise_list (snd (strip_applications (right_side (conclusion at_root)))) r.laws.nil_not_cons in
            equality_modus_ponens differs at_root) th

    (** [(raw_i xs cs vs = raw_i' ys ds ws) = F] for distinct constructors, by
        comparing the root label of component [i]: raw constructor [i] has
        one, and raw constructor [i'] has none.  No rewriting is needed. *)
    let raw_distinct r i i' =
      let xs, cs, vs = raw_vars r i "" and ys, ds, ws = raw_vars r i' "'" in
      let eq = make_equation (raw_app r i xs cs vs, raw_app r i' ys ds ws) in
      let own = label r.components.(i).nested xs vs in
      let th = apply_to_theorem (apply_to_theorem (apply_to_term (component r i) (assumption eq)) (path_nil r.steps)) own in
      let th = evaluate_components r i (i, xs, cs, vs) (i', ys, ds, ws) th in
      let falsity = refute_at_root r (equality_modus_ponens th (root_label (left_side (conclusion th)))) in
      generalise_list (xs @ cs @ vs @ ys @ ds @ ws) (to_equals_falsity (not_intro (discharge eq falsity)))

    (** [⊢ a_1 = b_1], ..., [⊢ a_n = b_n] from [⊢ tuple as = tuple bs]. *)
    let split_tuple n th =
      if n = 1 then [ th ]
      else
        let left, _ = destruct_equation (conclusion th) in
        let t = variant (free_variables (conclusion th)) (make_variable ("t", type_of left)) in
        List.init n (fun index ->
            let selected = apply_to_term (make_abstraction (t, Tuple.project n index t)) th in
            let reduce = then_conversion beta_conversion Tuple.projection_conversion in
            conversion_rule (then_conversion (left_operand_conversion reduce) (operand_conversion reduce)) selected)

    (** The label equation [⊢ label xs vs = label ys ws] under the hypothesis
        [raw_i xs cs vs = raw_i ys ds ws], from component [i] at the root. *)
    let label_equation r i (xs, cs, vs) (ys, ds, ws) h =
      let nested = r.components.(i).nested in
      let own = label nested xs vs in
      let th = apply_to_theorem (apply_to_theorem (apply_to_term (component r i) h) (path_nil r.steps)) own in
      let th = evaluate_components r i (i, xs, cs, vs) (i, ys, ds, ws) th in
      let other = equality_modus_ponens th (root_label (left_side (conclusion th))) in
      let body = conclusion other in
      let at_root th = right_conjunct th in
      if is_disjunction body then
        let left, right = destruct_disjunction body in
        disj_cases other (at_root (assumption left)) (contradiction (make_equation (own, label nested ys ws)) (refute_at_root r (assumption right)))
      else at_root other

    (** [Γ ⊢ body[b/z]] from [eq : Γ ⊢ a = b] and [th : Γ ⊢ body[a/z]]. *)
    let transport z body eq th =
      let reduce = beta_conversion in
      let congruence = apply_to_term (make_abstraction (z, body)) eq in
      equality_modus_ponens (conversion_rule (then_conversion (left_operand_conversion reduce) (operand_conversion reduce)) congruence) th

    (** [⊢ c = d] for carriers from [⊢ proj j c = proj j d] for every component [j]. *)
    let carrier_extensionality r c d comps =
      (* The expansion of a value into its components is proved once, as its
         proof is quadratic in their number. *)
      let variable, extension = Lazy.force r.extension in
      let at value = instantiate_theorem [ value, to_variable variable ] extension in
      transitivity (sym (at c)) (transitivity (tuple_congr comps) (at d))

    (** [⊢ r = s] from [th : ⊢ r q l = s q l], for relations [r] and [s] and
        variables [q] and [l] free in neither nor in the hypotheses. *)
    let component_extensionality q l th =
      let pointwise variable th =
        let left, right = destruct_equation (conclusion th) in
        let relation term = fst (destruct_application term) in
        transitivity (sym (Schemas.eta (relation left)))
          (transitivity (abstraction_congruence variable th) (Schemas.eta (relation right))) in
      pointwise q (pointwise l th)

    (** A target of a path below the root: a child, or a position of a nested
        argument. *)
    type target = To_child of int | To_nested of int

    (** [⊢ found = sought], for [found] of the form
        [∃p' q'. d. (p = p' ∧ q = q') ∧ B p' q'] and [sought] the existential
        [∃d. B p q], where [p'] and [q'] are determined by the equations. *)
    let determined found sought =
      let forward =
        choose_chain_fresh (free_variables sought) 3 (assumption found) (fun bound body ->
            let equations, rest = conjunct_pair body in
            let first, second = conjunct_pair equations in
            let at_given = substitution_rule [ sym first; sym second ] rest in
            exists sought (Internal_error.nth bound 2) at_given) in
      let backward =
        let d, body = destruct_exists sought in
        let rec matrix term count = if count = 0 then term else matrix (snd (destruct_exists term)) (count - 1) in
        let first, second = destruct_conjunction (fst (destruct_conjunction (matrix found 3))) in
        let p = left_side first and q = left_side second in
        choose d (assumption sought)
          (exists_chain found [ p; q; d ] (conj (conj (reflexive p) (reflexive q)) (assumption body))) in
      implication_antisymmetry_rule (discharge found forward) (discharge sought backward)

    (** [descent_law r i root target] is what a component of raw constructor
        [i] says at a path [path_cons s q], [s] the step to [target]: that
        the child holds there, as [⊢ (own ∨ …) = child_j q l], or that some
        value stored at the position does, as
        [⊢ (own ∨ …) = (∃d. stored_n position d ∧ held_n d q l)]. The
        left side is the component's body, with the root disjunct
        [path_cons s q = path_nil ∧ own] when [root], over the relations the
        component holds at the children and nested arguments. The statement
        depends on the steps alone, so it is proved once for all the
        components, and the constructors, that share them; rewriting each
        component instead would make injectivity cubic in the number of
        constructors. *)
    let descent_law r i root target =
      let component_i = r.components.(i) in
      let child_steps = List.init component_i.children (r.steps.child i) in
      let positions = List.mapi (fun n (container : Container.presentation) ->
          make_variable ("position" ^ string_of_int (n + 1), container.position_type)) component_i.nested in
      let nested_steps = List.mapi (r.steps.nested i) positions in
      let index = match target with To_child j -> j | To_nested n -> component_i.children + n in
      let key = child_steps @ nested_steps, root, index in
      match Descents.find_opt r.descents key with
      | Some descent -> descent
      | None ->
          let taken = List.map destruct_type_variable (type_variables r.carrier @ type_variables r.steps.ty
              @ List.concat_map (fun (container : Container.presentation) -> type_variables container.position_type)
                component_i.nested) in
          let rec apart name = if List.mem name taken then apart (name ^ "'") else make_type_variable name in
          let label_variable = apart "label" and path_ty = path_ty r.steps.ty in
          let relation_ty = make_function_type (path_ty, make_function_type (label_variable, prop_type)) in
          let own = make_variable ("own", prop_type) in
          let held_children = fresh_vars "child" (List.map (fun _ -> relation_ty) child_steps) in
          let stored = fresh_vars "stored" (List.map (fun (container : Container.presentation) ->
              make_function_type (container.position_type, make_function_type (r.carrier, prop_type))) component_i.nested) in
          let held_nested = fresh_vars "held" (List.map (fun _ -> make_function_type (r.carrier, relation_ty)) component_i.nested) in
          let path = make_variable ("q", path_ty) and at = make_variable ("l", label_variable) in
          let below = make_variable ("q'", path_ty) and d = make_variable ("d", r.carrier) in
          let position, step = match target with
            | To_child j -> None, r.steps.child i j
            | To_nested n ->
                let position = make_variable ("position", (Internal_error.nth component_i.nested n).position_type) in
                Some position, r.steps.nested i n position in
          let here = mk_path_cons r.steps (step, path) in
          let into step = make_equation (here, mk_path_cons r.steps (step, below)) in
          let roots = if root then [ make_conjunction (make_equation (here, path_nil r.steps), own) ] else [] in
          let children = List.map2 (fun step relation ->
              make_exists (below, make_conjunction (into step, make_applications (relation, [ below; at ]))))
              child_steps held_children in
          let nests = List.map2 (fun (position, step) (stored, held) ->
              make_iterated_exists ([ position; below; d ], make_conjunctions
                [ into step; make_applications (stored, [ position; d ]); make_applications (held, [ d; below; at ]) ]))
              (List.combine positions nested_steps) (List.combine stored held_nested) in
          let body = make_disjunctions (roots @ children @ nests) in
          let expected = match target, position with
            | To_child j, _ -> make_applications (Internal_error.nth held_children j, [ path; at ])
            | To_nested n, Some position ->
                make_exists (d, make_conjunction (make_applications (Internal_error.nth stored n, [ position; d ]),
                                                  make_applications (Internal_error.nth held_nested n, [ d; path; at ])))
            | To_nested _, None -> Internal_error.violated "datatype: a nested target has a position" in
          let law = rewrite_conversion (Tuple.rewrites @ r.laws.rewrites) body in
          (* A nested argument's disjunct is left as
             [∃position' q' d. (position = position' ∧ q = q') ∧ …]. *)
          let law = match target with
            | To_child _ -> law
            | To_nested _ -> transitivity law (determined (right_side (conclusion law)) expected) in
          if not (alpha_equal (right_side (conclusion law)) expected) then
            Internal_error.violated "datatype: a path below the root does not select its own disjunct";
          let descent = { label_variable; own; held_children; stored; held_nested; path; at; position; law } in
          Descents.add r.descents key descent;
          descent

    (** [Γ ⊢ E[own] = E[other]], beta-normal, from [h : Γ ⊢ raw_i own =
        raw_i other]: component [k'] of both sides at the path below the root
        to [target], at the path [q] and label [l] returned with it, where
        [E] is [child_j]'s component [k'] for a child, and
        [∃d. contents v position d ∧ proj k' d q l] for a nested argument
        at the position [position]. *)
    let below_root r i k' target h ?position (xs, cs, vs) (ys, ds, ws) =
      let k = Array.length r.components and component_i = r.components.(i) in
      let descent = descent_law r i (i = k') target in
      let label_ty = tuple_ty r.components.(k').label_types in
      let at_label = [ label_ty, to_type_variable descent.label_variable ] in
      let instance term = to_variable (Kernel.instantiate at_label term) in
      let q = descent.path and l = Kernel.instantiate at_label descent.at in
      let law = instantiate_type_variables at_label descent.law in
      let positions = match position, descent.position with
        | Some position, Some generic -> [ position, to_variable generic ]
        | None, None -> []
        | Some _, None | None, Some _ -> Internal_error.violated "datatype: a position for a nested target alone" in
      let d = make_variable ("d", r.carrier) in
      let side (xs, cs, vs) =
        let own = if i <> k' then [] else
            [ make_equation (l, label component_i.nested xs vs), instance descent.own ] in
        let children = List.map2 (fun child relation -> Tuple.project k k' child, instance relation)
            cs descent.held_children in
        let stored = List.map2 (fun ((container : Container.presentation), value) relation ->
            make_application (container.contents, value), instance relation)
            (List.combine component_i.nested vs) descent.stored in
        let held = List.map (fun relation -> make_abstraction (d, Tuple.project k k' d), instance relation)
            descent.held_nested in
        conversion_rule beta_normalise_conversion
          (instantiate_theorem (own @ children @ stored @ held @ positions) law) in
      let step = match target, position with
        | To_child j, _ -> r.steps.child i j
        | To_nested n, Some position -> r.steps.nested i n position
        | To_nested _, None -> Internal_error.violated "datatype: a nested target has a position" in
      let here = mk_path_cons r.steps (step, q) in
      let compared = evaluate_components r k' (i, xs, cs, vs) (i, ys, ds, ws)
          (apply_to_theorem (apply_to_theorem (apply_to_term (component r k') h) here) l) in
      let compared = conversion_rule beta_normalise_conversion compared in
      q, l, transitivity (sym (side (xs, cs, vs))) (transitivity compared (side (ys, ds, ws)))

    (** [Γ ⊢ ∀position x. contents mine position x ⇒ contents theirs position x]
        for nested argument [n], from [h : Γ ⊢ raw_i own = raw_i other] and
        [shapes : Γ ⊢ shape mine = shape theirs]. *)
    let contained r i n h own other shapes =
      let k = Array.length r.components in
      let certificate = Internal_error.nth r.components.(i).certificates n in
      let p = certificate.presentation in
      let nth_nested (_, _, vs) = Internal_error.nth vs n in
      let mine = nth_nested own and theirs = nth_nested other in
      let into, _, _ = Container.admissibility_rules certificate mine and _, onto, _ = Container.admissibility_rules certificate theirs in
      let avoid = free_variables_of_list (conclusion h :: conclusion shapes :: hypotheses h @ hypotheses shapes) in
      let position = variant avoid (make_variable ("position", p.position_type)) in
      let x = variant (position :: avoid) (make_variable ("x", r.carrier)) in
      let stored_term = make_applications (p.contents, [ mine; position; x ]) in
      let stored = assumption stored_term in
      let into = specialise position into in
      let some_stored = fst (destruct_implication (conclusion into)) in
      let bound, body = destruct_exists some_stored in
      let enabled = modus_ponens into (exists some_stored x (by_normal (substitute [ x, to_variable bound ] body) stored)) in
      let enabled = by_normal (make_applications (p.enabled, [ make_application (p.shape, mine); position ])) enabled in
      let z = variant (x :: position :: avoid) (make_variable ("z", p.shape_type)) in
      let enabled = transport z (make_applications (p.enabled, [ z; position ])) shapes enabled in
      let some = discharge_premise (specialise position onto) enabled in
      let found = choose_chain_fresh (x :: position :: avoid) 1 some (fun bound theirs_stored ->
          let y = Internal_error.head bound in
          let _, _, mine_functional = Container.admissibility_rules certificate mine
          and _, _, theirs_functional = Container.admissibility_rules certificate theirs in
          (* Below the position, the tree [raw_i own] has what [raw_i other]
             has there: the only value each stores at it. *)
          let comps = List.init k (fun j ->
              let q, l, same = below_root r i j (To_nested n) h ~position own other in
              let projected value = make_applications (Tuple.project k j value, [ q; l ]) in
              let across same (from, from_stored) (to_, to_stored) functional =
                let below = assumption (projected from) in
                let sought, found = destruct_equation (conclusion same) in
                let bound, body = destruct_exists sought in
                let witness = exists sought from
                    (by_normal (substitute [ from, to_variable bound ] body) (conj from_stored below)) in
                let other_witness = equality_modus_ponens same witness in
                let bound, body = destruct_exists found in
                let avoid = y :: x :: position :: q :: l :: avoid
                    @ free_variables_of_list (conclusion to_stored :: hypotheses other_witness @ hypotheses to_stored) in
                let d = variant avoid bound in
                let body = substitute [ d, to_variable bound ] body in
                let held, at_d = conjunct_pair (assumption body) in
                let specialised = specialise_list [ position; d; to_ ] functional in
                let premise = fst (destruct_implication (conclusion specialised)) in
                let value = discharge_premise specialised (by_normal premise (conj held to_stored)) in
                let c = variant (d :: avoid) (make_variable ("c", r.carrier)) in
                discharge (projected from) (choose d other_witness (transport c (projected c) value at_d)) in
              let forward = across same (x, stored) (y, theirs_stored) theirs_functional in
              let backward = across (sym same) (y, theirs_stored) (x, stored) mine_functional in
              component_extensionality q l (implication_antisymmetry_rule forward backward)) in
          let same = carrier_extensionality r x y comps in
          let c = variant (y :: x :: position :: avoid) (make_variable ("c", r.carrier)) in
          transport c (make_applications (p.contents, [ theirs; position; c ])) (sym same) theirs_stored) in
      generalise_list [ position; x ] (discharge stored_term found)

    (** [Γ ⊢ v = w] for nested argument [n] of raw constructor [i], from
        [h : Γ ⊢ raw_i own = raw_i other] and [shapes : Γ ⊢ shape v =
        shape w]: equal shapes and contents determine the value. *)
    let nested_equation r i n h own other shapes =
      let certificate = Internal_error.nth r.components.(i).certificates n in
      let nth_nested (_, _, vs) = Internal_error.nth vs n in
      let v = nth_nested own and w = nth_nested other in
      let forward = contained r i n h own other shapes and backward = contained r i n (sym h) other own (sym shapes) in
      let position, x = match fst (strip_forall (conclusion forward)) with [ position; x ] -> position, x
        | _ -> Internal_error.violated "datatype: contents relate positions to values" in
      let pointwise = implication_antisymmetry_rule (specialise_list [ position; x ] forward) (specialise_list [ position; x ] backward) in
      let eta = Matching.eta_conversion in
      let eta_both th = conversion_rule (then_conversion (left_operand_conversion eta) (operand_conversion eta)) th in
      let contents = eta_both (abstraction_congruence position (eta_both (abstraction_congruence x pointwise))) in
      discharge_premise (specialise_list [ v; w ] (Container.separating certificate)) (conj shapes contents)

    (** [(raw_i xs cs vs = raw_i ys ds ws) = (x1 = y1 /\ ... /\ c1 = d1 /\ ... /\ v1 = w1 /\ ...)]. *)
    let raw_injective r i =
      let xs, cs, vs = raw_vars r i "" and ys, ds, ws = raw_vars r i "'" in
      let component_i = r.components.(i) in
      let eq = make_equation (raw_app r i xs cs vs, raw_app r i ys ds ws) in
      let h = assumption eq in
      let label_eqs =
        if component_i.label_types = [] then []
        else if component_i.nested = [] then
          let th = compare_components r i (i, xs, cs, vs) (i, ys, ds, ws)
              (apply_to_theorem (apply_to_theorem (apply_to_term (component r i) h) (path_nil r.steps)) (tuple xs)) in
          conj_parts (List.length xs) th
        else split_tuple (List.length component_i.label_types) (label_equation r i (xs, cs, vs) (ys, ds, ws) h)
      in
      let field_eqs = List.filteri (fun index _ -> index < List.length xs) label_eqs in
      let child_eq j c d =
        let k = Array.length r.components in
        let comp_eq i' =
          let q, l, same = below_root r i i' (To_child j) h (xs, cs, vs) (ys, ds, ws) in
          component_extensionality q l same in
        carrier_extensionality r c d (List.init k comp_eq)
      in
      let child_eqs = List.mapi (fun j (c, d) -> child_eq j c d) (List.combine cs ds) in
      let nested_eqs = List.mapi (fun n shapes -> nested_equation r i n h (xs, cs, vs) (ys, ds, ws) shapes)
          (List.filteri (fun index _ -> index >= List.length xs) label_eqs) in
      let forward = list_conj (field_eqs @ child_eqs @ nested_eqs) in
      let back =
        let parts = conj_parts (List.length xs + List.length cs + List.length vs) (assumption (conclusion forward)) in
        List.fold_left application_congruence (reflexive component_i.constant) parts
      in
      generalise_list (xs @ cs @ vs @ ys @ ds @ ws) (implication_antisymmetry_rule (discharge eq forward) (discharge (conclusion forward) back))

  end

  open Raw

  (** {2 The datatype} *)

  module Theorems = struct
    (** Variables for constructor [i]: its arguments in declared order, and
       separately its fields, its recursive children and its nested
       arguments.  The [j]th recursive child has type [children j], [dty]
       unless one sort of a group refers to another. *)
    let ctor_vars ?children args_spec dty suffix =
      let children = Option.value children ~default:(fun _ -> dty) in
      let _, _, _, rev_args, xs, ts, us =
        List.fold_left
          (fun (nx, nt, nu, acc, xs, ts, us) a ->
            match a with
            | Field ty ->
                let x = make_variable ("x" ^ suffix ^ string_of_int (nx + 1), ty) in
                (nx + 1, nt, nu, x :: acc, xs @ [ x ], ts, us)
            | Rec ->
                let t = make_variable ("t" ^ suffix ^ string_of_int (nt + 1), children nt) in
                (nx, nt + 1, nu, t :: acc, xs, ts @ [ t ], us)
            | Nested _ ->
                let u = make_variable ("u" ^ suffix ^ string_of_int (nu + 1), Datatype_registry.argument_type dty a) in
                (nx, nt, nu + 1, u :: acc, xs, ts, us @ [ u ]))
          (0, 0, 0, [], [], [], []) args_spec
      in
      (List.rev rev_args, xs, ts, us)

    (** The distinctness of a type: its shape, or, for a type of several
        constructors that is no enumeration, the rules its construction
        proved, which its eliminator indexes once it is specified. *)
    type distinctness = Shape of Datatype_registry.shape | Proved of thm list

    type representation = {
      subtype : Subtype.t;
      constants : term list;
      distinctness : distinctness;
      distinct_at : int -> int -> thm;
          (** The distinctness of constructors [i] and [i'], without a search. *)
      injectivity : thm list;
      induction : thm;
      cases : thm;
    }

    (** A nested argument's container and laws at the datatype [dty] and
        its carrier: its container in [dty], the map [rep]-ing its values
        into the carrier, and the instances of its laws. *)
    type nested_at = {
      source : Container.t;
      mapping : term;
      contents_map : thm;
      injective : thm;
      lift : thm;
      every_law : thm;
    }

    let nested_at dty carrier (nesting : Datatype_registry.nesting) =
      let source = [ dty, to_type_variable nesting.hole ] in
      let both = source @ [ carrier, to_type_variable nesting.target ] in
      { source = Container.instantiate source nesting.container;
        mapping = Kernel.instantiate both nesting.mapping;
        contents_map = instantiate_type_variables both nesting.contents_map;
        injective = instantiate_type_variables both nesting.injective;
        lift = instantiate_type_variables both nesting.lift;
        every_law = instantiate_type_variables source nesting.every_law }

    (** [every P u], beta-normal, with [⊢ every P u = Container.every c P u]. *)
    let every_premise (nested : nested_at) predicate value =
      let law = specialise_list [ predicate; value ] nested.every_law in
      let normal = beta_normalise_conversion (left_side (conclusion law)) in
      right_side (conclusion normal), transitivity (sym normal) law

    (** The [n] conjuncts of a term, none when [n] is zero. *)
    let conj_list term n = if n = 0 then [] else if n = 1 then [ term ] else split_n destruct_conjunction n term

    (** The [n] conjuncts of an assumed conjunction, none when [n] is zero. *)
    let conj_list_theorems term n = if n = 0 then [] else conj_parts n (assumption term)

    (** [∀ȳ. A ⇒ B] or [∀ȳ. B]: its variables, premise and conclusion. *)
    let open_clause term =
      let variables, body = strip_forall term in
      if is_implication body then
        let premise, conclusion = destruct_implication body in
        variables, Some premise, conclusion
      else variables, None, body

    (** Declare a group of datatypes over one carrier: the raw trees of
        each sort, defined together as an inductive group; each sort's
        comprehension type and constructors; their distinctness and
        injectivity; the joint induction of the group; and each sort's own
        induction and cases.  [names] are the sorts, [ctors] the
        constructors of every sort in order, [owner.(i)] the sort of
        constructor [i] and [rec_sorts.(i)] the sorts of its recursive
        arguments.  A sort's own induction treats the arguments of its
        siblings as fields; for a group of one it is the joint induction.
        Nested arguments occur in groups of one only. *)
    let prove_type steps names parameters ctors owner rec_sorts =
      let name = Internal_error.head names and m = List.length names in
      let sorts = List.init m Fun.id in
      let r = make_raw steps name ctors in
      let k = (Array.length r.components) in
      let specs = List.map snd ctors in
      let child_sort i j = Internal_error.nth rec_sorts.(i) j in
      let own s = List.filter (fun i -> owner.(i) = s) (List.init k Fun.id) in
      (* The least sets of raw trees closed under the raw constructors: a raw
         tree whose children and whose nested arguments' stored values are
         trees of their sorts. *)
      let tvars = Array.of_list (List.map (fun s ->
          make_variable ((if m = 1 then "tr" else "tr" ^ string_of_int (s + 1)), make_function_type (r.carrier, prop_type))) sorts) in
      let tvar = tvars.(0) in
      let stored_trees (container : Container.presentation) value =
        let position = make_variable ("position", container.position_type) and d = make_variable ("d", r.carrier) in
        make_iterated_forall ([ position; d ], make_implication (make_applications (container.contents, [ value; position; d ]),
                                                                 make_application (tvar, d))) in
      let tree_clause i =
        let xs, cs, vs = raw_vars r i "" in
        let concl_tm = make_application (tvars.(owner.(i)), raw_app r i xs cs vs) in
        let premises = List.mapi (fun j c -> make_application (tvars.(child_sort i j), c)) cs
                       @ List.map2 stored_trees r.components.(i).nested vs in
        let body = if premises = [] then concl_tm else make_implication (make_conjunctions premises, concl_tm) in
        make_iterated_forall (xs @ cs @ vs, body)
      in
      let rules = make_conjunctions (List.init k tree_clause) in
      let trees =
        if m = 1 then [ Inductive.new_inductive_closure environment (Ident.of_string (generated "tree" name)) rules ]
        else Inductive.new_mutual_inductive_closure environment
            (List.mapi (fun s sort -> Ident.of_string (generated "tree" sort), tvars.(s)) names) rules
      in
      let tree_inducts = Array.of_list (List.map (fun (tree : Inductive.closure) -> tree.closure_induct) trees) in
      let tree_consts = Array.of_list (List.map (fun sort ->
          make_constant (Environment.signature environment) (generated "tree" sort, [])) names) in
      let tree_const = tree_consts.(0) in
      let tree_rule_list = (Internal_error.head trees).Inductive.closure_rules in
      let cvar = make_variable ("c", r.carrier) in
      let sts = Array.of_list (List.mapi (fun s sort -> Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string sort; representation = Ident.of_string (generated "rep" sort);
            parameters; predicate = make_abstraction (cvar, make_application (tree_consts.(s), cvar)) })) names) in
      let dtys = Array.map (fun (st : Subtype.t) -> st.ty) sts in
      (* The first sort, the only one of a group with nested arguments. *)
      let st = sts.(0) and dty = dtys.(0) in
      let rep_at s t = make_application (sts.(s).Subtype.rep, t) in
      let vars i suffix = ctor_vars ~children:(fun j -> dtys.(child_sort i j)) (Internal_error.nth specs i) dty suffix in
      (* The variables of constructor [i] as its own sort sees them, which
         its facts are stated with. *)
      let local_vars i suffix = ctor_vars (seen_by dtys rec_sorts.(i) owner.(i) (Internal_error.nth specs i)) dtys.(owner.(i)) suffix in
      let nested = Array.of_list (List.map (fun args -> List.map (nested_at dty r.carrier) (nestings args)) specs) in
      let mapped (nested : nested_at) u = make_applications (nested.mapping, [ st.Subtype.rep; u ]) in
      (* [⊢ ∀position d. contents (map rep u) position d ⇒ tree d]: the values
         a nested argument stores are representations. *)
      let stored_representations (nested : nested_at) u rule_premise =
        let positions, body = strip_forall rule_premise in
        let position, d = match positions with [ position; d ] -> position, d
          | _ -> Internal_error.violated "datatype: a nested premise binds a position and a value" in
        let stored, _ = destruct_implication body in
        let law = specialise_list [ st.Subtype.rep; u; position; d ] nested.contents_map in
        let witness = equality_modus_ponens law (by_normal (left_side (conclusion law)) (assumption stored)) in
        let x, inner = destruct_exists (conclusion witness) in
        let x' = variant (free_variables rule_premise @ free_variables (conclusion witness)) x in
        let inner = substitute [ x', to_variable x ] inner in
        let same = right_conjunct (assumption inner) in
        let member = equality_modus_ponens (apply_to_term tree_const (sym same)) (Subtype.member_rep st x') in
        generalise_list [ position; d ] (discharge stored (choose x' witness member))
      in
      (* Constructors, by unique choice from the raw constructors. *)
      let make_ctor i (cname, _) =
        let args, xs, ts, us = vars i "" in
        let images = List.map2 mapped nested.(i) us in
        let children = List.mapi (fun j t -> rep_at (child_sort i j) t) ts in
        let raw = raw_app r i xs children images in
        let rule = specialise_list (xs @ children @ images) (Internal_error.nth tree_rule_list i) in
        let member =
          if ts = [] && us = [] then rule
          else
            let premises = conj_list (fst (destruct_implication (conclusion rule))) (List.length ts + List.length us) in
            let nested_premises = List.filteri (fun index _ -> index >= List.length ts) premises in
            modus_ponens rule (list_conj (List.mapi (fun j t -> Subtype.member_rep sts.(child_sort i j) t) ts
                                          @ List.map2 (fun (n, u) premise -> stored_representations n u premise)
                                              (List.combine nested.(i) us) nested_premises)) in
        let ue = Subtype.unique_element sts.(owner.(i)) raw member in
        Environment.declare environment (fun signature -> new_specification signature cname (Schemas.unique_skolem args (generalise_list args ue)))
      in
      let con_reps = List.mapi make_ctor ctors in
      let consts = List.map (fun (cname, _) -> make_constant (Environment.signature environment) (cname, [])) ctors in
      let ctor_app i args = make_applications (Internal_error.nth consts i, args) in
      (* Distinctness.  The representations of distinct constructions are
         distinct raw trees: the constructors' specifications carry the
         equation across. *)
      let distinct i i' =
        let args, _, _, _ = local_vars i "" and args', _, _, _ = local_vars i' "'" in
        let eq = make_equation (ctor_app i args, ctor_app i' args') in
        let raws = transitivity (sym (specialise_list args (Internal_error.nth con_reps i)))
            (transitivity (apply_to_term sts.(owner.(i)).Subtype.rep (assumption eq)) (specialise_list args' (Internal_error.nth con_reps i'))) in
        let left, right = destruct_equation (conclusion raws) in
        let separate = specialise_list (snd (strip_applications left) @ snd (strip_applications right)) (raw_distinct r i i') in
        let falsity = equality_modus_ponens separate raws in
        generalise_list (args @ args') (to_equals_falsity (not_intro (discharge eq falsity)))
      in
      (* Only one of each unordered pair is derived; its converse follows by
         symmetry of equality, at the cost of a few rules, not a rewrite.
         Every ordered pair is still published, since the simplifier needs a
         rule per pair to rewrite each equation of constructors to ⊥; the
         interface's [distinct] says why a linear set would weaken it. *)
      let flipped i i' th =
        let args, _, _, _ = local_vars i "" and args', _, _, _ = local_vars i' "'" in
        let eq = make_equation (ctor_app i args, ctor_app i' args') in
        let falsity = equality_modus_ponens (specialise_list (args' @ args) th) (sym (assumption eq)) in
        generalise_list (args @ args') (to_equals_falsity (not_intro (discharge eq falsity)))
      in
      let table = Array.make_matrix k k None in
      for i = 0 to k - 1 do
        for i' = i + 1 to k - 1 do
          if owner.(i) = owner.(i') then begin
            let th = distinct i i' in
            table.(i).(i') <- Some th;
            table.(i').(i) <- Some (flipped i' i th)
          end
        done
      done;
      let distinct_at i i' = match table.(i).(i') with Some th -> th | None -> invalid_arg "datatype: distinct_at" in
      let distinctness s = match own s with
        | [] | [ _ ] -> Shape (Datatype_registry.general_shape [])
        | own -> Proved (List.concat_map (fun i -> List.filter_map (fun i' ->
            if i = i' then None else Some (distinct_at i i')) own) own) in
      (* [⊢ ∀u u'. (map rep u = map rep u') = (u = u')]: mapping the
         injective representation is injective. *)
      let mapped_injective (nested : nested_at) =
        let u = make_variable ("u", (nested.source.presentation.value_type)) in
        let u' = make_variable ("u'", type_of u) in
        let equation = make_equation (mapped nested u, mapped nested u') in
        let injective = modus_ponens (specialise_list [ st.Subtype.rep; u; u' ] nested.injective) st.Subtype.injective in
        let forward = modus_ponens injective (by_normal (fst (destruct_implication (conclusion injective))) (assumption equation)) in
        let same = make_equation (u, u') in
        let back = apply_to_term (make_application (nested.mapping, st.Subtype.rep)) (assumption same) in
        generalise_list [ u; u' ] (implication_antisymmetry_rule (discharge equation forward) (discharge same back))
      in
      (* Injectivity. *)
      let injective i =
        let args, _, _, _ = local_vars i "" and args', _, _, _ = local_vars i "'" in
        if args = [] then None
        else
          let th1 = sym (specialise_matching_list [ ctor_app i args; ctor_app i args' ] (Subtype.rep_inj_eq sts.(owner.(i)))) in
          let stages =
            then_conversion (pure_rewrite_conversion [ Internal_error.nth con_reps i ])
              (then_conversion (pure_rewrite_conversion [ raw_injective r i ])
                 (pure_rewrite_conversion (List.map Subtype.rep_inj_eq (Array.to_list sts) @ List.map mapped_injective nested.(i))))
          in
          Some (generalise_list (args @ args') (conversion_rule (operand_conversion stages) th1))
      in
      let injective_ths s = List.filter_map injective (own s) in
      (* Structural induction: the hypothesis holds of each recursive child
         and of every value each nested argument stores. *)
      let pvars = Array.of_list (List.map (fun s ->
          make_variable ((if m = 1 then "p" else "p" ^ string_of_int (s + 1)), make_function_type (dtys.(s), prop_type))) sorts) in
      let pvar = pvars.(0) in
      let step_tm i =
        let args, _, ts, us = vars i "" in
        let concl_tm = make_application (pvars.(owner.(i)), ctor_app i args) in
        let hypotheses = List.filter_map (fun arg ->
            match List.find_index (term_equal arg) ts with
            | Some j -> Some (make_application (pvars.(child_sort i j), arg))
            | None -> match List.find_index (term_equal arg) us with
              | Some j -> Some (fst (every_premise (Internal_error.nth nested.(i) j) pvar arg))
              | None -> None) args in
        let body = if hypotheses = [] then concl_tm else make_implication (make_conjunctions hypotheses, concl_tm) in
        make_iterated_forall (args, body)
      in
      let steps_tm = make_conjunctions (List.init k step_tm) in
      let step_ths = conj_parts k (assumption steps_tm) in
      let dvars = Array.map (fun dty -> variant (Array.to_list pvars) (make_variable ("d", dty))) dtys in
      let r_body s c =
        make_conjunction (make_application (tree_consts.(s), c),
                          make_forall (dvars.(s), make_implication (make_equation (rep_at s dvars.(s), c), make_application (pvars.(s), dvars.(s))))) in
      let instances = List.map (fun s -> make_abstraction (cvar, r_body s cvar)) sorts in
      let tree_insts = Array.map (fun induct -> beta_rule (specialise_list instances induct)) tree_inducts in
      let clauses = conj_list (fst (destruct_implication (conclusion tree_insts.(0)))) k in
      (* The hypotheses in the declared order of the recursive and nested arguments. *)
      let interleave i child_ps nested_ps =
        let children = ref child_ps and nesteds = ref nested_ps in
        List.filter_map (function
            | Rec -> (match !children with p :: rest -> children := rest; Some p | [] -> None)
            | Nested _ -> (match !nesteds with p :: rest -> nesteds := rest; Some p | [] -> None)
            | Field _ -> None) (Internal_error.nth specs i)
      in
      let closure i clause =
        let s = owner.(i) in
        let st = sts.(s) and pvar = pvars.(s) and dvar = dvars.(s) and rep_of = rep_at s in
        let variables, premise, _ = open_clause clause in
        let args, _, ts, us = vars i "" in
        let nfields = List.length r.components.(i).field_types and nchildren = r.components.(i).children in
        let xs = List.filteri (fun index _ -> index < nfields) variables in
        let cs = List.filteri (fun index _ -> index >= nfields && index < nfields + nchildren) variables in
        let vs = List.filteri (fun index _ -> index >= nfields + nchildren) variables in
        let prems = match premise with None -> [] | Some premise -> conj_list_theorems premise (List.length cs + List.length vs) in
        let child_prems = List.filteri (fun index _ -> index < List.length cs) prems in
        let nested_prems = List.filteri (fun index _ -> index >= List.length cs) prems in
        (* The tree part of each premise. *)
        let trees = List.map left_conjunct child_prems in
        let stored_trees = List.map (fun premise ->
            let positions, body = strip_forall (conclusion premise) in
            let stored, _ = destruct_implication body in
            generalise_list positions (discharge stored (left_conjunct (modus_ponens (specialise_list positions premise) (assumption stored)))))
            nested_prems in
        let tree_raw =
          let rule = specialise_list (xs @ cs @ vs) (Internal_error.nth tree_rule_list i) in
          if cs = [] && vs = [] then rule else modus_ponens rule (list_conj (trees @ stored_trees))
        in
        let rep_d = make_equation (rep_of dvar, raw_app r i xs cs vs) in
        let avoid = Array.to_list dvars @ Array.to_list pvars @ args @ variables in
        (* Each child is a representation. *)
        let child_exists = List.mapi (fun j (c, tr) -> equality_modus_ponens (Subtype.range_at sts.(child_sort i j) c) tr) (List.combine cs trees) in
        (* Each nested argument is the image of a value of the datatype. *)
        let nested_exists = List.map2 (fun (n, v) stored ->
            let lift = specialise_list [ st.Subtype.rep; v ] n.lift in
            let _, rest = destruct_implication (conclusion lift) in
            let lift = modus_ponens lift st.Subtype.injective in
            let images, _ = destruct_implication rest in
            let positions, body = strip_forall images in
            let stored_value, _ = destruct_implication body in
            let tree = discharge_premise (specialise_list positions stored) (assumption stored_value) in
            let image = equality_modus_ponens (Subtype.range_at st (Internal_error.nth positions 1)) tree in
            discharge_premise lift (generalise_list positions (discharge stored_value image)))
            (List.combine nested.(i) vs) stored_trees in
        let rec choose_all exs acc =
          match exs with
          | [] ->
              let chosen = List.rev acc in
              let child_chosen = List.filteri (fun index _ -> index < List.length cs) chosen in
              let nested_chosen = List.filteri (fun index _ -> index >= List.length cs) chosen in
              let replacement = List.combine ts (List.map fst child_chosen) @ List.combine us (List.map fst nested_chosen) in
              let args' = List.map (fun a -> match assoc_term a replacement with Some t -> t | None -> a) args in
              (* [P t] for each child, from the premise at its representation. *)
              let child_ps = List.map2 (fun (t, e) premise -> modus_ponens (specialise t (right_conjunct premise)) e) child_chosen child_prems in
              (* [every P u] for each nested argument, from the premise at
                 each stored value's representation. *)
              let nested_ps = List.map2 (fun ((u, e), n) premise ->
                  let _, law = every_premise n pvar u in
                  let positions, body = strip_forall (right_side (conclusion law)) in
                  let stored, _ = destruct_implication body in
                  let position, x = match positions with [ position; x ] -> position, x
                    | _ -> Internal_error.violated "datatype: every binds a position and a value" in
                  let contents_law = specialise_list [ st.Subtype.rep; u; position; rep_of x ] n.contents_map in
                  let some_stored = right_side (conclusion contents_law) in
                  let bound, body = destruct_exists some_stored in
                  let image = equality_modus_ponens (sym contents_law)
                      (exists some_stored x (by_normal (substitute [ x, to_variable bound ] body)
                                               (conj (assumption stored) (reflexive (rep_of x))))) in
                  let image = pure_rewrite_rule [ e ] image in
                  let held = discharge_premise (specialise_list [ position; rep_of x ] premise) image in
                  let px = modus_ponens (specialise x (right_conjunct held)) (reflexive (rep_of x)) in
                  equality_modus_ponens (sym law) (generalise_list [ position; x ] (discharge stored px)))
                  (List.combine nested_chosen nested.(i)) nested_prems in
              let con_eq =
                transitivity (specialise_list args' (Internal_error.nth con_reps i))
                  (List.fold_left application_congruence (reflexive (make_applications (r.components.(i).constant, xs)))
                     (List.map snd child_chosen @ List.map snd nested_chosen))
              in
              let c_app = ctor_app i args' in
              let d_eq = modus_ponens (specialise_list [ dvar; c_app ] st.Subtype.injective) (transitivity (assumption rep_d) (sym con_eq)) in
              let step = specialise_list args' (Internal_error.nth step_ths i) in
              let p_c = if child_ps = [] && nested_ps = [] then step else modus_ponens step (list_conj (interleave i child_ps nested_ps)) in
              equality_modus_ponens (apply_to_term pvar (sym d_eq)) p_c
          | ex :: rest ->
              let s, body = destruct_exists (conclusion ex) in
              let t = variant (avoid @ List.map fst acc) (make_variable ((if List.length acc < List.length cs then "t" else "u")
                                                                      ^ string_of_int (List.length acc + 1), type_of s)) in
              let e = assumption (substitute [ (t, to_variable s) ] body) in
              choose t ex (choose_all rest ((t, e) :: acc))
        in
        let th = conj tree_raw (generalise dvar (discharge rep_d (choose_all (child_exists @ nested_exists) []))) in
        generalise_list variables (match premise with None -> th | Some premise -> discharge premise th)
      in
      let closures = list_conj (List.mapi closure clauses) in
      let p_d s =
        let all_c = modus_ponens tree_insts.(s) closures and dvar = dvars.(s) in
        let rb = modus_ponens (specialise (rep_at s dvar) all_c) (Subtype.member_rep sts.(s) dvar) in
        generalise dvar (modus_ponens (specialise dvar (right_conjunct rb)) (reflexive (rep_at s dvar)))
      in
      let mutual_induct = generalise_list (Array.to_list pvars) (discharge steps_tm (list_conj (List.map p_d sorts))) in
      (* A sort's own induction, from the joint one at the trivial property
         of every other sort: the hypotheses at its siblings' arguments are
         then trivial and dropped, and its siblings' steps hold outright. *)
      let local_induct s =
        if m = 1 then mutual_induct
        else
          let p = make_variable ("p", make_function_type (dtys.(s), prop_type)) in
          let local_step i =
            let args, _, ts, _ = local_vars i "" in
            let concl_tm = make_application (p, ctor_app i args) in
            let hypotheses = List.filter_map (fun arg ->
                if List.exists (term_equal arg) ts then Some (make_application (p, arg)) else None) args in
            make_iterated_forall (args, if hypotheses = [] then concl_tm else make_implication (make_conjunctions hypotheses, concl_tm))
          in
          let local_steps_tm = make_conjunctions (List.map local_step (own s)) in
          let local_ths = conj_parts (List.length (own s)) (assumption local_steps_tm) in
          let trivial s' = if s' = s then p else make_abstraction (make_variable ("d", dtys.(s')), truth_term) in
          let inst = beta_rule (specialise_list (List.map trivial sorts) mutual_induct) in
          let step i step_term =
            let args, premise, _ = open_clause step_term in
            let proved =
              if owner.(i) <> s then truth
              else
                let local = specialise_list args (Internal_error.nth local_ths (Internal_error.expected "the position" (List.find_index (Int.equal i) (own s)))) in
                let hypotheses = match premise with
                  | None -> []
                  | Some premise -> conj_list_theorems premise (List.length rec_sorts.(i)) in
                match List.filteri (fun j _ -> child_sort i j = s) hypotheses with
                | [] -> local
                | own_hypotheses -> modus_ponens local (list_conj own_hypotheses)
            in
            generalise_list args (match premise with Some premise -> discharge premise proved | None -> proved)
          in
          let steps = conj_list (fst (destruct_implication (conclusion inst))) k in
          let all = modus_ponens inst (list_conj (List.mapi step steps)) in
          generalise p (discharge local_steps_tm (Internal_error.nth (conj_parts m all) s))
      in
      (* Cases, by induction, whose hypotheses go unused. *)
      let cases_of s induct =
        let own = own s and dvar = dvars.(s) in
        let n = List.length own in
        let case_body d =
          make_disjunctions
            (List.map (fun i ->
                 let args, _, _, _ = local_vars i "" in
                 make_iterated_exists (args, make_equation (d, ctor_app i args))) own)
        in
        let inst = beta_rule (specialise (make_abstraction (dvar, case_body dvar)) induct) in
        let cases_steps = conj_list (fst (destruct_implication (conclusion inst))) n in
        let step index step_term =
          let args, premise, conclusion_term = open_clause step_term in
          let c_app = ctor_app (Internal_error.nth own index) args in
          let ds = split_n destruct_disjunction n conclusion_term in
          let proved = disj_inject ds index (exists_chain (Internal_error.nth ds index) args (reflexive c_app)) in
          generalise_list args (match premise with Some p -> discharge p proved | None -> proved)
        in
        modus_ponens inst (list_conj (List.mapi step cases_steps))
      in
      let representation s =
        let own = own s and induct = local_induct s in
        { subtype = sts.(s); constants = List.map (Internal_error.nth consts) own;
          distinctness = distinctness s;
          distinct_at = (fun index index' -> distinct_at (Internal_error.nth own index) (Internal_error.nth own index'));
          injectivity = injective_ths s; induction = induct; cases = cases_of s induct }
      in
      List.map representation sorts, mutual_induct

    (** {2 The recursion theorem} *)

    (** A nested argument's container and laws at the datatype [dty] and a
        result type [xty]: the type [body[xty/hole]]
        of its result, and the laws lifting a relation and a function from
        the datatype to the result type through it, with [related g u w]
        building the lifted relation as those laws state it. *)
    type nested_result = {
      result_type : simple_type;
      related : term -> term -> term -> term;
      relate_unique : thm;
      related_map : thm;
      map_law : thm;
      result_every_law : thm;
    }

    let nested_result dty xty (nesting : Datatype_registry.nesting) =
      let source = [ dty, to_type_variable nesting.hole ] in
      let both = source @ [ xty, to_type_variable nesting.target ] in
      (* The law's fresh element type is chosen in the hole, which must
         still be a type variable then. *)
      let relate_unique = Container.relate_unique nesting.container in
      let relation = Internal_error.head (fst (strip_forall (conclusion relate_unique))) in
      let element = fst (destruct_function_type (snd (destruct_function_type (type_of relation)))) in
      let related relation value other = Datatype_registry.related nesting ~element:dty relation value other in
      { result_type = substitute_types [ xty, to_type_variable nesting.hole ] nesting.body; related;
        relate_unique = instantiate_type_variables (source @ [ xty, to_type_variable element ]) relate_unique;
        related_map = instantiate_type_variables both nesting.related_map;
        map_law = instantiate_type_variables both nesting.map_law;
        result_every_law = instantiate_type_variables source nesting.every_law }

    (** [public n h u], the public map of [h] over [u], beta-normal, and
        [⊢ public n h u = mapping h u]. *)
    let public_image n h u =
      let law = specialise_list [ h; u ] n.map_law in
      let normal = beta_normalise_conversion (left_side (conclusion law)) in
      right_side (conclusion normal), transitivity (sym normal) law

    (** The recursion theorem of a group of [m] sorts, proved through the
       graphs of its functions: one inductive relation for each sort, the
       relations defined together.  [ctors] are the constructors of every
       sort in order, [owner.(i)] the sort of constructor [i],
       [rec_sorts.(i)] the sorts of its recursive arguments, and [induct]
       the joint induction, its steps in that order.  Each sort has its own
       result type variable, and the function [f_i] of constructor [i]
       computes the result at its sort from its arguments and the results
       [r1 ... rn] at its recursive and nested arguments, in declared order:
       [fn_s t] at a recursive argument [t] of sort [s], and the public map
       of [fn] over a nested argument, which occurs in a group of one only.
       For a group of one sort the theorem is

       [⊢ ∀f1 ... fk. ∃!fn. ∧_i ∀args. fn (C_i args) = f_i args r1 ... rn],

       and for a group of several, whose functions have results of different
       types and so form no one value, existence and uniqueness are stated
       apart:

       [⊢ ∀f1 ... fk. (∃fn1 ... fnm. E[fn̄]) ∧
                     (∀g1 ... gm g'1 ... g'm. E[ḡ] ∧ E[ḡ'] ⇒ g1 = g'1 ∧ ... ∧ gm = g'm)],

       [E[fn̄]] being the conjunction of the equations of every constructor.
       Returns the theorem and the result type variables in sort order. *)
    let prove_recursion avoid names ctors dtys consts owner rec_sorts induct distinct_at injective_of =
      let k = List.length ctors and m = Array.length dtys in
      let specs = List.map snd ctors in
      let sorts = List.init m Fun.id in
      let child_sort i j = Internal_error.nth rec_sorts.(i) j in
      let own s = List.filter (fun i -> owner.(i) = s) (List.init k Fun.id) in
      let local_index i = Internal_error.expected "the position" (List.find_index (Int.equal i) (own owner.(i))) in
      (* The result types are also apart from the holes and targets of nested
         arguments, so that they survive their instantiation. *)
      let holes = List.concat_map (fun args -> List.concat_map (fun (nesting : Datatype_registry.nesting) ->
          [ destruct_type_variable nesting.hole; destruct_type_variable nesting.target ]) (nestings args)) specs in
      let taken = avoid @ holes @ List.concat_map (fun dty -> List.map destruct_type_variable (type_variables dty)) (Array.to_list dtys) in
      let rec fresh_tys i taken count =
        if count = 0 then []
        else
          let n = Notation.type_variable i in
          if List.mem n taken then fresh_tys (i + 1) taken count
          else make_type_variable n :: fresh_tys (i + 1) (n :: taken) (count - 1)
      in
      let xtys = Array.of_list (fresh_tys 0 taken m) in
      let vars i suffix = ctor_vars ~children:(fun j -> dtys.(child_sort i j)) (Internal_error.nth specs i) dtys.(owner.(i)) suffix in
      let nested = Array.of_list (List.map (fun args -> List.map (nested_result dtys.(0) xtys.(0)) (nestings args)) specs) in
      (* The recursive arguments of constructor [i], each with its sort, and
         its nested arguments, in declared order. *)
      let recursive i =
        let args, _, ts, us = vars i "" in
        List.filter_map (fun arg ->
            match List.find_index (term_equal arg) ts with
            | Some j -> Some (`Child (arg, child_sort i j))
            | None -> match List.find_index (term_equal arg) us with
              | Some j -> Some (`Stored (arg, Internal_error.nth nested.(i) j))
              | None -> None) args in
      let result_type = function `Child (_, s) -> xtys.(s) | `Stored (_, n) -> n.result_type in
      let rvars i suffix = List.mapi (fun j r -> make_variable ("y" ^ suffix ^ string_of_int (j + 1), result_type r)) (recursive i) in
      let fty i =
        let args, _, _, _ = vars i "" in
        List.fold_right (fun a b -> make_function_type (type_of a, b)) (args @ rvars i "") xtys.(owner.(i))
      in
      let fs = List.init k (fun i -> make_variable ("f" ^ string_of_int (i + 1), fty i)) in
      let ctor_app i args = make_applications (Internal_error.nth consts i, args) in
      let f_app i args ys = make_applications (Internal_error.nth fs i, args @ ys) in
      let numbered base s = if m = 1 then base else base ^ string_of_int (s + 1) in
      (* [relates graphs r y]: [graph_s t y] at a recursive argument [t] of
         sort [s], and the lifted relation between a nested argument and [y]. *)
      let relates graphs r y = match r with
        | `Child (t, s) -> make_applications (graphs.(s), [ t; y ])
        | `Stored (u, n) -> n.related graphs.(0) u y in
      let gvars = Array.of_list (List.map (fun s ->
          make_variable (numbered "graph" s, make_function_type (dtys.(s), make_function_type (xtys.(s), prop_type)))) sorts) in
      let g_clause i =
        let args, _, _, _ = vars i "" and ys = rvars i "" in
        let concl_tm = make_applications (gvars.(owner.(i)), [ ctor_app i args; f_app i args ys ]) in
        let body =
          if ys = [] then concl_tm
          else make_implication (make_conjunctions (List.map2 (relates gvars) (recursive i) ys), concl_tm)
        in
        make_iterated_forall (args @ ys, body)
      in
      let rules = make_conjunctions (List.init k g_clause) in
      let graphs = Array.of_list (
          if m = 1 then [ Inductive.new_inductive_definition environment (Ident.of_string (generated "graph" (Internal_error.head names))) rules ]
          else (Inductive.new_mutual_inductive_definition environment
                  (List.mapi (fun s sort -> Ident.of_string (generated "graph" sort), gvars.(s)) names) rules).relations) in
      let gs = Array.map (fun (graph : Inductive.t) -> graph.const) graphs in
      let g_app s d y = make_applications (gs.(s), [ d; y ]) in
      let rule_at i args ys prems =
        let rule = specialise_list (args @ ys) (Internal_error.nth graphs.(owner.(i)).Inductive.rules (local_index i)) in
        if prems = [] then rule
        else
          let premises = conj_list (fst (destruct_implication (conclusion rule))) (List.length prems) in
          modus_ponens rule (list_conj (List.map2 by_normal premises prems))
      in
      let dvars = Array.map (fun dty -> make_variable ("d", dty)) dtys in
      let yvars = Array.map (fun xty -> make_variable ("y", xty)) xtys in
      (* The results of the functions [hs] at the recursive and nested
         arguments of constructor [i]. *)
      let results hs i = List.map (function
          | `Child (t, s) -> make_application (hs.(s), t)
          | `Stored (u, n) -> fst (public_image n hs.(0) u)) (recursive i) in
      (* [⊢ related G u (public h u)], from [holds [position; x] stored :
         ⊢ G x (h x)] under [stored : contents u position x]. *)
      let mapped_related n relation h u holds =
        let law = specialise_list [ relation; h; u ] n.related_map in
        let premise, _ = destruct_implication (conclusion law) in
        let positions, body = strip_forall premise in
        let stored, wanted = destruct_implication body in
        let proved = generalise_list positions (discharge stored (by_normal wanted (holds positions (assumption stored)))) in
        let _, equation = public_image n h u in
        let mapped = right_side (conclusion equation) in
        let related = by_normal (n.related relation u mapped) (modus_ponens law proved) in
        let w = variant (free_variables_of_list (conclusion related :: hypotheses related)) (make_variable ("w", n.result_type)) in
        transport w (n.related relation u w) (sym equation) related
      in
      (* [⊢ Container.every c P u] from the induction hypothesis [every P u]. *)
      let every_hypothesis n predicate u hypothesis =
        let law = specialise_list [ predicate; u ] n.result_every_law in
        equality_modus_ponens law (by_normal (left_side (conclusion law)) hypothesis)
      in
      (* The joint induction at [λd. body s d] for each sort [s], with its
         step clauses. *)
      let induction_at body =
        let inst = beta_rule (specialise_list (List.map (fun s -> make_abstraction (dvars.(s), body s dvars.(s))) sorts) induct) in
        inst, conj_list (fst (destruct_implication (conclusion inst))) k
      in
      (* Every value of [G] at [C_i args] is [f_i args ys], given
         [gs : relates G r_j y_j] and [us : ∃!y. relates G r_j y]. *)
      let canon i args ys gs us avoid =
        let s = owner.(i) in
        let c_app = ctor_app i args in
        let target = f_app i args ys in
        let yv = variant avoid (make_variable ("y", xtys.(s))) in
        let g_y = g_app s c_app yv in
        let cases_inst = specialise_list [ c_app; yv ] graphs.(s).Inductive.cases in
        let ds = split_n destruct_disjunction (List.length (own s)) (right_side (conclusion cases_inst)) in
        let nargs = List.length args and r = List.length ys in
        let branch local th =
          let i' = Internal_error.nth (own s) local in
          let results' = List.length (recursive i') in
          let n_i' = List.length (Internal_error.nth specs i') + results' in
          choose_chain_fresh (avoid @ [ yv ]) n_i' th (fun ws body_th ->
              let parts = conj_parts (if results' > 0 then 2 else 1) body_th in
              let eq_con, eq_y = conjunct_pair (Internal_error.head parts) in
              if i' <> i then contradiction (make_equation (yv, target)) (equality_modus_ponens (top_rewrite_conversion (distinct_at i i') (conclusion eq_con)) eq_con)
              else
                let arg_eqs = if nargs = 0 then [] else conj_parts nargs (pure_rewrite_rule [ injective_of i ] eq_con) in
                let back = List.map sym arg_eqs in
                let ys' = List.filteri (fun j _ -> j >= nargs) ws in
                let prems = if r = 0 then [] else conj_parts r (Internal_error.nth parts 1) in
                let y_back =
                  List.map2
                    (fun (y', prem) (y_j, (g, u)) ->
                      sym (discharge_premise (specialise_list [ y_j; y' ] (uniqueness u)) (conj g (substitution_rule back prem))))
                    (List.combine ys' prems) (List.combine ys (List.combine gs us))
                in
                substitution_rule (back @ y_back) eq_y)
        in
        generalise yv (discharge g_y (disj_elim ds (equality_modus_ponens cases_inst (assumption g_y)) branch 0))
      in
      (* Each graph is functional, by joint induction. *)
      let unique_at s d = make_unique_exists (yvars.(s), g_app s d yvars.(s)) in
      let graph_unique =
        let inst, clauses = induction_at unique_at in
        let step i clause =
          let s = owner.(i) in
          let args, premise, _ = open_clause clause in
          let c_app = ctor_app i args in
          let rs = recursive i in
          let hypotheses = match premise with None -> [] | Some p -> conj_list_theorems p (List.length rs) in
          let us = List.map2 (fun r hypothesis -> match r with
              | `Child _ -> hypothesis
              | `Stored (u, n) ->
                  discharge_premise (specialise_list [ gs.(0); u ] n.relate_unique)
                    (every_hypothesis n (make_abstraction (dvars.(0), unique_at 0 dvars.(0))) u hypothesis)) rs hypotheses in
          let ys = rvars i "" in
          let avoid = fs @ args @ ys @ Array.to_list dvars @ Array.to_list yvars in
          let rec choose_all us_left ys_left gs =
            match (us_left, ys_left) with
            | [], [] ->
                let gs = List.rev gs in
                let gc = rule_at i args ys gs in
                let can = canon i args ys gs us avoid in
                let exist_th = exists (make_exists (yvars.(s), g_app s c_app yvars.(s))) (f_app i args ys) gc in
                let a = variant avoid (make_variable ("a", xtys.(s))) in
                let b = variant (a :: avoid) (make_variable ("b", xtys.(s))) in
                let h = make_conjunction (g_app s c_app a, g_app s c_app b) in
                let ha, hb = conjunct_pair (assumption h) in
                let uniq = generalise_list [ a; b ] (discharge h (transitivity (modus_ponens (specialise a can) ha) (sym (modus_ponens (specialise b can) hb)))) in
                uexists_intro exist_th uniq
            | u :: us_rest, y :: ys_rest ->
                let ex = existence u in
                let bv, body = destruct_exists (conclusion ex) in
                choose y ex (choose_all us_rest ys_rest (assumption (substitute [ (y, to_variable bv) ] body) :: gs))
            | _ -> Internal_error.violated "the recursion witnesses and their variables differ in number"
          in
          let th = choose_all us ys [] in
          generalise_list args (match premise with Some p -> discharge p th | None -> th)
        in
        Array.of_list (conj_parts m (modus_ponens inst (list_conj (List.mapi step clauses))))
      in
      let sks = Array.mapi (fun s unique -> Schemas.unique_skolem [ dvars.(s) ] unique) graph_unique in
      let fn_tys = Array.mapi (fun s dty -> make_function_type (dty, xtys.(s))) dtys in
      let fnvs = Array.of_list (List.map (fun s -> variant fs (make_variable (numbered "fn" s, fn_tys.(s)))) sorts) in
      let eq_tm hs i =
        let args, _, _, _ = vars i "" in
        make_iterated_forall (args, make_equation (make_application (hs.(owner.(i)), ctor_app i args), f_app i args (results hs i)))
      in
      let eqs_tm hs = make_conjunctions (List.init k (eq_tm hs)) in
      (* From [ghs.(s) : ∀d. G_s d (h_s d)] for every sort derive the
         equations for [hs]. *)
      let equations hs ghs =
        list_conj
          (List.init k (fun i ->
               let s = owner.(i) in
               let args, _, _, _ = vars i "" in
               let c_app = ctor_app i args in
               let prems = List.map (function
                   | `Child (t, s') -> specialise t ghs.(s')
                   | `Stored (u, n) -> mapped_related n gs.(0) hs.(0) u (fun positions _ -> specialise (Internal_error.nth positions 1) ghs.(0)))
                   (recursive i) in
               let g_rule = rule_at i args (results hs i) prems in
               let u = uniqueness (specialise c_app graph_unique.(s)) in
               generalise_list args (modus_ponens (specialise_list [ make_application (hs.(s), c_app); operand (conclusion g_rule) ] u) (conj (specialise c_app ghs.(s)) g_rule))))
      in
      (* From the equations for [hs] derive [∀d. G_s d (h_s d)] for every
         sort, by joint induction. *)
      let graph_of_equations hs eqs_th =
        let at s d = g_app s d (make_application (hs.(s), d)) in
        let inst, clauses = induction_at at in
        let eq_list = conj_parts k eqs_th in
        let step i clause =
          let s = owner.(i) in
          let args, premise, _ = open_clause clause in
          let c_app = ctor_app i args in
          let rs = recursive i in
          let hypotheses = match premise with None -> [] | Some p -> conj_list_theorems p (List.length rs) in
          let prems = List.map2 (fun r hypothesis -> match r with
              | `Child _ -> hypothesis
              | `Stored (u, n) ->
                  let every = every_hypothesis n (make_abstraction (dvars.(0), at 0 dvars.(0))) u hypothesis in
                  mapped_related n gs.(0) hs.(0) u (fun positions stored -> discharge_premise (specialise_list positions every) stored)) rs hypotheses in
          let g_rule = rule_at i args (results hs i) prems in
          let eq = specialise_list args (Internal_error.nth eq_list i) in
          let th = equality_modus_ponens (apply_to_term (make_application (gs.(s), c_app)) (sym eq)) g_rule in
          generalise_list args (match premise with None -> th | Some p -> discharge p th)
        in
        Array.of_list (conj_parts m (modus_ponens inst (list_conj (List.mapi step clauses))))
      in
      let exist_eqs =
        let ghs = Array.mapi (fun s fnv -> assumption (make_forall (dvars.(s), g_app s dvars.(s) (make_application (fnv, dvars.(s)))))) fnvs in
        let eqs = equations fnvs ghs in
        let witnessed = exists_chain (make_iterated_exists (Array.to_list fnvs, conclusion eqs)) (Array.to_list fnvs) eqs in
        List.fold_right (fun s th -> choose fnvs.(s) (existence sks.(s)) th) sorts witnessed
      in
      let functions suffix avoid =
        Array.of_list (List.fold_left (fun chosen s ->
            let name = if m = 1 then "g" ^ suffix else "g" ^ suffix ^ string_of_int (s + 1) in
            chosen @ [ variant (chosen @ avoid) (make_variable (name, fn_tys.(s))) ]) [] sorts) in
      let hs = functions "" (Array.to_list fnvs @ fs) in
      let hs' = functions "'" (Array.to_list hs @ Array.to_list fnvs @ fs) in
      let hyp_tm = make_conjunction (eqs_tm hs, eqs_tm hs') in
      let e1, e2 = conjunct_pair (assumption hyp_tm) in
      let gh1 = graph_of_equations hs e1 and gh2 = graph_of_equations hs' e2 in
      let same = list_conj (List.map (fun s ->
          modus_ponens (specialise_list [ hs.(s); hs'.(s) ] (uniqueness sks.(s))) (conj gh1.(s) gh2.(s))) sorts) in
      let uniq_eqs = generalise_list (Array.to_list hs @ Array.to_list hs') (discharge hyp_tm same) in
      let theorem = if m = 1 then uexists_intro exist_eqs uniq_eqs else conj exist_eqs uniq_eqs in
      (generalise_list fs theorem, xtys)

    (** The own recursion theorem of sort [s] of a group of several, as
       {!prove_recursion} states that of a group of one: over the
       constructors [local] of the sort, whose arguments of its siblings are
       fields, with a result type variable apart from [avoid] and the type
       of the sort.  It is the group's recursion [mutual], its result types
       [xtys] instantiated at that variable for [s] and at the unit for its
       siblings: each function of [s] passes over the units its siblings
       give, and every function of a sibling gives the unit.  Uniqueness at
       [s] is that of the function with the constant functions of its
       siblings. *)
    let local_recursion avoid mutual xtys s dtys ctors consts owner rec_sorts local =
      let k = List.length ctors and m = Array.length dtys in
      let sorts = List.init m Fun.id in
      let own = List.filter (fun i -> owner.(i) = s) (List.init k Fun.id) in
      let position i = Internal_error.expected "the position" (List.find_index (Int.equal i) own) in
      let dty = dtys.(s) in
      let names = avoid @ List.map destruct_type_variable (type_variables dty) in
      let rec fresh_ty i =
        let n = Notation.type_variable i in
        if List.mem n names then fresh_ty (i + 1) else make_type_variable n
      in
      let xty = fresh_ty 0 in
      let local_specs = Array.of_list (List.map snd local) in
      let local_vars n = ctor_vars local_specs.(n) dty "" in
      let local_children n = let args, _, ts, _ = local_vars n in List.filter (fun a -> List.exists (term_equal a) ts) args in
      let local_fs = List.mapi (fun n _ ->
          let args, _, _, _ = local_vars n in
          make_variable ("f" ^ string_of_int (n + 1),
                         List.fold_right (fun ty result -> make_function_type (ty, result))
                           (List.map type_of args @ List.map (fun _ -> xty) (local_children n)) xty))
          local in
      let fn_ty = make_function_type (dty, xty) in
      let fnv = variant local_fs (make_variable ("fn", fn_ty)) in
      let ctor_app i args = make_applications (Internal_error.nth consts i, args) in
      let eq_tm h n =
        let args, _, _, _ = local_vars n in
        make_iterated_forall (args, make_equation (make_application (h, ctor_app (Internal_error.nth own n) args),
                                                   make_applications (Internal_error.nth local_fs n,
                                                                      args @ List.map (fun t -> make_application (h, t)) (local_children n))))
      in
      let eqs_tm h = make_conjunctions (List.mapi (fun n _ -> eq_tm h n) local) in
      let instance = List.map (fun s' -> (if s' = s then xty else Unit.unit_ty), to_type_variable xtys.(s')) sorts in
      (* The function of each constructor of the group. *)
      let algebra i =
        let args, _, ts, _ =
          ctor_vars ~children:(fun j -> dtys.(Internal_error.nth rec_sorts.(i) j)) (snd (Internal_error.nth ctors i)) dtys.(owner.(i)) "" in
        let ys = List.mapi (fun j _ ->
            make_variable ("y" ^ string_of_int (j + 1), if Internal_error.nth rec_sorts.(i) j = s then xty else Unit.unit_ty)) ts in
        let body =
          if owner.(i) <> s then Unit.unit_tm
          else make_applications (Internal_error.nth local_fs (position i), args @ List.filteri (fun j _ -> Internal_error.nth rec_sorts.(i) j = s) ys) in
        make_abstractions (args @ ys, body)
      in
      let instantiated = beta_rule (specialise_list (List.init k algebra) (instantiate_type_variables instance mutual)) in
      let existence_part, uniqueness_part = conjunct_pair instantiated in
      let exist_eqs =
        choose_chain_fresh (fnv :: local_fs) m existence_part (fun chosen equations ->
            let parts = conj_parts k equations in
            exists (make_exists (fnv, eqs_tm fnv)) (Internal_error.nth chosen s) (list_conj (List.map (Internal_error.nth parts) own)))
      in
      let h1 = variant (fnv :: local_fs) (make_variable ("g", fn_ty)) in
      let h2 = variant (h1 :: fnv :: local_fs) (make_variable ("g'", fn_ty)) in
      let hyp_tm = make_conjunction (eqs_tm h1, eqs_tm h2) in
      let e1, e2 = conjunct_pair (assumption hyp_tm) in
      (* The function at [s] with the constant functions of its siblings. *)
      let family h = List.map (fun s' ->
          if s' = s then h else make_abstraction (make_variable ("d", dtys.(s')), Unit.unit_tm)) sorts in
      let applied = beta_rule (specialise_list (family h1 @ family h2) uniqueness_part) in
      let both, _ = destruct_implication (conclusion applied) in
      let first, second = destruct_conjunction both in
      let equations eqs required =
        let own_eqs = conj_parts (List.length own) eqs in
        list_conj (List.mapi (fun i part ->
            if owner.(i) = s then Internal_error.nth own_eqs (position i)
            else
              let bound, body = strip_forall part in
              generalise_list bound (reflexive (left_side body))) (split_n destruct_conjunction k required))
      in
      let same = modus_ponens applied (conj (equations e1 first) (equations e2 second)) in
      let uniq_eqs = generalise_list [ h1; h2 ] (discharge hyp_tm (Internal_error.nth (conj_parts m same) s)) in
      (generalise_list local_fs (uexists_intro exist_eqs uniq_eqs), xty)

  end

  open Theorems

  (** {2 Enumerations}

      A datatype without parameters whose constructors take no arguments is
      an enumeration: the comprehension of the numbers below the number [k]
      of its constructors, constructor [i] standing for [i], and its
      representation is the index [T.index] of its interface. The numbers
      are stated as the source spells them, as the natural numerals
      [0], [1], [2], … ({!Natural_numeral}), so that [k] constructors take
      [O(k log k)] symbols to number, and each is computed to successor form
      only inside the proofs that step through it. Its other
      theorems are those the general construction proves, statement for
      statement and name for name, derived from the numbers instead of from
      trees: no step compares two constructors. Distinctness, one rule for
      each ordered pair, is [k²] rules, so none is proved when the type is
      declared: a simplification procedure, [T.distinct], proves the one an
      equation of two constructors needs, and the list is proved only for
      a reader that asks for it ({!Datatype_registry.distinct}). *)
  module Enumeration = struct
    (** Whether a datatype is an enumeration. *)
    let applies parameters ctors = parameters = [] && List.for_all (fun (_, args) -> args = []) ctors

    (** The numbers below [k] in successor form, each the successor of the
        one before, so that numbers in different theorems are the same
        terms. *)
    let successors k =
      let numbers = Array.make k zero_term in
      for i = 1 to k - 1 do numbers.(i) <- make_successor numbers.(i - 1) done;
      numbers

    (** The basis of an enumeration's distinctness: its index, its
        constructors and their index values. *)
    let distinctness_basis ~index ~constructors ~values ~laws =
      Constructor_distinctness.make ~index ~constructors ~values ~laws ~zero_not_suc:Nat.zero_not_suc_eq ~suc_inj:Nat.suc_inj

    (** The index of an enumeration: its representation [T.index], the
        values [⊢ T.index C_i = i], and [⊢ ∀x y. (T.index x = T.index y) =
        (x = y)], from the injectivity of the representation, so that
        equality of the enumeration is equality of numbers. *)
    let index st con_reps =
      let x = make_variable ("x", st.Subtype.ty) and y = make_variable ("y", st.Subtype.ty) in
      let same_index = make_equation (make_application (st.Subtype.rep, x), make_application (st.Subtype.rep, y)) in
      let index_injective = generalise_list [ x; y ]
          (prove_iff same_index (make_equation (x, y))
             (modus_ponens (specialise_list [ x; y ] st.Subtype.injective))
             (apply_to_term st.Subtype.rep)) in
      Datatype_registry.enumeration ~index:st.Subtype.rep ~values:(Array.to_list con_reps) ~index_injective

    (** The comprehension, constructors, distinctness, cases and induction
        theorems of an enumeration, as {!Theorems.prove_type} gives those of
        any datatype, with each constructor's index [⊢ T.index C_i = i]
        and the numerals. *)
    let prove_type name ctors numerals =
      let k = List.length ctors in
      let numbers = Array.init k (Natural_numeral.numeral numerals) in
      (* [m = 0 ∨ m = 1 ∨ … ∨ m = k − 1]. *)
      let below m = List.init k (fun i -> make_equation (m, numbers.(i))) in
      let n = make_variable ("n", nat_type) in
      let st = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string name; representation = Generated_name.member "index" (Ident.of_string name);
            parameters = []; predicate = make_abstraction (n, make_disjunctions (below n)) }) in
      let dty = st.Subtype.ty in
      let rep_of t = make_application (st.Subtype.rep, t) in
      (* [⊢ T.index C_i = i], by unique choice of the element at [i]. *)
      let make_ctor i (cname, _) =
        let member = disj_inject (below numbers.(i)) i (reflexive numbers.(i)) in
        let ue = Subtype.unique_element st numbers.(i) member in
        Environment.declare environment (fun signature -> new_specification signature cname (Schemas.unique_skolem [] ue)) in
      let con_reps = Array.of_list (List.mapi make_ctor ctors) in
      let consts = List.map (fun (cname, _) -> make_constant (Environment.signature environment) (cname, [])) ctors in
      let ctor = Array.of_list consts in
      let basis = distinctness_basis ~index:st.Subtype.rep ~constructors:consts ~values:(Array.to_list con_reps)
          ~laws:(Natural_numeral.laws numerals) in
      let distinct_at = Constructor_distinctness.differ basis in
      (* Cases, from the range of the representation: [rep d = i] makes [d]
         the constructor whose representation is [i]. *)
      let pvar = make_variable ("p", make_function_type (dty, prop_type)) in
      let dvar = variant [ pvar ] (make_variable ("d", dty)) in
      let is_constructor = List.init k (fun i -> make_equation (dvar, ctor.(i))) in
      let cases =
        generalise dvar (disj_elim (below (rep_of dvar)) (Subtype.member_rep st dvar) (fun i at ->
            let same = transitivity at (sym con_reps.(i)) in
            disj_inject is_constructor i (modus_ponens (specialise_list [ dvar; ctor.(i) ] st.Subtype.injective) same)) 0) in
      (* Induction, by cases. *)
      let steps_tm = make_conjunctions (List.init k (fun i -> make_application (pvar, ctor.(i)))) in
      let steps = Array.of_list (conj_parts k (assumption steps_tm)) in
      let p_d = disj_elim is_constructor (specialise dvar cases) (fun i at ->
          equality_modus_ponens (apply_to_term pvar (sym at)) steps.(i)) 0 in
      let induct = generalise pvar (discharge steps_tm (generalise dvar p_d)) in
      let representation = { subtype = st; constants = consts; distinct_at; injectivity = []; induction = induct; cases;
                             distinctness = Shape (Datatype_registry.enumeration_shape (index st con_reps) basis) } in
      representation, con_reps, numbers


    (** [⊢ ∀f1 ... fk. ∃!fn. fn C_1 = f1 ∧ … ∧ fn C_k = fk], as
        {!Theorems.prove_recursion} states it. The function is [rep]
        followed by a sequence over the numbers: the sequence [D_j], from
        the recursion theorem of the numbers, is [f_j] at zero and [D_{j+1}]
        one further on, so [D_0 i = f_i] after [i] steps, each numeral [i]
        computed to successor form by the numerals' laws. Each sequence is
        a witness eliminated again, so the theorem stands at the grade of
        the recursion of the numbers. *)
    let prove_recursion representation con_reps numbers numerals =
      let k = List.length representation.constants in
      let st = representation.subtype in
      let dty = st.Subtype.ty and ctor = Array.of_list representation.constants in
      let xty = make_type_variable (Notation.type_variable 0) in
      let fs = Array.init k (fun i -> make_variable ("f" ^ string_of_int (i + 1), xty)) in
      let fn_ty = make_function_type (dty, xty) in
      let fnv = variant (Array.to_list fs) (make_variable ("fn", fn_ty)) in
      let eqs_tm h = make_conjunctions (List.init k (fun i -> make_equation (make_application (h, ctor.(i)), fs.(i)))) in
      let dvar = make_variable ("d", dty) in
      (* The sequences, last first, each with its laws assumed. *)
      let sequence_ty = make_function_type (nat_type, xty) in
      let n = make_variable ("n", nat_type) and y = make_variable ("y", xty) in
      let chosen = ref (fnv :: Array.to_list fs) in
      let sequences = Array.make k None in
      for j = k - 1 downto 0 do
        (* The last sequence is constant; each other one moves on to the next. *)
        let next = if j = k - 1 then fs.(j) else
            match sequences.(j + 1) with
            | Some (sequence, _, _, _) -> make_application (sequence, n)
            | None -> Internal_error.violated "enumeration: a sequence is chosen before the one it moves on to" in
        let recursion = existence (beta_rule (Schemas.nat_recursion fs.(j) (make_abstractions ([ n; y ], next)))) in
        let bound, body = destruct_exists (conclusion recursion) in
        let sequence = variant !chosen (make_variable ("D" ^ string_of_int j, sequence_ty)) in
        chosen := sequence :: !chosen;
        let at_zero, onwards = conjunct_pair (assumption (substitute [ (sequence, to_variable bound) ] body)) in
        sequences.(j) <- Some (sequence, recursion, at_zero, onwards)
      done;
      let sequences = Array.map (Internal_error.expected "the sequence") sequences in
      let first, _, _, _ = sequences.(0) in
      let compute = Constructor_distinctness.successor_form
          ~laws:(Constructor_distinctness.computing (Natural_numeral.laws numerals)) in
      let computed = Array.map compute numbers in
      let successor i = right_side (conclusion computed.(i)) in
      (* [⊢ D_0 i = f_i], through [⊢ D_j (i − j) = f_i]. *)
      let value i =
        let rec walk j =
          let _, _, at_zero, onwards = sequences.(j) in
          if j = i then at_zero else transitivity (specialise (successor (i - j - 1)) onwards) (walk (j + 1)) in
        walk 0 in
      let witness = make_abstraction (dvar, make_application (first, make_application (st.Subtype.rep, dvar))) in
      let witnessed = list_conj (List.init k (fun i ->
          let applied = make_application (witness, ctor.(i)) in
          transitivity (beta_conversion applied) (transitivity (apply_to_term first con_reps.(i))
                                                     (transitivity (apply_to_term first computed.(i)) (value i))))) in
      let exists_th = exists (make_exists (fnv, eqs_tm fnv)) witness witnessed in
      let exist_eqs = Array.fold_left (fun th (sequence, recursion, _, _) -> choose sequence recursion th) exists_th sequences in
      (* Two functions with the equations agree at every constructor, so
         everywhere. *)
      let h1 = variant (fnv :: Array.to_list fs) (make_variable ("g", fn_ty)) in
      let h2 = variant (h1 :: fnv :: Array.to_list fs) (make_variable ("g'", fn_ty)) in
      let hyp_tm = make_conjunction (eqs_tm h1, eqs_tm h2) in
      let e1, e2 = conjunct_pair (assumption hyp_tm) in
      let eqs1 = Array.of_list (conj_parts k e1) and eqs2 = Array.of_list (conj_parts k e2) in
      let is_constructor = List.init k (fun i -> make_equation (dvar, ctor.(i))) in
      let pointwise = disj_elim is_constructor (specialise dvar representation.cases) (fun i at ->
          transitivity (apply_to_term h1 at) (transitivity eqs1.(i) (transitivity (sym eqs2.(i)) (apply_to_term h2 (sym at))))) 0 in
      let equal = pure_rewrite_rule [ Schemas.eta_ax ] (abstraction_congruence dvar pointwise) in
      let uniq_eqs = generalise_list [ h1; h2 ] (discharge hyp_tm equal) in
      (generalise_list (Array.to_list fs) (uexists_intro exist_eqs uniq_eqs), xty)
  end

  (** The basis of the distinctness of a type of several constructors that
      is no enumeration, read off its eliminator [T.case]: its index is
      [T.case] at the constant functions of the numbers below [k], so that
      the eliminator's equation for the constructor [C_i] is
      [⊢ ∀xs. index (C_i xs) = i], stated with the variables
      {!Theorems.ctor_vars} names and so its distinctness rules as
      {!Theorems.prove_type} states them. No step compares two
      constructors, and nothing is proved for a pair until it is asked
      for. *)
  let indexed_basis dty constants ctors result_ty (eliminator : Eliminator.t) =
    let numbers = Enumeration.successors (List.length ctors) in
    let arguments = List.map (fun (_, args) -> let variables, _, _, _ = Theorems.ctor_vars args dty "" in variables) ctors in
    let functions = List.mapi (fun i variables -> make_abstractions (variables, numbers.(i))) arguments in
    let at_numbers = [ nat_type, to_type_variable result_ty ] in
    let values = List.map2 (fun variables equation ->
        generalise_list variables
          (beta_rule (specialise_list (functions @ variables) (instantiate_type_variables at_numbers equation))))
        arguments eliminator.eliminator.equations in
    let index = fst (destruct_application (left_side (snd (strip_forall (conclusion (Internal_error.head values)))))) in
    Enumeration.distinctness_basis ~index ~constructors:constants ~values ~laws:[]

  (** {2 Records}

      A datatype of one constructor whose arguments are all fields, a
      record, is the comprehension of the tuple of its fields under [⊤]:
      its representation is a bijection onto the tuples, so the
      constructor is the unique function sending a tuple's components to
      the element representing it, and cases, induction and recursion
      follow from the projections of the representation, without the
      trees and the recursion graph of any other datatype. The theorems
      are stated exactly as {!Theorems} states them, at the joined
      support of the field types. *)
  module Record = struct
    (** Whether a datatype of the given constructors is a record. *)
    let applies ctors = match ctors with
      | [ (_, (_ :: _ as arguments)) ] -> List.for_all (function Field _ -> true | Rec | Nested _ -> false) arguments
      | _ -> false

    (** The comprehension, constructor, injectivity, cases and induction
        of a record, with [⊢ ∀xs. rep (C xs) = tuple xs]. *)
    let prove_type name parameters (cname, arguments) =
      let types = List.map (function Field ty -> ty | Rec | Nested _ -> Internal_error.violated "record: a field") arguments in
      let count = List.length types in
      let host = Tuple.tuple_type types in
      let o = make_variable ("o", host) in
      let st = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string name; representation = Ident.of_string (generated "rep" name);
            parameters; predicate = make_abstraction (o, truth_term) }) in
      let dty = st.Subtype.ty and rep = st.Subtype.rep in
      let xs, _, _, _ = ctor_vars arguments dty "" in
      (* Unique choice is taken once, over the tuple of the fields: the
         constructor is that choice applied to the tuple, and two functions
         agreeing at every tuple of fields are equal by extensionality, a
         field at a time. *)
      let obligation =
        let o = variant xs o in
        let abstraction = Schemas.unique_skolem [ o ] (generalise o (Subtype.unique_element st o truth)) in
        let chosen, chosen_law = destruct_unique_exists (conclusion abstraction) in
        let fresh = variant (o :: xs) chosen in
        let chosen_law = substitute [ (fresh, to_variable chosen) ] chosen_law in
        let chosen = fresh in
        let mk = variant (chosen :: o :: xs) (make_variable ("mk", List.fold_right (fun ty range -> make_function_type (ty, range)) types dty)) in
        let specification f = make_iterated_forall (xs, make_equation (make_application (rep, make_applications (f, xs)), Tuple.tuple xs)) in
        let candidate = make_abstractions (xs, make_application (chosen, Tuple.tuple xs)) in
        let meets = transitivity (apply_to_term rep (beta_normalise_conversion (make_applications (candidate, xs))))
            (specialise (Tuple.tuple xs) (assumption chosen_law)) in
        let existence = choose chosen (existence abstraction)
            (exists (make_exists (mk, specification mk)) candidate (generalise_list xs meets)) in
        let other = variant (mk :: chosen :: o :: xs) (make_variable ("mk'", type_of mk)) in
        let both = make_conjunction (specification mk, specification other) in
        let first, second = conjunct_pair (assumption both) in
        let pointwise =
          let agree = transitivity (specialise_list xs first) (sym (specialise_list xs second)) in
          equality_modus_ponens (specialise_list [ make_applications (mk, xs); make_applications (other, xs) ] (Subtype.rep_inj_eq st)) agree in
        (* From [mk xs = mk' xs] to [mk = mk'], the last field first. *)
        let rec extensional bound equation = match List.rev bound with
          | [] -> equation
          | last :: reversed ->
              let rest = List.rev reversed in
              let left = make_applications (mk, rest) and right = make_applications (other, rest) in
              extensional rest (transitivity (sym (Schemas.eta left)) (transitivity (abstraction_congruence last equation) (Schemas.eta right))) in
        uexists_intro existence (generalise_list [ mk; other ] (discharge both (extensional xs pointwise))) in
      let construction = Environment.declare environment (fun signature -> new_specification signature cname obligation) in
      let constant = make_constant (Environment.signature environment) (cname, []) in
      let applied values = make_applications (constant, values) in
      (* [⊢ rep (C xs) = tuple xs], and [⊢ project i (rep e) = …] from an
         equation [⊢ rep e = …], through the abstraction of the projection. *)
      let represented = specialise_list xs construction in
      let rep_of value = make_application (rep, value) in
      (* The projections of an equation [⊢ a = b] between tuples of
         [count] components, [⊢ project i a = project i b], and with
         [reduce] each right side reduced by the product's laws, taken in
         one walk down the tuple: the [i]th is reached by the steps
         before it, not by a walk of its own, so the components of a
         record cost its width and not its square. *)
      let projections ?(reduce = false) equation =
        let step project equation =
          let applied = apply_to_term (fst (strip_applications (project (left_side (conclusion equation))))) equation in
          if reduce then transitivity applied (Tuple.projection_conversion (right_side (conclusion applied))) else applied in
        let rec walk equation remaining =
          if remaining = 1 then [ equation ]
          else step Tuple.mk_fst equation :: walk (step Tuple.mk_snd equation) (remaining - 1) in
        Array.of_list (walk equation count) in
      let components = projections ~reduce:true represented in
      let component i = components.(i) in
      let primed, _, _, _ = ctor_vars arguments dty "'" in
      let at values theorem = instantiate_theorem (List.combine values (List.map to_variable xs)) theorem in
      let injective =
        let equation = make_equation (applied xs, applied primed) in
        let represented_equal = projections (apply_to_term rep (assumption equation)) in
        let components' = projections ~reduce:true (at primed represented) in
        let forward = list_conj (List.init count (fun i ->
            transitivity (sym (component i)) (transitivity represented_equal.(i) components'.(i)))) in
        let back = List.fold_left application_congruence (reflexive constant)
            (conj_parts count (assumption (conclusion forward))) in
        generalise_list (xs @ primed)
          (implication_antisymmetry_rule (discharge equation forward) (discharge (conclusion forward) back)) in
      (* Every element is the constructor at the components of its
         representation. *)
      let d = make_variable ("d", dty) in
      let components = Tuple.projections count (rep_of d) in
      let rebuilt =
        let agree = transitivity (at components represented) (Tuple.tuple_eta count (rep_of d)) in
        modus_ponens (specialise_list [ applied components; d ] st.Subtype.injective) agree in
      let cases =
        generalise d (exists_chain (List.fold_right (fun x body -> make_exists (x, body)) xs (make_equation (d, applied xs)))
                        components (sym rebuilt)) in
      let p = make_variable ("p", make_function_type (dty, prop_type)) in
      let premise = make_iterated_forall (xs, make_application (p, applied xs)) in
      let induct =
        generalise p (discharge premise (generalise d
          (equality_modus_ponens (apply_to_term p rebuilt) (specialise_list components (assumption premise))))) in
      ({ subtype = st; constants = [ constant ]; distinctness = Theorems.Shape (Datatype_registry.general_shape []);
         distinct_at = (fun _ _ -> Internal_error.violated "record: one constructor has no distinctness");
         injectivity = [ injective ]; induction = induct; cases }, component, components, rebuilt)

    (** [⊢ ∀f1. ∃!fn. ∀xs. fn (C xs) = f1 xs], as {!Theorems.prove_recursion}
        states it: the function is [f1] at the components of the
        representation, and two functions with the equation agree at
        every element, each being the constructor at its components. *)
    let prove_recursion avoid representation (_, arguments) component components rebuilt =
      let st = representation.subtype in
      let dty = st.Subtype.ty and constant = Internal_error.head representation.constants in
      let count = List.length arguments in
      let names = avoid @ List.map destruct_type_variable (type_variables dty) in
      let rec fresh_ty i = let n = Notation.type_variable i in if List.mem n names then fresh_ty (i + 1) else make_type_variable n in
      let xty = fresh_ty 0 in
      let xs, _, _, _ = ctor_vars arguments dty "" in
      let f = make_variable ("f1", List.fold_right (fun x range -> make_function_type (type_of x, range)) xs xty) in
      let fn = variant [ f ] (make_variable ("fn", make_function_type (dty, xty))) in
      let law g = make_iterated_forall (xs, make_equation (make_application (g, make_applications (constant, xs)), make_applications (f, xs))) in
      let d = make_variable ("d", dty) in
      let witness = make_abstraction (d, make_applications (f, components)) in
      (* [fn (C xs) = f1 (project 1 (rep (C xs))) … = f1 xs]. *)
      let computes =
        let fields = List.fold_left application_congruence (reflexive f) (List.init count component) in
        generalise_list xs (transitivity (beta_conversion (make_application (witness, make_applications (constant, xs)))) fields) in
      let existence = exists (make_exists (fn, law fn)) witness computes in
      let g = variant [ f; fn ] (make_variable ("g", type_of fn)) in
      let h = variant [ f; fn; g ] (make_variable ("g'", type_of fn)) in
      let both = make_conjunction (law g, law h) in
      let on_g, on_h = conjunct_pair (assumption both) in
      let at_element fn law = transitivity (sym (apply_to_term fn rebuilt)) (specialise_list components law) in
      let pointwise = transitivity (at_element g on_g) (sym (at_element h on_h)) in
      let equal = transitivity (sym (Schemas.eta g)) (transitivity (abstraction_congruence d pointwise) (Schemas.eta h)) in
      (generalise f (uexists_intro existence (generalise_list [ g; h ] (discharge both equal))), xty)
  end

  (** An enumeration's index as a definition by pattern matching, one
      clause [index c_i = i] for each constructor in declared order. *)
  let index_presentation (enumeration : Datatype_registry.enumeration) =
    let clause value =
      let left, right = destruct_equation (conclusion value) in
      { Match_spec.arguments = [ Match_spec.Constructor (operand left, []) ]; guard = None; body = right } in
    let name, signature = destruct_constant enumeration.index in
    { Match_spec.name = Ident.of_string name; signature; clauses = List.map clause enumeration.values; context = [] }

  (** A validated group: its sorts' names, its parameters, the constructors
      of every sort in order, the sort of each constructor and the sorts of
      each constructor's recursive arguments. *)
  type validated = {
    sorts : Ident.t list;
    names : string list;
    params : simple_type list;
    ctors : (string * arg list) list;
    owner : int array;
    rec_sorts : int list array;
  }

  let validate_spec ?nesting (spec : Datatype_spec.t) =
    if spec.sorts = [] then Refusal.refuse "data: expected a datatype";
    let m = List.length spec.sorts in
    let params = List.map make_type_variable spec.parameters in
    if List.length (List.sort_uniq type_compare params) <> List.length params then
      Refusal.refuse "data: the parameters must be distinct";
    List.iteri (fun s (sort : Datatype_spec.sort) ->
        if List.exists (fun (other : Datatype_spec.sort) -> Ident.to_string other.name = Ident.to_string sort.name)
            (List.filteri (fun other _ -> other < s) spec.sorts) then
          Refusal.refuse ("data: the type " ^ Ident.basename sort.name ^ " is declared more than once")) spec.sorts;
    let in_group s = s >= 0 && s < m in
    let validate_sort (sort : Datatype_spec.sort) =
      let sort_name = sort.name in
      let name = Ident.to_string sort_name in
      if sort.constructors = [] then Refusal.refuse "data: expected at least one constructor";

      (* A name that is neither a parameter nor a declared type is read as a
         type variable, so a misspelt or undeclared type surfaces here. *)
      let field i ctor a = function
        | Datatype_spec.Rec s when in_group s -> Rec
        | Datatype_spec.Rec _ ->
            Refusal.refuse ("data: an argument of constructor " ^ Ident.basename ctor ^ " names a sort outside the group")
        | Datatype_spec.Instance _ ->
            Internal_error.violated "datatype: a nonuniform occurrence is declared by the nonuniform construction"
        | Datatype_spec.Nested { body; hole; sort } ->
            if not (in_group sort) then
              Refusal.refuse ("data: an argument of constructor " ^ Ident.basename ctor ^ " names a sort outside the group");
            if m > 1 then
              Refusal.refuse ("data: constructor " ^ Ident.basename ctor
                        ^ " stores a type of its group inside another type, which types defined together do not support");
            let (module N : Nesting) = match nesting with
              | Some nesting -> nesting
              | None -> Refusal.refuse ("data: constructor " ^ Ident.basename ctor ^ " stores " ^ name
                                  ^ " inside another type, and no container package resolves nested arguments here") in
            if not (is_type_variable hole) || type_member hole params || not (type_member hole (type_variables body)) then
              Internal_error.violated "data: the hole of a nested argument is a fresh type variable of its body";
            List.iter (fun tv ->
                if not (type_equal tv hole || type_member tv params) then
                  Refusal.refuse ("data: an argument of constructor " ^ Ident.basename ctor ^ " mentions "
                            ^ destruct_type_variable tv ^ ", which is neither a declared type nor a parameter of "
                            ^ name)) (type_variables body);
            Nested (N.resolve environment ~sort ~hole body
                      ~name:(Generated_name.internal ("nested_" ^ string_of_int i ^ "_" ^ string_of_int a) sort_name))
        | Datatype_spec.Field ty ->
            List.iter (fun tv ->
                if not (type_member tv params) then
                  Refusal.refuse ("data: an argument of constructor " ^ Ident.basename ctor ^ " mentions "
                            ^ destruct_type_variable tv ^ ", which is neither a declared type nor a parameter of "
                            ^ name)) (type_variables ty);
            Field ty
      in
      List.mapi (fun i (ctor : Datatype_spec.constructor) ->
          (Ident.to_string ctor.name, List.mapi (field i ctor.name) ctor.arguments)) sort.constructors
    in
    let constructors = List.map validate_sort spec.sorts in
    let owner = Array.of_list (List.concat (List.mapi (fun s ctors -> List.map (fun _ -> s) ctors) constructors)) in
    let rec_sorts = Array.of_list (List.concat_map (fun (sort : Datatype_spec.sort) ->
        List.map (fun (ctor : Datatype_spec.constructor) ->
            List.filter_map (function Datatype_spec.Rec s -> Some s | Field _ | Instance _ | Nested _ -> None) ctor.arguments)
          sort.constructors) spec.sorts) in
    { sorts = List.map (fun (sort : Datatype_spec.sort) -> sort.name) spec.sorts;
      names = List.map (fun (sort : Datatype_spec.sort) -> Ident.to_string sort.name) spec.sorts;
      params; ctors = List.concat constructors; owner; rec_sorts }

  (** Register sort [datatype] of a group, from its representation,
      recursion theorem, result type and constructors as it sees them: its
      inhabitance, eliminator and distinctness, and its registry entry.
      [own_fields] names its constructors' fields, [sort_types] are the
      types of the group's sorts, [constants] the constructors of all of
      them, and [joint] is the group entry of a sort declared with others. *)
  let register_sort ?joint ~record_applies ~own_fields ~sort_types ~constants ~params datatype
      ((representation : representation), recursion, result_ty, ctors) =
      let st = representation.subtype and consts = representation.constants in
      let injective = representation.injectivity in
      (* The fields of a record are named where a proof takes a value apart,
         as the structure package named them. A type of several
         constructors keeps positional names: a split binds a field in each
         alternative, and a field shared by them is read by its selector in
         the very proof that splits, as in [cases l; cases (index l)], where
         a part named [index] would hide the selector. *)
      let named = if List.length consts = 1 && List.length own_fields = 1 then name_fields (List.combine consts own_fields) else Fun.id in
      let induct = named representation.induction and cases = named representation.cases in
      let constructors = List.map2 (fun (cname, arguments) constant ->
          Datatype_registry.constructor ~name:(Ident.of_string cname) ~constant ~arguments) ctors consts in
      (* The finiteness check above counts direct recursive arguments only:
         whether a nested one needs a value of this sort depends on its
         container, which the search for an inhabitant finds out. Its
         theorem is the sort's published inhabitance. A type may be empty,
         as one of its fields' types may be: when the search finds no
         value, its inhabitance is conditional on the fields of its first
         constructor holding no value of the group, or else of the first
         whose fields of the group the search fills, and a record's is
         conditional on its fields, read off it once it is registered. A
         refusal with a nested argument is then one no container can
         satisfy. *)
      let inhabited = if record_applies then None else begin
        let nested (_, arguments) = List.exists (function Datatype_registry.Nested _ -> true | Rec | Field _ -> false) arguments in
        match Inhabitance.prove ~constructors:constants ?chosen:(Inhabitance.chosen ~sorts:sort_types constructors)
                ~sorts:sort_types (Environment.syntax environment) ~parameters:params st.Subtype.ty with
        | theorem -> Some theorem
        | exception Refusal.Refused {origin = Not_applicable; _} when List.exists nested ctors ->
            let name = Ident.basename datatype in
            Refusal.refuse ("data: " ^ name ^ " has no finite constructor-generated value: no constructor builds one without a value of "
                      ^ name ^ ", counting nested arguments, as of " ^ Ident.basename (Ident.of_string (fst (List.find nested ctors)))
                      ^ ", whose container needs one; use a comprehension type for an intentionally empty type")
      end in
      let eliminator =
        Eliminator.specify environment ~datatype ~constructors:ctors
          ~ty:st.Subtype.ty ~recursion ~result_ty in
      (* The index is the eliminator's, whose grade is the recursion's: a
         type whose recursion needs more than its construction's
         distinctness did keeps the rules it proved. *)
      let shape = match representation.distinctness with
        | Shape shape -> shape
        | Proved rules ->
            let basis = indexed_basis st.Subtype.ty consts ctors result_ty eliminator in
            let grade theorem = let _, _, _, grade = destruct_theorem theorem in grade in
            let indexed = List.fold_left (fun bound value -> World.join bound (grade value)) World.intuitionistic
                basis.Constructor_distinctness.values in
            if List.for_all (fun proved -> World.leq indexed proved)
                (List.sort_uniq World.compare (List.map grade rules))
            then Datatype_registry.indexed_shape basis
            else Datatype_registry.general_shape rules in
      let dt =
        Datatype_registry.make ~eliminator:eliminator.Eliminator.eliminator ?group:joint ~ty:st.Subtype.ty
          ~constructors
          ~shape ~injective ~induct ~cases ~recursion ~result_ty ()
      in
      Environment.register_datatype environment datatype dt;
      datatype, dt, eliminator, inhabited

  (** The step type of a group with nested arguments: a non-recursive
      datatype with one constructor for each recursive or nested argument of
      each constructor, the latter taking a position of its container. *)
  let rec step_type datatype ctors =
    let slots = List.mapi (fun i (_, args) -> List.filter_map Fun.id (List.mapi (fun a argument ->
        let name = Generated_name.internal ("step_" ^ string_of_int i ^ "_" ^ string_of_int a) datatype in
        match argument with
        | Rec -> Some (name, None)
        | Nested (nesting : Datatype_registry.nesting) -> Some (name, Some nesting.container.presentation.position_type)
        | Field _ -> None) args)) ctors in
    let positions = List.concat_map (List.filter_map snd) slots in
    let parameters = List.fold_left (fun found ty ->
        List.fold_left (fun found variable -> if type_member variable found then found else found @ [ variable ]) found
          (type_variables ty)) [] positions in
    let step = match (fun (declared, _, _) -> declared) (declare
        { Datatype_spec.parameters = List.map destruct_type_variable parameters;
          sorts = [ { name = Generated_name.internal "step" datatype;
                      constructors = List.concat_map (List.map (fun (name, position) ->
                          { Datatype_spec.name; arguments = Option.to_list (Option.map (fun ty -> Datatype_spec.Field ty) position) })) slots } ] })
      with [ (_, step, _, _) ] -> step | _ -> Internal_error.violated "datatype: a step type is one datatype" in
    let constants = ref (List.map (fun (constructor : constructor) -> constructor.constant) step.constructors) in
    let next () = match !constants with constant :: rest -> constants := rest; constant
      | [] -> Internal_error.violated "datatype: a step for every recursive or nested argument" in
    let children = Array.of_list (List.map (fun (_, args) -> List.filter_map (function
        | Rec -> Some (`Child (next ())) | Nested _ -> Some (`Nested (next ())) | Field _ -> None) args) ctors) in
    let select i j wanted = Internal_error.nth (List.filter_map wanted children.(i)) j in
    { ty = step.ty;
      child = (fun i j -> select i j (function `Child constant -> Some constant | `Nested _ -> None));
      nested = (fun i j position -> make_application (select i j (function `Nested constant -> Some constant | `Child _ -> None), position));
      rewrites = Datatype_registry.distinct step @ step.injective }

  (** Declare a group of datatypes: each sort with its eliminator, and the
      joint induction of the group, a sort's own for a group of one. *)
  and declare ?nesting ?(fields = []) spec =
    if Nonuniform.applies spec then declare_nonuniform ?nesting ~fields spec else
    let group = validate_spec ?nesting spec in
    let names = group.names and params = group.params and ctors = group.ctors in
    let m = List.length names in
    List.iter (fun name ->
        if declares_type (Environment.signature environment) name then
          Refusal.refuse ("data: type " ^ name ^ " is already declared")) names;

    let constructor_names = List.map fst ctors in
    let generated = List.concat_map (fun name ->
        [ generated "tree" name; generated "rep" name; generated "graph" name; generated "step" name ]) names
      @ List.mapi (fun i _ -> generated ("raw_" ^ string_of_int i) (Internal_error.head names)) constructor_names in
    let single = m = 1 in
    let enumeration_applies = single && Enumeration.applies spec.parameters ctors in
    let record_applies = single && Record.applies ctors in
    let index = if enumeration_applies
      then [ Ident.to_string (Generated_name.member "index" (Internal_error.head group.sorts)) ] else [] in
    let all = constructor_names @ generated @ index in
    List.iteri (fun index name ->
        if List.mem name (List.filteri (fun other _ -> other < index) constructor_names) then
          Refusal.refuse ("data: " ^ name ^ " names more than one constructor")) constructor_names;
    List.iter (fun n ->
        if declares_constant (Environment.signature environment) n then
          Refusal.refuse ("data: constant " ^ n ^ " is already declared")) all;

    (* The sorts with a finite constructor-generated value: least such that
       some constructor's recursive arguments all have one. *)
    let finite = Array.make m false in
    let rec saturate () =
      let grown = ref false in
      List.iteri (fun i _ ->
          let s = group.owner.(i) in
          if not finite.(s) && List.for_all (fun s' -> finite.(s')) group.rec_sorts.(i) then begin
            finite.(s) <- true;
            grown := true
          end) ctors;
      if !grown then saturate () in
    saturate ();
    List.iteri (fun s name ->
        if not finite.(s) then
          Refusal.refuse ("data: " ^ name
                    ^ " has no finite constructor-generated value; use a comprehension type for an intentionally empty type"))
      names;
    let avoid = List.map destruct_type_variable params in
    (* Each sort's representation, recursion theorem and result type, the
       arguments of its constructors as the sort sees them, its enumeration,
       and the joint induction. *)
    let sorts, mutual_induct, mutual_recursion =
      if enumeration_applies then
        let name = Internal_error.head names in
        let numerals = match Natural_numeral.resolve (Environment.snapshot environment) with
          | Ok numerals -> numerals
          | Error reason ->
              Refusal.refuse ("data: " ^ Ident.basename (Ident.of_string name)
                              ^ " is an enumeration, which numbers its constructors by the natural numerals, but "
                              ^ reason) in
        let representation, con_reps, numbers = Enumeration.prove_type name ctors numerals in
        let recursion, result_ty = Enumeration.prove_recursion representation con_reps numbers numerals in
        [ representation, recursion, result_ty, ctors ],
        representation.induction, recursion
      else if record_applies then
        let ctor = Internal_error.head ctors in
        let representation, component, components, rebuilt = Record.prove_type (Internal_error.head names) spec.parameters ctor in
        let recursion, result_ty = Record.prove_recursion avoid representation ctor component components rebuilt in
        [ representation, recursion, result_ty, ctors ], representation.induction, recursion
      else
        let nested = List.exists (fun (_, arguments) ->
            List.exists (function Nested _ -> true | Field _ | Rec -> false) arguments) ctors in
        let steps = if nested then step_type (Internal_error.head group.sorts) ctors else numeral_steps in
        let representations, mutual_induct =
          prove_type steps names spec.parameters ctors group.owner group.rec_sorts in
        let representations = Array.of_list representations in
        let types = Array.map (fun (representation : representation) -> representation.subtype.Subtype.ty) representations in
        (* Each constructor's place among those of its sort. *)
        let own s = List.filter (fun i -> group.owner.(i) = s) (List.init (List.length ctors) Fun.id) in
        let position i = Internal_error.expected "the position" (List.find_index (Int.equal i) (own group.owner.(i))) in
        let with_arguments i = List.filter (fun i' -> snd (Internal_error.nth ctors i') <> []) (own group.owner.(i)) in
        let constants = List.concat_map (fun (representation : representation) -> representation.constants)
            (Array.to_list representations) in
        let mutual_recursion, result_tys =
          prove_recursion avoid names ctors types constants group.owner group.rec_sorts mutual_induct
            (fun i i' -> representations.(group.owner.(i)).distinct_at (position i) (position i'))
            (fun i -> Internal_error.nth representations.(group.owner.(i)).injectivity
                (Internal_error.expected "the position" (List.find_index (Int.equal i) (with_arguments i)))) in
        (* A sort sees the arguments of its siblings as fields, and its own
           recursion is the group's at the unit for its siblings. *)
        let local s = List.filteri (fun i _ -> group.owner.(i) = s)
            (List.mapi (fun i (cname, arguments) -> cname, seen_by types group.rec_sorts.(i) s arguments) ctors) in
        List.mapi (fun s (representation : representation) ->
            let own = local s in
            let recursion, result_ty =
              if m = 1 then mutual_recursion, result_tys.(0)
              else local_recursion avoid mutual_recursion result_tys s types ctors constants group.owner
                  group.rec_sorts own in
            representation, recursion, result_ty, own) (Array.to_list representations),
        mutual_induct, mutual_recursion in
    let constants = List.concat_map (fun ((representation : representation), _, _, _) -> representation.constants) sorts in
    let sort_types = List.map (fun ((representation : representation), _, _, _) -> representation.subtype.Subtype.ty) sorts in
    let finish s datatype sort =
      let joint = if m = 1 then None
        else Some (Datatype_registry.group ~sorts:sort_types ~sort:s ~mutual_induct ~mutual_recursion) in
      let own_fields =
        let before = List.fold_left (fun count (sort : Datatype_spec.sort) -> count + List.length sort.constructors) 0
            (List.filteri (fun index _ -> index < s) spec.Datatype_spec.sorts) in
        let (representation : representation), _, _, _ = sort in
        List.filteri (fun index _ -> index >= before && index < before + List.length representation.constants) fields in
      register_sort ?joint ~record_applies ~own_fields ~sort_types ~constants ~params datatype sort
    in
    List.mapi (fun s (datatype, sort) -> finish s datatype sort) (List.combine group.sorts sorts),
    mutual_induct, mutual_recursion

  (** Declare a nonuniform datatype, a group of one sort, by
      {!Nonuniform.declare}, over internal datatypes this package declares,
      and register it as any other. *)
  and declare_nonuniform ?nesting ~fields spec =
    let (module N : Nesting) = match nesting with
      | Some nesting -> nesting
      | None -> Refusal.refuse "data: a nonuniform datatype stores its parameter in shapes nested through containers, and no container package resolves them here" in
    let callbacks = { Nonuniform.environment;
                      declare = (fun spec -> match declare ?nesting spec with
                          | [ (_, datatype, _, _) ], _, _ -> datatype
                          | _ -> Internal_error.violated "datatype: an internal datatype of one sort");
                      resolve = (fun ~name ~hole body -> N.resolve environment ~name ~hole ~sort:0 body) } in
    let declared : Nonuniform.t = Nonuniform.declare callbacks spec in
    let representation = { subtype = declared.subtype; constants = declared.constants;
                           distinctness = Proved declared.distinct; distinct_at = declared.distinct_at;
                           injectivity = declared.injectivity; induction = declared.induction; cases = declared.cases } in
    let sort = Internal_error.head spec.sorts in
    let name = Ident.to_string sort.name in
    let params = List.map make_type_variable spec.parameters in
    let dty = declared.subtype.Subtype.ty in
    (* Every argument is a field, so the case principle is the recursion. *)
    let count = List.length declared.constants in
    let with_arguments = List.filter (fun i -> snd (Internal_error.nth declared.arguments i) <> []) (List.init count Fun.id) in
    let recursion, result_tys =
      prove_recursion (List.map destruct_type_variable params) [ name ] declared.arguments [| dty |] declared.constants
        (Array.make count 0) (Array.make count []) declared.induction declared.distinct_at
        (fun i -> Internal_error.nth declared.injectivity
            (Internal_error.expected "the position" (List.find_index (Int.equal i) with_arguments))) in
    [ register_sort ~record_applies:false ~own_fields:fields ~sort_types:[ dty ]
        ~constants:declared.constants ~params sort.name
        ((representation : representation), recursion, result_tys.(0), declared.arguments) ],
    declared.induction, recursion

  let define_type (datatype, dt, eliminator, _) =
    let index_values = match Datatype_registry.as_enumeration dt with
      | Some enumeration -> enumeration.values
      | None -> [] in
    (* A distinctness derived from an index is the procedure [T.distinct],
       tried only on equations of the type. A proof cites an enumeration's
       by that name as it would the rules; an indexed datatype publishes
       its rules as the fact of that name, proved when cited, and the
       procedure stands for them only among the simplifier's rules. *)
    let procedure citation basis =
      Environment.add_proc ~citation ~operand:(fst (destruct_type dt.ty)) ~procedure:(Distinctness datatype)
        environment (Ident.to_string (Generated_name.member "distinct" datatype)) (Some "=")
        (distinctness_conversion basis);
      [] in
    let distinct = match dt.shape with
      | Enumeration { basis; _ } -> procedure Citable basis
      | Indexed { basis; _ } -> procedure Uncitable basis
      | General _ -> Datatype_registry.distinct dt in
    Environment.add_simps environment (distinct @ dt.injective @ index_values);
    Eliminator.register environment ~datatype dt eliminator;
    Option.iter (fun (enumeration : Datatype_registry.enumeration) ->
        Environment.register_code environment
          (Code_registry.make (Environment.signature environment)
             ~presentation:(index_presentation enumeration) ~equations:(list_conj enumeration.values)
             ~kind:Code_registry.Plain ~witnesses:[])) (Datatype_registry.as_enumeration dt);
    (* The cases theorem read as a split rule, so that the reasoner can take a
       value of the type apart where a function is waiting on it.  Distinctness
       and injectivity stay simplification rules only: as introduction rules
       they would fill the equality bucket with one rule per pair of
       constructors and be tried against every equation in sight. *)
    Environment.add_rules environment Split [ Simp.mk_split dt.cases ];
    dt

  let define_group ?nesting ?fields spec =
    let declared, mutual_induct, mutual_recursion = declare ?nesting ?fields spec in
    let datatypes = List.map define_type declared in
    let inhabited = List.map2 (fun (_, _, _, found) dt -> match found with
        | Some theorem -> theorem
        | None -> inhabited environment dt) declared datatypes in
    { datatypes; inhabited; mutual_induct; mutual_recursion }

  end

  let define_group environment ?nesting ?fields spec =
    let module C = Construction (struct let environment = environment end) in
    Environment.transaction environment (fun () -> C.define_group ?nesting ?fields spec)

  let define_types environment ?nesting ?fields spec = (define_group environment ?nesting ?fields spec).datatypes

end

module With_nesting (D : Package) (N : Nesting) = struct
  let define_group environment ?nesting ?fields spec =
    D.define_group environment ~nesting:(Option.value nesting ~default:(module N : Nesting)) ?fields spec

  let define_types environment ?nesting ?fields spec = (define_group environment ?nesting ?fields spec).datatypes
end

let induction_tactic dt = Tactics.induction_tac dt.induct

let datatypes environment = Datatype_registry.datatypes (Environment.datatypes environment)

let at_type registry ty =
  Option.map (fun (declared : t) -> instantiate (type_match declared.ty ty []) declared)
    (Datatype_registry.declared_at registry ty)

let datatype environment name = Datatype_registry.datatype (Environment.datatypes environment) name

let datatype_opt environment name = Datatype_registry.datatype_opt (Environment.datatypes environment) name

let datatype_of_constructor environment name =
  Datatype_registry.datatype_of_constructor (Environment.datatypes environment) name

let distinct = Datatype_registry.distinct

let eliminator (datatype : t) = datatype.eliminator.combinator

(* Both laws are read off the cases theorem [∀d. d = C_1 ∨ … ∨ d = C_k]:
   [x] is one of the constructors, so the property holds at [x] when it
   holds at each of them, and holds at one of them when it holds at [x]. *)
let quantifier_expansions (datatype : t) =
  match Datatype_registry.as_enumeration datatype with
  | None -> None
  | Some _ ->
      let constructors = List.map (fun (c : constructor) -> c.constant) datatype.constructors in
      let p = make_variable ("p", make_function_type (datatype.ty, prop_type)) in
      let x = variant [ p ] (make_variable ("x", datatype.ty)) in
      let holds value = make_application (p, value) in
      let instances = List.map holds constructors in
      let is_constructor = List.map (fun c -> make_equation (x, c)) constructors in
      let constructor_of = specialise x datatype.cases in
      let every =
        prove_iff (make_forall (x, holds x)) (make_conjunctions instances)
          (fun universal -> list_conj (List.map (fun c -> specialise c universal) constructors))
          (fun conjunction ->
             let parts = Array.of_list (conj_parts (List.length constructors) conjunction) in
             generalise x (disj_elim is_constructor constructor_of (fun i at ->
                 equality_modus_ponens (apply_to_term p (sym at)) parts.(i)) 0)) in
      let witnessed = make_exists (x, holds x) in
      let some =
        prove_iff witnessed (make_disjunctions instances)
          (fun existential -> choose x existential (disj_map is_constructor constructor_of (fun _ at ->
               equality_modus_ponens (apply_to_term p at) (assumption (holds x)))))
          (fun disjunction -> disj_elim instances disjunction (fun i instance ->
               exists witnessed (List.nth constructors i) instance) 0) in
      Some (generalise p every, generalise p some)
