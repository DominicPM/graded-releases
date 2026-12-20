[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module SMT = Graded_solvers.Smt_engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Str = SMT.Strings.Theory.Operator
module Regex = Graded_solvers.Smt_engine.Computability.FormalLanguage.Regular.Expression.Extended.Basic

let refuse message = Refusal.refuse ("smt: " ^ message)

let natural = Graded_rational.natural_of_small

let index value = match Graded_rational.natural_index value with
  | Some index when index >= 0 -> index
  | _ -> refuse "a number of the generated code is outside the machine range"

module Types = Map.Make (struct type t = simple_type let compare = type_compare end)

(* The arithmetic of a type: its ordered carrier and the sort that it owns. *)
type arithmetic = {carrier : Linear_arithmetic.ordered_carrier; sort : Sort.sort}

type instance = {
  ty : simple_type;
  datatype : Datatype_registry.t;
  subterm : Datatype_registry.subterm option;
  constructors : (term * (simple_type * Ident.t option) list) array;
  first : int;
  selectors : (term * int) list;
  tester : term option;
}

(* The constructors that write the expressions of memberships, at their
   types: those of the expressions, in the engine's order, of the classes'
   lists, empty and nonempty, and of their intervals. *)
type grammar = {expressions : term array; empty_class : term; add_class : term; interval : term}

(* What an uninterpreted function symbol's number stands for: a head
   applied to all of its arguments at once, or the apply symbol of a
   function type, which applies a partial application to one more
   argument. *)
type function_head = Head of term | Apply

type definition =
  | Case of instance
  | Unfolding
  | Equations of {instance : instance; column : int}
  | Cited of {fact : int; witnesses : term list}

(* A function by pattern matching on one of its arguments, read from its
   own equations ([pattern_function]): that argument's position, the
   function's arity, and each constructor's clause, by the constructor's
   name, as the equation [f p₁ … pₙ = b] with its universal prefix open. *)
type pattern = {column : int; arity : int; clauses : (string * term) list}

(* A quantified fact that defines a head ([quote_fact]): its matrix
   [h x₁ … xₙ = r], whose left side applies [h] to its bound variables,
   each once; those variables in [h]'s order and outermost first; its
   atom; and the ground instances that it may still define. *)
type defining = {
  head : term;
  parameters : term list;
  prefix : term list;
  equation : term;
  atom : int;
  mutable left : int;
}

type t = {
  control : Search_control.t;
  signature : signature;
  digits : Numeral.digits option;
  read : simple_type -> Linear_arithmetic.ordered_carrier option;
  mutable table : Table.table;
  terms : term Dynarray.t;
  under : bool Dynarray.t;
  mutable positions : int Term_map.t;
  mutable sorts : int Types.t;
  mutable arithmetics : arithmetic option Types.t;
  mutable owners : (Sort.sort * simple_type) list;
  arrays : Array_solver.t list;
  mutable array_types : (Sort.sort * simple_type) list;
  mutable stores : (simple_type * term) list;
  mutable constant_roles : (simple_type * term) list;
  mutable constants : int Term_map.t;
  mutable functions : int Term_map.t;
  function_heads : function_head Dynarray.t;
  valued : unit Term_map.t;
  datatypes : Datatype_registry.state option;
  instances : instance Dynarray.t;
  descriptions : SMT.Datatypes.Signature.field_description list list Dynarray.t;
  mutable instance_numbers : int Types.t;
  mutable constructor_total : int;
  mutable selector_total : int;
  mutable facts : SMT.Quantifiers.Fact.fact list;
  definitions : (int * definition) Dynarray.t;
  defined : (int, unit) Hashtbl.t;
  unfoldable : (string, (term * term) option) Hashtbl.t;
  equations : string -> thm list;
  patterned : (string, pattern option) Hashtbl.t;
  representations : (string, unit) Hashtbl.t Lazy.t;
  mutable defining : defining list;
  mutable binders : term list;
  free : term list option;
  strings : Reflective_strings.t option;
  words : Machine_words.t list;
  mutable word_widths : (int * simple_type) list;
  naturals : Linear_arithmetic.ordered_carrier option Lazy.t;
  mutable grammar : grammar option option;
}

(* Generated code under a control's work hook, which every step of the
   extracted engine charges. *)
let charged control action =
  Solver_control.with_charge ~charge:(Search_control.charge control) action

let function_typed = function
  | Type_application (symbol, _, _) -> symbol_equal symbol Syntax.function_symbol
  | Type_variable _ -> false

(* The variables and constants of a function type that head a term of a
   function type where it occurs other than as the head of an application:
   as an argument, a side of an equation, or alone. *)
let valued_heads propositions =
  let rec value valued term =
    let head, arguments = Syntax.strip_applications term in
    let valued = match head with
      | Constant (symbol, _) when Syntax.is_logical_symbol symbol -> valued
      | (Variable _ | Constant _) when function_typed (type_of term) -> Term_map.add head () valued
      | Variable _ | Constant _ | Application _ -> valued
      | Abstraction (_, body, _) -> value valued body in
    List.fold_left value valued arguments in
  List.fold_left value Term_map.empty propositions

let create ~control ~signature ?(carrier = fun _ -> None) ?(arrays = []) ?datatypes ?strings ?(words = [])
    ?(propositions = []) ?(equations = fun _ -> []) () =
  let terms = Dynarray.create () in
  Dynarray.add_last terms Syntax.truth_term;
  Dynarray.add_last terms Syntax.falsity_term;
  {control; signature; digits = Numeral.digits signature; read = carrier; table = charged control Table.empty;
   terms; under = Dynarray.make 2 false; positions = Term_map.empty; sorts = Types.empty;
   arithmetics = Types.empty; owners = []; arrays; array_types = []; stores = []; constant_roles = [];
   constants = Term_map.empty; functions = Term_map.empty; function_heads = Dynarray.create ();
   valued = valued_heads propositions; datatypes;
   instances = Dynarray.create ();
   descriptions = Dynarray.create (); instance_numbers = Types.empty; constructor_total = 0;
   selector_total = 0; facts = []; definitions = Dynarray.create (); defined = Hashtbl.create 16;
   unfoldable = Hashtbl.create 16; equations; patterned = Hashtbl.create 16;
   representations = lazy (let names = Hashtbl.create 64 in
                           List.iter (fun (_, (representation, _, _)) -> Hashtbl.replace names representation ())
                             (Kernel.type_definitions signature);
                           names);
   defining = []; binders = []; free = (if propositions = [] then None else Some (free_variables_of_list propositions)); strings; words; word_widths = [];
   naturals = lazy (carrier Syntax.nat_type);
   grammar = None}

let size quotation = Dynarray.length quotation.terms

let generated quotation action = charged quotation.control action

let problem quotation assertions =
  {SMT.Certificate.Check.terms = quotation.table;
   assertions = List.map natural (assertions @ List.map fst (Dynarray.to_list quotation.definitions));
   facts = List.rev quotation.facts;
   datatypes = charged quotation.control (fun () ->
       SMT.Datatypes.Signature.build (Dynarray.to_list quotation.descriptions))}

(* Refuse a position the table does not hold. *)
let held quotation position =
  if position < 0 || position >= Dynarray.length quotation.terms then
    refuse "a table position is absent"

let under_binder quotation position =
  held quotation position;
  Dynarray.get quotation.under position

let term quotation position =
  if under_binder quotation position then refuse "a position under a binder has no term";
  Dynarray.get quotation.terms position

let node quotation position =
  held quotation position;
  charged quotation.control (fun () -> Table.node_at quotation.table (natural position))

let number find add key map counter =
  match find key map with
  | Some k -> k, map
  | None -> let k = counter map in k, add key k map

(* The arithmetic of a type, read once. The first discrete carrier met owns
   [Integer] and the first other one [Real]; a later carrier of the same kind
   is quoted as uninterpreted, so that no constraint relates two carriers.
   The natural numbers are a discrete carrier too, and quotation adds no
   fact [0 ≤ n] for them; the engine route asserts those. *)
let arithmetic quotation ty =
  match Types.find_opt ty quotation.arithmetics with
  | Some found -> found
  | None ->
      let found = match quotation.read ty with
        | None -> None
        | Some carrier ->
            let sort = if carrier.Linear_arithmetic.discrete then Sort.Integer else Sort.Real in
            match List.assoc_opt sort quotation.owners with
            | Some owner when not (type_equal owner ty) -> None
            | Some _ -> Some {carrier; sort}
            | None -> quotation.owners <- (sort, ty) :: quotation.owners; Some {carrier; sort} in
      quotation.arithmetics <- Types.add ty found quotation.arithmetics;
      found

(* The machine words of a type, read once: the descriptor whose carrier it
   is, when it is the first such type of its width that quotation meets.
   The engine's sort of words is their width, and it shares a node, such as
   a constant, between types of one width, while each node denotes one
   term; so the words of a later type of the width are uninterpreted, which
   is sound but incomplete. A law that reads an operation whose own type is
   another, such as a concatenation, reads it resized to the width's type
   ([Machine_words]). *)
let word quotation ty =
  match List.find_opt (fun words -> type_equal (Machine_words.carrier words) ty) quotation.words with
  | None -> None
  | Some words ->
      let width = Machine_words.width words in
      match List.assoc_opt width quotation.word_widths with
      | Some owner when type_equal owner ty -> Some words
      | Some _ -> None
      | None -> quotation.word_widths <- (width, ty) :: quotation.word_widths; Some words

let machine_words quotation ty = word quotation ty

let words quotation = quotation.words

let reals quotation =
  Option.bind (List.assoc_opt Sort.Real quotation.owners) (fun ty ->
      Option.map (fun {carrier; _} -> carrier) (Option.join (Types.find_opt ty quotation.arithmetics)))

let datatypes quotation = quotation.datatypes

(* Whether a type is the word carrier of the strings interface. *)
let is_word quotation ty =
  match quotation.strings with
  | Some strings -> type_equal (Reflective_strings.carrier strings) ty
  | None -> false

(* The type of the expressions whose languages memberships are in. *)
let expression_type quotation =
  Option.bind quotation.strings (fun strings ->
      Option.map (fun (language, _) ->
          let _, rest = Syntax.destruct_function_type (type_of language) in
          fst (Syntax.destruct_function_type rest)) (Reflective_strings.membership strings))

let is_expression quotation ty =
  match expression_type quotation with
  | Some expression -> type_equal expression ty
  | None -> false

(* The arrays descriptor whose admitted carrier is exactly the type. *)
let array quotation ty =
  List.find_opt (fun descriptor ->
      Search_control.step quotation.control; type_equal (Array_solver.carrier descriptor) ty) quotation.arrays

(* The eliminator of a datatype at an instance and a result type, over one
   branch for each constructor from the constructor's fields to the result;
   none when the eliminator has no such instance. *)
let eliminator_at (datatype : Datatype_registry.t) ty constructors result =
  let branch fields = List.fold_right (fun (field, _) result -> Syntax.make_function_type (field, result))
      fields result in
  let expected = List.fold_right (fun (_, fields) result -> Syntax.make_function_type (branch fields, result))
      (Array.to_list constructors) (Syntax.make_function_type (ty, result)) in
  let combinator = datatype.eliminator.combinator in
  match Matching.match_type (type_of combinator) expected [] with
  | substitution -> Some (instantiate substitution combinator)
  | exception Matching.Match_miss _ -> None

(* An array type is the sort of its index and element sorts; each such type
   is remembered with its sort, which no other type has, for denotation. A
   type of no arithmetic carrier whose head is a registered datatype is a
   datatype sort, numbered by instance in first-quotation order. *)
let rec sort quotation ty =
  if type_equal ty prop_type then Sort.Boolean
  else if is_word quotation ty then Sort.String
  else if is_expression quotation ty then Sort.RegularLanguage
  else match word quotation ty with
  | Some words -> Sort.BitVector (natural (Machine_words.width words))
  | None ->
  match arithmetic quotation ty with
    | Some {sort; _} -> sort
    | None ->
        match instance quotation ty with
        | Some k -> Sort.Datatype (natural k)
        | None ->
        match array quotation ty with
        | Some _ ->
            let index, element = Syntax.destruct_function_type ty in
            let sort = Sort.ArraySort (sort quotation index, sort quotation element) in
            if not (List.exists (fun (_, known) -> type_equal known ty) quotation.array_types) then
              quotation.array_types <- (sort, ty) :: quotation.array_types;
            sort
        | None ->
            let k, sorts = number Types.find_opt Types.add ty quotation.sorts Types.cardinal in
            quotation.sorts <- sorts;
            Sort.Uninterpreted (natural k)

(* The number of the datatype instance of a type of no arithmetic carrier
   that is no string sort, registering it on first sight. Its number is fixed before its fields are
   quoted, so that a recursive or mutually recursive field finds it; its
   selectors are numbered per problem, in the registry's order, and its
   constructors after those of every earlier instance, as
   [Signature.build] numbers them. *)
and instance quotation ty =
  match Types.find_opt ty quotation.instance_numbers with
  | Some k -> Some k
  | None ->
      match quotation.datatypes, arithmetic quotation ty with
      | None, _ | _, Some _ -> None
      | Some _, None when is_word quotation ty || is_expression quotation ty
                          || Option.is_some (word quotation ty) -> None
      | Some state, None ->
          match Datatype_registry.declared_at state ty with
          | None -> None
          | Some datatype ->
              Search_control.step quotation.control;
              let substitution = Matching.match_type datatype.Datatype_registry.ty ty [] in
              let name = List.find_map (fun (name, (known : Datatype_registry.t)) ->
                  if type_equal known.ty datatype.ty then Some name else None) (Datatype_registry.datatypes state) in
              let fields = Option.bind name (Datatype_registry.field_names state) in
              let subterm = Option.bind name (Datatype_registry.subterm state) in
              let names = match fields with
                | Some fields -> fields.names
                | None -> List.map (fun (c : Datatype_registry.constructor) -> List.map (fun _ -> None) c.arguments)
                            datatype.constructors in
              let constructors = Array.of_list (List.map2 (fun (c : Datatype_registry.constructor) names ->
                  instantiate substitution c.constant,
                  List.map2 (fun argument name ->
                      substitute_types substitution (Datatype_registry.argument_type datatype.ty argument), name)
                    c.arguments names) datatype.constructors names) in
              let selectors = match fields with
                | None -> []
                | Some fields -> List.map (fun (name, selector) ->
                    let n = quotation.selector_total in
                    quotation.selector_total <- n + 1;
                    name, (instantiate substitution selector, n)) fields.selectors in
              let k = Dynarray.length quotation.instances in
              Dynarray.add_last quotation.instances
                {ty; datatype; subterm; constructors; first = quotation.constructor_total;
                 selectors = List.map snd selectors; tester = eliminator_at datatype ty constructors prop_type};
              Dynarray.add_last quotation.descriptions [];
              quotation.constructor_total <- quotation.constructor_total + Array.length constructors;
              quotation.instance_numbers <- Types.add ty k quotation.instance_numbers;
              let code = function
                | None -> natural 0
                | Some name -> match List.find_opt (fun (known, _) -> Ident.equal known name) selectors with
                  | Some (_, (_, n)) -> natural (n + 1)
                  | None -> refuse "a named field has no selector" in
              let describe (field, name) =
                {SMT.Datatypes.Signature.field_sort = sort quotation field; field_selector = code name} in
              Dynarray.set quotation.descriptions k
                (Array.to_list (Array.map (fun (_, fields) -> List.map describe fields) constructors));
              Some k

(* The selectors of the fields of an instance's constructor at a place, in
   field order, when every field has one. *)
let field_selectors quotation (known : instance) place =
  Option.bind (instance quotation known.ty) (fun k ->
      Option.bind (List.nth_opt (Dynarray.get quotation.descriptions k) place) (fun fields ->
          List.fold_right (fun (field : SMT.Datatypes.Signature.field_description) selectors ->
              Option.bind selectors (fun selectors ->
                  let code = index field.field_selector in
                  Option.map (fun selector -> selector :: selectors)
                    (List.find_map (fun (selector, n) -> if n = code - 1 then Some selector else None)
                       known.selectors)))
            fields (Some [])))

(* A branch applied to arguments and beta-reduced, each argument for its
   binder in turn, as [Conversion.list_beta_conversion] reduces it; none
   when the branch has fewer binders than arguments. *)
let rec applied branch arguments = match arguments, branch with
  | [], _ -> Some branch
  | argument :: rest, Abstraction _ ->
      let binder, body = Syntax.destruct_abstraction branch in
      applied (substitute [argument, to_variable binder] body) rest
  | _ :: _, (Variable _ | Constant _ | Application _) -> None

(* [λx₁ … xₖ. body] over binders of the fields' types, none of them free in
   [body]. *)
let vacuous fields body =
  let avoid = free_variables body in
  let binders = List.fold_left (fun binders (field, _) ->
      variant (binders @ avoid) (make_variable ("field", field)) :: binders) [] fields in
  Syntax.make_abstractions (List.rev binders, body)

(* The eliminator of an instance at any sort, a machine word's among them,
   applied to one branch for each constructor and to a value [v], with the
   instance, [v] and each branch read at [v]: a branch without fields as
   itself and a branch [λx₁ … xₖ. b] as [b] at the selectors [f₁ v … fₖ v]
   of its constructor's fields; none unless every branch reads so. *)
let case_readings quotation term =
  let head, arguments = Syntax.strip_applications term in
  match List.rev arguments with
  | value :: reversed ->
      Option.bind (instance quotation (type_of value)) (fun k ->
          let known = Dynarray.get quotation.instances k in
          let branches = List.rev reversed in
          if List.length branches = Array.length known.constructors
             && Option.equal alpha_equal (Some head)
                  (eliminator_at known.datatype known.ty known.constructors (type_of term)) then
            let reading m branch =
              if List.is_empty (snd known.constructors.(m)) then Some branch
              else Option.bind (field_selectors quotation known m) (fun selectors ->
                  applied branch (List.map (fun selector -> make_application (selector, value)) selectors)) in
            Option.map (fun readings -> known, value, readings)
              (List.fold_right (fun read readings ->
                   Option.bind read (fun read -> Option.map (List.cons read) readings))
                  (List.mapi reading branches) (Some []))
          else None)
  | _ -> None

(* Why a node would break the equation invariants on which the engine's
   E-graph explains what it implies (`Logic.SMT.Terms.Operator`), if it
   would: no [Equal] relates formulas, whose equation is an [Iff], and an
   equation that is an argument of an operator comparing its arguments as
   terms stands under a [Proxy] ([proxied] below, the rule of the SMT-LIB
   elaborator's [make_node]). *)
let equation_breach quotation (built : Table.node) =
  let arguments = List.map (fun argument -> node quotation (index argument)) built.arguments in
  let formula (argument : Table.node) = match[@warning "-4"] argument.sort with Sort.Boolean -> true | _ -> false in
  let equation (argument : Table.node) = match[@warning "-4"] argument.operator with Operator.Equal -> true | _ -> false in
  match[@warning "-4"] built.operator with
  | Operator.Equal when List.exists formula arguments -> Some "an Equal would relate formulas, which only an Iff may"
  | operator when SMT.SMTLIB.Elaboration.Symbols.Basic.compares_arguments operator
                  && List.exists equation arguments ->
      Some "an equation would be an argument of an operator that compares its arguments as terms, outside a Proxy"
  | _ -> None

(* A new position lies under a binder when its node is a bound variable or
   has an argument under one. A node that would break the engine's equation
   invariants is a defect of quotation, which no certificate could repair. *)
let intern quotation term (node : Table.node) =
  Search_control.step quotation.control;
  Option.iter (fun breach -> Internal_error.violated ("smt quotation: " ^ breach)) (equation_breach quotation node);
  let table, position = charged quotation.control (fun () -> Table.intern quotation.table node) in
  let position = index position in
  quotation.table <- table;
  if position = Dynarray.length quotation.terms then begin
    Dynarray.add_last quotation.terms term;
    Dynarray.add_last quotation.under (match[@warning "-4"] node.operator with
        | Operator.Bound _ -> true
        | _ -> List.exists (fun argument -> Dynarray.get quotation.under (index argument)) node.arguments)
  end
  else if position > Dynarray.length quotation.terms then
    Internal_error.violated "the table skipped a position";
  position

(* A logical constant applied to anything that is not one of the connectives
   at its arity, such as a quantifier, heads no uninterpreted function. *)
let logical = function
  | Constant (symbol, _) -> Syntax.is_logical_symbol symbol
  | Variable _ | Application _ | Abstraction _ -> false

let integer_of_natural value = Big_natural.to_z ~step:ignore value
let natural_of_integer value = Big_natural.of_z ~step:ignore (Z.abs value)

(* The term of a natural number at a carrier: zero, one, or the binary
   numeral, as the library writes each. *)
let natural_term quotation (carrier : Linear_arithmetic.ordered_carrier) value =
  if Big_natural.is_zero value then Some carrier.zero
  else if Big_natural.is_one value then Some carrier.one
  else match carrier.numeral, quotation.digits with
    | Some numeral, Some digits -> Some (make_application (numeral, Numeral.term digits value))
    | _ -> None

(* The value of a numeral term, when the term is exactly how [natural_term]
   writes that value. Another spelling of a number stays uninterpreted, so
   that each numeral position has one term. *)
let numeral_value quotation (carrier : Linear_arithmetic.ordered_carrier) term =
  if alpha_equal term carrier.zero then Some Big_natural.zero
  else if alpha_equal term carrier.one then Some Big_natural.one
  else match quotation.digits, Algebra_terms.app1o carrier.numeral term with
    | Some digits, Some argument ->
        Option.bind (Numeral.value digits argument) (fun value ->
            match natural_term quotation carrier value with
            | Some written when alpha_equal written term -> Some value
            | _ -> None)
    | _ -> None

(* The value of a quotient [p / q] of numerals at a carrier that is not
   discrete, each written as [natural_term] writes it, with [p] positive and
   the fraction in lowest terms with [q > 1]: the one spelling of the
   rational, which [rational_term] writes too, so that each numeral
   position has one term. Ordered, the carrier has characteristic zero, so
   [q ≠ 0]; replay proves it. Where replay cannot cancel [q]'s inverse, a
   fraction is an uninterpreted term, as any other application. *)
let fraction_value quotation (carrier : Linear_arithmetic.ordered_carrier) term =
  if carrier.discrete || Option.is_some carrier.fractions then None
  else
    Option.bind (Algebra_terms.app2o carrier.fraction term) (fun (p, q) ->
        match numeral_value quotation carrier p, numeral_value quotation carrier q with
        | Some p, Some q
          when not (Big_natural.is_zero p) && Big_natural.compare q Big_natural.one > 0
               && Big_natural.is_one (Big_natural.gcd p q) ->
            let rational value = Graded_rational.from_integer (integer_of_natural value) in
            Some (Graded_rational.divide (rational p) (rational q))
        | _ -> None)

(* The arithmetic operator of a term at its carrier, with its arguments. At
   the carrier that owns [Real], the cast [c t] of its floor law
   ([Linear_arithmetic.ordered_carrier]) is [ToReal] when the integers [t]
   own [Integer]; at the carrier that owns [Integer], the floor [f x] of
   the law of the carrier that owns [Real] is [ToInteger], whose integers
   are then the carrier's own. *)
let arithmetic_node quotation (carrier : Linear_arithmetic.ordered_carrier) term =
  let binary operator = Option.map (fun (x, y) -> operator, [x; y]) in
  let owns sort ty = match arithmetic quotation ty with
    | Some found -> found.sort = sort
    | None -> false in
  let integer_part () = match[@warning "-4"] term with
    | Application (_, x, _) when not (type_equal (type_of x) carrier.carrier) && owns Sort.Real (type_of x) ->
        Option.bind (arithmetic quotation (type_of x)) (fun {carrier = reals; _} ->
            Option.map (fun x -> Operator.ToInteger, [x]) (Algebra_terms.app1o reals.floor term))
    | _ -> None in
  let cast () =
    Option.bind (Algebra_terms.app1o carrier.cast term) (fun t ->
        if owns Sort.Integer (type_of t) then Some (Operator.ToReal, [t]) else None) in
  let numeral = match numeral_value quotation carrier term with
    | Some value -> Some (Graded_rational.from_integer (integer_of_natural value))
    | None -> fraction_value quotation carrier term in
  match numeral with
  | Some value -> Some (Operator.Numeral value, [])
  | None ->
      List.find_map Fun.id [
        binary Operator.Add (Algebra_terms.app2 carrier.add term);
        binary Operator.Subtract (Algebra_terms.app2o carrier.subtract term);
        binary Operator.Multiply (Algebra_terms.app2o carrier.multiply term);
        (if carrier.discrete then binary Operator.IntegerDivide (Algebra_terms.app2o carrier.quotient term)
         else None);
        (if carrier.discrete then binary Operator.Modulo (Algebra_terms.app2o carrier.remainder term)
         else None);
        (if carrier.discrete then
           Option.map (fun x -> Operator.Absolute, [x]) (Algebra_terms.app1o carrier.absolute term)
         else None);
        (if carrier.discrete then integer_part () else cast ());
        Option.map (fun x -> Operator.Negate, [x]) (Algebra_terms.app1o carrier.negate term)]

(* The operation of the stores, or of the constant arrays, of a carrier is
   the first one quoted, which denotation applies; whether a later one
   agrees with it, so that a term with another operation, such as one over
   another dictionary, is not read as a store or constant array sharing a
   node with a different term. *)
let first_operation known ty operation =
  match List.find_opt (fun (seen, _) -> type_equal seen ty) known with
  | Some (_, first) -> alpha_equal first operation, known
  | None -> true, (ty, operation) :: known

(* The body of a branch under exactly [n] binders. *)
let rec branch_body n branch =
  if n = 0 then Some branch
  else match branch with
    | Abstraction _ -> branch_body (n - 1) (snd (Syntax.destruct_abstraction branch))
    | Variable _ | Constant _ | Application _ -> None

(* The last code of SMT-LIB's alphabet, U+2FFFF, and the surrogates: a
   literal's codes are scalar values of the alphabet, the codes that both a
   character and an SMT string letter have. *)
let alphabet_code value =
  let at = Big_natural.of_string in
  Big_natural.compare value (at "196607") <= 0
  && not (Big_natural.compare (at "55296") value <= 0 && Big_natural.compare value (at "57343") <= 0)

let engine_natural value = Graded_rational.natural_literal (Big_natural.to_string value)
let source_natural value = Big_natural.of_z ~step:ignore (Graded_rational.integer_of_natural value)

(* A natural number as the natural numbers' carrier writes it, read once
   apart from the ownership of the arithmetic sorts. *)
let code_value quotation term =
  Option.bind (Lazy.force quotation.naturals) (fun carrier -> numeral_value quotation carrier term)

let code_term quotation value =
  match Lazy.force quotation.naturals with
  | Some carrier -> natural_term quotation carrier value
  | None -> None

(* [f x y] for exactly the operation [f]. *)
let applied2 operation = function
  | Application (Application (f, x, _), y, _) when alpha_equal f operation -> Some (x, y)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(* The constructors of the datatype declared at a type, instantiated there,
   in declared order with their fields' types, when their field counts are
   [arities]. *)
let constructors_at quotation ty arities =
  Option.bind quotation.datatypes (fun state ->
      Option.bind (Datatype_registry.declared_at state ty) (fun (datatype : Datatype_registry.t) ->
          if List.map (fun (c : Datatype_registry.constructor) -> List.length c.arguments) datatype.constructors
             <> arities then None
          else
            let substitution = Matching.match_type datatype.ty ty [] in
            Some (List.map (fun (c : Datatype_registry.constructor) ->
                instantiate substitution c.constant,
                List.map (fun argument ->
                    substitute_types substitution (Datatype_registry.argument_type datatype.ty argument))
                  c.arguments) datatype.constructors)))

(* The expressions' constructors, read once: a datatype of nine
   constructors with the fields of the engine's, whose class is a list of a
   datatype of one constructor of two fields. *)
let grammar quotation =
  match quotation.grammar with
  | Some found -> found
  | None ->
      let found = Option.bind (expression_type quotation) (fun expression ->
          Option.bind (constructors_at quotation expression [0; 0; 1; 2; 2; 2; 1; 1; 3]) (fun expressions ->
              match List.nth expressions 2 with
              | _, [code_set] ->
                  Option.bind (constructors_at quotation code_set [0; 2]) (function
                    | [(empty_class, []); (add_class, [interval_type; _])] ->
                        Option.map (fun intervals ->
                            {expressions = Array.of_list (List.map fst expressions); empty_class; add_class;
                             interval = fst (List.hd intervals)})
                          (constructors_at quotation interval_type [2])
                    | _ -> None)
              | _ -> None)) in
      quotation.grammar <- Some found;
      found

(* The engine's expression of a closed expression term, each number written
   as the natural numbers' carrier writes it; any other term has none. *)
let read_expression quotation term =
  Option.bind (grammar quotation) (fun grammar ->
      let rec intervals term =
        let head, arguments = Syntax.strip_applications term in
        if alpha_equal head grammar.empty_class && arguments = [] then Some []
        else if alpha_equal head grammar.add_class then
          match arguments with
          | [first; rest] ->
              (match Syntax.strip_applications first with
               | interval, [lo; hi] when alpha_equal interval grammar.interval ->
                   (match code_value quotation lo, code_value quotation hi, intervals rest with
                    | Some lo, Some hi, Some rest ->
                        Some (Graded_solvers.Smt_engine.Interval (engine_natural lo, engine_natural hi) :: rest)
                    | _ -> None)
               | _ -> None)
          | _ -> None
        else None in
      let rec read term =
        let head, arguments = Syntax.strip_applications term in
        let rec find k =
          if k >= Array.length grammar.expressions then None
          else if alpha_equal grammar.expressions.(k) head then Some k else find (k + 1) in
        let both f a b = match read a, read b with Some a, Some b -> Some (f a b) | _ -> None in
        match find 0, arguments with
        | Some 0, [] -> Some Regex.Empty
        | Some 1, [] -> Some Regex.Epsilon
        | Some 2, [c] -> Option.map (fun c -> Regex.Characters c) (intervals c)
        | Some 3, [a; b] -> both (fun a b -> Regex.Concatenate (a, b)) a b
        | Some 4, [a; b] -> both (fun a b -> Regex.Union (a, b)) a b
        | Some 5, [a; b] -> both (fun a b -> Regex.Intersect (a, b)) a b
        | Some 6, [a] -> Option.map (fun a -> Regex.Complement a) (read a)
        | Some 7, [a] -> Option.map (fun a -> Regex.Star a) (read a)
        | Some 8, [a; lo; hi] ->
            (match read a, code_value quotation lo, code_value quotation hi with
             | Some a, Some lo, Some hi -> Some (Regex.Repeat (a, engine_natural lo, engine_natural hi))
             | _ -> None)
        | _ -> None in
      if free_variables term = [] then read term else None)

(* The codes of a literal word: the empty word, or letters of the alphabet
   added in front of a literal word. *)
let read_literal quotation strings term =
  let empty = Reflective_strings.empty_word strings in
  let rec read term =
    if alpha_equal term empty then Some []
    else
      Option.bind (Reflective_strings.letters strings) (fun (cons, character) ->
          Option.bind (applied2 cons term) (fun (letter, rest) ->
              match letter with
              | Application (named, code, _) when alpha_equal named character ->
                  (match code_value quotation code with
                   | Some code when alphabet_code code ->
                       Option.map (fun rest -> engine_natural code :: rest) (read rest)
                   | Some _ | None -> None)
              | Variable _ | Constant _ | Application _ | Abstraction _ -> None)) in
  read term

(* Whether the natural numbers own [Integer], so that the lengths and counts
   of words are integers. *)
let counted quotation =
  match[@warning "-4"] arithmetic quotation Syntax.nat_type with
  | Some {sort = Sort.Integer; _} -> true
  | Some _ | None -> false

(* The string operator of a term, with its arguments: at the word carrier,
   the empty word and literal words, the concatenation of two words, and
   [take n s] as [Substring [s; 0; n]] and [drop n s] as
   [Substring [s; n; length s]]; the length of a word; a membership of a
   word in the language of a closed expression at the bound coding; and
   that expression. Counts and lengths are read only when the natural
   numbers own [Integer]. *)
let string_node quotation term =
  Option.bind quotation.strings (fun strings ->
      let ty = type_of term in
      if type_equal ty (Reflective_strings.carrier strings) then
        match read_literal quotation strings term with
        | Some codes -> Some (Operator.Text (Str.Literal codes), [])
        | None ->
            match applied2 (Reflective_strings.source_append strings) term with
            | Some (x, y) -> Some (Operator.Text Str.Concatenate, [x; y])
            | None ->
                Option.bind (Reflective_strings.slices strings) (fun (take, drop) ->
                    if not (counted quotation) then None
                    else
                      match applied2 take term, applied2 drop term with
                      | Some (n, s), _ ->
                          Option.map (fun zero -> Operator.Text Str.Substring, [s; zero; n])
                            (code_term quotation Big_natural.zero)
                      | None, Some (n, s) ->
                          Some (Operator.Text Str.Substring,
                                [s; n; make_application (Reflective_strings.source_length strings, s)])
                      | None, None -> None)
      else if type_equal ty Syntax.nat_type then
        match term with
        | Application (length, s, _) when alpha_equal length (Reflective_strings.source_length strings)
                                         && counted quotation ->
            Some (Operator.Text Str.Length, [s])
        | Variable _ | Constant _ | Application _ | Abstraction _ -> None
      else if type_equal ty prop_type then
        Option.bind (Reflective_strings.membership strings) (fun (language, member) ->
            Option.bind (applied2 member term) (fun (word, set) ->
                match applied2 language set, Reflective_strings.coding strings with
                | Some (coding, expression), Some bound when alpha_equal coding bound ->
                    Option.map (fun _ -> Operator.Text Str.Member, [word; expression])
                      (read_expression quotation expression)
                | _ -> None))
      else if is_expression quotation ty then
        Option.map (fun expression -> Operator.Text (Str.Regex expression), []) (read_expression quotation term)
      else None)

(* The tester of the constructor at a place of an instance, applied to a
   value: the instance's eliminator at [prop] over the branch
   [λx₁ … xₖ. ⊤] of that constructor and [λx₁ … xₖ. ⊥] of each other. *)
let tester_at (instance : instance) tester m value =
  let branches = List.mapi (fun k (_, fields) ->
      let binders = List.mapi (fun i (field, _) -> make_variable ("field" ^ string_of_int i, field)) fields in
      Syntax.make_abstractions (binders, if k = m then Syntax.truth_term else Syntax.falsity_term))
      (Array.to_list instance.constructors) in
  Syntax.make_applications (tester, branches @ [value])

(* Whether an instance is that of a conditional: two constructors, neither
   with fields, whose eliminator has an instance at [prop]. *)
let conditional_instance (instance : instance) =
  Array.length instance.constructors = 2
  && Array.for_all (fun (_, fields) -> List.is_empty fields) instance.constructors
  && Option.is_some instance.tester

(* The datatype operator of a term that is no connective, with its
   arguments: a full application of a constructor of a datatype instance,
   the selector of a named field applied to a value of an instance, a
   tester, the instance's eliminator at [prop] over one branch for each
   constructor, [λargs. ⊤] or [λargs. ⊥] with exactly one [⊤], applied to a
   value, and a conditional, the eliminator at any other branches of an
   instance of two constructors without fields ([conditional_instance]),
   applied to a value [v], as [IfThenElse] over the tester of the first
   constructor at [v] and the branches in order. The conditional's node
   stands for the case analysis itself, so that congruence, which relates
   nodes by their terms, replays over it. *)
let datatype_node quotation term =
  let head, arguments = Syntax.strip_applications term in
  let at ty = Option.map (Dynarray.get quotation.instances) (instance quotation ty) in
  let constructor () = Option.bind (at (type_of term)) (fun instance ->
      let rec find m =
        if m >= Array.length instance.constructors then None
        else
          let constant, fields = instance.constructors.(m) in
          if alpha_equal constant head && List.length fields = List.length arguments then
            Some (Operator.Constructor (natural (instance.first + m)), arguments)
          else find (m + 1) in
      find 0) in
  let selector () = match term with
    | Application (selector, value, _) ->
        Option.bind (at (type_of value)) (fun instance ->
            List.find_map (fun (known, n) ->
                if alpha_equal known selector then Some (Operator.Selector (natural n), [value]) else None)
              instance.selectors)
    | Variable _ | Constant _ | Abstraction _ -> None in
  let tester () = match List.rev arguments with
    | value :: reversed ->
        Option.bind (at (type_of value)) (fun instance ->
            match instance.tester with
            | Some tester when alpha_equal tester head
                               && List.length reversed = Array.length instance.constructors ->
                let flag m branch = match branch_body (List.length (snd instance.constructors.(m))) branch with
                  | Some body when alpha_equal body Syntax.truth_term -> Some true
                  | Some body when alpha_equal body Syntax.falsity_term -> Some false
                  | Some _ | None -> None in
                let flags = List.mapi flag (List.rev reversed) in
                (match List.find_index (Option.equal Bool.equal (Some true)) flags with
                 | Some m when List.for_all Option.is_some flags
                               && List.length (List.filter (Option.equal Bool.equal (Some true)) flags) = 1 ->
                     Some (Operator.Tester (natural (instance.first + m)), [value])
                 | Some _ | None -> None)
            | Some _ | None -> None)
    | [] -> None in
  let conditional () = Option.bind (case_readings quotation term) (fun (instance, value, readings) ->
      match instance.tester, readings with
      | Some tester, [x; y] when conditional_instance instance ->
          Some (Operator.IfThenElse, [tester_at instance tester 0 value; x; y])
      | _ -> None) in
  List.find_map (fun read -> read ()) [constructor; selector; tester; conditional]

(* The definitions of a case analysis [t] on a value [v] whose branches
   all read at [v] ([case_readings]), each with [v]'s instance: [t = r]
   when every branch reads [r], and otherwise, at an instance whose
   eliminator has an instance at [prop], [c ⇒ t = r] for the tester [c] at
   [v] and the reading [r] of each constructor. No reader reads [t]: a node
   whose term were not [t] would break the replay of congruence, which
   relates nodes by their terms, and of a fact's instances. So quotation
   keeps [t]'s node, uninterpreted, and asserts its definitions. *)
let case_definitions quotation term =
  match case_readings quotation term with
  | None -> []
  | Some (instance, value, readings) ->
      match readings, instance.tester with
      | reading :: rest, _ when List.for_all (alpha_equal reading) rest ->
          [instance, Syntax.make_equation (term, reading)]
      | _, Some tester ->
          let count = Array.length instance.constructors in
          List.mapi (fun m reading ->
              let flag k = vacuous (snd instance.constructors.(k))
                  (if k = m then Syntax.truth_term else Syntax.falsity_term) in
              let test = Syntax.make_applications (tester, List.init count flag @ [value]) in
              instance, Syntax.make_implication (test, Syntax.make_equation (term, reading))) readings
      | _, None -> []

(* The nodes that an unfolding may add to the table, at most, for each
   occurrence of a variable, a constant, an abstraction or an application
   in the application that it defines ([unfolding]). *)
let unfolding_ratio = 8

(* Whether a subterm passes a test, each shared node tested once. *)
let exists_subterm test term =
  let seen = Term_nodes.create 16 in
  let rec visit = function
    | [] -> false
    | term :: rest when Term_nodes.mem seen term -> visit rest
    | term :: rest ->
        Term_nodes.add seen term ();
        test term || match term with
          | Application (f, x, _) -> visit (f :: x :: rest)
          | Abstraction (_, body, _) -> visit (body :: rest)
          | Variable _ | Constant _ -> visit rest in
  visit [term]

(* The definition [c = λx₁ … xₖ. b] of a constant, as [c] and its right
   side, when an application of [c] may be unfolded: the definition has no
   hypotheses and holds at grade I, its right side mentions neither [c]
   nor the representation constant of a defined type, and [b], below the
   λ-prefix, has no abstraction, so no quantifier. A definition at a
   stronger grade stays opaque, as does a recursive one, whose right side
   is a recursion combinator applied to an abstraction, and one that reads
   a value through its type's representation, as a structure's field
   selectors and so a class's operations do: the representation is no part
   of the type's interface. Each name is looked up once. *)
let basic_definition quotation (symbol : constant symbol) =
  let found = match Hashtbl.find_opt quotation.unfoldable symbol.name with
    | Some found -> found
    | None ->
        let found = Option.bind (Kernel.definition quotation.signature symbol.name) (fun definition ->
            let statement = conclusion definition in
            if not (List.is_empty (hypotheses definition))
               || not (World.leq (Tactics.support definition) World.intuitionistic)
               || not (Syntax.is_equation statement) then None
            else
              let right = Syntax.right_side statement in
              match Syntax.left_side statement with
              | Constant (defined, _) as generic when symbol_equal defined symbol ->
                  let _, body = Syntax.strip_abstractions right in
                  let recursive = exists_subterm (function
                      | Constant (other, _) -> symbol_equal other symbol
                      | Variable _ | Application _ | Abstraction _ -> false) right in
                  let binding = exists_subterm (function
                      | Abstraction _ -> true
                      | Variable _ | Constant _ | Application _ -> false) body in
                  let representing = exists_subterm (function
                      | Constant (other, _) -> Hashtbl.mem (Lazy.force quotation.representations) other.name
                      | Variable _ | Application _ | Abstraction _ -> false) right in
                  if recursive || binding || representing then None else Some (generic, right)
              | Variable _ | Constant _ | Application _ | Abstraction _ -> None) in
        Hashtbl.replace quotation.unfoldable symbol.name found;
        found in
  match found with
  | Some (Constant (defined, _), _) when symbol_equal defined symbol -> found
  | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None

(* A term with each redex at the head of its spine reduced in turn, as
   [Conversion.beta_conversion] reduces it. *)
let rec head_beta term =
  match term with
  | Application (f, x, _) ->
      (match head_beta f with
       | Abstraction (v, body, _) -> head_beta (substitute [x, v] body)
       | (Variable _ | Constant _ | Application _) as reduced -> if reduced == f then term else make_application (reduced, x))
  | Variable _ | Constant _ | Abstraction _ -> term

(* The number of nodes that quoting a term would add: its distinct
   subterms that the table does not hold, none within an abstraction,
   which quotation reads as a constant. *)
let added quotation term =
  let seen = Term_nodes.create 16 in
  let rec visit count = function
    | [] -> count
    | term :: rest when Term_nodes.mem seen term || Term_map.mem term quotation.positions -> visit count rest
    | term :: rest ->
        Search_control.step quotation.control;
        Term_nodes.add seen term ();
        match term with
        | Application (f, x, _) -> visit (count + 1) (f :: x :: rest)
        | Variable _ | Constant _ | Abstraction _ -> visit (count + 1) rest in
  visit 0 [term]

(* Whether quoting [reading] for [term] adds at most [unfolding_ratio]
   nodes to the table for each occurrence of a variable, a constant, an
   abstraction or an application in [term]. *)
let within_ratio quotation term reading =
  let nodes = added quotation reading in
  let need = (nodes + unfolding_ratio - 1) / unfolding_ratio in
  let size = Syntax.term_size ~step:(fun () -> Search_control.step quotation.control)
      ~include_applications:true ~limit:(need - 1) term in
  need = 0 || size >= need

(* The unfolding [r] of an application [t = c a₁ … aₙ] of a constant
   whose definition [c = λx₁ … xₖ. b] is basic ([basic_definition]), with
   [n ≥ k]: [b] at [c]'s type in [t], with each [xᵢ] replaced by [aᵢ],
   applied to the remaining arguments, its head redexes reduced
   ([head_beta]), as [let_in a (λx. b)] unfolds to [b] with [a] for [x].
   Nothing is unfolded that would add more nodes to the table than
   [unfolding_ratio] times [t]'s size ([within_ratio]). *)
let unfolding quotation term =
  match Syntax.strip_applications term with
  | Constant (symbol, ty), (_ :: _ as arguments) ->
      Option.bind (basic_definition quotation symbol) (fun (generic, right) ->
          match Matching.match_type (type_of generic) ty [] with
          | exception Matching.Match_miss _ -> None
          | types ->
              let binders, body = Syntax.strip_abstractions (instantiate types right) in
              let count = List.length binders in
              if List.length arguments < count then None
              else
                let replaced = List.filteri (fun i _ -> i < count) arguments
                and rest = List.filteri (fun i _ -> i >= count) arguments in
                let reading = head_beta (Syntax.make_applications
                    (substitute (List.combine replaced (List.map to_variable binders)) body, rest)) in
                if within_ratio quotation term reading then Some reading else None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(* Whether the terms are distinct, alpha-equivalent ones being the same. *)
let rec distinct = function
  | [] -> true
  | term :: rest -> not (List.exists (alpha_equal term) rest) && distinct rest

(* The clauses of a constant's own equations ([equations]) when they define
   it by pattern matching on one argument only, the same in every clause:
   each clause [f p₁ … pₙ = b] has a constructor applied to variables at
   that argument, variables everywhere else, each variable once, and a
   right side [b] that mentions neither [f] nor any abstraction, so no
   quantifier, at the clause of each constructor. The equations hold at
   grade I and have no hypotheses. Such a function calls itself nowhere,
   though the definition package defines it by primitive recursion on that
   argument, so that no basic definition reads it ([basic_definition]).
   Each name is looked up once. *)
let pattern_function quotation (symbol : constant symbol) =
  match Hashtbl.find_opt quotation.patterned symbol.name with
  | Some found -> found
  | None ->
      let theorems = quotation.equations symbol.name in
      let rec clauses proposition = match Syntax.as_forall proposition with
        | Some (_, body) -> clauses body
        | None -> match Syntax.as_conjunction proposition with
          | Some (a, b) -> clauses a @ clauses b
          | None -> [proposition] in
      let variable = function Variable _ -> true | Constant _ | Application _ | Abstraction _ -> false in
      let clause equation =
        if not (Syntax.is_equation equation) then None
        else match Syntax.strip_applications (Syntax.left_side equation) with
          | Constant (head, _), patterns when String.equal head.name symbol.name ->
              (match List.filter (fun (_, pattern) -> not (variable pattern)) (List.mapi (fun i p -> i, p) patterns) with
               | [column, pattern] ->
                   (match Syntax.strip_applications pattern with
                    | Constant (constructor, _), fields when List.for_all variable fields ->
                        let right = Syntax.right_side equation in
                        let recursive = exists_subterm (function
                            | Constant (other, _) -> String.equal other.name symbol.name
                            | Variable _ | Application _ | Abstraction _ -> false) right in
                        let binding = exists_subterm (function
                            | Abstraction _ -> true
                            | Variable _ | Constant _ | Application _ -> false) right in
                        if recursive || binding || not (distinct (fields @ List.filter variable patterns)) then None
                        else Some (column, List.length patterns, (constructor.name, equation))
                    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None)
               | _ -> None)
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
      let found =
        if List.is_empty theorems
           || List.exists (fun theorem -> not (List.is_empty (hypotheses theorem))
                                          || not (World.leq (Tactics.support theorem) World.intuitionistic)) theorems
        then None
        else match List.map clause (List.concat_map (fun theorem -> clauses (conclusion theorem)) theorems) with
          | Some (column, arity, _) :: _ as read when List.for_all Option.is_some read ->
              let read = List.filter_map Fun.id read in
              let names = List.map (fun (_, _, (name, _)) -> name) read in
              if List.for_all (fun (c, a, _) -> c = column && a = arity) read
                 && List.length (List.sort_uniq String.compare names) = List.length names
              then Some {column; arity; clauses = List.map (fun (_, _, found) -> found) read}
              else None
          | _ -> None in
      Hashtbl.replace quotation.patterned symbol.name found;
      found

(* The case form [e b₁ … bₘ v] of an application [t = f a₁ … aₙ] of a
   function by pattern matching on its argument [v] ([pattern_function]),
   at an instance whose every constructor has a clause: [e] the instance's
   eliminator at [t]'s type and [bⱼ] the right side of the [j]th
   constructor's clause at [t]'s types, with the other arguments for their
   variables, as a function of the constructor's fields, its binders named
   apart from [t]'s variables. With the instance and [v]'s position among
   [a₁ … aₙ]. None unless the case analysis reads at [v]
   ([case_readings]), where quoting it would add more nodes than
   [within_ratio] allows, or where the case form is [t] itself, as an
   eliminator's is: [case_definitions] defines a case analysis. *)
let case_form quotation term =
  match Syntax.strip_applications term with
  | Constant (symbol, ty), (_ :: _ as arguments) ->
      Option.bind (pattern_function quotation symbol) (fun pattern ->
          if List.length arguments <> pattern.arity then None
          else
            let value = List.nth arguments pattern.column in
            Option.bind (instance quotation (type_of value)) (fun k ->
                let known = Dynarray.get quotation.instances k in
                Option.bind (eliminator_at known.datatype known.ty known.constructors (type_of term)) (fun eliminator ->
                    let avoid = free_variables term in
                    let branch (constructor, _) =
                      let name = match constructor with
                        | Constant (c, _) -> Some c.name
                        | Variable _ | Application _ | Abstraction _ -> None in
                      Option.bind name (fun name -> Option.bind (List.assoc_opt name pattern.clauses) (fun equation ->
                          let head, _ = Syntax.strip_applications (Syntax.left_side equation) in
                          match Matching.match_type (type_of head) ty [] with
                          | exception Matching.Match_miss _ -> None
                          | types ->
                              let equation = instantiate types equation in
                              let _, patterns = Syntax.strip_applications (Syntax.left_side equation) in
                              let _, fields = Syntax.strip_applications (List.nth patterns pattern.column) in
                              let taken = avoid @ free_variables equation in
                              let binders = List.rev (List.fold_left (fun binders field ->
                                  variant (binders @ taken) field :: binders) [] fields) in
                              let others = List.concat (List.mapi (fun i pattern' ->
                                  if i = pattern.column then [] else [List.nth arguments i, to_variable pattern']) patterns) in
                              let renamed = List.map2 (fun binder field -> binder, to_variable field) binders fields in
                              Some (Syntax.make_abstractions
                                      (binders, substitute (renamed @ others) (Syntax.right_side equation))))) in
                    let branches = List.map branch (Array.to_list known.constructors) in
                    if List.length pattern.clauses <> Array.length known.constructors
                       || List.exists Option.is_none branches then None
                    else
                      let reading = Syntax.make_applications (eliminator, List.filter_map Fun.id branches @ [value]) in
                      if not (alpha_equal reading term) && Option.is_some (case_readings quotation reading)
                         && within_ratio quotation term reading
                      then Some (known, pattern.column, reading) else None)))
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(* Whether a term applies the head of a fact that defines it to as many
   arguments as the fact's matrix does. *)
let applies defining term =
  let head, arguments = Syntax.strip_applications term in
  List.compare_lengths arguments defining.parameters = 0 && alpha_equal head defining.head

(* The instance [h a₁ … aₙ = r'] at an application [h a₁ … aₙ] of a fact
   that defines [h] ([defining]), with the terms at which the fact's prefix
   is specialised to give it, outermost first, while the fact may define
   another instance. *)
let defining_instance defining term =
  if defining.left = 0 || not (applies defining term) then None
  else begin
    defining.left <- defining.left - 1;
    let _, arguments = Syntax.strip_applications term in
    let pairs = List.combine arguments defining.parameters in
    let witness binder = fst (List.find (fun (_, parameter) -> term_equal parameter binder) pairs) in
    Some (Cited {fact = defining.atom; witnesses = List.map witness defining.prefix},
          substitute (List.map (fun (argument, parameter) -> argument, to_variable parameter) pairs)
            defining.equation)
  end

(* The array operator of a term that is no connective, with its arguments:
   a complete store of the bound update at an array carrier; a constant
   array of the bound constant role, or, at a carrier whose interface binds
   no constant role, an abstraction whose body does not mention its binder;
   and otherwise a read of a term of an array carrier, arrays of arrays
   among them. Each store and constant array node has one spelling. *)
let array_node quotation term =
  let control = quotation.control in
  let ty = type_of term in
  let constant_array descriptor =
    match Array_solver.constant_array ~control descriptor term, term with
    | Some entry, _ ->
        let agrees, roles = first_operation quotation.constant_roles ty (fst (Syntax.destruct_application term)) in
        quotation.constant_roles <- roles;
        if agrees then Some entry else None
    | None, Abstraction _ when not (Array_solver.binds_constant descriptor) ->
        let binder, body = Syntax.destruct_abstraction term in
        if is_free_in binder body then None else Some body
    | None, (Variable _ | Constant _ | Application _ | Abstraction _) -> None in
  let written = Option.bind (array quotation ty) (fun descriptor ->
      match Array_solver.store ~control descriptor term with
      | Some (array, index, entry) ->
          let rest, _ = Syntax.destruct_application term in
          let rest, _ = Syntax.destruct_application rest in
          let agrees, stores = first_operation quotation.stores ty (fst (Syntax.destruct_application rest)) in
          quotation.stores <- stores;
          if agrees then Some (Operator.Store, [array; index; entry]) else None
      | None ->
          Option.map (fun entry ->
              let index, _ = Syntax.destruct_function_type ty in
              Operator.ConstantArray (sort quotation index), [entry]) (constant_array descriptor)) in
  match written, term with
  | Some _, _ -> written
  | None, Application (array_term, index, _) when Option.is_some (array quotation (type_of array_term)) ->
      Some (Operator.Select, [array_term; index])
  | None, (Variable _ | Constant _ | Application _ | Abstraction _) -> None

(* The bit-vector operation of a word that its type's laws read
   ([Machine_words.read]). An operand of another type, such as the narrower
   word of a zero extension or the wider word of an extraction, is read at
   its own type's words, and without them the word is opaque. *)
let word_node quotation term =
  Option.bind (word quotation (type_of term)) (fun words ->
      Option.bind (Machine_words.read ~control:quotation.control words term) (fun (operator, arguments) ->
          let read x = type_equal (type_of x) (type_of term) || Option.is_some (word quotation (type_of x)) in
          if List.for_all read arguments then Some (Operator.Bits operator, arguments) else None))

(* The comparison that a proposition makes between two words of a type of
   machine words, as a comparison law of its words reads it
   ([Machine_words.read_comparison]); or that it makes between two terms of
   an arithmetic carrier, or the test of a discrete carrier's divisibility
   relation [k ∣ x] by a positive numeral [k], which the engine reads as
   [x mod k = 0] and replay by the law that relates the two, or at the
   carrier that owns [Real] the integer test [P x] of its law
   [P x ⇔ c (f x) = x] ([Linear_arithmetic.ordered_carrier]), which the
   engine reads as [IsInteger]. *)
let comparison quotation term =
  let compared_words = match term with
    | Application (Application (_, x, _), _, _) ->
        Option.bind (word quotation (type_of x)) (fun words ->
            Option.map (fun (operator, arguments) -> Operator.Bits operator, arguments)
              (Machine_words.read_comparison ~control:quotation.control words term))
    | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
  match compared_words with
  | Some _ -> compared_words
  | None ->
  let related = match term with
    | Application (Application (_, x, _), _, _) ->
        Option.bind (arithmetic quotation (type_of x)) (fun {carrier; _} ->
            match Algebra_terms.app2 carrier.at_most term, Algebra_terms.app2 carrier.less term with
            | Some (x, y), _ -> Some (Operator.LessEqual, [x; y])
            | None, Some (x, y) -> Some (Operator.Less, [x; y])
            | None, None when carrier.discrete ->
                Option.bind (Algebra_terms.app2o carrier.divides term) (fun (k, x) ->
                    match numeral_value quotation carrier k with
                    | Some value when not (Big_natural.is_zero value) -> Some (Operator.Divisible (engine_natural value), [x])
                    | Some _ | None -> None)
            | None, None -> None)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
  match related, term with
  | Some _, _ -> related
  | None, Application (_, x, _) ->
      Option.bind (arithmetic quotation (type_of x)) (fun {carrier; sort} ->
          if sort = Sort.Real then
            Option.map (fun x -> Operator.IsInteger, [x]) (Algebra_terms.app1o carrier.integral term)
          else None)
  | None, (Variable _ | Constant _ | Abstraction _) -> None

(* Whether a term mentions one of the bound variables of a fact's prefix. *)
let mentions binders term = List.exists (fun binder -> is_free_in binder term) binders

(* Why quotation would not read a matrix over the bound variables of its
   prefix structurally, if it would not. Every subterm that mentions a
   bound variable must be the variable itself, a connective or an equation
   of such subterms, or an application of a head that mentions none and is
   no logical constant, which quotation reads over its arguments; so no
   term with a bound variable free is ever an uninterpreted constant or
   the head of an uninterpreted function. *)
let rec unread binders term =
  if not (mentions binders term) then None
  else match Syntax.connective term with
    | Truth | Falsity -> None
    | Neg a -> unread binders a
    | Conj (a, b) | Disj (a, b) | Imp (a, b) | Eq (a, b) ->
        (match unread binders a with
         | None -> unread binders b
         | Some _ as found -> found)
    | Forall _ | Exists _ | Uexists _ -> Some "a bound variable occurs under a quantifier of the matrix"
    | Other ->
        match term with
        | Variable _ | Constant _ -> None
        | Abstraction _ -> Some "a bound variable occurs under an abstraction of the matrix"
        | Application _ ->
            let head, arguments = Syntax.strip_applications term in
            match head with
            | Variable _ when mentions binders head -> Some "a bound variable is applied"
            | Abstraction _ when mentions binders head ->
                Some "a bound variable occurs under an abstraction of the matrix"
            | _ when logical head ->
                Some "a bound variable occurs under a logical constant that is not fully applied"
            | Variable _ | Constant _ | Application _ | Abstraction _ ->
                List.find_map (unread binders) arguments

(* The position of an argument, quoted at [position], of a node of the
   operator: under a proxy when the argument is an equation and congruence
   compares the operator's arguments ([compares_arguments], the rule of the
   SMT-LIB elaborator's [make_node]). The E-graph merges an equation's
   sides but never puts the equation itself with ⊤ or ⊥, so without the
   proxy congruence would not see that [g (x = y)] is [g ⊤] once [x = y]
   holds. A proxy denotes its argument. *)
let proxied quotation operator argument position =
  if not (SMT.SMTLIB.Elaboration.Symbols.Basic.compares_arguments operator) then position
  else match[@warning "-4"] (node quotation position).operator with
    | Operator.Equal ->
        intern quotation argument
          {Table.operator = Operator.Proxy; arguments = [natural position]; sort = Sort.Boolean}
    | _ -> position

(* The prefix of the binder that [as_binder] reads, opened as [specialise]
   opens a universal: each bound variable in turn, outermost first, renamed
   to a variable free in none of [avoid] nor any earlier one. *)
let open_binders as_binder avoid proposition =
  let rec opened avoid binders body =
    match as_binder body with
    | None -> List.rev binders, body
    | Some (binder, inner) ->
        let fresh = variant avoid binder in
        let inner = if term_equal fresh binder then inner else substitute [fresh, to_variable binder] inner in
        opened (fresh :: avoid) (fresh :: binders) inner in
  opened avoid [] proposition

(* The universal prefix of a proposition, opened. *)
let open_prefix = open_binders Syntax.as_forall

(* The head and parameters of a matrix that defines a head: an equation
   [h x₁ … xₙ = r] whose left side applies a variable or a constant [h],
   no logical constant and none of the bound variables, to the bound
   variables, each once. *)
let defined_head binders matrix =
  if not (Syntax.is_equation matrix) then None
  else
    let head, parameters = Syntax.strip_applications (Syntax.left_side matrix) in
    let once binder = List.length (List.filter (term_equal binder) parameters) = 1 in
    match head with
    | (Variable _ | Constant _) when not (logical head) && not (mentions binders head)
                                     && List.compare_lengths parameters binders = 0
                                     && List.for_all once binders ->
        Some (head, parameters)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(* [binders] numbers the bound variables of the fact whose matrix is being
   quoted, each the node [Bound i]; outside a fact it is empty. *)
let rec quote_under binders quotation term =
  Search_control.step quotation.control;
  match Term_map.find_opt term quotation.positions with
  | Some position -> position
  | None ->
  (* A universal in a ground proposition is the atom of a quantified fact
     that is not asserted: the engine instantiates it where its atom holds
     and chooses a counterexample where it fails. One that is no fact
     stays opaque. *)
  match nested quotation binders term with
  | Some atom -> atom
  | None ->
      let ty = type_of term in
      let node operator arguments =
        let arguments = List.map (fun argument ->
            natural (proxied quotation operator argument (quote_under binders quotation argument)))
            arguments in
        {Table.operator; arguments; sort = sort quotation ty} in
      (* [unread] admits no matrix in which a bound variable reaches here. *)
      let opaque_key key =
        if mentions (List.map fst (Term_map.bindings binders)) key then
          refuse "a bound variable occurs where quotation reads no structure" in
      let opaque () = match Syntax.strip_applications term with
        | head, (_ :: _ as arguments) when not (logical head) ->
            opaque_key head;
            (* A head that occurs as a value is applied through the apply
               symbol of each partial application's type, one argument at a
               time, so that congruence relates its applications to its
               equations. The symbol's key is [λf x. f x] at that type. *)
            let applied, operands, symbol = if Term_map.mem head quotation.valued then
                let partial, last = Syntax.destruct_application term in
                let domain, _ = Syntax.destruct_function_type (type_of partial) in
                let f = make_variable ("f", type_of partial) and x = make_variable ("x", domain) in
                make_abstraction (f, make_abstraction (x, make_application (f, x))), [partial; last], Apply
              else head, arguments, Head head in
            let k, functions = number Term_map.find_opt Term_map.add applied quotation.functions Term_map.cardinal in
            quotation.functions <- functions;
            if k = Dynarray.length quotation.function_heads then
              Dynarray.add_last quotation.function_heads symbol;
            node (Operator.Function (natural k)) operands
        | _ ->
            opaque_key term;
            let k, constants = number Term_map.find_opt Term_map.add term quotation.constants Term_map.cardinal in
            quotation.constants <- constants;
            node (Operator.Constant (natural k)) [] in
      let arithmetic () = if type_equal ty prop_type then comparison quotation term
        else Option.bind (arithmetic quotation ty) (fun {carrier; _} -> arithmetic_node quotation carrier term) in
      let built = match Term_map.find_opt term binders with
        | Some i -> node (Operator.Bound (natural i)) []
        | None ->
        match arithmetic () with
        | Some (operator, arguments) -> node operator arguments
        | None ->
            match Syntax.connective term with
            | Truth -> node Operator.Truth []
            | Falsity -> node Operator.Falsity []
            | Neg a -> node Operator.Not [a]
            | Conj (a, b) -> node Operator.And [a; b]
            | Disj (a, b) -> node Operator.Or [a; b]
            | Imp (a, b) -> node Operator.Implies [a; b]
            (* An equation between formulas is the engine's equivalence,
               never its [Equal], which relates terms of other sorts: the
               E-graph would merge the two formulas as terms. Preprocessing
               writes a ground assertion so; a fact's matrix it never sees. *)
            | Eq (a, b) when type_equal (type_of a) prop_type -> node Operator.Iff [a; b]
            | Eq (a, b) -> node Operator.Equal [a; b]
            | Forall _ | Exists _ | Uexists _ -> opaque ()
            | Other ->
                match word_node quotation term with
                | Some (operator, arguments) -> node operator arguments
                | None ->
                match string_node quotation term with
                | Some (operator, arguments) -> node operator arguments
                | None ->
                match datatype_node quotation term with
                | Some (operator, arguments) -> node operator arguments
                | None ->
                    match array_node quotation term with
                    | Some (operator, arguments) -> node operator arguments
                    | None -> opaque () in
      let position = intern quotation term built in
      quotation.positions <- Term_map.add term position quotation.positions;
      (* An uninterpreted application that mentions no bound variable,
         once its position is known, with its definitions. *)
      (match[@warning "-4"] built.operator with
       | Operator.Function _ when not (mentions (List.map fst (Term_map.bindings binders)) term) ->
           List.iter (define binders quotation)
             (List.map (fun (instance, statement) -> Case instance, statement) (case_definitions quotation term)
              @ (match case_form quotation term with
                  | Some (instance, column, reading) ->
                      [Equations {instance; column}, Syntax.make_equation (term, reading)]
                  | None ->
                      Option.fold ~none:[] ~some:(fun reading -> [Unfolding, Syntax.make_equation (term, reading)])
                        (unfolding quotation term))
              @ List.filter_map (fun defining -> defining_instance defining term) quotation.defining)
       | _ -> ());
      position

(* A definition of a kind, quoted and asserted unless one at its position
   is asserted already. *)
and define binders quotation (kind, statement) =
  let definition = quote_under binders quotation statement in
  if not (Hashtbl.mem quotation.defined definition) then begin
    Hashtbl.replace quotation.defined definition ();
    Dynarray.add_last quotation.definitions (definition, kind)
  end

(* The atom of a universal quoted outside any fact as a fact of its own,
   when the quotation knows the free variables of the propositions it
   quotes, from which the fact's bound variables are named apart, unless
   quotation reads no fact in it. *)
and nested quotation binders term =
  match quotation.free with
  | Some free when Term_map.is_empty binders && Syntax.is_forall term ->
      Result.to_option (quote_fact quotation ~avoid:free ~instances:0 term)
  | Some _ | None -> None

and quote_fact quotation ~avoid ~instances proposition =
  match Term_map.find_opt proposition quotation.positions with
  | Some position ->
      (match[@warning "-4"] (node quotation position).operator with
       | Operator.Quantifier _ -> Ok position
       | _ -> Error "the proposition was quoted before as a ground term")
  | None ->
      let avoid = avoid @ free_variables proposition @ quotation.binders in
      match open_prefix avoid proposition with
      | [], _ -> Error "the proposition is not a universal"
      | binders, universal ->
          (* An existential prefix after the universal one binds the fact's
             witness variables, numbered after its universal ones, which
             each instance eliminates at fresh constants. *)
          let witnesses, opened = open_binders Syntax.as_exists (binders @ avoid) universal in
          match unread (binders @ witnesses) opened with
          | Some reason -> Error reason
          | None ->
              quotation.binders <- binders @ witnesses @ quotation.binders;
              let numbered = List.fold_left (fun numbered binder ->
                  Term_map.add binder (Term_map.cardinal numbered) numbered) Term_map.empty
                  (binders @ witnesses) in
              let matrix = quote_under numbered quotation opened in
              let number = natural (List.length quotation.facts) in
              let atom = intern quotation proposition
                  {Table.operator = Operator.Quantifier number; arguments = []; sort = Sort.Boolean} in
              quotation.positions <- Term_map.add proposition atom quotation.positions;
              let sorts = List.map (fun binder -> sort quotation (type_of binder)) binders in
              let witness_sorts = List.map (fun binder -> sort quotation (type_of binder)) witnesses in
              quotation.facts <- {SMT.Quantifiers.Fact.number; sorts; matrix = natural matrix; witness_sorts}
                                 :: quotation.facts;
              (* A fact that defines a head defines its ground applications
                 quoted so far, and those quoted later as they are. *)
              Option.iter (fun (head, parameters) ->
                  let defining = {head; parameters; prefix = binders; equation = opened; atom;
                                  left = instances} in
                  quotation.defining <- quotation.defining @ [defining];
                  List.iter (fun position ->
                      let term = Dynarray.get quotation.terms position in
                      if not (Dynarray.get quotation.under position) && applies defining term then
                        match[@warning "-4"] (node quotation position).operator with
                        | Operator.Function _ ->
                            Option.iter (define Term_map.empty quotation) (defining_instance defining term)
                        | _ -> ())
                    (List.init (Dynarray.length quotation.terms) Fun.id))
                (if instances > 0 && List.is_empty witnesses then defined_head binders opened else None);
              Ok atom

let quote quotation term = quote_under Term_map.empty quotation term

(* Whether a quoted term's carrier owns an arithmetic sort. *)
let owned quotation sort = List.mem_assoc sort quotation.owners

(* The carrier that owns an arithmetic sort. Where no quoted term has
   [Integer], the integers of the floor law of the carrier that owns
   [Real] own it once a certificate cites it: the integer part [f x] that
   the axioms of an integer test [P x] cite is a node a certificate may add,
   so its sort is no quoted term's when the goal mentions no floor. *)
let owner quotation sort =
  let carrier_of ty = match arithmetic quotation ty with
    | Some {carrier; sort = owned} when owned = sort -> Some carrier
    | Some _ | None -> None in
  match List.assoc_opt sort quotation.owners with
  | Some ty -> (match carrier_of ty with
      | Some carrier -> carrier
      | None -> Internal_error.violated "an owned sort lost its carrier")
  | None ->
      let floor_integers = match[@warning "-4"] sort with
        | Sort.Integer ->
            Option.bind (reals quotation) (fun reals ->
                Option.bind reals.Linear_arithmetic.floor (fun floor ->
                    Option.map snd (Syntax.as_function_type (type_of floor))))
        | _ -> None in
      match Option.bind floor_integers carrier_of with
      | Some carrier -> carrier
      | None -> refuse "a certificate node has an arithmetic sort that no quoted term has"

let required what = function
  | Some operation -> operation
  | None -> refuse ("the carrier of a certificate node has no " ^ what)

(* The term of a rational at a carrier: its magnitude, negated when
   negative. An integer magnitude is its numeral, and a fraction in lowest
   terms is [p / q] as quotation reads it, or, at a carrier without
   division, [p ⋅ q⁻¹]. *)
let rational_term quotation (carrier : Linear_arithmetic.ordered_carrier) value =
  let at magnitude = match natural_term quotation carrier magnitude with
    | Some term -> term
    | None -> refuse "the carrier of a certificate node has no numerals" in
  let numerator = Graded_rational.numerator value in
  let whole = at (natural_of_integer numerator) in
  let denominator = Graded_rational.integer_of_natural (Graded_rational.denominator value) in
  let magnitude =
    if Z.equal denominator Z.one then whole
    else
      let q = at (natural_of_integer denominator) in
      match carrier.fraction with
      | Some divide -> Syntax.make_applications (divide, [whole; q])
      | None ->
          Syntax.make_applications (required "multiplication" carrier.multiply,
                                    [whole; make_application (required "inverse" carrier.invert, q)]) in
  if Z.sign numerator >= 0 then magnitude
  else make_application (required "negation" carrier.negate, magnitude)

let affine quotation sort terms constant =
  let carrier = owner quotation sort in
  let multiply = required "multiplication" carrier.multiply in
  List.fold_left (fun sum (coefficient, term) ->
      Syntax.make_applications (carrier.add,
        [sum; Syntax.make_applications (multiply, [rational_term quotation carrier coefficient; term])]))
    (rational_term quotation carrier constant) terms

(* The instance of an engine constructor number, with the constructor's
   place among its own. *)
let constructor quotation c =
  List.find_map (fun instance ->
      let m = c - instance.first in
      if m >= 0 && m < Array.length instance.constructors then Some (instance, m) else None)
    (Dynarray.to_list quotation.instances)

let eliminator instance result = eliminator_at instance.datatype instance.ty instance.constructors result

(* The case analysis that a conditional of the condition [c] between [x]
   and [y] denotes, when [c] is the tester of a constructor at a value [v]
   of an instance of a conditional ([conditional_instance]): the
   instance's eliminator at [x]'s type over [x] for that constructor and
   [y] for the other, applied to [v]. *)
let conditional quotation c x y =
  match List.rev (snd (Syntax.strip_applications c)) with
  | value :: _ ->
      List.find_map (fun instance ->
          match instance.tester with
          | Some tester when conditional_instance instance && type_equal instance.ty (type_of value) ->
              List.find_map (fun m ->
                  if not (alpha_equal c (tester_at instance tester m value)) then None
                  else Option.map (fun eliminator ->
                      Syntax.make_applications (eliminator, (if m = 0 then [x; y] else [y; x]) @ [value]))
                      (eliminator instance (type_of x)))
                [0; 1]
          | Some _ | None -> None)
        (Dynarray.to_list quotation.instances)
  | [] -> None

let selector quotation f =
  List.find_map (fun instance ->
      List.find_map (fun (selector, n) -> if n = f then Some (instance, selector) else None) instance.selectors)
    (Dynarray.to_list quotation.instances)

let definitions quotation = Dynarray.to_list quotation.definitions

let function_equations quotation name = quotation.equations name

let datatype quotation k =
  if k >= 0 && k < Dynarray.length quotation.instances then Some (Dynarray.get quotation.instances k) else None

let strings quotation = quotation.strings

let constructors quotation ty =
  Option.bind quotation.datatypes (fun state ->
      Option.map (fun (datatype : Datatype_registry.t) ->
          let substitution = Matching.match_type datatype.ty ty [] in
          List.map (fun (c : Datatype_registry.constructor) -> instantiate substitution c.constant)
            datatype.constructors)
        (Datatype_registry.declared_at state ty))

(* The strings interface, which a certificate's string node needs. *)
let interface quotation =
  match quotation.strings with
  | Some strings -> strings
  | None -> refuse "a certificate string node needs the strings interface"

let code quotation value =
  match code_term quotation (source_natural value) with
  | Some term -> term
  | None -> refuse "a certificate string node needs the natural numbers' numerals"

(* The term of an engine expression, built by the constructors that
   quotation reads. *)
let expression_term quotation expression =
  match grammar quotation with
  | None -> refuse "a certificate expression has no expression constructors to write it"
  | Some grammar ->
      let at k arguments = Syntax.make_applications (grammar.expressions.(k), arguments) in
      let rec write = function
        | Regex.Empty -> grammar.expressions.(0)
        | Regex.Epsilon -> grammar.expressions.(1)
        | Regex.Characters intervals ->
            at 2 [List.fold_right (fun (Graded_solvers.Smt_engine.Interval (lo, hi)) rest ->
                Syntax.make_applications (grammar.add_class,
                  [Syntax.make_applications (grammar.interval, [code quotation lo; code quotation hi]); rest]))
                intervals grammar.empty_class]
        | Regex.Concatenate (a, b) -> at 3 [write a; write b]
        | Regex.Union (a, b) -> at 4 [write a; write b]
        | Regex.Intersect (a, b) -> at 5 [write a; write b]
        | Regex.Complement a -> at 6 [write a]
        | Regex.Star a -> at 7 [write a]
        | Regex.Repeat (a, lo, hi) -> at 8 [write a; code quotation lo; code quotation hi] in
      write expression

(* The literal word of codes of the alphabet. *)
let literal_term quotation codes =
  let strings = interface quotation in
  match Reflective_strings.letters strings with
  | None -> refuse "a certificate literal needs the strings interface's letters"
  | Some (cons, character) ->
      List.fold_right (fun value rest ->
          if not (alphabet_code (source_natural value)) then
            refuse "a certificate literal has a code that no character of the alphabet has";
          Syntax.make_applications (cons, [make_application (character, code quotation value); rest]))
        codes (Reflective_strings.empty_word strings)

type difference = {
  minuend : term option;
  subtrahend : term option;
  carrier : Linear_arithmetic.ordered_carrier;
}

(* The sum of two parts of a difference, [None] standing for zero. *)
let part_sum (carrier : Linear_arithmetic.ordered_carrier) a b = match a, b with
  | None, x | x, None -> x
  | Some a, Some b -> Some (Syntax.make_applications (carrier.add, [a; b]))

let difference quotation term differences (node : Table.node) =
  match[@warning "-4"] node.sort with
  | (Sort.Integer | Sort.Real) as sort when List.mem_assoc sort quotation.owners ->
      let carrier = owner quotation sort in
      if Option.is_some carrier.subtract then None
      else
        let read at = match differences (index at) with
          | Some d -> d
          | None -> {minuend = Some (term (index at)); subtrahend = None; carrier} in
        let sum = part_sum carrier in
        let product a b = match a, b with
          | Some a, Some b -> Some (Syntax.make_applications (required "multiplication" carrier.multiply, [a; b]))
          | _ -> None in
        let plus d e = {d with minuend = sum d.minuend e.minuend; subtrahend = sum d.subtrahend e.subtrahend} in
        let minus d e = {d with minuend = sum d.minuend e.subtrahend; subtrahend = sum d.subtrahend e.minuend} in
        let times d e =
          {d with minuend = sum (product d.minuend e.minuend) (product d.subtrahend e.subtrahend);
                  subtrahend = sum (product d.minuend e.subtrahend) (product d.subtrahend e.minuend)} in
        let cites = List.exists (fun at -> Option.is_some (differences (index at))) node.arguments in
        (match[@warning "-4"] node.operator, node.arguments with
         | Operator.Subtract, first :: (_ :: _ as rest) ->
             Some (List.fold_left (fun d at -> minus d (read at)) (read first) rest)
         | Operator.Negate, [x] -> let d = read x in Some {d with minuend = d.subtrahend; subtrahend = d.minuend}
         | Operator.Numeral value, [] when Graded_rational.less value Graded_rational.zero ->
             Some {minuend = None; subtrahend = Some (rational_term quotation carrier (Graded_rational.negate value));
                   carrier}
         | Operator.Add, first :: rest when cites ->
             Some (List.fold_left (fun d at -> plus d (read at)) (read first) rest)
         | Operator.Multiply, first :: rest when cites ->
             Some (List.fold_left (fun d at -> times d (read at)) (read first) rest)
         | _ -> None)
  | _ -> None

(* A comparison or an equation between [x] and [y], one of them a
   difference, as [x⁺ + y⁻] against [y⁺ + x⁻]. *)
let moved term differences (node : Table.node) =
  match[@warning "-4"] node.operator, node.arguments with
  | (Operator.LessEqual | Operator.Less | Operator.GreaterEqual | Operator.Greater | Operator.Equal), [x; y]
    when node.sort = Sort.Boolean ->
      let dx = differences (index x) and dy = differences (index y) in
      (match (match dx with Some d -> Some d | None -> dy) with
       | None -> None
       | Some {carrier; _} ->
           let read at = function
             | Some d -> d
             | None -> {minuend = Some (term (index at)); subtrahend = None; carrier} in
           let dx = read x dx and dy = read y dy in
           let side a b = Option.value (part_sum carrier a b) ~default:carrier.zero in
           let left = side dx.minuend dy.subtrahend and right = side dy.minuend dx.subtrahend in
           let compare at_most a b = Syntax.make_applications (at_most, [a; b]) in
           Some (match[@warning "-4"] node.operator with
             | Operator.LessEqual -> compare carrier.at_most left right
             | Operator.Less -> compare carrier.less left right
             | Operator.GreaterEqual -> compare carrier.at_most right left
             | Operator.Greater -> compare carrier.less right left
             | _ -> Syntax.make_equation (left, right)))
  | _ -> None

(* The term of a node that is no comparison or equation of a difference. *)
let denote_node quotation term (node : Table.node) =
  let argument at =
    let at = index at in
    if at < size quotation && Dynarray.get quotation.under at then
      refuse "a certificate node has an argument under a binder";
    term at in
  let arguments = List.map argument node.arguments in
  let boolean = node.sort = Sort.Boolean in
  let carrier () = owner quotation node.sort in
  let fold operation = function
    | first :: rest -> List.fold_left (fun sum x -> Syntax.make_applications (operation, [sum; x])) first rest
    | [] -> Internal_error.violated "an arithmetic fold over no arguments" in
  let compare at_most x y = match arithmetic quotation (type_of x) with
    | Some {carrier; _} -> Syntax.make_applications (at_most carrier, [x; y])
    | None -> refuse "a certificate comparison relates terms of no arithmetic carrier" in
  match[@warning "-4"] node.operator, arguments with
  | Operator.Truth, [] when boolean -> Syntax.truth_term
  | Operator.Falsity, [] when boolean -> Syntax.falsity_term
  | Operator.Not, [a] when boolean -> Syntax.make_negation a
  | Operator.And, xs when boolean -> Syntax.make_conjunctions xs
  | Operator.Or, [] when boolean -> Syntax.falsity_term
  | Operator.Or, xs when boolean -> Syntax.make_disjunctions xs
  | Operator.Implies, [a; b] when boolean -> Syntax.make_implication (a, b)
  | (Operator.Iff | Operator.Equal), [a; b] when boolean -> Syntax.make_equation (a, b)
  | Operator.Proxy, [a] -> a
  | Operator.LessEqual, [x; y] when boolean -> compare (fun c -> c.at_most) x y
  | Operator.Less, [x; y] when boolean -> compare (fun c -> c.less) x y
  | Operator.GreaterEqual, [x; y] when boolean -> compare (fun c -> c.at_most) y x
  | Operator.Greater, [x; y] when boolean -> compare (fun c -> c.less) y x
  | Operator.Numeral value, [] -> rational_term quotation (carrier ()) value
  | Operator.Add, [] -> (carrier ()).zero
  | Operator.Add, xs -> fold (carrier ()).add xs
  | Operator.Multiply, [] -> (carrier ()).one
  | Operator.Multiply, xs -> fold (required "multiplication" (carrier ()).multiply) xs
  | Operator.Subtract, (_ :: _ :: _ as xs) -> fold (required "subtraction" (carrier ()).subtract) xs
  | Operator.Negate, [x] -> make_application (required "negation" (carrier ()).negate, x)
  | Operator.Divide, (x :: (_ :: _ as divisors)) ->
      let c = carrier () in
      List.fold_left (fun quotient d ->
          Syntax.make_applications (required "multiplication" c.multiply,
                             [quotient; make_application (required "inverse" c.invert, d)])) x divisors
  | Operator.IntegerDivide, [x; d] -> Syntax.make_applications (required "the quotient" (carrier ()).quotient, [x; d])
  | Operator.Modulo, [x; d] -> Syntax.make_applications (required "the remainder" (carrier ()).remainder, [x; d])
  | Operator.Absolute, [x] -> make_application (required "the absolute value" (carrier ()).absolute, x)
  | Operator.ToReal, [t] -> make_application (required "integer cast" (carrier ()).cast, t)
  | Operator.ToInteger, [x] ->
      (match arithmetic quotation (type_of x) with
       | Some {carrier; _} -> make_application (required "floor" carrier.floor, x)
       | None -> refuse "a certificate integer part is of a term of no arithmetic carrier")
  | Operator.IsInteger, [x] when boolean ->
      (match arithmetic quotation (type_of x) with
       | Some {carrier; _} -> make_application (required "integer test" carrier.integral, x)
       | None -> refuse "a certificate integer test is of a term of no arithmetic carrier")
  | Operator.Divisible k, [x] when boolean ->
      (match arithmetic quotation (type_of x) with
       | Some {carrier; _} ->
           let k = match natural_term quotation carrier (source_natural k) with
             | Some k -> k
             | None -> refuse "the carrier of a certificate divisibility test has no numerals" in
           Syntax.make_applications (required "divisibility" carrier.divides, [k; x])
       | None -> refuse "a certificate divisibility test is of a term of no arithmetic carrier")
  | Operator.Constructor c, xs ->
      (match constructor quotation (index c) with
       | Some (instance, m) -> Syntax.make_applications (fst instance.constructors.(m), xs)
       | None -> refuse "a certificate constructor belongs to no quoted datatype")
  | Operator.Selector f, [value] ->
      (match selector quotation (index f) with
       | Some (_, selector) -> make_application (selector, value)
       | None -> refuse "a certificate selector belongs to no quoted datatype")
  | Operator.Tester c, [value] ->
      (match constructor quotation (index c) with
       | Some ({tester = Some tester; _} as instance, m) -> tester_at instance tester m value
       | Some _ | None -> refuse "a certificate tester has no eliminator at a quoted datatype")
  | Operator.IfThenElse, [condition; x; y] ->
      (match conditional quotation condition x y with
       | Some term -> term
       | None -> refuse "a certificate conditional's condition is no tester of a quoted datatype of two \
                         constructors without fields")
  | Operator.Select, [array_term; at] -> make_application (array_term, at)
  | Operator.Store, [array_term; at; entry] ->
      (* The operation of a quoted store of the carrier, with its complete
         dictionary prefix, which a bound role need not hold. *)
      (match List.find_opt (fun (ty, _) -> type_equal ty (type_of array_term)) quotation.stores with
       | Some (_, operation) -> Syntax.make_applications (operation, [array_term; at; entry])
       | None -> refuse "a certificate store writes an array of a carrier that no quoted store has")
  | Operator.ConstantArray _, [entry] ->
      (match List.find_opt (fun (sort, _) -> sort = node.sort) quotation.array_types with
       | Some (_, ty) ->
           (match List.find_opt (fun (known, _) -> type_equal known ty) quotation.constant_roles,
                  array quotation ty with
            | Some (_, operation), _ -> make_application (operation, entry)
            | None, Some descriptor when Array_solver.binds_constant descriptor ->
                refuse "a certificate constant array has a carrier whose constant role no quoted term applies"
            | None, _ ->
                let index, _ = Syntax.destruct_function_type ty in
                let rec binder k =
                  let candidate = make_variable ((if k = 0 then "index" else "index" ^ string_of_int k), index) in
                  if is_free_in candidate entry then binder (k + 1) else candidate in
                make_abstraction (binder 0, entry))
       | None -> refuse "a certificate constant array has a sort that no quoted array has")
  | Operator.Text Str.Concatenate, xs ->
      let strings = interface quotation in
      (match List.rev xs with
       | [] -> Reflective_strings.empty_word strings
       | last :: reversed ->
           let append = Reflective_strings.source_append strings in
           List.fold_left (fun rest x -> Syntax.make_applications (append, [x; rest])) last reversed)
  | Operator.Text (Str.Literal codes), [] -> literal_term quotation codes
  | Operator.Text Str.Length, [x] -> make_application (Reflective_strings.source_length (interface quotation), x)
  | Operator.Text ((Str.Substring | Str.At | Str.Prefix | Str.Suffix) as operator), x :: counts ->
      let strings = interface quotation in
      let take, drop = match Reflective_strings.slices strings with
        | Some slices -> slices
        | None -> refuse "a certificate substring needs the strings interface's slicing" in
      let slice operation count word = Syntax.make_applications (operation, [count; word]) in
      let zero = code quotation (Graded_rational.natural_of_small 0)
      and one = code quotation (Graded_rational.natural_of_small 1) in
      (match[@warning "-4"] operator, counts with
       | Str.Substring, [i; n] when alpha_equal i zero -> slice take n x
       | Str.Substring, [i; n] when alpha_equal n (make_application (Reflective_strings.source_length strings, x)) ->
           slice drop i x
       | Str.Substring, [i; n] -> slice take n (slice drop i x)
       | Str.At, [i] -> slice take one (slice drop i x)
       | Str.Prefix, [n] -> slice take n x
       | Str.Suffix, [n] -> slice drop n x
       | _ -> refuse "a certificate substring has another arity")
  | Operator.Text Str.FirstDifference, [x; y] ->
      (match Reflective_strings.first_difference (interface quotation) with
       | Some difference -> Syntax.make_applications (difference, [x; y])
       | None -> refuse "a certificate first difference needs the strings interface's first difference")
  | Operator.Text Str.Member, [word; expression] ->
      let strings = interface quotation in
      (match Reflective_strings.membership strings, Reflective_strings.coding strings with
       | Some (language, member), Some coding ->
           Syntax.make_applications (member, [word; Syntax.make_applications (language, [coding; expression])])
       | _ -> refuse "a certificate membership needs the strings interface's languages")
  | Operator.Text (Str.Regex expression), [] -> expression_term quotation expression
  | Operator.Function k, xs ->
      (* An application that a quantifier instance adds. The checker admits
         it beside a node of the problem with its symbol and sorts. *)
      let k = index k in
      if k >= Dynarray.length quotation.function_heads then
        refuse "a certificate application has a symbol that quotation never numbered";
      let apply f x = match type_of f with
        | Type_application (symbol, [domain; _], _)
          when symbol_equal symbol Syntax.function_symbol && type_equal domain (type_of x) ->
            make_application (f, x)
        | _ -> refuse "a certificate application has an argument outside its symbol's domain" in
      (match Dynarray.get quotation.function_heads k, xs with
       | Head head, _ :: _ -> List.fold_left apply head xs
       | Apply, [partial; x] -> apply partial x
       | _ -> refuse "a certificate application has another arity than its symbol")
  | Operator.Bits operator, xs ->
      (* A comparison, of the Boolean sort, is read at its words' type. *)
      let words = match[@warning "-4"] node.sort, xs with
        | Sort.BitVector width, _ ->
            Option.bind (List.assoc_opt (index width) quotation.word_widths) (word quotation)
        | Sort.Boolean, x :: _ -> word quotation (type_of x)
        | _ -> None in
      (match Option.bind words (fun words -> Machine_words.denote words operator xs) with
       | Some term -> term
       | None -> refuse "a certificate bit-vector node has an operator that no law of its words reads")
  | _ -> refuse "a certificate node has an operator that replay does not denote"

let denote ?differences quotation term (node : Table.node) =
  match Option.bind differences (fun differences -> moved term differences node) with
  | Some moved -> moved
  | None -> denote_node quotation term node
