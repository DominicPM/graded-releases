(** See the interface. *)
open Graded

type grade_claim = Constructive | Stated

type entry = { label : string; source : string; grade : World.t; claim : grade_claim }

let axiom_names =
  [ "eta_ax"; "unique_choice"; "nat_induction"; "nat_recursion"; "kreisel_putnam"; "weak_excluded_middle";
    "prelinearity"; "smetanich"; "excluded_middle"; "countable_choice"; "dependent_choice";
    "boolean_prime_ideal"; "choice" ]

let variable_numbers =
  [ "p", 0; "q", 1; "r", 2; "x", 3; "y", 4; "f", 5; "n", 6; "t", 7; "step", 8; "zero", 9; "one", 10;
    "meet", 11; "join", 12; "complement", 13; "filter", 14; "u", 15; "z", 16 ]

let problem fmt = Printf.ksprintf failwith fmt

(* Kernel type variables are the Greek letters the kernel's own types use. *)
let type_variable_number = function
  | "α" -> 0
  | "β" -> 1
  | name -> problem "Kernel_export: type variable %s has no number" name

(* A list sorted by the stamp of the symbol each name stands for. *)
let by_stamp names stamp =
  List.sort (fun a b -> Int.compare (stamp a) (stamp b)) names

let builtin_types = [ "fun"; "prop" ]

type naming = { type_names : string list; constant_names : string list }

let naming signature =
  let types = List.filter (fun name -> not (List.mem name builtin_types)) (List.map fst (Kernel.types signature)) in
  {
    type_names = by_stamp types (fun name -> (Kernel.type_symbol signature name).Kernel.stamp);
    constant_names =
      by_stamp (List.map fst (Kernel.constants signature))
        (fun name -> (Kernel.constant_symbol signature name).Kernel.stamp) }

let initial = naming Kernel.Signature.initial

let position what names name =
  let rec find i = function
    | [] -> problem "Kernel_export: %s %s is not in the kernel's tables" what name
    | head :: tail -> if String.equal head name then i else find (i + 1) tail in
  find 0 names

let rec render_type naming ty =
  match ty with
  | Kernel.Type_variable name -> Printf.sprintf "(TypeVariable %d)" (type_variable_number name)
  | Kernel.Type_application (symbol, arguments, _) -> (
      let argument = render_type naming in
      match symbol.Kernel.name, arguments with
      | "prop", [] -> "Prop"
      | "fun", [ domain; codomain ] -> Printf.sprintf "(Function %s %s)" (argument domain) (argument codomain)
      | name, _ when not (List.mem name builtin_types) ->
          (* A constructor applied to arguments is a spine of applications. *)
          List.fold_left (fun head arg -> Printf.sprintf "(Apply %s %s)" head (argument arg))
            (Printf.sprintf "(Constructor %d)" (position "type constructor" naming.type_names name)) arguments
      | name, _ -> problem "Kernel_export: type constructor %s is applied to %d arguments" name (List.length arguments))

let variable_text naming variables name ty =
  match List.assoc_opt name variables with
  | Some number -> Printf.sprintf "(Variable %d %s)" number (render_type naming ty)
  | None -> problem "Kernel_export: variable %s has no number" name

let rec render_term ?(variables = variable_numbers) naming tm =
  let term = render_term ~variables naming in
  match tm with
  | Kernel.Variable { var_name = name; var_ty = ty; _ } -> Printf.sprintf "(var %s)" (variable_text naming variables name ty)
  | Kernel.Constant (symbol, ty) ->
      Printf.sprintf "(declared %d %s)" (position "constant" naming.constant_names symbol.Kernel.name)
        (render_type naming ty)
  | Kernel.Application (f, x, _) -> Printf.sprintf "(app %s %s)" (term f) (term x)
  | Kernel.Abstraction (v, body, _) ->
      Printf.sprintf "(abstraction %s %s)" (variable_text naming variables v.var_name v.var_ty) (term body)

let render_world (world : World.t) =
  let level = function
    | World.I -> "Intuitionistic"
    | Kp -> "KreiselPutnam"
    | W -> "WeakExcludedMiddle"
    | D -> "Prelinearity"
    | Sm -> "Smetanich"
    | C -> "Classical"
    | C_bpi -> "ClassicalBpi" in
  let choice = function World.Plain -> "NoChoice" | Cc -> "CountableChoice" | Dc -> "DependentChoice" in
  match World.coordinates world with
  | None -> "FullChoice"
  | Some (l, c) -> Printf.sprintf "(Below %s %s)" (level l) (choice c)

let signature = Kernel.Signature.initial
let type_names = initial.type_names
let constant_names = initial.constant_names
let initial_type ty = render_type initial ty
let initial_term tm = render_term initial tm
let type_number naming name = position "type constructor" naming.type_names name
let constant_number naming name = position "constant" naming.constant_names name

(* The right-hand side of the equation [c = r] that a definition returns. *)
let defining_term name =
  match Kernel.definition signature name with
  | None -> None
  | Some theorem -> (
      match Kernel.conclusion theorem with
      | Kernel.Application (Kernel.Application (_, _, _), body, _) -> Some body
      | _ -> problem "Kernel_export: the definition of %s is not an equation" name)

let constant_entry name =
  let number = position "constant" constant_names name in
  let ty = initial_type (Kernel.constant_type signature name) in
  let source, what =
    match defining_term name with
    | Some body -> Printf.sprintf "DefineConstant %d %s %s" number ty (initial_term body), "definition"
    | None -> Printf.sprintf "PrimitiveConstant %d %s" number ty, "primitive" in
  { label = Printf.sprintf "%s %s" what name; source; grade = Kernel.constant_support signature name;
    claim = Constructive }

let type_entry name =
  { label = "primitive type " ^ name;
    source = Printf.sprintf "PrimitiveType %d %d" (position "type constructor" type_names name)
        (Kernel.type_arity signature name);
    grade = Kernel.type_constructor_support signature name; claim = Constructive }

let axiom_entry name =
  match Kernel.axiom signature name with
  | None -> problem "Kernel_export: the kernel has no axiom %s" name
  | Some theorem ->
      let grade = Kernel.grade theorem in
      { label = "axiom " ^ name;
        source = Printf.sprintf "FoundationAxiom %d %s %s" (position "axiom" axiom_names name)
            (initial_term (Kernel.conclusion theorem)) (render_world grade);
        grade; claim = Stated }

let entries () =
  let kernel_axioms = List.sort String.compare (List.map fst (Kernel.axioms signature)) in
  if not (List.equal String.equal kernel_axioms (List.sort String.compare axiom_names)) then
    problem "Kernel_export: the kernel's axioms are [%s], not the formalisation's [%s]"
      (String.concat "; " kernel_axioms) (String.concat "; " axiom_names);
  (* Types and constants share one chronology: the stamp of each symbol. *)
  let stamped =
    List.map (fun name -> (Kernel.type_symbol signature name).Kernel.stamp, type_entry name) type_names
    @ List.map (fun name -> (Kernel.constant_symbol signature name).Kernel.stamp, constant_entry name) constant_names in
  List.map snd (List.sort (fun (a, _) (b, _) -> Int.compare a b) stamped) @ List.map axiom_entry axiom_names

(* The definitions and equations that unfold the transcription to raw constructors. *)
let unfolding =
  [
    "eta_axiom.def"; "functional_schema.def"; "unique_choice_axiom.def"; "choice_axiom.def";
    "induction_axiom.def"; "recursion_axiom.def"; "countable_choice_axiom.def";
    "dependent_choice_axiom.def"; "kreisel_putnam_axiom.def"; "weak_excluded_middle_axiom.def";
    "prelinearity_axiom.def"; "smetanich_axiom.def"; "excluded_middle_axiom.def";
    "identity_definition.def"; "truth_definition.def"; "conjunction_definition.def";
    "implication_definition.def"; "disjunction_definition.def"; "falsity_definition.def";
    "negation_definition.def"; "universal_definition.def"; "existential_definition.def";
    "unique_existential_definition.def"; "natural_type_symbol.def"; "equality_symbol.def";
    "truth_symbol.def"; "conjunction_symbol.def"; "implication_symbol.def";
    "universal_symbol.def"; "existential_symbol.def"; "disjunction_symbol.def";
    "falsity_symbol.def"; "negation_symbol.def"; "unique_existential_symbol.def";
    "zero_symbol.def"; "successor_symbol.def"; "eta_axiom_name.def";
    "unique_choice_axiom_name.def"; "induction_axiom_name.def"; "recursion_axiom_name.def";
    "kreisel_putnam_axiom_name.def"; "weak_excluded_middle_axiom_name.def";
    "prelinearity_axiom_name.def"; "smetanich_axiom_name.def"; "excluded_middle_axiom_name.def";
    "countable_choice_axiom_name.def"; "dependent_choice_axiom_name.def";
    "boolean_prime_ideal_axiom_name.def"; "choice_axiom_name.def"; "boolean_laws.def";
    "boolean_algebra.def"; "proper_filter.def"; "prime_homomorphism.def";
    "boolean_prime_ideal_axiom.def"; "alpha_type.def"; "beta_type.def"; "natural_type.def";
    "app2.def"; "equals.def"; "truth.def"; "falsity.def"; "logical_operation.def";
    "conjunction.def"; "implication.def"; "disjunction.def"; "negation.def";
    "quantifier_constant.def"; "quantifier.def"; "for_all.def"; "there_exists.def";
    "there_exists_unique.def"; "zero_term.def"; "successor.def"; "initial_constants.def";
    "initial_axioms.def"; "initial_declarations.def"; "prop_p.def"; "prop_q.def"; "prop_r.def";
    "elem_x.def"; "elem_y.def"; "pred_p.def"; "nat_n.def"; "nat_pred_p.def"; "map_t.def";
    "beta_y.def"; "map_f.def"; "connective_f.def"; "relation_r.def"; "sequence_f.def";
    "step_s.def"; "indexed_r.def"; "endo_r.def"; "bool_zero.def"; "bool_one.def"; "bool_meet.def";
    "bool_join.def"; "bool_complement.def"; "bool_filter.def"; "bool_hom.def"; "bool_x.def";
    "bool_z.def"; "intuitionistic_world.def"; "kreisel_putnam_world.def";
    "weak_excluded_middle_world.def"; "prelinearity_world.def"; "smetanich_world.def";
    "classical_world.def"; "countable_choice_world.def"; "dependent_choice_world.def";
    "boolean_prime_ideal_world.def"; "choice_world.def"; "for_alls.simps"; "conjunctions.simps"; ]

let identifier label =
  String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') then c else '_') label

let theory_text ~name entries =
  let lemma index entry =
    Printf.sprintf "/// %s.\nlemma drift_%d_%s:\n  shows nth initial_declarations %d = Just (%s)\n  by (simp add: %s)\n"
      entry.label index (identifier entry.label) index entry.source (String.concat " " unfolding) in
  let header =
    String.concat "\n"
      [ "theory " ^ name ^ " where"; ""; "import Arithmetic.Natural.Addition"; "open import Arithmetic.Natural.Basic";
        "open import Data.List.Basic";
        "open import Data.Maybe.Basic"; "open import Function.Basic";
        "open import Logic.Binding.Term as Named"; "open import Logic.Graded.Declarations.Basic";
        "open import Logic.Graded.Declarations.Initial.Axioms";
        "open import Logic.Graded.Declarations.Initial.Definitions";
        "open import Logic.Graded.Declarations.Initial.Names";
        "open import Logic.Graded.Declarations.Initial.PrimeIdeal";
        "open import Logic.Graded.Declarations.Initial.Terms";
        "open import Logic.Graded.Declarations.Initial.Theory";
        "open import Logic.Graded.Declarations.Initial.Variables";
        "open import Logic.Graded.Worlds.Basic"; "open import Logic.HigherOrder.Syntax.Term";
        "open import Logic.HigherOrder.Syntax.Type"; ""; "" ] in
  header
  ^ String.concat "\n" (List.mapi lemma entries)
  ^ Printf.sprintf "\n/// The initial theory has exactly the kernel's declarations.\nlemma drift_length:\n  shows length initial_declarations = %d\n  by (simp add: %s)\n"
      (List.length entries) (String.concat " " unfolding)
