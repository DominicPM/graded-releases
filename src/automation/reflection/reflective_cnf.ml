[@@@warning "+4"]

(** Source models imply actual kernel clauses; kernel cuts alone refute them. *)
open Kernel
open Syntax

let refuse message = Refusal.refuse ("clausal reflection: " ^ message)
let require condition message = if not condition then refuse message
let arrow a b = make_function_type (a, b)
let apply operation values = Matching.beta_norm (make_applications (operation, values))
let forall variables body = List.fold_right (fun variable body -> make_forall (variable, body)) variables body
let specialise theorem values = List.fold_left (fun theorem value -> Logic.specialise value theorem) theorem values

let protect_control request action =
  Callback_guard.protect (fun () -> Search_control.poll request) @@ fun poll ->
  Callback_guard.protect (Search_control.forward_trace request) @@ fun report ->
  let control = Search_control.worker request ~cancelled:(fun () -> poll (); false)
      ~trace:(if Search_control.has_trace request then Some report else None) in
  Search_control.observe control (fun () -> action control)

(* The source clause codec: the six clause roles of a registration, read
   with their interdependent types, and a bounded structural decoder of
   constructor clauses that keeps the source's own terms. Decoding has no
   proof authority; every traversal charges the caller's control. *)
module Codec = struct
  type sequence = {nil : term; cons : term}
  type clause_codec = {clauses : sequence; clause : sequence; positive : term; negative : term}
  type source_literal = {positive : bool; index : int; index_term : term; tail : term}
  type source_clause = {value : term; tail : term; literals : source_literal list}

  let typed_role role name expected =
    let value = role name in
    require (type_equal (type_of value) expected) ("wrong type for codec role " ^ name);
    value

  let role_sequence role nil cons element =
    {nil; cons = typed_role role cons (arrow element (arrow (type_of nil) (type_of nil)))}

  (* Exactly the roles clauses_nil, clauses_cons, clause_nil, clause_cons,
     positive and negative, validated with the registry's bounds and the
     receiving signature, without consulting datatype metadata. *)
  let of_entry ~control ~signature entry =
    Search_control.poll control;
    Reflection_registry.validate ~control signature entry;
    let role name = Search_control.step control; Reflection_registry.term entry name in
    let clauses_nil = role "clauses_nil" and clause_nil = role "clause_nil" in
    let positive = role "positive" in
    let domain, literal_type = match as_function_type (type_of positive)
      with Some shape -> shape | None -> refuse "wrong type for codec role positive" in
    require (type_equal domain nat_type) "wrong argument type for codec role positive";
    let negative = typed_role role "negative" (arrow nat_type literal_type) in
    require (not (alpha_equal positive negative)) "the literal polarity roles must differ";
    {clauses = role_sequence role clauses_nil "clauses_cons" (type_of clause_nil);
     clause = role_sequence role clause_nil "clause_cons" literal_type; positive; negative}

  let decode_list ~control shape decode value =
    let rec collect values value =
      Search_control.step control;
      let head, arguments = strip_applications value in
      match arguments with
      | [] when alpha_equal head shape.nil ->
          List.fold_left (fun result value -> Search_control.step control; value :: result) [] values
      | [first; rest] when alpha_equal head shape.cons -> collect (decode first rest :: values) rest
      | _ -> refuse "the source contains a non-constructor list" in
    collect [] value

  (* The clauses of a constructor CNF, in order with repetitions and empty
     clauses, each literal's index a machine-sized natural literal below
     [dimension]; each clause and literal keeps its source term and the
     list tail after it. *)
  let decode ~control ~numerals ~dimension (codec : clause_codec) value =
    Search_control.poll control;
    require (dimension >= 0 && dimension <= max_int / 2)
      "the dimension exceeds the native watch-index range";
    let number value =
      Search_control.step control;
      match Evaluation.natural_machine_value numerals value with
      | Some index when index >= 0 -> index
      | _ -> refuse "literal indices must be machine-sized natural literals" in
    let decode_literal value tail =
      Search_control.step control;
      let constructor, arguments = strip_applications value in
      let index_term = match arguments with [index] -> index | _ -> refuse "malformed literal" in
      let index = number index_term in
      require (index < dimension) "a literal index is outside the declared dimension";
      let positive = if alpha_equal constructor codec.positive then true
        else if alpha_equal constructor codec.negative then false
        else refuse "the source contains an unknown literal constructor" in
      {positive; index; index_term; tail} in
    decode_list ~control codec.clauses (fun value tail ->
        {value; tail; literals = decode_list ~control codec.clause decode_literal value}) value
end

type laws = {cnf_cons : thm; cnf_nil : thm; clause_cons : thm; clause_nil : thm;
             positive : thm; negative : thm; unsatisfiable : thm}
type block_laws = {nil : thm; cons : thm}
type blocks = {nil : term; cons : term; concat : term; laws : block_laws}
type t = {
  codec : Codec.clause_codec;
  cnf : term; clause : term; unsatisfiable : term; atom : term;
  positive : term; negative : term; valuation_type : simple_type; laws : laws;
  blocks : blocks option; evidence : thm list; terms : term list; support : World.t;
}
type prepared = {
  descriptor : t; source : term; valuation : term; model : term;
  signature : signature; bound : World.t; clauses : Propositional_sat.prepared;
  source_problem : Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.problem_problem;
}

let unsatisfiable (descriptor : t) = descriptor.unsatisfiable

let admit_evidence ~control ~signature ~bound descriptor =
  List.iter (fun theorem -> Search_control.step control;
      require (Signature.admits signature theorem) "semantic evidence belongs to another signature") descriptor.evidence;
  List.iter (fun term -> Search_control.step control;
      require (Signature.admits_term signature term) "semantic vocabulary belongs to another signature") descriptor.terms;
  require (World.leq descriptor.support bound) "semantic evidence exceeds the requested grade"

let admit ~control ~signature ~bound descriptor =
  protect_control control (fun control -> admit_evidence ~control ~signature ~bound descriptor)

let create ~control ~signature entry =
  protect_control control @@ fun control ->
  let step () = Search_control.step control in
  let codec = Codec.of_entry ~control ~signature entry in
  let role name = step (); Reflection_registry.term entry name in
  let cnf_nil = codec.clauses.nil and cnf_cons = codec.clauses.cons
  and clause_nil = codec.clause.nil and clause_cons = codec.clause.cons
  and positive = codec.positive and negative = codec.negative in
  let cnf = role "cnf_satisfies" and clause = role "clause_satisfies"
  and unsatisfiable = role "cnf_unsatisfiable" and atom = role "valuation_atom" in
  let valuation_type, rest = match as_function_type (type_of atom)
    with Some shape -> shape | None -> refuse "the valuation atom is not a function" in
  require (type_equal rest (arrow nat_type prop_type)) "the valuation atom has another index/result type";
  let input, _ = match as_function_type valuation_type
    with Some shape -> shape | None -> refuse "the valuation is not a function" in
  require (type_equal input nat_type) "the valuation has another index type";
  let cnf_type = type_of cnf_nil and clause_type = type_of clause_nil in
  let literal_type = snd (destruct_function_type (type_of positive)) in
  require (type_equal (type_of cnf) (arrow valuation_type (arrow cnf_type prop_type))
           && type_equal (type_of clause) (arrow valuation_type (arrow clause_type prop_type))
           && type_equal (type_of unsatisfiable) (arrow cnf_type prop_type))
    "the satisfaction operations have inconsistent types";
  let bundle = Reflection_registry.fact entry "clausal_semantics" in
  require (context bundle = [] && hypotheses bundle = [] && free_variables (conclusion bundle) = [])
    "semantic evidence must be closed without hypotheses";
  let parts = Logic.conjuncts bundle in
  require (List.length parts = 7) "expected seven independently quantified satisfaction equations";
  (* The literal predicate is fixed by this explicit contract's third equation,
     not searched for among ambient facts or guessed by declaration name. *)
  let clause_equation = match parts with
    | _ :: _ :: equation :: _ -> equation
    | _ -> Refusal.refuse "reflective CNF: the contract has no clause constructor equation" in
  let variables, _ = strip_forall (conclusion clause_equation) in
  require (List.length variables = 3) "the clause constructor equation has another parameter list";
  let types = List.fold_left2 (fun types variable expected -> type_match (type_of variable) expected types)
      [] variables [valuation_type; literal_type; clause_type] in
  Quotation_bounds.check ~types ~step [conclusion clause_equation];
  let variables, exposed = Logic.specialise_all_variables []
      (instantiate_type_variables types clause_equation) in
  let first = fst (destruct_disjunction (right_side (conclusion exposed))) in
  let literal = match variables with
    | valuation :: atom :: _ -> make_abstraction (valuation, make_abstraction (atom, first))
    | _ -> Refusal.refuse "reflective CNF: the clause constructor equation has too few parameters" in
  require (free_variables literal = []) "the literal predicate captures another clause parameter";
  let v = make_variable ("clausal_valuation", valuation_type)
  and c = make_variable ("clausal_clause", clause_type)
  and cs = make_variable ("clausal_formula", cnf_type)
  and l = make_variable ("clausal_literal", literal_type)
  and n = make_variable ("clausal_index", nat_type) in
  let satisfies c = apply clause [v; c] and satisfies_cnf cs = apply cnf [v; cs] in
  let schemas = [
    forall [v; c; cs] (make_equation (satisfies_cnf (apply cnf_cons [c; cs]),
        make_conjunction (satisfies c, satisfies_cnf cs)));
    forall [v] (make_equation (satisfies_cnf cnf_nil, truth_term));
    forall [v; l; c] (make_equation (satisfies (apply clause_cons [l; c]),
        make_disjunction (apply literal [v; l], satisfies c)));
    forall [v] (make_equation (satisfies clause_nil, falsity_term));
    forall [v; n] (make_equation (apply literal [v; apply positive [n]], apply atom [v; n]));
    forall [v; n] (make_equation (apply literal [v; apply negative [n]], make_negation (apply atom [v; n])));
    forall [cs] (make_equation (apply unsatisfiable [cs],
        forall [v] (make_negation (satisfies_cnf cs)))) ] in
  let match_schema message theorem schema =
      step ();
      let substitutions, types = try Matching.first_order [] (conclusion theorem) schema
        with Matching.Match_miss _ -> refuse message in
      require (substitutions = []) "closed semantic evidence has free substitutions";
      Quotation_bounds.check ~types ~step [conclusion theorem];
      let theorem = instantiate_type_variables types theorem in
      require (Matching.eta_equal (conclusion theorem) schema) message;
      Matching.eta_bridge schema theorem in
  let evidence = List.map2 (match_schema "a semantic equation differs from its required schema") parts schemas in
  let laws = match evidence with
    | [cnf_cons; cnf_nil; clause_cons; clause_nil; positive; negative; unsatisfiable] ->
        {cnf_cons; cnf_nil; clause_cons; clause_nil; positive; negative; unsatisfiable}
    | _ -> Internal_error.violated "the CNF package states seven laws" in
  let block_roles = ["blocks_nil"; "blocks_cons"; "blocks_concat"] in
  let block_terms = List.map (fun name -> List.assoc_opt name entry.Reflection_registry.terms) block_roles in
  let block_fact = List.assoc_opt "block_semantics" entry.Reflection_registry.facts in
  let blocks, block_evidence, block_terms = match block_terms, block_fact with
    | [None; None; None], None -> None, [], []
    | [Some nil; Some cons; Some concat], Some bundle ->
        let blocks_type = type_of nil in
        require (type_equal (type_of cons) (arrow cnf_type (arrow blocks_type blocks_type)))
          "the block-list constructor has another type";
        require (type_equal (type_of concat) (arrow blocks_type cnf_type))
          "the block concatenation has another type";
        require (context bundle = [] && hypotheses bundle = [] && free_variables (conclusion bundle) = [])
          "block semantic evidence must be closed without hypotheses";
        let parts = Logic.conjuncts bundle in
        require (List.length parts = 2) "expected empty and cons block satisfaction equations";
        let blocks_value = make_variable ("clausal_blocks", blocks_type)
        and block = make_variable ("clausal_block", cnf_type) in
        let concatenate value = apply concat [value] in
        let block_schemas = [
          forall [v] (satisfies_cnf (concatenate nil));
          forall [v; block; blocks_value] (make_equation
            (satisfies_cnf (concatenate (apply cons [block; blocks_value])),
             make_conjunction (satisfies_cnf block, satisfies_cnf (concatenate blocks_value)))) ] in
        let evidence = List.map2
            (match_schema "a block semantic equation differs from its required schema") parts block_schemas in
        let laws = match evidence with [nil; cons] -> {nil; cons} | _ -> Internal_error.violated "the list package states two laws" in
        Some {nil; cons; concat; laws}, evidence, [nil; cons; concat]
    | _ -> refuse "the block reflection roles must be registered together" in
  let evidence = evidence @ block_evidence in
  let terms = [cnf_nil; cnf_cons; clause_nil; clause_cons; positive; negative; cnf; clause;
      unsatisfiable; atom; literal] @ block_terms in
  let support = List.fold_left (fun world theorem -> step (); World.join world (Tactics.support theorem))
      World.intuitionistic evidence in
  let support = List.fold_left (fun world term -> step (); World.join world (term_support term)) support terms in
  {codec; cnf; clause; unsatisfiable; atom; positive; negative; valuation_type; laws; blocks;
   evidence; terms; support}

(* Saved clauses contain only logical data. Their proofs run under the replay
   invocation's work observer, never a preparation control or callback. *)
let clause_proof descriptor valuation source_literals literals satisfied =
  let law theorem values = Work_budget.step (); specialise theorem values in
  let rec refute source_literals satisfied =
    Work_budget.step ();
    match source_literals with
    | [] -> equality_modus_ponens (law descriptor.laws.clause_nil [valuation]) satisfied
    | (literal : Codec.source_literal) :: rest ->
        let atom = apply descriptor.atom [valuation; literal.index_term] in
        let source_literal = apply (if literal.positive then descriptor.positive else descriptor.negative)
            [literal.index_term] in
        let clause_equation = law descriptor.laws.clause_cons [valuation; source_literal; literal.tail] in
        let disjunction = equality_modus_ponens clause_equation satisfied in
        let left, right = destruct_disjunction (conclusion disjunction) in
        let interpreted = equality_modus_ponens
            (law (if literal.positive then descriptor.laws.positive else descriptor.laws.negative)
               [valuation; literal.index_term]) (Conversion.assumption left) in
        let contradiction = if literal.positive then
            Logic.modus_ponens (Logic.not_elim (Conversion.assumption (make_negation atom))) interpreted
          else Logic.modus_ponens (Logic.not_elim interpreted) (Conversion.assumption atom) in
        let remainder = refute rest (Conversion.assumption right) in
        Logic.disj_cases disjunction contradiction remainder in
  List.fold_left (fun proof literal ->
      Work_budget.step (); Logic.add_assum (Clause.hypothesis literal) proof)
    (refute source_literals satisfied) literals

let native_clause_list ~control decoded =
  List.map (fun (clause : Codec.source_clause) ->
      Search_control.step control;
      List.map (fun (literal : Codec.source_literal) ->
        Search_control.step control;
        let index = Graded_rational.natural_of_small literal.index in
        if literal.positive then Graded_solvers.Smt_engine.Positive index
        else Graded_solvers.Smt_engine.Negative index) clause.literals) decoded

let project_cnf ~control descriptor valuation decoded model =
  let current = ref model in
  let law theorem values = Search_control.step control; specialise theorem values in
  let clauses = List.map (fun (clause : Codec.source_clause) ->
      Search_control.step control;
      require (List.compare_length_with clause.literals Quotation_bounds.default_limits.depth <= 0)
        "a source clause exceeds the bounded proof depth";
      let split = equality_modus_ponens
          (law descriptor.laws.cnf_cons [valuation; clause.value; clause.tail]) !current in
      let satisfied = Logic.left_conjunct split in
      require (alpha_equal (conclusion satisfied) (apply descriptor.clause [valuation; clause.value]))
        "a projected source clause has another interpretation";
      current := Logic.right_conjunct split;
      let literals = List.map (fun (literal : Codec.source_literal) ->
          Clause.{sign = literal.positive; atom = apply descriptor.atom [valuation; literal.index_term]})
          clause.literals in
      let source_literals = clause.literals in
      Clause.make [] [] literals
        (lazy (clause_proof descriptor valuation source_literals literals satisfied))) decoded in
  let empty = law descriptor.laws.cnf_nil [valuation] in
  require (alpha_equal (conclusion !current) (left_side (conclusion empty)))
    "the source projection did not reach the declared empty normal form";
  clauses

let finish_preparation ~control ~dimension descriptor ~source ~valuation ~model ~signature ~bound
    source_clauses clauses =
  let source_problem = {
    Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.variable_count =
      Graded_rational.natural_of_small dimension;
    clause_list = source_clauses;
  } in
  let clauses = Propositional_sat.prepare ~control clauses in
  {descriptor; source; valuation; model; signature; bound; clauses; source_problem}

let prepare ~control ~signature ~bound ~numerals ~dimension descriptor source =
  protect_control control @@ fun control ->
  Search_control.poll control;
  require (free_variables source = [] && Signature.admits_term signature source)
    "the normalized source CNF is open or foreign";
  admit_evidence ~control ~signature ~bound descriptor;
  let decoded = Codec.decode ~control ~numerals ~dimension descriptor.codec source in
  let source_clauses = native_clause_list ~control decoded in
  let valuation = make_variable ("source_cnf_valuation", descriptor.valuation_type) in
  let model = apply descriptor.cnf [valuation; source] in
  let clauses = project_cnf ~control descriptor valuation decoded (Conversion.assumption model) in
  finish_preparation ~control ~dimension descriptor ~source ~valuation ~model ~signature ~bound
    source_clauses clauses

let prepare_blocks ~control ~signature ~bound ~numerals ~dimension descriptor ~equation =
  protect_control control @@ fun control ->
  Search_control.poll control;
  require (dimension >= 0 && dimension <= max_int / 2)
    "the dimension exceeds the native watch-index range";
  let blocks = match descriptor.blocks with Some blocks -> blocks
    | None -> refuse "the descriptor has no checked block semantics" in
  require (Signature.admits signature equation) "the block evaluation belongs to another signature";
  require (context equation = [] && hypotheses equation = [])
    "block evaluation must be closed without hypotheses";
  require (World.leq (grade equation) bound) "block evaluation exceeds the requested grade";
  let original, concrete = try left_side (conclusion equation), right_side (conclusion equation)
    with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "block evaluation is not an equation" in
  let blocks_type = type_of blocks.nil in
  require (type_equal (type_of original) blocks_type && type_equal (type_of concrete) blocks_type)
    "block evaluation has another list type";
  require (free_variables original = [] && free_variables concrete = [])
    "block evaluation contains an open block list";
  admit_evidence ~control ~signature ~bound descriptor;
  let source = apply blocks.concat [original] in
  require (Signature.admits_term signature source) "the concatenated source blocks are foreign";
  let valuation = make_variable ("source_cnf_valuation", descriptor.valuation_type) in
  let model = apply descriptor.cnf [valuation; source] in
  let flattened = Conversion.apply_to_term blocks.concat equation |> Conversion.beta_rule in
  let correspondence = Conversion.apply_to_term (apply descriptor.cnf [valuation]) flattened
      |> Conversion.beta_rule in
  let concrete_model = equality_modus_ponens correspondence (Conversion.assumption model) in
  let law theorem values = Search_control.step control; specialise theorem values in
  let rec collect source_clauses clauses current value =
    Search_control.step control;
    let constructor, arguments = strip_applications value in
    match arguments with
    | [] when alpha_equal constructor blocks.nil ->
        let empty = law blocks.laws.nil [valuation] in
        require (alpha_equal (conclusion current) (conclusion empty))
          "block projection did not reach the declared empty block list";
        List.rev source_clauses, List.rev clauses
    | [head; tail] when alpha_equal constructor blocks.cons ->
        let split = equality_modus_ponens (law blocks.laws.cons [valuation; head; tail]) current in
        let head_model = Logic.left_conjunct split in
        require (alpha_equal (conclusion head_model) (apply descriptor.cnf [valuation; head]))
          "a projected source block has another interpretation";
        let decoded = Codec.decode
            ~control ~numerals ~dimension descriptor.codec head in
        let projected = project_cnf ~control descriptor valuation decoded head_model in
        let native = native_clause_list ~control decoded in
        collect (List.rev_append native source_clauses) (List.rev_append projected clauses)
          (Logic.right_conjunct split) tail
    | _ -> refuse "block evaluation contains a non-constructor outer list" in
  let source_clauses, clauses = collect [] [] concrete_model concrete in
  finish_preparation ~control ~dimension descriptor ~source ~valuation ~model ~signature ~bound
    source_clauses clauses

let problem prepared = Propositional_sat.problem prepared.clauses
let source_problem prepared = prepared.source_problem

let reconstruct ~control prepared certificate =
  protect_control control @@ fun control ->
  let falsehood = Propositional_sat.reconstruct ~control prepared.clauses certificate in
  let inner = Tactics.{ctx = [prepared.valuation]; asl = ["source model", Conversion.assumption prepared.model];
      ambient = []; w = falsity_term; bound = prepared.bound} in
  let falsehood = Proof_state.certify prepared.signature inner ~operation:"source CNF refutation" falsehood in
  let all = Logic.generalise prepared.valuation
      (Logic.not_intro (Logic.discharge prepared.model falsehood)) in
  let definition = specialise prepared.descriptor.laws.unsatisfiable [prepared.source] in
  let result = equality_modus_ponens (Conversion.sym definition) all in
  Proof_state.certify prepared.signature
    (Tactics.mk_goal ~bound:prepared.bound (apply prepared.descriptor.unsatisfiable [prepared.source]))
    ~operation:"source CNF unsatisfiability" result
