[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module Engine = Graded_solvers.Smt_engine
module Blast = Engine.Logic.SMT.BitVector.Theory.Blast.Certificate
module Bv = Engine.Logic.SMT.BitVector.Theory.Operator
module Table = Engine.Logic.SMT.Terms.Table
module Operator = Engine.Logic.SMT.Terms.Operator
module Sort = Engine.Logic.SMT.Terms.Sort
module Preprocess = Engine.Logic.SMT.Preprocess.Certificate

let refuse message = Refusal.refuse ("smt: " ^ message)


(* The CNF semantics of the interface: satisfaction of a list of clauses
   and of a clause unfolded at their heads, and the truth of the literals
   of a valuation, with the constructor of the positive literals. *)
type semantics = {
  clauses_cons : thm;
  clause_cons : thm;
  clause_nil : thm;
  positive : thm;
  negative : thm;
  positive_name : string;
  lift : term;
}

(* What the realized telescope gives under [P v]: the satisfaction of each
   gate clause and the decoding of the blocks, with the evaluator that
   computed the telescope. *)
type realized = {
  exists : thm;
  gates : thm array Lazy.t;
  decoded : thm;
  evaluator : Computation.evaluator;
}

type t = {
  control : Search_control.t;
  computation : Computation.environment;
  goal : Tactics.goal;
  quotation : Smt_terms.t;
  term : int -> term;
  certificate : Blast.blast_certificate;
  interface : Reflection_registry.entry;
  valuation : term;
  semantics : semantics;
  numerals : Evaluation.numerals;
  mutable realized : realized option;
}

let required_facts = ["blast_satisfies"; "inputs_sized"; "linked_bit"; "clausal_semantics"]
let required_terms = ["assignment"; "bounds"; "words_nil"; "words_cons"]

let missing quotation =
  match Smt_terms.words quotation with
  | [] -> Some "a lemma on machine words needs the words of the bit-vector theory's interface"
  | words :: _ ->
      let interface = Machine_words.interface words in
      match List.find_opt (fun role -> not (List.mem_assoc role interface.facts)) required_facts with
      | Some role -> Some ("the bit-vector theory's interface binds no fact " ^ role)
      | None ->
          Option.map (fun role -> "the bit-vector theory's interface binds no term " ^ role)
            (List.find_opt (fun role -> not (List.mem_assoc role interface.terms)) required_terms)

let fact interface role =
  match List.assoc_opt role interface.Reflection_registry.facts with
  | Some law -> law
  | None -> refuse ("bit-blasting replay needs the interface's fact " ^ role)

let role interface name =
  match List.assoc_opt name interface.Reflection_registry.terms with
  | Some term -> term
  | None -> refuse ("bit-blasting replay needs the interface's term " ^ name)

(* A fact of the interface at the terms given for its universally bound
   variables, which are named as the library states them, binder by
   binder, so that the type of a variable left [unbound] is its type at the
   earlier bindings: that variable stands for itself. *)
let at ?(unbound = []) interface name bindings =
  let rec specialise theorem =
    let statement = conclusion theorem in
    if not (Syntax.is_forall statement) then theorem
    else
      let binder, _ = Syntax.destruct_forall statement in
      let variable, ty = Syntax.destruct_variable binder in
      let argument = match List.assoc_opt variable bindings with
        | Some term -> term
        | None when List.mem variable unbound -> make_variable (variable, ty)
        | None ->
            refuse (Printf.sprintf "the interface's fact %s has a variable %s that replay does not bind"
                      name variable) in
      specialise (Logic.specialise_matching_list [argument] theorem) in
  specialise (fact interface name)

(* The premises of a statement, in order. *)
let rec premises statement =
  if Syntax.is_implication statement then
    let premise, rest = Syntax.destruct_implication statement in
    premise :: premises rest
  else []

(* The elements of a list written by its constructors. *)
let rec elements term =
  match Syntax.strip_applications term with
  | _, [x; rest] -> x :: elements rest
  | _ -> []

(* The argument of [Just x]. *)
let just term =
  match term with
  | Application (_, value, _) -> value
  | Variable _ | Constant _ | Abstraction _ -> refuse "a computation of the telescope gives no value"

let semantics interface =
  match Logic.conj_parts 7 (fact interface "clausal_semantics") with
  | [clauses_cons; _; clause_cons; clause_nil; positive; negative; _] ->
      let _, opened = Logic.specialise_all_variables [] positive in
      let left, right = Syntax.destruct_equation (conclusion opened) in
      (* The name of the positive constructor, which the law states at
         literals of any type. *)
      let positive_name = match Syntax.strip_applications left with
        | _, [evaluated] ->
            (match Syntax.strip_applications evaluated with
             | _, [_; literal] -> fst (Syntax.destruct_constant (fst (Syntax.strip_applications literal)))
             | _ -> refuse "the interface's literal semantics has another shape")
        | _ -> refuse "the interface's literal semantics has another shape" in
      {clauses_cons; clause_cons; clause_nil; positive; negative; positive_name;
       lift = fst (Syntax.strip_applications right)}
  | _ -> refuse "the interface's clausal semantics has another shape"

let create ~control ~computation ~context ~bound ~avoid quotation ~term certificate =
  let interface = match Smt_terms.words quotation with
    | words :: _ -> Machine_words.interface words
    | [] ->
        refuse "a lemma on machine words needs the words of the bit-vector theory's interface" in
  let computation = match Smt_terms.words quotation with
    | words :: _ -> Machine_words.computation words
    | [] -> computation in
  let goal = Tactics.mk_goal ~bound ~ctx:context Syntax.falsity_term in
  let numerals = match Computation.numerals (Computation.evaluator computation goal []) with
    | Some numerals -> numerals
    | None -> refuse "bit-blasting replay needs the goal's numerals" in
  let semantics = semantics interface in
  let truth, _ = Syntax.destruct_function_type (type_of semantics.lift) in
  let valuation = variant avoid (make_variable ("wires", Syntax.make_function_type (Syntax.nat_type, truth))) in
  {control; computation; goal; quotation; term; certificate; interface; valuation; semantics; numerals;
   realized = None}

let numeral replay n = Evaluation.natural_machine_term replay.numerals n

let wire replay n = make_application (replay.semantics.lift, make_application (replay.valuation, numeral replay n))

(* [⊢ q ∨ ¬q] for the atom [q = lift (v n)] of a wire, by the cases of the
   Boolean [v n] that the Boolean datatype's law gives: at each constructor
   [c], [lift c ∨ ¬lift c] computes to [⊤], [lift] giving [⊤] or [⊥]. The
   decision is computed whole, since computation refuses a proposition
   whose value is [⊥]. *)
let decide_wire replay q =
  match q with
  | Application (lift, (Application (valuation, _, _) as bit), _)
    when alpha_equal lift replay.semantics.lift && alpha_equal valuation replay.valuation ->
      Option.map (fun (datatype : Datatype_registry.t) ->
          let evaluate = Computation.evaluate (Computation.evaluator replay.computation replay.goal []) in
          let cases = Logic.specialise_matching bit datatype.cases in
          let decision = Syntax.make_disjunction (q, Syntax.make_negation q) in
          let case value =
            let equal = Conversion.assumption value in
            let at_bit term = if alpha_equal term bit then equal else Refusal.refuse "not the wire's Boolean" in
            let rewritten = Conversion.once_depth_conversion ~control:replay.control at_bit decision in
            let computed = transitivity rewritten (evaluate (Syntax.right_side (conclusion rewritten))) in
            if not (alpha_equal (Syntax.right_side (conclusion computed)) Syntax.truth_term) then
              refuse "the decision of a wire does not compute to truth at a Boolean constructor";
            Logic.from_equals_truth computed in
          let first, second = Syntax.destruct_disjunction (conclusion cases) in
          Logic.disj_cases cases (case first) (case second))
        (Option.bind (Smt_terms.datatypes replay.quotation) (fun state ->
             Datatype_registry.declared_at state (type_of bit)))
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(* The descriptor and the word of a position of the table. *)
let words_at replay position =
  let source = replay.term position in
  match Smt_terms.machine_words replay.quotation (type_of source) with
  | Some words -> words, source
  | None -> refuse "an opaque entry of the telescope is no machine word"

(* The satisfaction of each gate clause, from the satisfaction of their
   list, once the list is written out. *)
let gates replay evaluator satisfied =
  let listed = match Syntax.strip_applications (conclusion satisfied) with
    | _, [_; clauses] -> clauses
    | _ -> refuse "the realized gate clauses are not a satisfaction" in
  let written = Computation.evaluate evaluator listed in
  let satisfied = equality_modus_ponens (Conversion.operand_conversion (fun _ -> written) (conclusion satisfied))
      satisfied in
  let rec split theorem collected =
    Search_control.step replay.control;
    match Syntax.strip_applications (conclusion theorem) with
    | _, [_; clauses] ->
        (match Syntax.strip_applications clauses with
         | _, [clause; rest] ->
             let unfolded = equality_modus_ponens
                 (Logic.specialise_matching_list [replay.valuation; clause; rest] replay.semantics.clauses_cons)
                 theorem in
             let first, later = Logic.conjunct_pair unfolded in
             split later (first :: collected)
         | _ -> Array.of_list (List.rev collected))
    | _ -> Array.of_list (List.rev collected) in
  split satisfied []

(* The descriptors of the quotation's machine words, one per type, of the
   types that own their widths ([Smt_terms.machine_words]): the laws of
   another type of an owned width, such as the literal law, would write a
   node of that width at the wrong type. *)
let described replay =
  List.sort_uniq (fun a b -> type_compare (Machine_words.carrier a) (Machine_words.carrier b))
    (List.filter (fun words ->
         Option.is_some (Smt_terms.machine_words replay.quotation (Machine_words.carrier words)))
        (Smt_terms.words replay.quotation))

(* The words of a position, in normal form ([Machine_words.normal]). *)
let normal_word replay position =
  let words, source = words_at replay position in
  words, Syntax.right_side (conclusion (Machine_words.normal ~control:replay.control (described replay) source))

(* The assignment of bitvectors to the positions that the [Input] entries
   of a telescope read: the embedding of each position's word, in normal
   form, and the empty bitvector at every other position. *)
let input replay entries =
  let interface = replay.interface in
  let inputs = List.filter_map (function
      | Blast.Input (t, _, _) -> Some (Smt_terms.index t)
      | Blast.Apply _ | Blast.Equal _ | Blast.Abstract _ | Blast.Refine _ -> None) entries in
  let assignment = role interface "assignment" and nil = role interface "words_nil"
  and cons = role interface "words_cons" in
  let filler = Syntax.make_applications (assignment, [nil; numeral replay 0]) in
  let embedded = List.init (List.fold_left max (-1) inputs + 1) (fun position ->
      if List.mem position inputs then
        let words, source = normal_word replay position in
        make_application (Machine_words.embed words, source)
      else filler) in
  make_application (assignment, List.fold_right (fun x rest -> Syntax.make_applications (cons, [x; rest])) embedded nil)

(* The evaluator of a telescope's entries at the quotation's words: the
   shifts by the literal amounts that its entries shift by, then the laws
   of the operators, then the interface's computation equations, with the
   conversion of Booleans to bitvectors and the operations of the words
   opaque, so that each value embeds a word as the laws write it. The
   shifts by literals come first, before the shift by a word's value reads
   the amount's literal. The laws of the entries that read a word of a type
   no wider or of another type, a shift by a narrower or a wider word's
   value, the zero extension of a word and the extraction of its low
   digits, come first of all, at the types of their words, before a law of
   the type's own words reads the resized amount as a word of the type.
   The computation equations come before the definitions they compute, so
   that the digits of a constant are computed by remainders rather than by
   a recursion through its predecessors. *)
let evaluator ?(applied = []) replay entries =
  let interface = replay.interface and described = described replay in
  let cross source =
    match Smt_terms.machine_words replay.quotation (type_of source) with
    | Some words -> Machine_words.cross_law ~control:replay.control words source
    | None -> [] in
  let cross = List.concat_map (function
      | Blast.Apply (t, _, _, _) -> cross (replay.term (Smt_terms.index t))
      | Blast.Input _ | Blast.Equal _ | Blast.Abstract _ | Blast.Refine _ -> []) entries
    @ List.concat_map cross applied in
  let shifts = List.sort_uniq compare (List.concat_map (function[@warning "-4"]
      | Blast.Apply (_, ((Bv.ShiftLeft | Bv.ShiftRight | Bv.ArithmeticShiftRight) as f), [_; amount], _) ->
          (match[@warning "-4"] List.nth_opt entries (Smt_terms.index amount) with
           | Some (Blast.Apply (_, Bv.Constant (_, k), [], _)) ->
               Option.to_list (Option.map (fun k -> f, k) (Graded_rational.natural_index k))
           | _ -> [])
      | Blast.Input _ | Blast.Apply _ | Blast.Equal _ | Blast.Abstract _ | Blast.Refine _ -> []) entries) in
  let laws = List.map fst cross @ List.concat_map (fun words ->
      List.filter_map (fun (f, k) -> Machine_words.shift_law words f k) shifts
      @ Machine_words.size_law words :: Machine_words.laws words) described
    @ interface.Reflection_registry.equations in
  (* The conversion of Booleans to bitvectors, as the link law writes a
     comparison's value. *)
  let of_bool = match premises (snd (Logic.specialise_all_variables [] (fact interface "linked_bit"))
                                |> conclusion) with
    | [_; _; valued] ->
        (match Syntax.right_side valued with
         | Application (_, converted, _) -> fst (Syntax.strip_applications converted)
         | Variable _ | Constant _ | Abstraction _ -> refuse "the interface's linked_bit has another shape")
    | _ -> refuse "the interface's linked_bit has another shape" in
  Computation.evaluator ~opaque:(of_bool :: List.concat_map snd cross @ List.concat_map Machine_words.opaque described)
    replay.computation replay.goal laws

let reification replay =
  Smt_reification.create ~signature:replay.computation.algebra.signature ~numerals:replay.numerals

(* The evidence that the telescope is realized: it is blasted and evaluated
   in the kernel at the embeddings of its opaque entries' words, by the
   laws of their operators. *)
let realize replay =
  let control = replay.control and interface = replay.interface in
  let reification = reification replay in
  let entries = replay.certificate.Blast.entries in
  let telescope = Smt_reification.entries reification entries in
  (* The blaster's limits: the certificate's wire bound, within which the
     checker blasts the telescope, with no term node to visit. *)
  let natural = Smt_reification.natural reification in
  let bounds = Syntax.make_applications (role interface "bounds",
      [natural replay.certificate.Blast.wire_bound; natural (Graded_rational.natural_of_small 0)]) in
  let input = input replay entries in
  let evaluator = evaluator replay entries in
  let evaluate term = Search_control.step control; Computation.evaluate evaluator term in
  let opened = at ~unbound:["result"; "values"] interface "blast_satisfies"
      ["bounds", bounds; "telescope", telescope; "input", input] in
  let blasted, evaluated = match premises (conclusion opened) with
    | blasted :: evaluated :: _ ->
        evaluate (Syntax.left_side blasted), evaluate (Syntax.left_side evaluated)
    | _ -> refuse "the interface's blast_satisfies has another shape" in
  let satisfies = at interface "blast_satisfies"
      ["bounds", bounds; "telescope", telescope; "input", input;
       "result", just (Syntax.right_side (conclusion blasted));
       "values", just (Syntax.right_side (conclusion evaluated))] in
  let sized = at interface "inputs_sized" ["input", input; "telescope", telescope] in
  let checked = match premises (conclusion sized) with
    | premise :: _ ->
        let computed = evaluate (Syntax.left_side premise) in
        if not (alpha_equal (conclusion computed) premise) then
          refuse "an opaque entry of the telescope reads a word of another width";
        Logic.modus_ponens sized computed
    | [] -> refuse "the interface's inputs_sized has another shape" in
  let exists = List.fold_left Logic.modus_ponens satisfies [blasted; evaluated; checked] in
  let binder, body = Syntax.destruct_exists (conclusion exists) in
  let body = match binder with
    | Variable v -> substitute [replay.valuation, v] body
    | Constant _ | Application _ | Abstraction _ -> refuse "the realized telescope binds no assignment" in
  let satisfied, decoded = Logic.conjunct_pair (Conversion.assumption body) in
  {exists; gates = lazy (gates replay evaluator satisfied); decoded; evaluator}

let realized replay =
  match replay.realized with
  | Some realized -> realized
  | None -> let realized = realize replay in replay.realized <- Some realized; realized

let fresh replay = replay.valuation, (realized replay).exists

(* Falsity from the satisfaction of a clause and the hypotheses of the
   denials of its literals. *)
let rec refute replay satisfied =
  Search_control.step replay.control;
  let clause = match Syntax.strip_applications (conclusion satisfied) with
    | _, [_; clause] -> clause
    | _ -> refuse "a gate clause is not a satisfaction" in
  match Syntax.strip_applications clause with
  | _, [] ->
      equality_modus_ponens (Logic.specialise_matching_list [replay.valuation] replay.semantics.clause_nil) satisfied
  | _, [literal; rest] ->
      let split = equality_modus_ponens
          (Logic.specialise_matching_list [replay.valuation; literal; rest] replay.semantics.clause_cons) satisfied in
      let first, later = Syntax.destruct_disjunction (conclusion split) in
      let head, index = match Syntax.strip_applications literal with
        | head, [index] -> head, index
        | _ -> refuse "a gate literal has another shape" in
      let at_literal =
        if Syntax.is_constant head && String.equal (fst (Syntax.destruct_constant head)) replay.semantics.positive_name
        then
          let holds = equality_modus_ponens
              (Logic.specialise_matching_list [replay.valuation; index] replay.semantics.positive)
              (Conversion.assumption first) in
          Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation (conclusion holds)))) holds
        else
          let fails = equality_modus_ponens
              (Logic.specialise_matching_list [replay.valuation; index] replay.semantics.negative)
              (Conversion.assumption first) in
          Logic.modus_ponens (Logic.not_elim fails)
            (Conversion.assumption (Syntax.destruct_negation (conclusion fails))) in
      Logic.disj_cases split at_literal (refute replay (Conversion.assumption later))
  | _ -> refuse "a gate clause is not a written list"

(* The interface's comparison law [compare_equal] at the words [x] and [y]:
   [⊢ (value (embed x) == value (embed y)) = True ⇔ x = y]. *)
let compare_equal replay x y =
  let _, opened = Logic.specialise_all_variables [] (fact replay.interface "compare_equal") in
  let words = match Smt_terms.machine_words replay.quotation (type_of x) with
    | Some words -> words
    | None -> refuse "an equation entry compares no machine words" in
  let stated = Syntax.right_side (conclusion opened) in
  let instance = match Matching.first_order [] stated (Syntax.make_equation (x, y)) with
    | substitution -> Conversion.instantiate_substitution substitution opened
    | exception Matching.Match_miss _ -> refuse "the interface's compare_equal compares no words" in
  (* The dictionary of the embedding, which only the law's left side reads. *)
  let embedded = make_application (Machine_words.embed words, x) in
  let rec dictionary term =
    match Matching.first_order [] term embedded with
    | substitution -> Some substitution
    | exception Matching.Match_miss _ ->
        match term with
        | Application (f, a, _) -> (match dictionary f with Some _ as found -> found | None -> dictionary a)
        | Abstraction (_, body, _) -> dictionary body
        | Variable _ | Constant _ -> None in
  match dictionary (Syntax.left_side (conclusion instance)) with
  | Some substitution -> Conversion.instantiate_substitution substitution instance
  | None -> refuse "the interface's compare_equal embeds no word of the type"

(* [⊢ lift (v w) ⇔ p] for the output wire [w] of a linked entry, [p] the
   source proposition that the entry's equation or comparison of words
   holds of, by the interface's law [compare_equal] or the comparison law
   of the entry's operator ({!Machine_words.comparison_law}). *)
let linked replay realized entry =
  let blocks, values = match Syntax.destruct_equation (conclusion realized.decoded) with
    | mapped, values ->
        (match Syntax.strip_applications mapped with
         | _, [_; blocks] -> blocks, values
         | _ -> refuse "the decoded blocks have another shape") in
  let index = numeral replay entry in
  let known = ["v", replay.valuation; "blocks", blocks; "values", values; "i", index] in
  let block, valued = match premises (conclusion (at ~unbound:["w"; "b"] replay.interface "linked_bit" known)) with
    | [_; block; valued] ->
        Computation.evaluate realized.evaluator (Syntax.left_side block),
        Computation.evaluate realized.evaluator (Syntax.left_side valued)
    | _ -> refuse "the interface's linked_bit has another shape" in
  let w = match elements (just (Syntax.right_side (conclusion block))) with
    | [w] -> w
    | _ -> refuse "a linked entry has no single output wire" in
  let b = match just (Syntax.right_side (conclusion valued)) with
    | Application (_, b, _) -> b
    | Variable _ | Constant _ | Abstraction _ -> refuse "a linked entry's value is no Boolean" in
  let bit = List.fold_left Logic.modus_ponens (at replay.interface "linked_bit" (known @ ["w", w; "b", b]))
      [realized.decoded; block; valued] in
  (* The words that the equation or comparison entry compares, read from
     the values of its operand entries, and the comparison operator. *)
  let operator, i, j = match[@warning "-4"] List.nth_opt replay.certificate.Blast.entries entry with
    | Some (Blast.Equal (_, i, j, _)) -> None, Smt_terms.index i, Smt_terms.index j
    | Some (Blast.Apply (_, f, [i; j], _)) -> Some f, Smt_terms.index i, Smt_terms.index j
    | _ -> refuse "a linked entry is no equation or comparison of words" in
  (* The lookup by which [linked_bit] reads the values. *)
  let lookup = fst (Syntax.strip_applications (Syntax.left_side (conclusion valued))) in
  let word k =
    let read = Computation.evaluate realized.evaluator
        (Syntax.make_applications (lookup, [values; numeral replay k])) in
    match just (Syntax.right_side (conclusion read)) with
    | Application (_, word, _) -> word
    | Variable _ | Constant _ | Abstraction _ -> refuse "an equated entry has no word" in
  let x = word i and y = word j in
  let compared = match operator with
    | None -> compare_equal replay x y
    | Some f ->
        match Option.bind (Smt_terms.machine_words replay.quotation (type_of x))
                (fun words -> Machine_words.comparison_law words f x y) with
        | Some law -> law
        | None -> refuse "a linked entry is no comparison that a law of its words reads" in
  (* The comparison's truth, as the telescope's evaluation writes it and as
     the law states it, computed alike. *)
  let truth = Syntax.right_side (conclusion bit) in
  let evaluate = Computation.evaluate ~allow_unchanged:true realized.evaluator in
  let computed = evaluate truth and stated = evaluate (Syntax.left_side (conclusion compared)) in
  if not (alpha_equal (Syntax.right_side (conclusion computed)) (Syntax.right_side (conclusion stated))) then
    refuse "a linked entry's comparison is not the law's comparison of its words";
  transitivity bit (transitivity computed (transitivity (Conversion.sym stated) compared))

let lemma replay ~link_atom leaf clause =
  ignore clause;
  let realized = realized replay in
  match leaf with
  | Engine.Gate k ->
      let gates = Lazy.force realized.gates in
      let k = Smt_terms.index k in
      if k >= Array.length gates then refuse "a gate lemma names an absent gate clause";
      refute replay gates.(k)
  | Engine.Link (k, forward) ->
      let entry, atom = match List.nth_opt replay.certificate.links (Smt_terms.index k) with
        | Some (entry, atom) -> Smt_terms.index entry, Smt_terms.index atom
        | None -> refuse "a link lemma names an absent link" in
      let linked = linked replay realized entry in
      let source = link_atom atom in
      let wire, proposition = Syntax.destruct_equation (conclusion linked) in
      (* The comparison writes a literal as the literal of its value. *)
      let normal = Machine_words.normal ~control:replay.control (Smt_terms.words replay.quotation) in
      let written = normal proposition and stated = normal source in
      let w = Syntax.right_side (conclusion written) and s = Syntax.right_side (conclusion stated) in
      (* The telescope's evaluation computes the words it compares, so that
         a local definition [let y = a in b] or a Boolean test such as
         [x <? y] inside an operand, or the definition [t = r] that
         quotation gives such a term, compares the words' values; the words
         of the atom's proposition compute to the same terms then. *)
      let alike w s =
        if alpha_equal w s then Some (reflexivity w)
        else
          let words = Conversion.binary_operands_conversion
              (Computation.evaluate ~allow_unchanged:true realized.evaluator) in
          match words w, words s with
          | computed, stated when alpha_equal (Syntax.right_side (conclusion computed))
                                    (Syntax.right_side (conclusion stated)) ->
              Some (transitivity computed (Conversion.sym stated))
          | _ -> None
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
      (* The entry may compare the words of an equation in the other
         order. *)
      let reversed () = match Syntax.as_equation w with
        | Some (x, y) ->
            let reversed = Syntax.make_equation (y, x) in
            Option.map (fun equal -> transitivity (Logic.prove_iff w reversed Conversion.sym Conversion.sym) equal)
              (alike reversed s)
        | None -> None in
      let oriented = match alike w s with
        | Some equal -> transitivity written equal
        | None ->
            match reversed () with
            | Some equal -> transitivity written equal
            | None -> refuse "a linked entry's comparison is not the proposition of its atom, as written or computed" in
      let iff = transitivity linked (transitivity oriented (Conversion.sym stated)) in
      (* [[¬a; w]] under [a] and [¬w], and [[a; ¬w]] under [¬a] and [w]. *)
      if forward then
        let holds = equality_modus_ponens (Conversion.sym iff) (Conversion.assumption source) in
        Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation wire))) holds
      else
        let holds = equality_modus_ponens iff (Conversion.assumption wire) in
        Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation source))) holds

(* The rewriting of words by the preprocessor. *)

let bit_vector (node : Table.node) = match[@warning "-4"] node.Table.sort with Sort.BitVector _ -> true | _ -> false

(* The telescope of the bit-vector nodes that the given positions reach,
   arguments first: an application of an operator to bit-vector nodes is an
   [Apply] entry of its arguments' entries, and every other bit-vector node
   an [Input] of its width; with the entry of each position reached. *)
let cone ~(node : int -> Table.node) roots =
  let entries = ref [] and count = ref 0 and entry = Hashtbl.create 16 in
  let natural = Graded_rational.natural_of_small and zero = Graded_rational.natural_of_small 0 in
  let rec visit position =
    match Hashtbl.find_opt entry position with
    | Some k -> k
    | None ->
        let ({Table.operator; arguments; sort} as read) = node position in
        let arguments = List.map Smt_terms.index arguments in
        let made = match[@warning "-4"] operator, sort with
          | Operator.Bits f, _ when List.for_all (fun a -> bit_vector (node a)) arguments ->
              let entries = List.map (fun a -> natural (visit a)) arguments in
              Blast.Apply (natural position, f, entries, zero)
          | _, Sort.BitVector width when bit_vector read -> Blast.Input (natural position, width, zero)
          | _ -> refuse "a rewritten word reads a node that is no bit-vector" in
        let k = !count in
        incr count;
        entries := made :: !entries;
        Hashtbl.replace entry position k;
        k in
  List.iter (fun position -> ignore (visit position)) roots;
  List.rev !entries, Hashtbl.find entry

(* The view of a telescope's values, the assignment that reads them, and
   their agreement ([value_view_agrees]), with the evaluator that computed
   them. *)
let agreement ?applied replay entries =
  let reification = reification replay in
  let telescope = Smt_reification.entries reification entries and input = input replay entries in
  let evaluator = evaluator ?applied replay entries in
  let evaluated = match premises (conclusion (at ~unbound:["values"] replay.interface "value_view_agrees"
                                                ["input", input; "telescope", telescope])) with
    | [evaluated] -> Computation.evaluate evaluator (Syntax.left_side evaluated)
    | _ -> refuse "the interface's value_view_agrees has another shape" in
  let values = just (Syntax.right_side (conclusion evaluated)) in
  let agrees = Logic.modus_ponens (at replay.interface "value_view_agrees"
                                     ["input", input; "telescope", telescope; "values", values]) evaluated in
  let view, assignment = match Syntax.strip_applications (conclusion agrees) with
    | _, [view; assignment] -> view, assignment
    | _ -> refuse "the interface's value_view_agrees has another shape" in
  agrees, view, assignment, evaluator

(* A fact of the interface at the bindings given, its premises before the
   agreement discharged by computing each left side, whose value binds the
   variable the premise's right side names. *)
let decided replay evaluator name bindings computed agrees =
  let decision = match premises (conclusion (at ~unbound:computed replay.interface name bindings)) with
    | decision :: _ -> Computation.evaluate evaluator (Syntax.left_side decision)
    | [] -> refuse ("the interface's " ^ name ^ " has another shape") in
  let found = just (Syntax.right_side (conclusion decision)) in
  let values = match computed, Syntax.strip_applications found with
    | [single], _ -> [single, found]
    | [first; second], (_, [x; y]) -> [first, x; second, y]
    | _ -> refuse ("the interface's " ^ name ^ " decides another shape") in
  List.fold_left Logic.modus_ponens (at replay.interface name (bindings @ values)) [decision; agrees]

(* [⊢ t = t'] for a term [t] of words in normal form ([Machine_words.normal])
   and rewritten bottom up by the word steps' [equations], each rewriting
   the term that this rewriting presents for its node to its result. *)
let rewriting replay equations term =
  let normal = Machine_words.normal ~control:replay.control (described replay) term in
  let rewrite term =
    match List.find_opt (fun equation -> alpha_equal (Syntax.left_side (conclusion equation)) term) equations with
    | Some equation -> equation
    | None -> Refusal.refuse "no word step" in
  transitivity normal
    (Conversion.try_conversion (Conversion.depth_conversion ~control:replay.control rewrite)
       (Syntax.right_side (conclusion normal)))

(* The operands that quotation reads a word over, and theirs in turn, such
   as the amount of a shift by a narrower word's value resized to the
   width: the words whose cross laws ([Machine_words.cross_law]) computing
   the reading of the word needs. *)
let rec readings replay term =
  match Smt_terms.machine_words replay.quotation (type_of term) with
  | None -> []
  | Some words ->
      match Machine_words.read ~control:replay.control words term with
      | None -> []
      | Some (_, operands) -> List.concat_map (fun x -> x :: readings replay x) operands

(* The application of the reference semantics to an operator and a list of
   bitvectors, as [rewrite_node_sound] states it. *)
let reference_apply replay =
  let _, opened = Logic.specialise_all_variables [] (fact replay.interface "rewrite_node_sound") in
  let rec consequent statement =
    if Syntax.is_implication statement then consequent (snd (Syntax.destruct_implication statement))
    else statement in
  fst (Syntax.strip_applications (Syntax.right_side (consequent (conclusion opened))))

(* The descriptor of a word's type. *)
let words_of replay x =
  match Smt_terms.machine_words replay.quotation (type_of x) with
  | Some words -> words
  | None -> refuse "a word step reads a term of no machine words"

(* The reading of a word [s] by the law that quotation reads it by: its
   operator, its operands, and the application of the reference semantics
   at that operator to the embeddings of a list of words. *)
let reading replay ~reification s =
  match Machine_words.read ~control:replay.control (words_of replay s) s with
  | None -> refuse "a word step presents a term that no law of its words reads"
  | Some (operator, operands) ->
      let nil = role replay.interface "words_nil" and cons = role replay.interface "words_cons" in
      let embedded x = make_application (Machine_words.embed (words_of replay x), x) in
      let application xs =
        Syntax.make_applications (reference_apply replay, [Smt_reification.bit_operator reification operator;
          List.fold_right (fun x rest -> Syntax.make_applications (cons, [embedded x; rest])) xs nil]) in
      operator, operands, application

(* [⊢ v = Just (embed s)] for a value [v = Just _] that [Just (embed s)]
   computes to, when it does. *)
let valued replay evaluator s value =
  match value with
  | Application (just, _, _) ->
      let wanted = make_application (just, make_application (Machine_words.embed (words_of replay s), s)) in
      if alpha_equal wanted value then Some (reflexivity value)
      else (match Computation.evaluate ~allow_unchanged:true evaluator wanted with
          | computed when alpha_equal (Syntax.right_side (conclusion computed)) value ->
              Some (Conversion.sym computed)
          | _ -> None
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None)
  | Variable _ | Constant _ | Abstraction _ -> None

(* [⊢ application xs = Just (embed s)] for the reading of [s] at its
   operands [xs]. *)
let reads replay evaluator s application operands =
  let computed = Computation.evaluate evaluator (application operands) in
  match valued replay evaluator s (Syntax.right_side (conclusion computed)) with
  | Some back -> transitivity computed back
  | None -> refuse "a word step's presented term is not the value of its reading"

(* The operands rewritten by the [previous] equations, and
   [⊢ application xs = application xs'], their congruence. *)
let rewritten_operands replay ~previous application operands =
  let rewrites = List.map (rewriting replay previous) operands in
  let operand term =
    match List.find_opt (fun e -> alpha_equal (Syntax.left_side (conclusion e)) term) rewrites with
    | Some e -> e
    | None -> Refusal.refuse "another term" in
  List.map (fun e -> Syntax.right_side (conclusion e)) rewrites,
  Conversion.try_conversion (Conversion.once_depth_conversion ~control:replay.control operand)
    (application operands)

(* [⊢ n = Just (embed s)] for the value [n] of a step's application at its
   rewritten arguments, [s] the term that rewriting presents for its node,
   which quotation reads over words that are not its subterms: the reading
   at its operands computes to [Just (embed s)], the operands rewrite by
   the [previous] equations to the words of the rewritten arguments, and
   the reading at those computes to [n]. *)
let presented_value replay ~previous ~reification evaluator presented computed =
  let _, operands, application = reading replay ~reification presented in
  let read = reads replay evaluator presented application operands in
  let rewritten, congruent = rewritten_operands replay ~previous application operands in
  let computes = Computation.evaluate evaluator (application rewritten) in
  if not (alpha_equal (Syntax.right_side (conclusion computes)) computed) then
    refuse "a word step's presented term computes to another value than its application";
  transitivity (Conversion.sym computes) (transitivity (Conversion.sym congruent) read)

(* [⊢ x = y] from [⊢ embed x = embed y]. *)
let injective replay embedded =
  let law = fact replay.interface "embed_injective" in
  let _, opened = Logic.specialise_all_variables [] law in
  let premise, _ = Syntax.destruct_implication (conclusion opened) in
  match Matching.first_order [] premise (conclusion embedded) with
  | substitution -> Logic.modus_ponens (Conversion.instantiate_substitution substitution opened) embedded
  | exception Matching.Match_miss _ -> refuse "the interface's embed_injective reads no equation of embeddings"

(* The default used by the assignment takes [Just x] to [x]. *)
let unwrap_values assignment evaluator values =
  let default = match assignment with
    | Abstraction (_, body, _) ->
        (match Syntax.strip_applications body with
         | head, [d; _] -> make_application (head, d)
         | _ -> refuse "the interface's value_view_agrees reads values another way")
    | Variable _ | Constant _ | Application _ -> refuse "the interface's value_view_agrees reads values another way" in
  let unwrapped = Conversion.apply_to_term default values in
  let a = Computation.evaluate evaluator (Syntax.left_side (conclusion unwrapped))
  and b = Computation.evaluate evaluator (Syntax.right_side (conclusion unwrapped)) in
  transitivity (Conversion.sym a) (transitivity unwrapped b)

(* [⊢ s = t] from [⊢ Just (embed s') = Just (embed t')], where [s] and [t]
   compute to [s'] and [t'] and the embedding is injective. *)
let unwrap replay assignment evaluator values s t =
  let equal = injective replay (unwrap_values assignment evaluator values) in
  let back term word =
    let computed = Computation.evaluate ~allow_unchanged:true evaluator term in
    if not (alpha_equal (Syntax.right_side (conclusion computed)) word) then
      refuse "a word step rewrites to another word than its result";
    computed in
  let left, right = Syntax.destruct_equation (conclusion equal) in
  transitivity (back s left) (transitivity equal (Conversion.sym (back t right)))

(* [⊢ s = t] for a word step that rewrites the application of [f] to the
   rewritten [arguments] to the node [result], [s] the term that rewriting
   presents for its node and [t] the normal form of the result's term:
   under the agreement of a telescope of those nodes, the rewrite has the
   value the operator gives their values ([rewrite_node_sound]), both
   computed at the embeddings of their words, and the embedding is
   injective. A node that quotation reads over words that are not its
   subterms, such as a resized amount, has that value through its reading
   ([presented_value]). *)
let application replay ~node ~previous ~at f arguments result =
  (* The result's entry gives the evaluator the law of a literal shift that
     the rewrite writes. *)
  let entries, entry = cone ~node (arguments @ [result]) in
  let reification = reification replay in
  let indices = List.map (fun a -> Graded_rational.natural_of_small (entry a)) arguments in
  let presented = Syntax.right_side (conclusion (rewriting replay previous (replay.term at))) in
  let target = Syntax.right_side
      (conclusion (Machine_words.normal ~control:replay.control (described replay) (replay.term result))) in
  (* The rewrite's soundness under the agreement of the telescope, its
     sides computed with the cross laws of the words [applied]. *)
  let attempt applied =
    let agrees, view, assignment, evaluator = agreement ~applied replay entries in
    let sound = decided replay evaluator "rewrite_node_sound"
        ["view", view; "f", Smt_reification.bit_operator reification f;
         "xs", Smt_reification.naturals reification indices; "v", assignment]
        ["rule"; "term"] agrees in
    let left, right = Syntax.destruct_equation (conclusion sound) in
    assignment, evaluator, sound, Computation.evaluate evaluator left, Computation.evaluate evaluator right in
  (* The application's value at the presented term: computed at once when
     the presented term computes to it, and otherwise through its reading,
     with the cross laws of every word that reading reads. *)
  let assignment, evaluator, sound, rewritten, applied =
    let assignment, evaluator, sound, rewritten, applied = attempt [replay.term at] in
    match valued replay evaluator presented (Syntax.right_side (conclusion applied)) with
    | Some back -> assignment, evaluator, sound, rewritten, transitivity applied back
    | None ->
        let assignment, evaluator, sound, rewritten, applied =
          attempt (replay.term at :: presented :: readings replay presented) in
        assignment, evaluator, sound, rewritten,
        transitivity applied (presented_value replay ~previous ~reification evaluator presented
                                (Syntax.right_side (conclusion applied))) in
  (* [Just (embed a) = Just (embed s)]. *)
  let values = transitivity (Conversion.sym rewritten) (transitivity sound applied) in
  Conversion.sym (unwrap replay assignment evaluator values target presented)

(* [⊢ s = t] for a word step that keeps its application of [f] over the
   rewritten [arguments], [s] the term that rewriting presents for its node
   and [t] the normal form of the result's term, where quotation reads [s]
   over words that are not its subterms, such as a resized amount: the
   reading of [s] at its operands, rewritten by the [previous] equations to
   the words of the arguments, is the reading of [t]. *)
let kept_equation replay ~node ~previous ~at arguments presented target =
  let entries, _ = cone ~node arguments in
  let reification = reification replay in
  let _, _, assignment, evaluator =
    agreement ~applied:(replay.term at :: presented :: target :: readings replay presented @ readings replay target)
      replay entries in
  let operator, operands, application = reading replay ~reification presented in
  let operator', operands', _ = reading replay ~reification target in
  if not (alpha_equal (Smt_reification.bit_operator reification operator)
            (Smt_reification.bit_operator reification operator')) then
    refuse "a kept word step presents another operator than its result";
  let read = reads replay evaluator presented application operands in
  let rewritten, congruent = rewritten_operands replay ~previous application operands in
  if not (List.equal alpha_equal rewritten operands') then
    refuse "a kept word step's operands rewrite to other words than its result's";
  let result = reads replay evaluator target application operands' in
  let values = transitivity (Conversion.sym read) (transitivity congruent result) in
  unwrap replay assignment evaluator values presented target

(* [⊢ (c = c') = ⊥] for an equation of two distinct constructors of a
   datatype that quotation was given, by its distinctness law. *)
let distinct replay equation =
  let left, _ = Syntax.destruct_equation equation in
  let datatype = Option.bind (Smt_terms.datatypes replay.quotation) (fun state ->
      Datatype_registry.declared_at state (type_of left)) in
  let instance law =
    let _, opened = Logic.specialise_all_variables [] law in
    match Matching.first_order [] (Syntax.left_side (conclusion opened)) equation with
    | substitution -> Some (Conversion.instantiate_substitution substitution opened)
    | exception Matching.Match_miss _ -> None in
  match Option.bind datatype (fun datatype -> List.find_map instance (Datatype_registry.distinct datatype)) with
  | Some law -> law
  | None -> refuse "a word equation decided false has no distinctness law of the Boolean constructors"

let boolean_truth replay statement =
  let p, t = Syntax.destruct_equation statement in
  if alpha_equal p t then Logic.to_equals_truth (reflexivity p) else distinct replay statement

(* Replay a comparison that preprocessing decides. The reference rewrite
   proves equality of the two encoded Boolean values. Use injectivity and
   the comparison law to turn that equality into a proposition rewrite. *)
let comparison replay ~node operator x y =
  let entries, entry = cone ~node [x; y] in
  let agrees, view, assignment, evaluator = agreement replay entries in
  let reification = reification replay in
  let indices = List.map (fun position -> Graded_rational.natural_of_small (entry position)) [x; y] in
  let sound = decided replay evaluator "rewrite_node_sound"
      ["view", view; "f", Smt_reification.bit_operator reification operator;
       "xs", Smt_reification.naturals reification indices; "v", assignment]
      ["rule"; "term"] agrees in
  let values = Conversion.binary_operands_conversion (Computation.evaluate evaluator) (conclusion sound) in
  let values = equality_modus_ponens values sound in
  let encoded = Conversion.sym (unwrap_values assignment evaluator values) in
  let boolean = function
    | Application (_, b, _) -> b
    | Variable _ | Constant _ | Abstraction _ -> refuse "a comparison rewrite has no encoded Boolean" in
  let p, q = Syntax.destruct_equation (conclusion encoded) in
  let booleans = Logic.modus_ponens
      (at replay.interface "of_bool_injective" ["p", boolean p; "q", boolean q]) encoded in
  let words, x = normal_word replay x and _, y = normal_word replay y in
  let law = match Machine_words.comparison_law words operator x y with
    | Some law -> law
    | None -> refuse "a comparison rewrite has no law of its words" in
  let condition = Syntax.left_side (conclusion law) in
  let operand term =
    if alpha_equal term (Syntax.left_side (conclusion booleans)) then booleans
    else refuse "the comparison law and the rewrite compute different tests" in
  let read = Conversion.left_operand_conversion
      (Computation.evaluate ~allow_unchanged:true evaluator) condition in
  let change = Conversion.left_operand_conversion operand (Syntax.right_side (conclusion read)) in
  let result = Syntax.right_side (conclusion change) in
  transitivity (Conversion.sym law) (transitivity read (transitivity change (boolean_truth replay result)))

(* [⊢ (s = t) = p] for a word step that decides the equation of the
   rewritten arguments [x] and [y] ([decide_equation_sound]), [p] the
   truth or falsity it decides. *)
let equation replay ~node x y =
  let entries, entry = cone ~node [x; y] in
  let agrees, view, assignment, evaluator = agreement replay entries in
  let reification = reification replay in
  let sound = decided replay evaluator "decide_equation_sound"
      ["view", view; "x", Smt_reification.natural reification (Graded_rational.natural_of_small (entry x));
       "y", Smt_reification.natural reification (Graded_rational.natural_of_small (entry y)); "v", assignment]
      ["p"] agrees in
  let left, right = Syntax.destruct_equation (conclusion sound) in
  let embedded = Conversion.binary_operands_conversion (Computation.evaluate evaluator) left in
  (* [p = True] as truth or falsity: [True = True] by reflexivity, and
     [False = True] by the distinctness of the Boolean constructors. *)
  let truth = boolean_truth replay right in
  let words = Syntax.right_side (conclusion embedded) in
  let ex, ey = Syntax.destruct_equation words in
  let source term = match term with
    | Application (_, word, _) -> word
    | Variable _ | Constant _ | Abstraction _ -> refuse "a decided word has no value" in
  let sx = source ex and sy = source ey in
  let stated = Syntax.make_equation (sx, sy) in
  let embed = match ex with
    | Application (head, _, _) -> head
    | Variable _ | Constant _ | Abstraction _ -> refuse "a decided word has no value" in
  let iff = Logic.prove_iff stated words
      (fun equal -> Conversion.apply_to_term embed equal)
      (fun embedded -> injective replay embedded) in
  transitivity iff (transitivity (Conversion.sym embedded) (transitivity sound truth))

let decided_equation replay ~node e =
  match[@warning "-4"] node e with
  | {Table.operator = Operator.Equal; arguments = [x; y]; _}
    when bit_vector (node (Smt_terms.index x)) && bit_vector (node (Smt_terms.index y)) ->
      equation replay ~node (Smt_terms.index x) (Smt_terms.index y)
  | _ -> refuse "a word equation lemma names no equation of words"

(* Whether a step keeps the application of [f] over the rewritten
   [arguments]: no rule rewrites it, so the preprocessor interns the same
   application over them ([simplify_bits]), and the rewriting of its
   arguments proves the step. *)
let kept replay ~node f arguments result =
  match[@warning "-4"] node result with
  | {Table.operator = Operator.Bits g; arguments = written; _} ->
      List.equal Int.equal (List.map Smt_terms.index written) arguments
      && (let reification = reification replay in
          alpha_equal (Smt_reification.bit_operator reification f) (Smt_reification.bit_operator reification g))
  | _ -> false

(* [⊢ ¬(s = t)] for the terms [s] and [t] of the positions [j] and [i] of
   the extended table, when the bit-vector theory decides their equation
   false ([equation]), through the rewriting of [t = s] to falsity by the
   decision and the symmetry of equality; none when no decision applies. *)
let unequal replay ~node i j =
  let false_by proof = alpha_equal (Syntax.right_side (conclusion proof)) Syntax.falsity_term in
  match equation replay ~node i j with
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
  | decided when not (false_by decided) -> None
  | decided ->
      let stated = Syntax.make_equation (replay.term i, replay.term j) in
      match rewriting replay [decided] stated with
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
      | proof when not (false_by proof) -> None
      | proof ->
          let swapped = Syntax.make_equation (replay.term j, replay.term i) in
          let apart = Logic.not_elim (Logic.from_equals_falsity proof) in
          let flipped = Conversion.sym (Conversion.assumption swapped) in
          Some (Logic.not_intro (Logic.discharge swapped (Logic.modus_ponens apart flipped)))

(* [⊢ s = t'] for a step that rewrites the read node [at] to [result]:
   [s] the read that rewriting by the earlier equations presents for the
   node, and [t'] the walk of the read of its rewritten array [a] at its
   rewritten index [j] down the stores ([Read_replay.walk]), each store
   passed by the decided difference of the indices ([unequal]). The walk
   starts from the read of the terms of [a] and [j], which [s] presents in
   normal form. *)
let read_equation replay ~node ~previous ~at a j result =
  let presented = Syntax.right_side (conclusion (rewriting replay previous (replay.term at))) in
  let walked = Read_replay.walk ~control:replay.control ~quotation:replay.quotation
      ~term:replay.term ~node ~unequal:(unequal replay ~node) a j result in
  let start = Syntax.left_side (conclusion walked) in
  if alpha_equal presented start then walked
  else
    let normal = Machine_words.normal ~control:replay.control (described replay) start in
    if alpha_equal presented (Syntax.right_side (conclusion normal)) then
      transitivity (Conversion.sym normal) walked
    else refuse "a read step's rewriting presents another read than its walk starts from"

let equations replay ~node steps =
  let rewritten = Hashtbl.create 16 in
  let current position = Option.value (Hashtbl.find_opt rewritten position) ~default:position in
  List.rev (List.fold_left (fun previous (Preprocess.Step (t, result, _)) ->
      Search_control.step replay.control;
      let t = Smt_terms.index t and result = Smt_terms.index result in
      let ({Table.operator; arguments; _} as read) = node t in
      let arguments = List.map (fun a -> current (Smt_terms.index a)) arguments in
      let truth = match[@warning "-4"] (node result).Table.operator with
        | Operator.Truth | Operator.Falsity -> true
        | _ -> false in
      let equation = match[@warning "-4"] operator, arguments with
        | Operator.Bits f, _ when bit_vector read ->
            if kept replay ~node f arguments result then
              (* A kept step over words that are not subterms of its node's
                 term changes what rewriting presents for the node. *)
              let presented = Syntax.right_side (conclusion (rewriting replay previous (replay.term t)))
              and target = Syntax.right_side (conclusion (Machine_words.normal ~control:replay.control
                                                            (described replay) (replay.term result))) in
              if alpha_equal presented target then None
              else Some (kept_equation replay ~node ~previous ~at:t arguments presented target)
            else Some (application replay ~node ~previous ~at:t f arguments result)
        | Operator.Equal, [x; y] when truth && bit_vector (node x) && bit_vector (node y) ->
            Some (equation replay ~node x y)
        | Operator.Bits operator, [x; y] when truth && bit_vector (node x) && bit_vector (node y) ->
            Some (comparison replay ~node operator x y)
        | Operator.Select, [a; j] -> Some (read_equation replay ~node ~previous ~at:t a j result)
        | _ -> None in
      Hashtbl.replace rewritten t result;
      Option.fold ~none:previous ~some:(fun equation -> equation :: previous) equation) [] steps)

let word_step ~(node : int -> Table.node) (Preprocess.Step (t, result, _)) =
  match[@warning "-4"] node (Smt_terms.index t) with
  | {Table.operator = Operator.Bits _; _} as read when bit_vector read -> true
  | {Table.operator = Operator.Bits _; arguments = [x; y]; _} ->
      bit_vector (node (Smt_terms.index x)) && bit_vector (node (Smt_terms.index y))
      && (match[@warning "-4"] (node (Smt_terms.index result)).Table.operator with
          | Operator.Truth | Operator.Falsity -> true
          | _ -> false)
  | {Table.operator = Operator.Equal; arguments = [x; _]; _} -> bit_vector (node (Smt_terms.index x))
  | {Table.operator = Operator.Select; arguments = [_; j]; _} ->
      bit_vector (node (Smt_terms.index j))
  | _ -> false
