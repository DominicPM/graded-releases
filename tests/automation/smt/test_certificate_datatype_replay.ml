(** Datatypes quote through the registered datatypes: each ground instance
    is a datatype sort, numbered before its fields so that a recursive field
    finds it, a full constructor application a [Constructor], a named
    field's selector a [Selector] and the eliminator at [prop] over ⊤ and ⊥
    branches a [Tester], and its eliminator at other branches over a type of
    two constructors without fields an [IfThenElse] of the first
    constructor's tester, whose definitional clauses replay by the cases of
    the value; the problem describes the instances to the engine,
    and each such node denotes its kernel term. The replay gate passes each
    datatype lemma, and classifies as gaps the acyclicity lemmas whose
    cycles cross instances other than the sorts of one group, or pass
    through a datatype without a recorded subterm relation or group. A
    split on a datatype node replays case by case, its fields fresh
    variables, nested splits within its branches, and chaining through it.
    The extracted engine's own refutations of datatype problems replay, and
    its datatype solver withholds none of its lemmas as refused by the
    checker's test, which would be a defect of that solver. *)
open Graded
open Kernel
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Signature = SMT.Datatypes.Signature
module Basic = SMT.Certificate.Basic
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Lemma = SMT.Datatypes.Certificate
module Proof = Engine.Logic.Congruence.Proof

let namespaces = ["Data.Boolean.Basic"; "Data.List.Basic"; "Logic.Propositional.Circuit.Arbitration"]
module Fixture = Fixture.Make (struct let theories = namespaces @ ["Data.Tree.Rose"] end)
let theory = Fixture.theory
let signature = Theory.signature theory
let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
    (Theory.scope theory) namespaces
let parse text = Parser.parse_term (Theory.syntax theory) ~scope text
let control () = Search_control.start {Search_control.default with max_steps = 1_000_000}
let number = Graded_rational.natural_of_small
let datatypes = Environment.datatypes Fixture.environment

let quoting ?(signature = signature) ?(datatypes = datatypes) () =
  Smt_terms.create ~control:(control ()) ~signature ~datatypes ()

let node = Smt_terms.node
let operator quotation position = (node quotation position).Table.operator
let sort quotation position = (node quotation position).Table.sort
let argument quotation position k =
  Option.get (Graded_rational.natural_index (List.nth (node quotation position).Table.arguments k))
(* The entries of a generated array of naturals, read under a work hook as
   generated code needs. *)
let entries array = Solver_control.unbudgeted (fun () ->
    List.map (fun n -> Option.get (Graded_rational.natural_index n)) (Engine.Persistent_array.to_list array))

(* The bit-blasting telescope of a refutation that blasts nothing. *)
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}

(* The term of the tester of the constructor of a construction at a value. *)
let tester quotation construction value =
  match operator quotation construction with
  | Operator.Constructor c ->
      Smt_terms.denote quotation (Smt_terms.term quotation)
        {Table.operator = Operator.Tester c; arguments = [number value]; sort = Sort.Boolean}
  | _ -> failwith "no construction"

(* Falsity from the assertions [atoms] by a certificate that adds the nodes
   [added], whose further atoms are the positions [extra], numbered after
   the assertions, and whose steps are given, in the context of the
   assertions' variables and [also]; the theorem rests only on the
   assertions, at I. *)
let replayed ?(signature = signature) ?(also = []) what quotation atoms certificate =
  let positions = List.map (Smt_terms.quote quotation) atoms in
  let context = List.sort_uniq alpha_compare (also @ List.concat_map free_variables atoms) in
  let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context ~bound:World.intuitionistic
      quotation ~assertions:(List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms)
      certificate in
  check (what ^ ": the conclusion is falsity") (alpha_equal (conclusion theorem) Syntax.falsity_term);
  check (what ^ ": the hypotheses are assertions")
    (List.for_all (fun h -> List.exists (alpha_equal h) atoms) (hypotheses theorem));
  check (what ^ ": the grade is I") (World.leq (grade theorem) World.intuitionistic)

let refuted ?signature ?(added = []) ?also what quotation atoms extra steps =
  replayed ?signature ?also what quotation atoms
    (Basic.Refutation (added, List.map (fun p -> Some (number p)) extra, no_blast, steps))

(* The positive and negative literals of a variable. *)
let positive v = Engine.Positive (number v) and negative v = Engine.Negative (number v)

(* The branches of a constructor split with no fields, one for each
   constructor in order. *)
let rec nullary = function
  | [] -> Basic.Covered
  | refutation :: rest -> Basic.Branch ([], refutation, nullary rest)

(* The refutation of a case [x = c] of a split of [x], against the
   assertion numbered [place] that denies the quoted equation [x = c] at
   [equation], the definition at [denial], after [inputs] units, the
   split's equation numbered [used] among them, whose construction is at
   [construction] and the quoted constructor at [constructor]: congruence
   gives the quoted equation from the split's, against the definitional
   clause of its denial. *)
let refute_case ~inputs ~used ~construction ~place ~equation ~constructor ~denial =
  Basic.Refutation ([], [Some (number equation)], no_blast,
    [LRAT.Lemma (number inputs, [negative used; positive inputs],
                 Basic.Congruence [Proof.Given (number 0); Proof.Congruent (number construction, number constructor, []);
                                   Proof.Transitive (number 0, number 1)]);
     LRAT.Lemma (number (inputs + 1), [negative place; negative inputs],
                 Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number denial, number 0)));
     LRAT.Add (number (inputs + 2), [], List.map number [used; inputs; place; inputs + 1])])

(* The denials [¬(x = c)] of a value [x] for each constructor [c] of its
   datatype in order, quoted, with the split of [x] that refutes them, the
   branch for [c] by [refute_case] after the [extra] further assertions,
   each split equation one more; [inner] wraps each branch's refutation. *)
let denials ?(extra = []) ?(splits = 1) ?(inner = Fun.id) quotation x constructors =
  let equations = List.map (fun c -> Syntax.make_equation (x, c)) constructors in
  let atoms = List.map Syntax.make_negation equations @ extra in
  let denied = List.map (Smt_terms.quote quotation) atoms in
  let equated = List.map (Smt_terms.quote quotation) equations in
  let value = Smt_terms.quote quotation x in
  let size = Smt_terms.size quotation in
  let inputs = List.length atoms + splits in
  let used = List.length atoms in
  atoms, Basic.Cases (number value, nullary (List.mapi (fun place equation ->
      inner
        (refute_case ~inputs ~used ~construction:size ~place ~equation
           ~constructor:(argument quotation equation 1) ~denial:(List.nth denied place))) equated))

(* [data colour = Red | Green | Blue], declared in the fixture's builder
   when first needed: three constructors without fields. *)
let colours = lazy (
  let sort name constructors = {Datatype_spec.name = Ident.of_string name; constructors} in
  let constructor name = {Datatype_spec.name = Ident.of_string name; arguments = []} in
  let group = Fixture.Package.define_group Fixture.environment
      {Datatype_spec.parameters = [];
       sorts = [sort "colour" [constructor "Red"; constructor "Green"; constructor "Blue"]]} in
  match group.datatypes with
  | [colour] -> List.map (fun (c : Datatype.constructor) -> c.constant) colour.constructors
  | _ -> failwith "a palette declares one sort")

(* The definitional clause [¬n; ¬a] of a negation node [n = ¬a], with
   [n] and [a] the variables given. *)
let negation identifier position n a =
  LRAT.Lemma (number identifier, [Engine.Negative (number n); Engine.Negative (number a)],
              Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number position, number 0)))
let lemma identifier literals leaf = LRAT.Lemma (number identifier, literals, Basic.Datatype leaf)
let add identifier hints = LRAT.Add (number identifier, [], List.map number hints)

(* [data tree α = Node α (forest α) and forest α = Bare | Grow (tree α)
   (forest α)], declared in the fixture's builder when first needed, with
   its constructors at their declared types over [α]. Each sort's own
   induction treats the other sort as a field, so a cycle between them
   crosses instances, and only the group's joint induction reaches it. *)
let grove = lazy (
  let alpha = make_type_variable "α" in
  let sort name constructors = {Datatype_spec.name = Ident.of_string name; constructors} in
  let constructor name arguments = {Datatype_spec.name = Ident.of_string name; arguments} in
  let group = Fixture.Package.define_group Fixture.environment
      {Datatype_spec.parameters = ["α"];
       sorts = [sort "tree" [constructor "Node" [Datatype_spec.Field alpha; Datatype_spec.Rec 1]];
                sort "forest" [constructor "Bare" [];
                               constructor "Grow" [Datatype_spec.Rec 0; Datatype_spec.Rec 1]]]} in
  let constant (datatype : Datatype.t) at = (List.nth datatype.constructors at : Datatype.constructor).constant in
  match group.datatypes with
  | [tree; forest] -> constant tree 0, constant forest 0, constant forest 1
  | _ -> failwith "a grove declares two sorts")

(* [data bin = Tip | Fork (bin × bin)], declared in the fixture's builder
   with its subterm relation when first needed: a datatype nested in a
   product, which has no registered interface, so its nesting has no
   membership at constructors. Its constructor [Fork] and the pair. *)
let bin = lazy (
  let module Tuple = (val Fixture.bootstrap.tuple) in
  let hole = make_type_variable "ρ" in
  let name = Ident.of_string "bin" in
  let declared = List.hd (Fixture.Package.define_types Fixture.environment
      {Datatype_spec.parameters = [];
       sorts = [{name; constructors = [{Datatype_spec.name = Ident.of_string "Tip"; arguments = []};
                                       {name = Ident.of_string "Fork";
                                        arguments = [Datatype_spec.Nested {body = Tuple.product_type hole hole; hole;
                                                                           sort = 0}]}]}]}) in
  let fact name = try Some (Fixture.fact name) with Failure _ | Not_found -> None in
  ignore (Subterm.define Fixture.environment ~fact ~datatype:name declared);
  let fork = (List.nth declared.constructors 1 : Datatype.constructor).constant in
  fork, Tuple.mk_pair)

(* Whether a position denotes its own term. *)
let denotes quotation position =
  alpha_equal (Smt_terms.denote quotation (Smt_terms.term quotation) (node quotation position))
    (Smt_terms.term quotation position)

let () =
  run "a recursive instance is one datatype sort, numbered before its fields" (fun () ->
      let quotation = quoting () in
      let cons = Smt_terms.quote quotation (parse "(x : α) # (l : list α)") in
      let nil = Smt_terms.quote quotation (parse "([] : list α)") in
      check "a full application of a constructor is Constructor"
        (match operator quotation cons with Operator.Constructor _ -> true | _ -> false);
      check "a constant constructor is Constructor"
        (match operator quotation nil with Operator.Constructor _ -> true | _ -> false);
      check "both have the datatype sort of the instance"
        (match sort quotation cons with Sort.Datatype _ -> sort quotation nil = sort quotation cons | _ -> false);
      check "the recursive field has the same sort" (sort quotation (argument quotation cons 1) = sort quotation cons);
      check "the element field is uninterpreted"
        (match sort quotation (argument quotation cons 0) with Sort.Uninterpreted _ -> true | _ -> false);
      check "the instance's constructors are numbered in declared order"
        (match operator quotation nil, operator quotation cons with
         | Operator.Constructor c, Operator.Constructor d ->
             Graded_rational.natural_index d = Option.map succ (Graded_rational.natural_index c)
         | _ -> false);
      check "each constructor position denotes its term" (denotes quotation cons && denotes quotation nil);
      check "the instance is found by its datatype number"
        (match sort quotation cons with
         | Sort.Datatype k ->
             Option.is_some (Smt_terms.datatype quotation (Option.get (Graded_rational.natural_index k)))
         | _ -> false));
  run "instances are numbered apart, their constructors after every earlier instance's" (fun () ->
      let quotation = quoting () in
      let generic = Smt_terms.quote quotation (parse "([] : list α)") in
      let boolean = Smt_terms.quote quotation (parse "([] : list bool)") in
      check "two instances have two sorts" (sort quotation generic <> sort quotation boolean);
      check "the later instance's constructors come after the earlier's"
        (match operator quotation generic, operator quotation boolean with
         | Operator.Constructor c, Operator.Constructor d ->
             Graded_rational.natural_index d = Option.map (( + ) 2) (Graded_rational.natural_index c)
         | _ -> false));
  run "named fields have selectors, and a field of a datatype sort has its own instance" (fun () ->
      let quotation = quoting () in
      let built = Smt_terms.quote quotation (parse "Bank (a : bool) b c d") in
      let selected = Smt_terms.quote quotation (parse "bit2 (r : bank)") in
      let nested = Smt_terms.quote quotation (parse "Requests (p : bank) q s t") in
      (* The Booleans are a registered datatype too, so each bank field is
         of a datatype sort. *)
      let equation = Smt_terms.quote quotation (parse "bit2 (r : bank) = a") in
      check "a record constructor is Constructor"
        (match operator quotation built with Operator.Constructor _ -> true | _ -> false);
      check "a selector of a named field is Selector over the value"
        (match operator quotation selected with
         | Operator.Selector _ -> argument quotation selected 0 = Smt_terms.quote quotation (parse "(r : bank)")
         | _ -> false);
      check "the selector belongs to the bank instance"
        (match operator quotation selected with
         | Operator.Selector f ->
             (match Smt_terms.selector quotation (Option.get (Graded_rational.natural_index f)) with
              | Some (instance, _) -> Array.length instance.Smt_terms.constructors = 1
              | None -> false)
         | _ -> false);
      check "a field of the record of banks has the bank sort"
        (sort quotation (argument quotation nested 0) = sort quotation built);
      check "constructor and selector positions denote their terms"
        (List.for_all (denotes quotation) [built; selected; nested]);
      let described = (Smt_terms.problem quotation [equation]).SMT.Certificate.Check.datatypes in
      check "the problem describes the two records and the Booleans of the banks' fields"
        (List.sort Int.compare (entries described.Signature.constructor_counts) = [1; 1; 2]);
      check "every field of either record is named, so has a coded selector"
        (let codes = entries described.Signature.field_selectors in
         List.length codes = 8 && List.for_all (fun code -> code > 0) codes);
      check "every field of either record is of a datatype sort"
        (List.for_all (fun code -> code > 0) (entries described.Signature.field_datatypes)));
  run "a tester is the eliminator at prop over truth and falsity branches" (fun () ->
      let quotation = quoting () in
      let value = Smt_terms.quote quotation (parse "(l : list α)") in
      let cons = Smt_terms.quote quotation (parse "(x : α) # (l : list α)") in
      let constructor = match operator quotation cons with
        | Operator.Constructor c -> c
        | _ -> failwith "the cons application is no constructor" in
      let tester = Smt_terms.denote quotation (Smt_terms.term quotation)
          {Table.operator = Operator.Tester constructor; arguments = [number value]; sort = Sort.Boolean} in
      let position = Smt_terms.quote quotation tester in
      check "the denoted tester quotes back to the same tester"
        (operator quotation position = Operator.Tester constructor && argument quotation position 0 = value);
      check "it denotes its term" (denotes quotation position);
      check "an eliminator at prop with two truth branches is no tester"
        (let head, arguments = Syntax.strip_applications tester in
         let both = Syntax.make_applications (head, Syntax.truth_term :: List.tl arguments) in
         match operator quotation (Smt_terms.quote quotation both) with
         | Operator.Tester _ -> false
         | _ -> true));
  run "a case analysis on a type of two constructors without fields is a conditional" (fun () ->
      let quotation = quoting () in
      let position = Smt_terms.quote quotation (parse "if (b : bool) then (x : α) else y") in
      let value = Smt_terms.quote quotation (parse "(b : bool)") in
      check "it is IfThenElse" (operator quotation position = Operator.IfThenElse);
      let condition = argument quotation position 0 in
      check "its condition is the tester of the first constructor at the value"
        (match operator quotation condition with
         | Operator.Tester c ->
             argument quotation condition 0 = value
             && (match Smt_terms.constructor quotation (Option.get (Graded_rational.natural_index c)) with
                 | Some (_, 0) -> true
                 | Some _ | None -> false)
         | _ -> false);
      check "its branches follow in order"
        (argument quotation position 1 = Smt_terms.quote quotation (parse "(x : α)")
         && argument quotation position 2 = Smt_terms.quote quotation (parse "(y : α)"));
      check "it denotes its case analysis" (denotes quotation position);
      check "it has no definitions to assert" (Smt_terms.definitions quotation = []);
      check "a case analysis over truth and falsity stays a tester"
        (match operator quotation (Smt_terms.quote quotation (parse "if (b : bool) then ⊤ else ⊥")) with
         | Operator.Tester _ -> true
         | _ -> false);
      check "a case analysis on a datatype with fields is no conditional"
        (match operator quotation (Smt_terms.quote quotation (parse "case (l : list α) of [] ⇒ (x : α) | z # _ ⇒ z")) with
         | Operator.IfThenElse -> false
         | _ -> true));
  run "a conditional's definitional clauses replay by the cases of its value" (fun () ->
      let analysis = "if (b : bool) then (x : α) else y" in
      let quotation = quoting () in
      let tested = Smt_terms.term quotation (argument quotation (Smt_terms.quote quotation (parse analysis)) 0) in
      (* Each equation is written as the engine writes the equations of a
         conditional's clauses, its smaller position first: the branch. *)
      let first = parse ("¬((x : α) = (" ^ analysis ^ "))") in
      let conditional = Smt_terms.quote quotation (parse analysis) in
      let positions = List.map (Smt_terms.quote quotation) [tested; first] in
      let equation = argument quotation (List.nth positions 1) 0 in
      refuted "the clause ¬c ∨ t = x" quotation [tested; first] [equation]
        [LRAT.Lemma (number 2, [negative 0; positive 2],
                     Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number conditional, number 0)));
         negation 3 (List.nth positions 1) 1 2;
         add 4 [0; 1; 2; 3]];
      let quotation = quoting () in
      let tested = Smt_terms.term quotation (argument quotation (Smt_terms.quote quotation (parse analysis)) 0) in
      let untested = Syntax.make_negation tested and second = parse ("¬((y : α) = (" ^ analysis ^ "))") in
      let conditional = Smt_terms.quote quotation (parse analysis) in
      (* The second clause is the conditional's second only when the table
         holds the equation of the first. *)
      ignore (Smt_terms.quote quotation (parse ("(x : α) = (" ^ analysis ^ ")")));
      let positions = List.map (Smt_terms.quote quotation) [untested; second] in
      let test = argument quotation (List.nth positions 0) 0 and equation = argument quotation (List.nth positions 1) 0 in
      refuted "the clause c ∨ t = y" quotation [untested; second] [test; equation]
        [LRAT.Lemma (number 2, [positive 2; positive 3],
                     Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number conditional, number 1)));
         negation 3 (List.nth positions 0) 0 2;
         negation 4 (List.nth positions 1) 1 3;
         add 5 [0; 1; 3; 4; 2]]);
  run "injectivity and distinctness replay by the registered laws" (fun () ->
      let quotation = quoting () in
      let equation = parse "(x : α) # (l : list α) = y # k" and denied = parse "¬((x : α) = y)" in
      let at = Smt_terms.quote quotation equation and negated = Smt_terms.quote quotation denied in
      let fields = argument quotation negated 0 in
      refuted "an injectivity lemma" quotation [equation; denied] [fields]
        [lemma 2 [negative 0; positive 2]
           (Lemma.Injective (number (argument quotation at 0), number (argument quotation at 1), number 0));
         negation 3 negated 1 2;
         add 4 [0; 2; 1; 3]];
      let quotation = quoting () in
      let clash = parse "(x : α) # (l : list α) = []" in
      let at = Smt_terms.quote quotation clash in
      refuted "a distinctness lemma" quotation [clash] []
        [lemma 1 [negative 0] (Lemma.Clash (number (argument quotation at 0), number (argument quotation at 1)));
         add 2 [0; 1]];
      let quotation = quoting () in
      let clash = parse "True = False" in
      let at = Smt_terms.quote quotation clash in
      refuted "a distinctness lemma of an enumeration" quotation [clash] []
        [lemma 1 [negative 0] (Lemma.Clash (number (argument quotation at 0), number (argument quotation at 1)));
         add 2 [0; 1]]);
  run "testers and selectors replay by the eliminator's equations" (fun () ->
      let quotation = quoting () in
      let cons = Smt_terms.quote quotation (parse "(x : α) # (l : list α)") in
      let nil = Smt_terms.quote quotation (parse "([] : list α)") in
      let own = tester quotation cons cons and other = tester quotation nil cons in
      let denied = Syntax.make_negation own in
      let negated = Smt_terms.quote quotation denied in
      refuted "a true tester lemma" quotation [denied] [Smt_terms.quote quotation own]
        [lemma 1 [positive 1] (Lemma.Test (number (Smt_terms.quote quotation own)));
         negation 2 negated 0 1;
         add 3 [0; 2; 1]];
      refuted "a false tester lemma" quotation [other] []
        [lemma 1 [negative 0] (Lemma.Test (number (Smt_terms.quote quotation other)));
         add 2 [0; 1]];
      let quotation = quoting () in
      let denied = parse "¬(bit2 (Bank (a : bool) b c d) = c)" in
      let negated = Smt_terms.quote quotation denied in
      let equation = argument quotation negated 0 in
      refuted "a selector lemma" quotation [denied] [equation]
        [lemma 1 [positive 1] (Lemma.Project (number (argument quotation equation 0)));
         negation 2 negated 0 1;
         add 3 [0; 2; 1]]);
  run "exhaustiveness and eta replay by the cases law" (fun () ->
      let quotation = quoting () in
      let value = Smt_terms.quote quotation (parse "(l : list α)") in
      let cons = Smt_terms.quote quotation (parse "(x : α) # (l : list α)") in
      let nil = Smt_terms.quote quotation (parse "([] : list α)") in
      let testers = [tester quotation nil value; tester quotation cons value] in
      let denials = List.map Syntax.make_negation testers in
      let negated = List.map (Smt_terms.quote quotation) denials in
      let tested = List.map (Smt_terms.quote quotation) testers in
      refuted "an exhaustiveness lemma" quotation denials tested
        [lemma 2 [positive 2; positive 3] (Lemma.Exhaustive (number value));
         negation 3 (List.nth negated 0) 0 2;
         negation 4 (List.nth negated 1) 1 3;
         add 5 [0; 1; 3; 4; 2]];
      let quotation = quoting () in
      let denied = parse "¬((r : bank) = Bank (bit0 r) (bit1 r) (bit2 r) (bit3 r))" in
      let negated = Smt_terms.quote quotation denied in
      let equation = argument quotation negated 0 in
      refuted "an eta lemma" quotation [denied] [equation]
        [lemma 1 [positive 1]
           (Lemma.Eta (number (argument quotation equation 0), number (argument quotation equation 1)));
         negation 2 negated 0 1;
         add 3 [0; 2; 1]]);
  run "acyclicity replays by the well-foundedness of the subterm relation" (fun () ->
      let quotation = quoting () in
      let loop = parse "(l : list α) = x # l" in
      let at = Smt_terms.quote quotation loop in
      refuted "a cycle of one step" quotation [loop] []
        [lemma 1 [negative 0] (Lemma.Acyclic [Engine.Field (number (argument quotation at 1), number 1)]);
         add 2 [0; 1]];
      let quotation = quoting () in
      let first = parse "(k : list α) = y # l" and second = parse "(l : list α) = x # k" in
      let one = Smt_terms.quote quotation first and other = Smt_terms.quote quotation second in
      refuted "a cycle of two steps" quotation [first; second] []
        [lemma 2 [negative 0; negative 1]
           (Lemma.Acyclic [Engine.Field (number (argument quotation other 1), number 1);
                           Engine.Field (number (argument quotation one 1), number 1)]);
         add 3 [0; 1; 2]]);
  run "acyclicity across the sorts of a group replays by its joint induction" (fun () ->
      let node, bare, grow = Lazy.force grove in
      let signature = Environment.signature Fixture.environment in
      let datatypes = Environment.datatypes Fixture.environment in
      let alpha = make_type_variable "α" in
      let x = make_variable ("x", alpha) and forest = type_of bare in
      let f = make_variable ("f", forest) and g = make_variable ("g", forest) in
      let planted = Syntax.make_applications (node, [x; f]) in
      let t = make_variable ("t", type_of planted) in
      let quotation = quoting ~signature ~datatypes () in
      (* [t = Node x f] and [f = Grow t g]: a tree in its own forest. *)
      let rooted = Syntax.make_equation (t, planted)
      and grown = Syntax.make_equation (f, Syntax.make_applications (grow, [t; g])) in
      let tree_at = Smt_terms.quote quotation rooted and forest_at = Smt_terms.quote quotation grown in
      refuted ~signature "a cycle from a tree through its forest" quotation [rooted; grown] []
        [lemma 2 [negative 0; negative 1]
           (Lemma.Acyclic [Engine.Field (number (argument quotation tree_at 1), number 1);
                           Engine.Field (number (argument quotation forest_at 1), number 0)]);
         add 3 [0; 1; 2]];
      (* [f = Grow (Node x f) g]: a forest whose first tree holds it, a cycle
         whose second source is the first's part itself. *)
      let quotation = quoting ~signature ~datatypes () in
      let held = Syntax.make_equation (f, Syntax.make_applications (grow, [planted; g])) in
      let at = Smt_terms.quote quotation held in
      let construction = argument quotation at 1 in
      refuted ~signature "a cycle from a forest through its first tree" quotation [held] []
        [lemma 1 [negative 0]
           (Lemma.Acyclic [Engine.Field (number construction, number 0);
                           Engine.Field (number (argument quotation construction 0), number 1)]);
         add 2 [0; 1]]);
  run "acyclicity through a nested datatype replays by its subterm relation and the membership of its container"
    (fun () ->
      (* The rose trees of [Data.Tree.Rose], whose children are a list. *)
      let parse text = Parser.parse_term (Theory.syntax theory)
          ~scope:(Namespace.open_namespace (Ident.of_string "Data.Tree.Rose") scope) text in
      let quotation = quoting () in
      (* [t = Node x ts] and [ts = t # rs]: a tree among its own children. *)
      let rooted = parse "(t : rose_tree α) = Node x ts" and listed = parse "(ts : list (rose_tree α)) = t # rs" in
      let tree_at = Smt_terms.quote quotation rooted and list_at = Smt_terms.quote quotation listed in
      refuted "a cycle from a tree through its first child" quotation [rooted; listed] []
        [lemma 2 [negative 0; negative 1]
           (Lemma.Acyclic [Engine.Field (number (argument quotation tree_at 1), number 1);
                           Engine.Field (number (argument quotation list_at 1), number 0)]);
         add 3 [0; 1; 2]];
      (* [ts = a # rs], [rs = t # qs] and [t = Node x ts]: a tree among the
         later children, a step down the list before the step to it. *)
      let quotation = quoting () in
      let atoms = [parse "(ts : list (rose_tree α)) = a # rs"; parse "(rs : list (rose_tree α)) = t # qs";
                   parse "(t : rose_tree α) = Node x ts"] in
      let positions = List.map (Smt_terms.quote quotation) atoms in
      let construction at = number (argument quotation (List.nth positions at) 1) in
      refuted "a cycle from a tree through a later child" quotation atoms []
        [lemma 3 [negative 0; negative 1; negative 2]
           (Lemma.Acyclic [Engine.Field (construction 2, number 1); Engine.Field (construction 0, number 1);
                           Engine.Field (construction 1, number 0)]);
         add 4 [0; 1; 2; 3]]);
  run "an expansion replays by the cases law, its witnesses selecting the value's fields" (fun () ->
      let quotation = quoting () in
      let value = Smt_terms.quote quotation (parse "(l : list α)") in
      let nil = Smt_terms.quote quotation (parse "([] : list α)") in
      let empty = tester quotation nil value in
      let denied = parse "¬((l : list α) = [])" in
      let negated = Smt_terms.quote quotation denied in
      refuted "an expansion without fields" quotation [empty; denied] [argument quotation negated 0]
        [lemma 2 [negative 0; positive 2] (Lemma.Expand (number value, number nil, [], []));
         negation 3 negated 1 2;
         add 4 [0; 1; 2; 3]];
      let quotation = quoting () in
      let element = parse "(a : α)" in
      let inhabitant = Smt_terms.quote quotation element in
      let value = Smt_terms.quote quotation (parse "(l : list α)") in
      let nil = Smt_terms.quote quotation (parse "([] : list α)") in
      (* The constructor after the empty list's is the list constructor. *)
      let cons = match operator quotation nil with
        | Operator.Constructor c -> number (Option.get (Graded_rational.natural_index c) + 1)
        | _ -> failwith "the empty list is no construction" in
      let nonempty = Smt_terms.denote quotation (Smt_terms.term quotation)
          {Table.operator = Operator.Tester cons; arguments = [number value]; sort = Sort.Boolean} in
      let empty = parse "(l : list α) = []" in
      List.iter (fun atom -> ignore (Smt_terms.quote quotation atom)) [nonempty; empty];
      (* The witnesses [x₁ : α] and [x₂ : list α], the application
         [e = x₁ # x₂], and the equations [l = e] and [e = []], added after
         the quoted nodes, the assertions' among them. *)
      let size = Smt_terms.size quotation in
      let fresh k at = {Table.operator = Operator.Constant (number (1000 + k)); arguments = [];
                        sort = sort quotation at} in
      let first = size and second = size + 1 and built = size + 2 and expanded = size + 3 and clash = size + 4 in
      let added =
        [fresh 0 inhabitant; fresh 1 value;
         {Table.operator = Operator.Constructor cons; arguments = [number first; number second];
          sort = sort quotation value};
         {Table.operator = Operator.Equal; arguments = [number value; number built]; sort = Sort.Boolean};
         {Table.operator = Operator.Equal; arguments = [number built; number nil]; sort = Sort.Boolean}] in
      refuted "an expansion with fields" quotation ~added ~also:[element] [nonempty; empty]
        [expanded; clash]
        [lemma 2 [negative 0; positive 2]
           (Lemma.Expand (number value, number built, [number first; number second],
                          [number inhabitant; number value]));
         LRAT.Lemma (number 3, [negative 2; negative 1; positive 3],
                     Basic.Congruence [Proof.Given (number 0); Proof.Given (number 1); Proof.Symmetric (number 0);
                                       Proof.Transitive (number 2, number 1)]);
         lemma 4 [negative 3] (Lemma.Clash (number built, number nil));
         add 5 [0; 1; 2; 3; 4]]);
  run "the engine refutes datatype problems, withholding no lemma" (fun () ->
      let search what atoms =
        let quotation = quoting () in
        let atoms = List.map parse atoms in
        let positions = List.map (Smt_terms.quote quotation) atoms in
        let outcome, refused = Solver_control.unbudgeted (fun () ->
            SMT.Engine.search_problem_with_refusals (Smt_terms.problem quotation positions) SMT.Engine.defaults) in
        check_eq (what ^ ": the lemmas withheld as refused by the checker's test") ~show:string_of_int 0
          (Option.get (Graded_rational.natural_index refused));
        match outcome with
        | Basic.Refuted certificate -> replayed what quotation atoms certificate
        | Basic.Model _ | Basic.Unknown _ -> failwith (what ^ ": the engine refuted nothing") in
      search "injectivity" ["(x : α) # (l : list α) = y # k"; "¬((x : α) = y)"];
      search "distinctness" ["(x : α) # (l : list α) = []"];
      search "a selector" ["¬(bit2 (Bank (a : bool) b c d) = c)"];
      search "eta" ["¬((r : bank) = Bank (bit0 r) (bit1 r) (bit2 r) (bit3 r))"];
      search "a cycle of one step" ["(l : list α) = x # l"];
      search "a cycle of two steps" ["(k : list α) = y # l"; "(l : list α) = x # k"];
      search "the cases of a truth value" ["¬((x : bool) = True)"; "¬((x : bool) = False)"]);
  run "the gate passes every datatype lemma" (fun () ->
      let quotation = quoting () in
      let gate leaf = Certificate_replay.unsupported quotation
          (Basic.Refutation ([], [], no_blast, [lemma 1 [] leaf])) in
      check "an acyclicity lemma through a read has a replayer"
        (gate (Lemma.Acyclic [Engine.Field (number 0, number 0); Engine.Read (number 0)]) = None);
      check "an acyclicity lemma over fields has a replayer"
        (gate (Lemma.Acyclic [Engine.Field (number 0, number 0)]) = None);
      check "an expansion has a replayer" (gate (Lemma.Expand (number 0, number 0, [], [])) = None);
      check "a tester lemma has a replayer" (gate (Lemma.Test (number 0)) = None));
  run "the gate classifies the acyclicity lemmas that replay does not cover" (fun () ->
      let quotation = quoting () in
      let gate path = Certificate_replay.unsupported quotation
          (Basic.Refutation ([], [], no_blast, [lemma 1 [] (Lemma.Acyclic path)])) in
      let field text k = Engine.Field (number (Smt_terms.quote quotation (parse text)), number k) in
      check "a cycle through instances at two types crosses instances"
        (gate [field "(x : α) # (l : list α)" 1; field "(y : β) # (m : list β)" 1]
         = Some (Certificate_replay.Gap Certificate_replay.Cycle_across_instances));
      check "a cycle through a datatype without recursive fields has no subterm relation"
        (gate [field "Bank (a : bool) b c d" 0]
         = Some (Certificate_replay.Gap Certificate_replay.Cycle_without_subterm_relation));
      check "a cycle through one recursive instance has a replayer"
        (gate [field "(x : α) # (l : list α)" 1] = None);
      let node, bare, grow = Lazy.force grove in
      let quotation = quoting ~signature:(Environment.signature Fixture.environment)
          ~datatypes:(Environment.datatypes Fixture.environment) () in
      let gate path = Certificate_replay.unsupported quotation
          (Basic.Refutation ([], [], no_blast, [lemma 1 [] (Lemma.Acyclic path)])) in
      (* The tree [Node a w] and the forest [Grow u v], over [α] or [β]. *)
      let at ty = [ty, to_type_variable (make_type_variable "α")] in
      let planted ty =
        let forest = type_of (instantiate (at ty) bare) in
        Syntax.make_applications (instantiate (at ty) node, [make_variable ("a", ty); make_variable ("w", forest)]) in
      let grown ty = Syntax.make_applications (instantiate (at ty) grow,
                                               [make_variable ("u", type_of (planted ty)); instantiate (at ty) bare]) in
      let field term k = Engine.Field (number (Smt_terms.quote quotation term), number k) in
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      check "a cycle through the sorts of one group at one instance has a replayer"
        (gate [field (planted alpha) 1; field (grown alpha) 0] = None);
      check "a cycle through the sorts of one group at two instances crosses instances"
        (gate [field (planted alpha) 1; field (grown beta) 0]
         = Some (Certificate_replay.Gap Certificate_replay.Cycle_across_instances));
      let fork, pair = Lazy.force bin in
      let quotation = quoting ~signature:(Environment.signature Fixture.environment)
          ~datatypes:(Environment.datatypes Fixture.environment) () in
      let gate path = Certificate_replay.unsupported quotation
          (Basic.Refutation ([], [], no_blast, [lemma 1 [] (Lemma.Acyclic path)])) in
      let field term k = Engine.Field (number (Smt_terms.quote quotation term), number k) in
      let tree = snd (Syntax.destruct_function_type (type_of fork)) in
      let p = make_variable ("p", fst (Syntax.destruct_function_type (type_of fork))) in
      let a = make_variable ("a", tree) and b = make_variable ("b", tree) in
      check "a cycle through a nested container without membership equations is a gap"
        (gate [field (make_application (fork, p)) 0; field (pair a b) 0]
         = Some (Certificate_replay.Gap Certificate_replay.Cycle_without_membership_equations));
      let parse text = Parser.parse_term (Theory.syntax theory)
          ~scope:(Namespace.open_namespace (Ident.of_string "Data.Tree.Rose") scope) text in
      let quotation = quoting () in
      let gate path = Certificate_replay.unsupported quotation
          (Basic.Refutation ([], [], no_blast, [lemma 1 [] (Lemma.Acyclic path)])) in
      let field text k = Engine.Field (number (Smt_terms.quote quotation (parse text)), number k) in
      check "a cycle through a rose tree's list of children has a replayer"
        (gate [field "Node (x : α) ts" 1; field "(t : rose_tree α) # rs" 0] = None));
  run "without the registry datatypes stay uninterpreted" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let cons = Smt_terms.quote quotation (parse "(x : α) # (l : list α)") in
      check "a constructor application is an uninterpreted function"
        (match operator quotation cons with Operator.Function _ -> true | _ -> false));
  run "a split replays each case of a datatype under its equation" (fun () ->
      let quotation = quoting () in
      let x = parse "(x : bool)" in
      let atoms, split = denials quotation x [parse "True"; parse "False"] in
      replayed "the Booleans' two cases" quotation atoms split;
      let constants = Lazy.force colours in
      let signature = Environment.signature Fixture.environment in
      let datatypes = Environment.datatypes Fixture.environment in
      let quotation = quoting ~signature ~datatypes () in
      let colour = make_variable ("x", type_of (List.hd constants)) in
      let atoms, split = denials quotation colour constants in
      replayed ~signature "three constructors' cases" quotation atoms split;
      check "a split's leaves are counted over its branches"
        (Certificate_replay.leaf_counts split = ["Congruence", 3; "Rewrite", 3]));
  run "a split nests within a branch, over the nodes the branch appends" (fun () ->
      let quotation = quoting () in
      let z = parse "(z : bool)" in
      let reflexive = Syntax.make_equation (z, z) in
      ignore (Smt_terms.quote quotation reflexive);
      let at = Smt_terms.quote quotation z in
      (* Each case of [x] splits [z] after its own two nodes, and refutes
         both of [z]'s cases by [x]'s. *)
      let inner refutation = Basic.Cases (number at, nullary [refutation; refutation]) in
      let atoms, split = denials ~extra:[reflexive] ~splits:2 ~inner quotation (parse "(x : bool)")
          [parse "True"; parse "False"] in
      replayed "a split of z in each case of x" quotation atoms split);
  run "a field of a split's construction is a fresh variable, which a nested split reads" (fun () ->
      let quotation = quoting () in
      let p = parse "(p : prop)" in
      let atoms = [p; Syntax.make_negation p] in
      let positions = List.map (Smt_terms.quote quotation) atoms in
      let bank = Smt_terms.quote quotation (parse "(r : bank)") in
      let size = Smt_terms.size quotation in
      (* [p] and [¬p] after [r = Bank y0 y1 y2 y3] and a case of [y0]. *)
      let contradiction = Basic.Refutation ([], [], no_blast,
          [LRAT.Lemma (number 4, [negative 1; negative 0],
                       Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (List.nth positions 1), number 0)));
           LRAT.Add (number 5, [], [number 0; number 1; number 4])]) in
      let fields = List.init 4 (fun j -> number (100 + j)) in
      let split = Basic.Cases (number bank,
          Basic.Branch (fields, Basic.Cases (number size, nullary [contradiction; contradiction]), Basic.Covered)) in
      replayed "a split of a bank's first field" quotation atoms split);
  run "an uncovered split is refused by the checker, and a split's leaves are gated" (fun () ->
      let quotation = quoting () in
      let atoms, split = denials quotation (parse "(x : bool)") [parse "True"; parse "False"] in
      let first = match split with
        | Basic.Cases (k, Basic.Branch (fields, refutation, _)) ->
            Basic.Cases (k, Basic.Branch (fields, refutation, Basic.Covered))
        | _ -> failwith "a split" in
      let positions = List.map (Smt_terms.quote quotation) atoms in
      let assertions = List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms in
      check "a split without the case False is refused"
        (match Certificate_replay.replay ~control:(control ()) ~signature ~context:(List.concat_map free_variables atoms)
                 ~bound:World.intuitionistic quotation ~assertions first with
         | _ -> false
         | exception Refusal.Refused _ -> true);
      (* An acyclicity lemma with a read after a read, which replay does not
         cover. *)
      let unread = Basic.Refutation ([], [], no_blast,
          [LRAT.Lemma (number 0, [], Basic.Datatype (SMT.Datatypes.Certificate.Acyclic
                                                       [Engine.Field (number 0, number 0); Engine.Read (number 0);
                                                        Engine.Read (number 0)]))]) in
      let gated = match split with
        | Basic.Cases (k, _) -> Basic.Cases (k, nullary [unread; unread])
        | _ -> failwith "a split" in
      check "a leaf without a replayer within a split is its gap"
        (Certificate_replay.unsupported quotation gated
         = Some (Certificate_replay.Gap Certificate_replay.Read_out_of_order)));
  run "chaining passes through a split, case by case" (fun () ->
      let quotation = quoting () in
      let atoms, split = denials quotation (parse "(x : bool)") [parse "True"; parse "False"] in
      let positions = List.map (Smt_terms.quote quotation) atoms in
      let assertions = List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms in
      let session = Certificate_replay.prepare ~control:(control ()) ~signature
          ~context:(List.concat_map free_variables atoms) ~bound:World.intuitionistic quotation ~assertions split in
      let goal = parse "(x : bool) = False" in
      match Certificate_replay.chain ~decide:(fun _ -> None) ~denial:(List.nth atoms 1) session goal with
      | Ok theorem ->
          check "the chained conclusion is the goal" (alpha_equal (conclusion theorem) goal);
          check "it rests on the other denial alone"
            (List.for_all (alpha_equal (List.hd atoms)) (hypotheses theorem));
          check "its grade is I" (World.leq (grade theorem) World.intuitionistic)
      | Error reason -> check ("chaining through the split stopped where " ^ reason) false);
  finish ()
