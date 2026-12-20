(** Arrays quote through an admitted arrays descriptor: a complete store of
    its update is a [Store], an application of a term of its carrier a
    [Select], and its constant role, or, without one, an abstraction that
    ignores its binder a [ConstantArray]; each position the certificate could add
    denotes its kernel term. The read lemmas replay to falsity from exactly
    the assertions, by the descriptor's source laws or by beta-reduction,
    under the guard as the source states it. A cycle through a read of an
    array field of a datatype replays by the datatype's subterm relation. *)
open Graded
open Kernel
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Basic = SMT.Certificate.Basic
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Proof = Engine.Logic.Congruence.Proof

module Fixture = Fixture.Make (struct let theories =
    ["Data.Boolean.Basic"; "Data.Boolean.Equality"; "Function.Basic"; "Function.Update"] end)
let theory = Fixture.theory
let signature = Theory.signature theory
let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
    (Theory.scope theory) ["Data.Boolean.Basic"; "Data.Boolean.Equality"; "Function.Update"]
let parse text = Parser.parse_term (Theory.syntax theory) ~scope text
let control () = Search_control.start {Search_control.default with max_steps = 100_000}
let number = Graded_rational.natural_of_small
let fact name = Fixture.fact name

(* An arrays interface over the carrier [actual], in [signature], with the
   source update laws and, unless [plain], the constant role bound, as an
   interface binds it, at the source carrier; its generic procedure is a
   closed placeholder, since proof authority comes from the role laws
   alone. *)
let descriptor_at ?(signature = signature) ?(plain = false) actual =
  let p = make_variable ("p", prop_type) and c = make_variable ("c", prop_type) in
  let checker = make_abstraction (p, make_abstraction (c, p)) and interpretation = make_abstraction (p, p) in
  let soundness =
    let expected = Syntax.make_iterated_forall ([p; c], Syntax.make_implication
        (Syntax.make_applications (checker, [p; c]), make_application (interpretation, p))) in
    let theorem = Logic.generalise_list [p; c] (Logic.discharge p (Conversion.assumption p)) in
    equality_modus_ponens (Conversion.sym (Conversion.beta_normalise_conversion expected)) theorem in
  let same = fact "Function.Update.update_same" in
  let carrier =
    let read = Syntax.left_side (conclusion (Logic.specialise_all same)) in
    let _, arguments = Syntax.strip_applications read in
    type_of (List.nth arguments (List.length arguments - 4)) in
  let entry = Reflection_registry.entry signature ~name:(Ident.of_string "Fixture.arrays") ~handler:"arrays"
      ~carrier ~checker ~interpretation ~soundness
      ~terms:(("update", make_constant signature ("Function.Update.update", []))
              :: if plain then [] else ["constant", make_constant_at_type signature ("Function.Basic.constant",
                  Syntax.make_function_type (snd (Syntax.destruct_function_type carrier), carrier))])
      ~facts:(["read_same", same; "read_other", fact "Function.Update.update_other"]
              @ if plain then [] else ["read_constant", fact "Function.Basic.constant_apply"]) () in
  let instantiation = Matching.match_type carrier actual [] in
  Array_solver.create ~instantiation ~control:(control ()) ~signature entry

let descriptor = descriptor_at (type_of (parse "(f : bool → α)"))
let nested = descriptor_at (type_of (parse "(m : bool → bool → α)"))
let plain = descriptor_at ~plain:true (type_of (parse "(f : bool → α)"))

let quoting ?(descriptor = descriptor) () = Smt_terms.create ~control:(control ()) ~signature ~arrays:[descriptor] ()

let node = Smt_terms.node
let argument quotation position k =
  Option.get (Graded_rational.natural_index (List.nth (node quotation position).Table.arguments k))

(* The bit-blasting telescope of a refutation that blasts nothing. *)
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}

(* Falsity from the single assertion [¬e] of an equation [e], by the read
   lemma [leaf] on the clause [e] and the definitional clause of the
   negation: the variables are the assertion and then [e]. *)
let refute_negated_equation ?descriptor leaf_of text =
  let atom = parse text in
  let quotation = quoting ?descriptor () in
  let position = Smt_terms.quote quotation atom in
  let equation = argument quotation position 0 in
  let certificate = Basic.Refutation ([], [Some (number equation)], no_blast,
    [LRAT.Lemma (number 1, [Engine.Positive (number 1)], Basic.Array (leaf_of quotation equation));
     LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Negative (number 1)],
              Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number position, number 0)));
     LRAT.Add (number 3, [], [number 0; number 2; number 1])]) in
  let context = List.sort_uniq alpha_compare (free_variables atom) in
  let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
      ~bound:World.intuitionistic quotation ~assertions:[position, Conversion.assumption atom] certificate in
  check (text ^ ": the conclusion is falsity") (alpha_equal (conclusion theorem) Syntax.falsity_term);
  check (text ^ ": the hypothesis is the assertion")
    (List.for_all (alpha_equal atom) (hypotheses theorem) && hypotheses theorem <> []);
  check (text ^ ": the grade is I") (World.leq (grade theorem) World.intuitionistic)

(* The read node on the left of an equation node, and its array. *)
let read_of quotation equation = argument quotation equation 0
let array_of quotation read = argument quotation read 0

let () =
  run "stores, reads and constant arrays quote to array nodes at the carrier's sort" (fun () ->
      let quotation = quoting () in
      let store = Smt_terms.quote quotation (parse "(f : bool → α)(i := v)") in
      let read = Smt_terms.quote quotation (parse "(f : bool → α)(i := v) j") in
      let role = Smt_terms.quote quotation (parse "(Function.Basic.constant : α → bool → α) v") in
      let shadowed = Smt_terms.quote quotation (parse "(λx : bool. (v : α))") in
      let uninterpreted = Smt_terms.quote quotation (parse "(h : α → α) v") in
      let without_role = quoting ~descriptor:plain () in
      let abstraction = Smt_terms.quote without_role (parse "(λx : bool. (v : α))") in
      let mentions = Smt_terms.quote without_role (parse "(λx : bool. (g : bool → α) x)") in
      let array_sort = (node quotation store).Table.sort in
      check "a store is Store over its array, index and entry"
        ((node quotation store).Table.operator = Operator.Store && List.length (node quotation store).Table.arguments = 3);
      check "the store has an array sort" (match array_sort with Sort.ArraySort _ -> true | _ -> false);
      check "its array has the same sort" ((node quotation (argument quotation store 0)).Table.sort = array_sort);
      check "a read is Select" ((node quotation read).Table.operator = Operator.Select);
      check "the constant role is ConstantArray"
        (match (node quotation role).Table.operator with Operator.ConstantArray _ -> true | _ -> false);
      check "beside a constant role an abstraction is opaque, so that a constant array has one term"
        (match (node quotation shadowed).Table.operator with Operator.Constant _ -> true | _ -> false);
      check "without a constant role an abstraction ignoring its binder is ConstantArray"
        (match (node without_role abstraction).Table.operator with Operator.ConstantArray _ -> true | _ -> false);
      check "an abstraction mentioning its binder is opaque"
        (match (node without_role mentions).Table.operator with Operator.Constant _ -> true | _ -> false);
      check "an application at no array carrier is an uninterpreted function"
        (match (node quotation uninterpreted).Table.operator with Operator.Function _ -> true | _ -> false);
      check "the descriptor is found for the carrier"
        (Option.is_some (Smt_terms.array quotation (type_of (parse "(f : bool → α)"))));
      let denotes quotation position =
        let term = Smt_terms.term quotation in
        check (Printf.sprintf "position %d denotes its term" position)
          (alpha_equal (Smt_terms.denote quotation term (node quotation position)) (term position)) in
      List.iter (denotes quotation) [store; read; role];
      denotes without_role abstraction);
  run "a read of an array of arrays is a read of a read" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature ~arrays:[descriptor; nested] () in
      let read = Smt_terms.quote quotation (parse "(m : bool → bool → α) i j") in
      let inner = argument quotation read 0 in
      check "the outer application is Select" ((node quotation read).Table.operator = Operator.Select);
      check "its array, the inner application, is Select too" ((node quotation inner).Table.operator = Operator.Select);
      check "the inner read has the element array's sort"
        (match (node quotation inner).Table.sort with Sort.ArraySort _ -> true | _ -> false));
  run "without descriptors arrays stay uninterpreted" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let read = Smt_terms.quote quotation (parse "(f : bool → α)(i := v) j") in
      check "the read is an uninterpreted function"
        (match (node quotation read).Table.operator with Operator.Function _ -> true | _ -> false));
  run "read lemmas replay by the source laws and beta-reduction" (fun () ->
      refute_negated_equation (fun quotation equation ->
          Engine.ReadSame (number (array_of quotation (read_of quotation equation))))
        "¬((f : bool → α)(i := v) i = v)";
      refute_negated_equation (fun quotation equation ->
          Engine.ReadConstant (number (array_of quotation (read_of quotation equation)),
                          number (argument quotation (read_of quotation equation) 1)))
        "¬((Function.Basic.constant : α → bool → α) v j = v)";
      refute_negated_equation ~descriptor:plain (fun quotation equation ->
          Engine.ReadConstant (number (array_of quotation (read_of quotation equation)),
                          number (argument quotation (read_of quotation equation) 1)))
        "¬((λx : bool. (v : α)) j = v)");
  run "a guarded read lemma takes the guard in either orientation" (fun () ->
      let atoms = List.map parse ["¬((i : bool) = j)"; "¬((f : bool → α)(i := v) j = f j)"] in
      let quotation = quoting () in
      let positions = List.map (Smt_terms.quote quotation) atoms in
      let guard = argument quotation (List.nth positions 0) 0
      and equation = argument quotation (List.nth positions 1) 0 in
      let read = read_of quotation equation in
      let certificate = Basic.Refutation ([], [Some (number guard); Some (number equation)], no_blast,
        [LRAT.Lemma (number 2, [Engine.Positive (number 2); Engine.Positive (number 3)],
                  Basic.Array (Engine.ReadOther (number (array_of quotation read), number (argument quotation read 1))));
         LRAT.Lemma (number 3, [Engine.Negative (number 0); Engine.Negative (number 2)],
                  Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (List.nth positions 0), number 0)));
         LRAT.Lemma (number 4, [Engine.Negative (number 1); Engine.Negative (number 3)],
                  Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (List.nth positions 1), number 0)));
         LRAT.Add (number 5, [], [number 0; number 1; number 3; number 4; number 2])]) in
      let context = List.sort_uniq alpha_compare (List.concat_map free_variables atoms) in
      let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context
          ~bound:World.intuitionistic quotation
          ~assertions:(List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms)
          certificate in
      check "the conclusion is falsity" (alpha_equal (conclusion theorem) Syntax.falsity_term);
      check "the hypotheses are the assertions"
        (List.for_all (fun h -> List.exists (alpha_equal h) atoms) (hypotheses theorem)));
  run "an extensionality lemma replays at C by its declared index witness" (fun () ->
      (* [s = g(i := g i)] differs from [g] at no index: at a fresh [k],
         [s k = g k] by the read over the store when [i ≠ k], and by the
         read at [i] and congruence when [i = k]. *)
      let quotation = quoting () in
      let denied = parse "¬((g : bool → α)(i := g i) = g)" in
      let negated = Smt_terms.quote quotation denied in
      let equation = argument quotation negated 0 in
      let store = argument quotation equation 0 and array = argument quotation equation 1 in
      let index = Smt_terms.quote quotation (parse "(i : bool)") in
      let own = Smt_terms.quote quotation (parse "(g : bool → α)(i := g i) i = g i") in
      let read = argument quotation own 0 and entry = argument quotation own 1 in
      let size = Smt_terms.size quotation in
      let k = size and stored = size + 1 and plain = size + 2 and reads = size + 3 and indices = size + 4 in
      let select a j = {Table.operator = Operator.Select; arguments = [number a; number j];
                        sort = (node quotation entry).Table.sort} in
      let equal x y = {Table.operator = Operator.Equal; arguments = [number x; number y]; sort = Sort.Boolean} in
      let added = [{Table.operator = Operator.Constant (number 1000); arguments = [];
                    sort = (node quotation index).Table.sort};
                   select store k; select array k; equal stored plain; equal index k] in
      let p v = Engine.Positive (number v) and n v = Engine.Negative (number v) in
      let certificate = Basic.Refutation (added,
          [Some (number equation); Some (number reads); Some (number indices); Some (number own)], no_blast,
        [LRAT.Lemma (number 1, [n 0; n 1],
                     Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number negated, number 0)));
         LRAT.Lemma (number 2, [p 1; n 2],
                     Basic.Array (Engine.Extensional (number store, number array, number k, number index)));
         LRAT.Lemma (number 3, [p 3; p 2], Basic.Array (Engine.ReadOther (number store, number k)));
         LRAT.Lemma (number 4, [p 4], Basic.Array (Engine.ReadSame (number store)));
         LRAT.Lemma (number 5, [n 3; n 4; p 2],
                     Basic.Congruence [Proof.Given (number 0); Proof.Given (number 1); Proof.Reflexive (number store);
                                       Proof.Symmetric (number 0);
                                       Proof.Congruent (number stored, number read, [number 2; number 3]);
                                       Proof.Transitive (number 4, number 1); Proof.Reflexive (number array);
                                       Proof.Congruent (number entry, number plain, [number 6; number 0]);
                                       Proof.Transitive (number 5, number 7)]);
         LRAT.Add (number 6, [], [number 0; number 1; number 2; number 3; number 4; number 5])]) in
      let context = List.sort_uniq alpha_compare (free_variables denied) in
      let replayed bound = Certificate_replay.replay ~control:(control ()) ~signature ~context ~bound quotation
          ~assertions:[negated, Conversion.assumption denied] certificate in
      let theorem = replayed World.classical in
      check "the conclusion is falsity" (alpha_equal (conclusion theorem) Syntax.falsity_term);
      check "the hypothesis is the assertion"
        (List.for_all (alpha_equal denied) (hypotheses theorem) && hypotheses theorem <> []);
      check "the grade is C, the reductio of the witness's evidence"
        (World.leq (grade theorem) World.classical && not (World.leq (grade theorem) World.intuitionistic));
      check "the gate refuses it below C"
        (match Certificate_replay.unsupported ~bound:World.intuitionistic quotation certificate with
         | Some (Certificate_replay.Grade {world; _} as refusal) ->
             World.equal world World.classical
             && Certificate_replay.reason refusal
                = "an array extensionality lemma is classical, and the goal's grade does not admit C"
         | Some _ | None -> false);
      refused_with "and so does replay"
        "smt: an array extensionality lemma is classical, and the goal's grade does not admit C"
        (fun () -> replayed World.intuitionistic));
  run "an acyclicity lemma through a function-space field replays by the subterm relation" (fun () ->
      (* [data tree = Leaf | Node tree (bool → tree)], declared with its
         subterm relation: the subterms of [Node t f] are [t] and every
         value of [f]. *)
      let bool = type_of (parse "(b : bool)") and hole = make_type_variable "ρ" in
      let constructor name arguments = {Datatype_spec.name = Ident.of_string name; arguments} in
      let spec = {Datatype_spec.parameters = []; sorts = [{Datatype_spec.name = Ident.of_string "tree"; constructors =
          [constructor "Leaf" [];
           constructor "Node" [Datatype_spec.Rec 0; Datatype_spec.Nested
                                 {body = Syntax.make_function_type (bool, hole); hole; sort = 0}]]}]} in
      let tree = List.hd (Fixture.Package.define_types Fixture.environment spec) in
      let fact name = try Some (fact name) with Failure _ | Not_found -> None in
      if Option.is_none (Subterm.define Fixture.environment ~fact ~datatype:(Ident.of_string "tree") tree) then
        failwith "the tree has no subterm relation";
      let signature = Environment.signature Fixture.environment in
      let branches = Syntax.make_function_type (bool, tree.ty) in
      let branch = (List.nth tree.constructors 1).constant in
      let make_node t f = Syntax.make_applications (branch, [t; f]) in
      let f = make_variable ("f", branches) and g = make_variable ("g", branches)
      and h = make_variable ("h", branches) and b = make_variable ("b", bool) and u = make_variable ("u", tree.ty) in
      (* Falsity from the assertions [atoms] by the acyclicity lemma of the
         path given their quotation, which denies every assertion. *)
      let refuted what atoms path =
        let quotation = Smt_terms.create ~control:(control ()) ~signature ~arrays:[descriptor_at ~signature branches]
            ~datatypes:(Environment.datatypes Fixture.environment) () in
        let positions = List.map (Smt_terms.quote quotation) atoms in
        let count = List.length atoms in
        let read_and_other at =
          let x = argument quotation at 0 and y = argument quotation at 1 in
          if (node quotation x).Table.operator = Operator.Select then x, y else y, x in
        let certificate = Basic.Refutation ([], [], no_blast,
          [LRAT.Lemma (number count, List.init count (fun v -> Engine.Negative (number v)),
                       Basic.Datatype (SMT.Datatypes.Certificate.Acyclic (path quotation read_and_other positions)));
           LRAT.Add (number (count + 1), [], List.init (count + 1) number)]) in
        let context = List.sort_uniq alpha_compare (List.concat_map free_variables atoms) in
        let theorem = Certificate_replay.replay ~control:(control ()) ~signature ~context ~bound:World.intuitionistic
            quotation certificate
            ~assertions:(List.map2 (fun position atom -> position, Conversion.assumption atom) positions atoms) in
        check (what ^ ": the conclusion is falsity") (alpha_equal (conclusion theorem) Syntax.falsity_term);
        check (what ^ ": the hypotheses are the assertions")
          (List.for_all (fun h -> List.exists (alpha_equal h) atoms) (hypotheses theorem));
        check (what ^ ": the grade is I") (World.leq (grade theorem) World.intuitionistic) in
      let field m k = Engine.Field (number m, number k) and read r = Engine.Read (number r) in
      (* [f b = Node u f]: the read [f b] of the field [f] is the construction. *)
      let loop = Syntax.make_equation (make_application (f, b), make_node u f) in
      refuted "a cycle through a read of the field itself" [loop] (fun _ split positions ->
          let r, m = split (List.hd positions) in [field m 1; read r]);
      refuted "the same cycle from its read step" [loop] (fun _ split positions ->
          let r, m = split (List.hd positions) in [read r; field m 1]);
      (* [f = g] and [g b = Node (Node u f) h]: from [Node u f] through its
         field [f], equal to [g], to the read [g b], which is the outer
         construction, whose first field is [Node u f]. *)
      refuted "a cycle through a read of an array equal to the field, and a field"
        [Syntax.make_equation (f, g); Syntax.make_equation (make_application (g, b), make_node (make_node u f) h)]
        (fun quotation split positions ->
           let r, outer = split (List.nth positions 1) in
           let inner = argument quotation outer 0 in
           [field inner 1; read r; field outer 0]));
  finish ()
