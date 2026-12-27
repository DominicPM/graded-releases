(* Datatypes declared together: each sort with its own constructors and
   facts over one representation, and the joint induction of the group. *)

open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let alpha = make_type_variable "α"

let constructor name arguments = { Datatype_spec.name = Ident.of_string name; arguments }

let sort name constructors = { Datatype_spec.name = Ident.of_string name; constructors }

let statement th =
  String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.concat " " (String.split_on_char '\n'
    (Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion th))))))

let same_statement name expected th = check_eq name ~show:Fun.id expected (statement th)

let type_name (datatype : Datatype.t) = Printer.string_of_type (Printer.options (Environment.syntax environment)) datatype.ty

let () =
  run "a tree and a forest declared together" (fun () ->
      (* [data tree α = Node α (forest α) and forest α = Nil | Cons (tree α) (forest α)]. *)
      let group = Package.define_group environment
          { Datatype_spec.parameters = [ "α" ];
            sorts = [ sort "tree" [ constructor "Node" [ Field alpha; Rec 1 ] ];
                      sort "forest" [ constructor "Nil" []; constructor "Cons" [ Rec 0; Rec 1 ] ] ] } in
      let tree, forest = match group.datatypes with
        | [ tree; forest ] -> tree, forest
        | _ -> failwith "expected two sorts" in
      check_eq "the sorts in declared order" ~show:Fun.id "tree α, forest α"
        (type_name tree ^ ", " ^ type_name forest);
      check "each sort has its own constructors"
        (List.map (fun (c : Datatype.constructor) -> Ident.to_string c.name) tree.constructors = [ "Node" ]
         && List.map (fun (c : Datatype.constructor) -> Ident.to_string c.name) forest.constructors = [ "Nil"; "Cons" ]);
      (* A sort sees its siblings as fields: the forest of a node is a
         field of the tree, and the tree of a forest a field of it. *)
      check "a sibling's argument is a field of its sort"
        (match (List.hd tree.constructors).arguments, (List.nth forest.constructors 1).arguments with
         | [ Field _; Field _ ], [ Field _; Rec ] -> true
         | _ -> false);
      same_statement "the joint induction reaches both sorts"
        "∀p1 p2. (∀x1 t1. p2 t1 ⇒ p1 (Node x1 t1)) ∧ p2 Nil ∧ (∀t1 t2. p1 t1 ∧ p2 t2 ⇒ p2 (Cons t1 t2)) ⇒ (∀d. p1 d) ∧ (∀d. p2 d)"
        group.mutual_induct;
      same_statement "a tree's own induction treats its forest as a field"
        "∀p. (∀x1 x2. p (Node x1 x2)) ⇒ (∀d. p d)" tree.induct;
      same_statement "a forest's own induction treats its trees as fields"
        "∀p. p Nil ∧ (∀x1 t1. p t1 ⇒ p (Cons x1 t1)) ⇒ (∀d. p d)" forest.induct;
      same_statement "a forest's cases"
        "∀d. d = Nil ∨ (∃x1 t1. d = Cons x1 t1)" forest.cases;
      check_eq "a forest's distinct constructors" ~show:string_of_int 2 (List.length (Datatype.distinct forest));
      check_eq "a tree has no distinct constructors" ~show:string_of_int 0 (List.length (Datatype.distinct tree));
      same_statement "a tree's injectivity"
        "∀x1 x2 x'1 x'2. Node x1 x2 = Node x'1 x'2 ⇔ x1 = x'1 ∧ x2 = x'2" (List.hd tree.injective);
      same_statement "a forest's injectivity"
        "∀x1 t1 x'1 t'1. Cons x1 t1 = Cons x'1 t'1 ⇔ x1 = x'1 ∧ t1 = t'1" (List.hd forest.injective);
      (* The group publishes the inhabitance its declaration proved, which is
         the one the registered sorts have. *)
      check "each sort's inhabitance is the one its registered datatype has"
        (List.for_all2 (fun datatype theorem ->
             alpha_equal (conclusion (Datatype.inhabited environment datatype)) (conclusion theorem))
            group.datatypes group.inhabited);
      check "every theorem is closed and constructive"
        (List.for_all closed_constructive
           (group.mutual_induct :: List.concat_map (fun (datatype : Datatype.t) ->
                datatype.induct :: datatype.cases :: datatype.recursion :: datatype.injective @ Datatype.distinct datatype)
               group.datatypes));
      (* Each sort has a result type of its own, so existence and
         uniqueness are stated apart. *)
      same_statement "the joint recursion"
        "∀(f1 : α → forest α → γ → β) (f2 : γ) (f3 : tree α → forest α → β → γ → γ). (∃(fn1 : tree α → β) (fn2 : forest α → γ). (∀(x1 : α) (t1 : forest α). fn1 (Node x1 t1) = f1 x1 t1 (fn2 t1)) ∧ fn2 Nil = f2 ∧ (∀(t1 : tree α) (t2 : forest α). fn2 (Cons t1 t2) = f3 t1 t2 (fn1 t1) (fn2 t2))) ∧ (∀(g1 : tree α → β) (g2 : forest α → γ) (g'1 : tree α → β) (g'2 : forest α → γ). ((∀(x1 : α) (t1 : forest α). g1 (Node x1 t1) = f1 x1 t1 (g2 t1)) ∧ g2 Nil = f2 ∧ (∀(t1 : tree α) (t2 : forest α). g2 (Cons t1 t2) = f3 t1 t2 (g1 t1) (g2 t2))) ∧ (∀(x1 : α) (t1 : forest α). g'1 (Node x1 t1) = f1 x1 t1 (g'2 t1)) ∧ g'2 Nil = f2 ∧ (∀(t1 : tree α) (t2 : forest α). g'2 (Cons t1 t2) = f3 t1 t2 (g'1 t1) (g'2 t2)) ⇒ g1 = g'1 ∧ g2 = g'2)"
        group.mutual_recursion;
      (* A sort's own recursion, derived from the joint one, treats its
         siblings as fields, as its own induction does. *)
      same_statement "a tree's own recursion" "∀f1. ∃!fn. ∀x1 x2. fn (Node x1 x2) = f1 x1 x2" tree.recursion;
      same_statement "a forest's own recursion"
        "∀f1 f2. ∃!fn. fn Nil = f1 ∧ (∀x1 t1. fn (Cons x1 t1) = f2 x1 t1 (fn t1))" forest.recursion;
      check "the joint recursion is closed and constructive" (closed_constructive group.mutual_recursion));
  run "a group of three sorts" (fun () ->
      (* Expressions, statements and declarations of a small language. *)
      let group = Package.define_group environment
          { Datatype_spec.parameters = [];
            sorts = [ sort "expression" [ constructor "Literal" [ Field Syntax.nat_type ]; constructor "Block" [ Rec 1 ] ];
                      sort "statement" [ constructor "Skip" []; constructor "Assign" [ Rec 2; Rec 0 ]; constructor "Sequence" [ Rec 1; Rec 1 ] ];
                      sort "declaration" [ constructor "Declare" [ Field Syntax.nat_type ] ] ] } in
      check_eq "three sorts" ~show:string_of_int 3 (List.length group.datatypes);
      same_statement "the joint induction"
        "∀p1 p2 p3. (∀x1. p1 (Literal x1)) ∧ (∀t1. p2 t1 ⇒ p1 (Block t1)) ∧ p2 Skip ∧ (∀t1 t2. p3 t1 ∧ p1 t2 ⇒ p2 (Assign t1 t2)) ∧ (∀t1 t2. p2 t1 ∧ p2 t2 ⇒ p2 (Sequence t1 t2)) ∧ (∀x1. p3 (Declare x1)) ⇒ (∀d. p1 d) ∧ (∀d. p2 d) ∧ (∀d. p3 d)"
        group.mutual_induct;
      let statement_type = List.nth group.datatypes 1 in
      same_statement "a statement's own induction"
        "∀p. p Skip ∧ (∀x1 x2. p (Assign x1 x2)) ∧ (∀t1 t2. p t1 ∧ p t2 ⇒ p (Sequence t1 t2)) ⇒ (∀d. p d)" statement_type.induct;
      check "every theorem is closed and constructive"
        (List.for_all closed_constructive
           (group.mutual_induct :: group.mutual_recursion :: List.concat_map (fun (datatype : Datatype.t) ->
                datatype.induct :: datatype.cases :: datatype.recursion :: datatype.injective) group.datatypes));
      (* A sort without recursive arguments of its own still gets the
         results of its siblings in the joint recursion. *)
      same_statement "a declaration's own recursion" "∀f1. ∃!fn. ∀x1. fn (Declare x1) = f1 x1"
        (List.nth group.datatypes 2).recursion;
      check "the joint recursion has a function for each sort"
        (match Syntax.strip_forall (conclusion group.mutual_recursion) with
         | functions, body -> List.length functions = 6
                              && List.length (fst (Syntax.strip_exists (fst (Syntax.destruct_conjunction body)))) = 3));
  run "a group of one" (fun () ->
      let group = Package.define_group environment
          { Datatype_spec.parameters = [];
            sorts = [ sort "chain" [ constructor "Chain_end" []; constructor "Chain_link" [ Rec 0 ] ] ] } in
      check "its joint principles are its own"
        (match group.datatypes with
         | [ chain ] -> term_equal (conclusion group.mutual_recursion) (conclusion chain.recursion)
                        && term_equal (conclusion group.mutual_induct) (conclusion chain.induct)
         | _ -> false));
  run "groups that are refused" (fun () ->
      refused_with "a sort without a finite value"
        "data: odd_only has no finite constructor-generated value; use a comprehension type for an intentionally empty type"
        (fun () -> Package.define_types environment
            { Datatype_spec.parameters = [];
              sorts = [ sort "even_only" [ constructor "Even_zero" []; constructor "Even_step" [ Rec 1 ] ];
                        sort "odd_only" [ constructor "Odd_step" [ Rec 1 ] ] ] });
      refused_with "a sort declared twice" "data: the type twin is declared more than once"
        (fun () -> Package.define_types environment
            { Datatype_spec.parameters = [];
              sorts = [ sort "twin" [ constructor "Twin_one" [] ]; sort "twin" [ constructor "Twin_two" [] ] ] });
      refused_with "a sort outside the group" "data: an argument of constructor Stray names a sort outside the group"
        (fun () -> Package.define_types environment
            { Datatype_spec.parameters = [];
              sorts = [ sort "stray_one" [ constructor "Stray" [ Rec 2 ] ]; sort "stray_two" [ constructor "Stray_leaf" [] ] ] });
      refused_with "a nested argument in a group"
        "data: constructor Nest stores a type of its group inside another type, which types defined together do not support"
        (fun () -> Package.define_types environment
            { Datatype_spec.parameters = [];
              sorts = [ sort "nest_one" [ constructor "Nest" [ Nested { body = Syntax.make_function_type (Syntax.nat_type, alpha); hole = alpha; sort = 1 } ] ];
                        sort "nest_two" [ constructor "Nest_leaf" [] ] ] }));

  run "a sort without a value the search finds" (fun () ->
      let comprehension name = (Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string name; representation = Ident.of_string (name ^ "_rep");
            parameters = []; predicate = make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term) })).ty in
      let empty = comprehension "mutual_empty" and void = comprehension "mutual_void" in
      let premise_types theorem = List.map (fun premise -> type_of (fst (Syntax.destruct_exists premise)))
          (fst (Syntax.strip_implications (conclusion theorem))) in
      (* A sibling is a field of its sort, but holds a value of the group:
         the chosen constructor is the first holding none. *)
      let group = Package.define_group environment
          { Datatype_spec.parameters = [];
            sorts = [ sort "guarded_left" [ constructor "Guard_left" [ Rec 1 ]; constructor "Stop_left" [ Field empty ] ];
                      sort "guarded_right" [ constructor "Stop_right" [ Field void ]; constructor "Guard_right" [ Rec 0 ] ] ] } in
      check "each sort is inhabited on condition of its chosen constructor's fields"
        (match List.map premise_types group.inhabited with
         | [ [ left ]; [ right ] ] -> type_equal left empty && type_equal right void
         | _ -> false);
      check "each sort's published inhabitance is the one its registered datatype has"
        (List.for_all2 (fun datatype theorem ->
             alpha_equal (conclusion (Datatype.inhabited environment datatype)) (conclusion theorem))
            group.datatypes group.inhabited);
      refused_with "a sort every constructor of which holds a value of the group has no chosen constructor"
        "inhabitance: found no value of the declared type: the bounded search builds one from constructors and the constants defined beside the types it depends on, and inhabitants of the type parameters, and assumes no concrete type inhabited; a datatype is instead inhabited on condition of the fields of its first constructor holding no value of its type, or else of the other fields of the first whose arguments of its type the search builds, and a comprehension type may be empty"
        (fun () -> Package.define_group environment
            { Datatype_spec.parameters = [];
              sorts = [ sort "held_left" [ constructor "Held_left" [ Rec 1 ] ];
                        sort "held_right" [ constructor "Held_stop" [ Field empty ]; constructor "Held_right" [ Rec 0 ] ] ] }));
  run "a group read from its declaration" (fun () ->
      let parse text = Parser.parse_datatype (Environment.syntax environment) text in
      let spec = parse "data term = Variable nat | Apply term arguments and arguments = Last term | More term arguments" in
      let arguments (constructor : Datatype_spec.constructor) = List.map (function
          | Datatype_spec.Rec s -> "Rec " ^ string_of_int s
          | Field _ -> "Field"
          | Instance _ -> "Instance"
          | Nested _ -> "Nested") constructor.arguments in
      check_eq "each type with its constructors, a later type mentioned before it is declared" ~show:Fun.id
        "term: Variable(Field) Apply(Rec 0, Rec 1); arguments: Last(Rec 0) More(Rec 0, Rec 1)"
        (String.concat "; " (List.map (fun (sort : Datatype_spec.sort) ->
             Ident.basename sort.name ^ ": " ^ String.concat " " (List.map (fun (constructor : Datatype_spec.constructor) ->
                 Ident.basename constructor.name ^ "(" ^ String.concat ", " (arguments constructor) ^ ")") sort.constructors))
             spec.sorts));
      refused_reporting "the types of a group share their parameters" "declared with the same parameters"
        (fun () -> parse "data left α = Left α (right α) | Stop and right β = Right (left β)");
      refused_reporting "a group derives nothing" "types declared together derive nothing"
        (fun () -> parse "data up = Up down | Top and down = Down up | Bottom deriving size"));

  finish ()
