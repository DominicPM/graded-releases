(* Datatypes and definitions by equations: what their packages refuse, and
   what they keep to themselves. *)

open Graded
open Kernel
open Check

module Fixture = Fixture.Numerals ()
open Fixture
module Tuple = (val bootstrap.tuple)
module Codata_package = Codata.Make (Package) (Unit_representation) (Tuple)
module Final_tree_package = Final_tree.Make (Package)
module Datatype_container = Container_datatype.Make (Package) (Unit_representation)
module Product_container = Container_product.Make (Package) (Tuple)
module Container_layers = Container_layer.Make (Package) (Unit_representation) (Tuple)

(* The name a cofun or codata source declares, to say which instance a check is about. *)
let declared_name source = List.nth (String.split_on_char ' ' source) 1

let () =
  ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
      "data list α = Nil | Cons α (list α)"));
  run "an equation's pattern variables are distinct" (fun () ->
      refused_with "a variable bound twice in one equation is named" "define: equation 2 binds t more than once in its patterns" (fun () ->
          Definition.define environment (Parser.parse_definition (Environment.syntax environment) "fun bad : list α → list α → list α where bad Nil l = l | bad t (Cons h t) = t")));
  run "a datatype's construction stays internal" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data tree α = Leaf | Node (tree α) α (tree α)"));
      (* A datatype's trees and recursion graph are internal to its
         construction: no later search should ever try their rules. *)
      let rec mentions_internal tm = match tm with
        | Constant (symbol, _) -> Generated_name.is_internal symbol.name
        | Kernel.Variable _ -> false
        | Application (f, x, _) -> mentions_internal f || mentions_internal x
        | Abstraction (v, body, _) -> mentions_internal (var_term v) || mentions_internal body in
      check "internal relations are not registered with the reasoner"
        (not (List.exists (fun th -> mentions_internal (conclusion th))
                (Rules.rules (Environment.snapshot environment).reasoner)));
      let pair = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data both β α = Both β α")) in
      check "parameters in declared order" ((Printer.string_of_type (Printer.options (Environment.syntax environment))) pair.ty = "both β α"));
  run "declarations that are rejected" (fun () ->
      refused_with "a type variable that is not a parameter"
        "data: an argument of constructor B1 mentions β, which is neither a declared type nor a parameter of bad1" (fun () ->
          List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data bad1 α = B1 β")));
      refused_with "an undeclared type"
        "data: an argument of constructor B2 mentions tlb_record, which is neither a declared type nor a parameter of bad2" (fun () ->
          List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data bad2 = B2 tlb_record")));
      refused_with "a repeated constructor is named" "data: Twice names more than one constructor" (fun () ->
          List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data twice = Twice | Twice")));
      let alpha = make_type_variable "α" in
      refused_with "a parameter named twice" "data: the parameters must be distinct" (fun () ->
          List.hd (Package.define_types environment
            { Datatype_spec.parameters = [ "α"; "α" ];
              sorts = [ { name = Ident.of_string "bad4";
                          constructors = [ { name = Ident.of_string "B4"; arguments = [ Field alpha ] } ] } ] }));
      refused_with "no constructor at all" "data: expected at least one constructor" (fun () ->
          List.hd (Package.define_types environment
            { Datatype_spec.parameters = []; sorts = [ { name = Ident.of_string "bad5"; constructors = [] } ] }));
      refused_reporting "the datatype nested in a datatype without a registered container" "is not public" (fun () ->
          List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data bad3 α = B3 (list (bad3 α))"))));
  run "a rejected datatype declares nothing" (fun () ->
      let signature () = Environment.signature environment in
      let snapshot () = (types (signature ()), constants (signature ()), axioms (signature ()),
                         definitions (signature ()), type_definitions (signature ())) in
      (* Declarations by name and type, their theorems by structure. *)
      let same_theorem left right = Syntax.compare_thm left right = 0 in
      let same_named same = List.equal (fun (name, left) (name', right) -> String.equal name name' && same left right) in
      let unchanged (types, constants, axioms, definitions, type_definitions)
          (types', constants', axioms', definitions', type_definitions') =
        types = types' && constants = constants'
        && same_named same_theorem axioms axioms' && same_named same_theorem definitions definitions'
        && same_named (fun (name, abs, rep) (name', abs', rep') ->
            String.equal name name' && same_theorem abs abs' && same_theorem rep rep') type_definitions type_definitions' in
      let before = snapshot () in
      refused_with "an empty recursive datatype is rejected"
        "data: loop has no finite constructor-generated value; use a comprehension type for an intentionally empty type"
        (fun () -> List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
            "data loop = Loop loop")));
      check "empty datatype failure left no declarations" (unchanged (snapshot ()) before);
      refused_with "constructor collision" "data: constant Zero is already declared"
        (fun () -> List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data recover_type = Zero")));
      check "datatype failure left no declarations" (unchanged (snapshot ()) before);
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data recover_type = Recover")));
  run "conditional inhabitance is checked rather than assumed" (fun () ->
      let box = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data box α = Box α")) in
      let theorem = Datatype.inhabited environment box in
      check "box inhabitance has exactly its parameter premise" (Syntax.is_implication (conclusion theorem));
      check "the theorem has no hypotheses" (hypotheses theorem = []);
      let list = Datatype.datatype environment (Ident.of_string "list") in
      check "lists need no inhabited element" (Syntax.is_exists (conclusion (Datatype.inhabited environment list)));
      let comprehension name signature = fst (Subtype.define signature
          {Subtype_spec.name=Ident.of_string name; representation=Ident.of_string (name ^ "_rep");
           parameters=[]; predicate=make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term)}) in
      let signature = comprehension "void" (comprehension "empty" (Environment.signature environment)) in
      let isolated = Environment.create (Environment.validated (Environment.with_signature signature (Environment.snapshot environment))) in
      (* No constructor builds a value of a type of empty fields, which is
         inhabited on condition of the fields of its first constructor
         holding no value of the type. *)
      let syntax = Environment.syntax isolated in
      let empty = make_type signature ("empty", []) and void = make_type signature ("void", []) in
      let premise_types theorem = List.map (fun premise -> type_of (fst (Syntax.destruct_exists premise)))
          (fst (Syntax.strip_implications (conclusion theorem))) in
      let conditional_on name types source =
        let theorem = List.hd (Package.define_group isolated (Parser.parse_datatype syntax source)).inhabited in
        let found = premise_types theorem in
        check name (List.length found = List.length types && List.for_all2 type_equal found types
                    && Syntax.is_exists (snd (Syntax.strip_implications (conclusion theorem)))
                    && closed_constructive theorem) in
      conditional_on "a concrete empty field is a premise, not assumed inhabited" [ empty ]
        "data broken = Broken empty | Shattered empty";
      conditional_on "the first constructor holding no value of the type is chosen, after the field search" [ void ]
        "data split = Split_again split | Split_left void nat | Split_right empty";
      conditional_on "the premises of the type parameters precede those of the chosen fields" [ make_type_variable "α"; empty ]
        "data guarded α = Guarded empty α (guarded α) | Guard empty α | Spare void";
      conditional_on "a value the search builds keeps the inhabitance unconditional" []
        "data mixed = Mixed empty | Plain nat";
      (* A record needs no witness, and is as inhabited as its fields. *)
      let record = List.hd (Package.define_types isolated (Parser.parse_datatype (Environment.syntax isolated)
          "data holder = Holder nat empty")) in
      check "a record of an empty field is inhabited only if that field is"
        (match Syntax.destruct_implication (conclusion (Datatype.inhabited isolated record)) with
         | premise, _ -> type_equal (type_of (fst (Syntax.destruct_exists premise))) (make_type (Environment.signature isolated) ("empty", []))
         | exception Failure _ -> false));
  run "inhabitance depends on the declaration's dependencies, not on other declarations visible" (fun () ->
      (* A comprehension of every natural number, declared in its own
         namespace, with no element defined beside it. *)
      let base = Environment.create (Environment.snapshot environment) in
      let secret = Environment.declare base (fun signature -> Subtype.define signature
          {Subtype_spec.name = Ident.of_string "Hidden.secret"; representation = Ident.of_string "Hidden.secret_rep";
           parameters = []; predicate = make_abstraction (make_variable ("n", Syntax.nat_type),
                                                           Syntax.make_equation (make_variable ("n", Syntax.nat_type),
                                                                                 make_variable ("n", Syntax.nat_type)))}) in
      (* An element of it, defined in the namespace given. *)
      let with_element name =
        let isolated = Environment.create (Environment.snapshot base) in
        let membership = Conversion.reflexive Syntax.zero_term in
        ignore (Environment.declare isolated (fun signature ->
            Kernel.new_specification signature name (Subtype.unique_element secret Syntax.zero_term membership)));
        isolated in
      let elsewhere = with_element "Elsewhere.known" and beside = with_element "Hidden.known" in
      let premises environment =
        let spec = { Datatype_spec.parameters = [];
                     sorts = [ { name = Ident.of_string "keeper";
                                 constructors = [ { Datatype_spec.name = Ident.of_string "Keeper"; arguments = [ Field secret.ty ] };
                                                  { name = Ident.of_string "Spare"; arguments = [ Field secret.ty ] } ] } ] } in
        let theorem = List.hd (Package.define_group environment spec).inhabited in
        check "the theorem is closed and constructive" (closed_constructive theorem);
        List.length (fst (Syntax.strip_implications (conclusion theorem))) in
      check_eq "with no element the type is a premise" ~show:string_of_int 1 (premises base);
      check_eq "an element defined in another namespace is not used" ~show:string_of_int 1 (premises elsewhere);
      check_eq "an element defined beside the type is" ~show:string_of_int 0 (premises beside));
  run "a datatype's own constructors do not weaken its inhabitance" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data token = Token"));
      let group = Package.define_group environment (Parser.parse_datatype (Environment.syntax environment)
          "data tokened α = Tokened token | Bare α") in
      check "a first constructor whose field is another datatype gives inhabitance without a premise"
        (Syntax.is_exists (conclusion (List.hd group.inhabited))));
  run "phantom datatype indices remain valid at empty parameter types" (fun () ->
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "phantom_empty";
            representation = Ident.of_string "phantom_empty_rep"; parameters = [];
            predicate = make_abstraction (make_variable ("p", prop_type), Syntax.falsity_term) }) in
      let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data phantom_chain α = PhantomLeaf nat | PhantomNext (phantom_chain α)")) in
      let inhabited = Datatype.inhabited environment datatype in
      check "a phantom parameter contributes no inhabitance premise"
        (Syntax.is_exists (conclusion inhabited) && closed_constructive inhabited);
      let theta = [empty.ty, to_type_variable (make_type_variable "α")] in
      check "empty-index inhabitance, recursion and induction reconstruct constructively"
        (List.for_all (fun theorem -> closed_constructive (instantiate_type_variables theta theorem))
           [inhabited; datatype.induct; datatype.cases; datatype.recursion]);
      check "the phantom argument stays in the actual type constructor"
        (type_arity (Environment.signature environment) "phantom_chain" = 1));
  run "function arguments construct inhabitants without populating an empty result type" (fun () ->
      let isolated = Environment.create (Environment.snapshot environment) in
      ignore (Environment.declare isolated (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "application_empty";
           representation=Ident.of_string "application_empty_rep"; parameters=[];
           predicate=make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term)}));
      let datatype = List.hd (Package.define_types isolated (Parser.parse_datatype (Environment.syntax isolated)
          "data continuation_value = Continuation_value ((nat → application_empty) → application_empty)")) in
      check "the functional field gives a closed constructive inhabitance certificate"
        (closed_constructive (Datatype.inhabited isolated datatype));
      let still_empty = List.hd (Package.define_group isolated (Parser.parse_datatype (Environment.syntax isolated)
          "data still_empty = Still_empty application_empty | Still_none application_empty")).inhabited in
      check "the continuation does not construct its empty result without an argument"
        (match Syntax.strip_implications (conclusion still_empty) with
         | [ premise ], _ -> type_equal (type_of (fst (Syntax.destruct_exists premise)))
                               (make_type (Environment.signature isolated) ("application_empty", []))
         | _ -> false));
  run "polymorphic eliminators cannot grow inhabitance search forever" (fun () ->
      let isolated = Environment.create (Environment.snapshot environment) in
      ignore (Package.define_types isolated (Parser.parse_datatype (Environment.syntax isolated)
          "data application_wrapper α = Application_wrapper α"));
      ignore (Definition.define isolated (Parser.parse_definition (Environment.syntax isolated)
          "fun application_unwrap : application_wrapper α → α where application_unwrap (Application_wrapper x) = x"));
      ignore (Environment.declare isolated (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "unwrapped_empty";
           representation=Ident.of_string "unwrapped_empty_rep"; parameters=[];
           predicate=make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term)}));
      let group, charged = work (fun () ->
          Package.define_group isolated (Parser.parse_datatype (Environment.syntax isolated)
            "data unwrapped = Unwrapped unwrapped_empty | Unwrapped_too unwrapped_empty")) in
      check "an unwrapper supplies no element of an empty type"
        (Syntax.is_implication (conclusion (List.hd group.inhabited)));
      check "growing application search remains cooperatively bounded" (charged < 2000000));
  run "datatype instantiation preserves an independent recursion result" (fun () ->
      let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data instantiation_layer α β = Instantiation_empty | Instantiation_more α β")) in
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let fixed = datatype.result_ty in
      let instance = Datatype.instantiate [fixed, to_type_variable alpha; Syntax.nat_type, to_type_variable datatype.result_ty] datatype in
      check "only declared parameters are instantiated"
        (type_equal instance.ty (substitute_types [fixed, to_type_variable alpha] datatype.ty));
      check "the recursion result remains a fresh type variable"
        (is_type_variable instance.result_ty && not (Syntax.type_member instance.result_ty (type_variables instance.ty)));
      let _, recursion = Logic.specialise_all_variables [] instance.recursion in
      let function_, _ = Syntax.destruct_unique_exists (conclusion recursion) in
      check "the recursion theorem has the independent result advertised by its metadata"
        (type_equal (type_of function_) (Syntax.make_function_type (instance.ty, instance.result_ty)));
      let result_at_nat = instantiate_type_variables [Syntax.nat_type, to_type_variable instance.result_ty] instance.recursion in
      check "specialising the recursion result preserves actual fixed parameters"
        (Syntax.type_member fixed (term_type_variables (conclusion result_at_nat))
         && Syntax.type_member beta (term_type_variables (conclusion result_at_nat))
         && not (Syntax.type_member instance.result_ty (term_type_variables (conclusion result_at_nat))));
      check "instantiated recursors remain closed and constructive" (closed_constructive result_at_nat);
      let again = Datatype.instantiate [instance.result_ty, to_type_variable beta] instance in
      check "repeated instantiation keeps each auxiliary result apart"
        (not (Syntax.type_member again.result_ty (type_variables again.ty))));
  run "plain definitions" (fun () ->
      refused_with "a missing equation names what it leaves out"
        "define: the equations do not cover only_zero (Suc n')" (fun () ->
          Definition.define environment (Parser.parse_definition (Environment.syntax environment)
            "fun only_zero : nat → nat where only_zero Zero = Zero"));
      refused_with "an equation that can never apply is named"
        "define: equation 2 is never used, since earlier equations match everything it matches" (fun () ->
          Definition.define environment (Parser.parse_definition (Environment.syntax environment)
            "fun twice_zero : nat → nat where twice_zero Zero = Zero | twice_zero Zero = Zero | twice_zero (Suc n) = n"));
      refused_with "recursion needs a pattern" "define: a recursive definition needs a constructor pattern" (fun () -> Definition.define environment (Parser.parse_definition (Environment.syntax environment) "def loop : nat → nat where loop n = loop n"));
      refused_with "a nested pattern left uncovered is named"
        "define: the equations do not cover nested (Cons (Suc n') t)" (fun () ->
          Definition.define environment (Parser.parse_definition (Environment.syntax environment)
            "fun nested : list nat → nat where nested Nil = Zero | nested (Cons Zero t) = Zero"));
      let second = Definition.define environment (Parser.parse_definition (Environment.syntax environment)
            "fun second : list nat → nat where second Nil = Zero | second (Cons h Nil) = h | second (Cons h (Cons k t)) = k") in
      check "matching inside a datatype compiles to its derived eliminator, with no notation declared"
        (List.length (Logic.conjuncts second) = 3));
  run "every datatype derives its eliminator" (fun () ->
      let syntax () = Environment.syntax environment in
      let shade = List.hd (Package.define_types environment (Parser.parse_datatype (syntax ())
          "data shade α = Dark | Light α | Mixed (shade α) α (shade α)")) in
      let eliminator = shade.eliminator in
      check "the eliminator is named beneath its datatype"
        (fst (Syntax.destruct_constant eliminator.combinator) = "shade.case");
      let display th = Printer.string_of_term (Printer.options (syntax ())) (conclusion th) in
      check "one equation for each constructor, of all its arguments, in declared order"
        (List.map display eliminator.equations
         = [ "∀(if_dark : β) (if_light : α → β) (if_mixed : shade α → α → shade α → β).\n  shade.case if_dark if_light if_mixed Dark = if_dark";
             "∀if_dark if_light if_mixed a.\n  shade.case if_dark if_light if_mixed (Light a) = if_light a";
             "∀if_dark if_light if_mixed s1 a s2.\n  shade.case if_dark if_light if_mixed (Mixed s1 a s2) = if_mixed s1 a s2" ]
         || (List.iter (fun th -> prerr_endline (display th)) eliminator.equations; false));
      let documentation = Eliminator.documentation ~datatype:(Ident.of_string "shade") eliminator in
      check "the eliminator's documentation states its equations with their names"
        (List.for_all (fun line -> List.mem line (String.split_on_char '\n' documentation))
           [ "- `shade.case if_dark if_light if_mixed Dark = if_dark`";
             "- `shade.case if_dark if_light if_mixed (Light a) = if_light a`";
             "- `shade.case if_dark if_light if_mixed (Mixed s1 a s2) = if_mixed s1 a s2`" ]
         || (prerr_endline documentation; false));
      check "the equations are constructive"
        (List.for_all (fun th -> World_name.name (grade th) = "I" && hypotheses th = []) eliminator.equations);
      check "the eliminator is a case analysis in scope"
        (Match_tree.case_operator (syntax ()) "Dark" = Some ("shade.case", [ "Dark"; "Light"; "Mixed" ]));
      check "the eliminator is executable code"
        (Option.is_some (Code_registry.find (Environment.snapshot environment).code
                           (match eliminator.combinator with Constant (symbol, _) -> symbol | _ -> assert false)));
      let shades = Definition.define environment (Parser.parse_definition (syntax ())
          "fun count : shade α → nat where count Dark = Zero | count (Light x) = Suc Zero | count (Mixed l x r) = Suc (count l)") in
      check "a recursive function matches through the eliminator" (List.length (Logic.conjuncts shades) = 3);
      let defined = Definition.define environment (Parser.parse_definition (syntax ())
          "def lightness : shade α → nat where lightness s = case s of Dark ⇒ Zero | Light x ⇒ Suc Zero | Mixed l x r ⇒ Zero") in
      check "a case expression elaborates to the eliminator and prints as one"
        (display defined = "∀s. lightness s = (case s of Light _ ⇒ Suc Zero | _ ⇒ Zero)"
         || (prerr_endline (display defined); false));
      let left = Definition.define environment (Parser.parse_definition (syntax ())
          "def left : shade α → shade α where left s = case s of Dark ⇒ s | Light x ⇒ s | Mixed smaller x larger ⇒ smaller") in
      check "a later arm of a case expression names the fields it binds"
        (display left = "∀s. left s = (case s of Mixed smaller _ _ ⇒ smaller | _ ⇒ s)"
         || (prerr_endline (display left); false));
      ignore (Package.define_types environment (Parser.parse_datatype (syntax ()) "data tone = Low | High"));
      ignore (Definition.define environment (Parser.parse_definition (syntax ())
          "fun tone_case : α → α → tone → α where tone_case l h Low = l | tone_case l h High = h"));
      check "case analysis is the derived eliminator's, in declared order"
        (Match_tree.case_operator (syntax ()) "Low" = Some ("tone.case", [ "Low"; "High" ]));
      check "a case analysis is not declared as notation"
        (match Parser.parse_command (syntax ()) "notation tone_cases : cases Low High = tone_case" with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} -> Text.contains message "case analysis is not declared as notation");
      (* [ABC] and [Abc] both want [if_abc], and [Abc1] wants [if_abc1]:
         numbering the first two from 1 regardless would give [Abc1]'s name
         twice, and one variable for two constructors. *)
      let spelling = List.hd (Package.define_types environment (Parser.parse_datatype (syntax ())
          "data spelling = ABC | Abc | Abc1")) in
      check "constructors whose names coincide in snake case have distinct functions"
        (match spelling.eliminator.equations with
         | equation :: _ ->
             let functions, _ = Syntax.strip_forall (conclusion equation) in
             List.map (fun f -> fst (Syntax.destruct_variable f)) functions = [ "if_abc2"; "if_abc3"; "if_abc1" ]
             || (prerr_endline (display equation); false)
         | [] -> false));
  run "the primitive types have registry eliminators" (fun () ->
      (* The numbers, unit and the product are registered from OCaml rather
         than declared, and their eliminators with them: [nat.case] and
         [unit.case] are specified from their recursion principles, and the
         product's is [uncurry], defined by projections. *)
      let syntax () = Environment.syntax environment in
      let display th = Printer.string_of_term (Printer.options (syntax ())) (conclusion th) in
      let eliminator name = (Datatype.datatype environment (Ident.of_string name)).eliminator in
      let shows name expected =
        let equations = List.map display (eliminator name).equations in
        check ("the equations of the eliminator of " ^ name) (equations = expected
          || (List.iter prerr_endline equations; false));
        check ("the eliminator of " ^ name ^ " is constructive")
          (List.for_all (fun th -> World_name.name (grade th) = "I" && hypotheses th = []) (eliminator name).equations) in
      shows "nat" [ "∀if_zero if_suc. nat.case if_zero if_suc Zero = if_zero";
                    "∀if_zero if_suc n. nat.case if_zero if_suc (Suc n) = if_suc n" ];
      shows "Prelude.Unit.unit" [ "∀if_unit. (case Prelude.Unit.Unit of Prelude.Unit.Unit ⇒ if_unit) = if_unit" ];
      shows "Prelude.Product.product"
        [ "∀(f : α → β → γ) (a : α) (b : β).\n  Prelude.Product.uncurry f (Prelude.Product.pair a b) = f a b" ];
      check "the numbers' case analysis is their eliminator"
        (Match_tree.case_operator (syntax ()) "Zero" = Some ("nat.case", [ "Zero"; "Suc" ]));
      check "a pair's case analysis is uncurry"
        (Match_tree.case_operator (syntax ()) "Prelude.Product.pair"
         = Some ("Prelude.Product.uncurry", [ "Prelude.Product.pair" ]));
      let predecessor = Definition.define environment (Parser.parse_definition (syntax ())
          "def predecessor : nat → nat where predecessor n = case n of Zero ⇒ Zero | Suc m ⇒ m") in
      check "a case expression on a number elaborates to nat.case and prints as one"
        (display predecessor = "∀n. predecessor n = (case n of Zero ⇒ Zero | Suc m ⇒ m)"
         || (prerr_endline (display predecessor); false)));
  run "an enumeration has the interface of any datatype of its shape" (fun () ->
      (* Without parameters, a datatype of constructors without arguments is
         built from the numbers; with a phantom parameter, the same shape is
         built from trees. Their facts state the same, under the same names,
         at the same grade, and one theory checks with either. *)
      let source parameter = Printf.sprintf {|theory Colours where

data colour%s = Red | Green | Blue

fun next : colour%s → colour%s where
  next Red = Green |
  next Green = Blue |
  next _ = Red

lemma next_blue: shows next Blue = Red
by (simp add: next.simps)

lemma red_green: shows Red ≠ Green
by (simp add: colour.distinct)

lemma every:
  fixes c : colour%s
  shows c = Red ∨ c = Green ∨ c = Blue
proof (cases c)
  case Red
  show ?thesis by (simp add: Red)
next
  case Green
  show ?thesis by (simp add: Green colour.distinct)
next
  case Blue
  show ?thesis by (simp add: Blue colour.distinct)
qed

lemma moves:
  fixes c : colour%s
  shows next c ≠ c
by (induct c; simp add: next.simps colour.distinct)
|} parameter parameter parameter parameter parameter in
      let checked parameter =
        let source = Source.make ~uri:"memory:///Colours.grd" ~version:0 (source parameter) in
        let theory = Theory.import ~name:(Theory_name.of_string "Colours") foundation imports in
        match parse_theory source |> success |> Theory_document.check theory with
        | Ok checked -> checked.Theory_document.theory
        | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let enumeration = checked "" and trees = checked " β" in
      (* The phantom parameter is the one difference between the two. It is
         not α, so that the result type of recursion is α in both. *)
      let rec same_type a b = match a, b with
        | Type_application (c, xs, _), Type_application (d, ys, _) ->
            c.name = d.name && (c.name = "Colours.colour" || List.equal same_type xs ys)
        | Type_variable x, Type_variable y -> x = y
        | _ -> false in
      let rec same_term a b = match a, b with
        | Kernel.Variable { var_name = x; var_ty = s; _ }, Kernel.Variable { var_name = y; var_ty = t; _ } -> x = y && same_type s t
        | Constant (c, s), Constant (d, t) -> c.name = d.name && same_type s t
        | Application (f, x, _), Application (g, y, _) -> same_term f g && same_term x y
        | Abstraction (v, body, _), Abstraction (w, other, _) -> same_term (var_term v) (var_term w) && same_term body other
        | _ -> false in
      List.iter (fun name ->
          (* An enumeration's distinctness is no fact but the list its
             datatype proves when asked. *)
          let theorems theory =
            if name = "Colours.colour.distinct" then
              Datatype.distinct (Datatype.datatype (Environment.create (Theory.environment theory)) (Ident.of_string "Colours.colour"))
            else (Theory.fact theory (Ident.of_string name)).theorems in
          let same th th' =
            let _, hypotheses, conclusion, grade = destruct_theorem th and _, hypotheses', conclusion', grade' = destruct_theorem th' in
            hypotheses = [] && hypotheses' = [] && same_term conclusion conclusion'
            && World_name.name grade = World_name.name grade' in
          check (name ^ " states the same on both constructions")
            (List.equal same (theorems enumeration) (theorems trees)))
        [ "Colours.colour.inhabited"; "Colours.colour.induct"; "Colours.colour.cases"; "Colours.colour.recursion";
          "Colours.colour.distinct"; "Colours.colour.case.simps"; "Colours.next.simps"; "Colours.every"; "Colours.moves" ];
      check "an enumeration's distinctness is a procedure a proof cites, not a fact"
        (Option.is_none (Theory.resolve_fact enumeration (Ident.of_string "colour.distinct"))
         && Theory.resolve_procedure enumeration (Ident.of_string "colour.distinct") = Some "Colours.colour.distinct"
         && Option.is_some (Theory.resolve_fact trees (Ident.of_string "colour.distinct")));
      refused_with "an enumeration has no injectivity facts" "unknown fact Colours.colour.injective"
        (fun () -> Theory.fact enumeration (Ident.of_string "Colours.colour.injective")));
  run "an enumeration's distinctness is a procedure a simplifier section cites" (fun () ->
      (* [colour.distinct] is no list of rules but the procedure that proves
         each [(C_i = C_j) = ⊥] in the kernel when a term needs it: a
         simplifier section cites it by that name, even after [only:], and
         takes it out with [del:]; anywhere theorems are wanted, citing it is
         refused by name rather than read as no theorems. *)
      let outcome body =
        let text = "theory Colours where\n\ndata colour = Red | Green | Blue\n\ndef favourite : colour where favourite = Red\n\n" ^ body ^ "\n" in
        let source = Source.make ~uri:"memory:///Colours.grd" ~version:0 text in
        let theory = Theory.import ~name:(Theory_name.of_string "Colours") foundation imports in
        match parse_theory source |> success |> Theory_document.check theory with
        | Ok _ -> Ok ()
        | Error diagnostic -> Error diagnostic.Diagnostic.message in
      let proves name body = check name (outcome body = Ok ()) in
      let refuses name expected body = match outcome body with
        | Ok () -> check (name ^ ": refused") false
        | Error message -> check (name ^ ": " ^ message) (Check.contains message expected) in
      proves "the simplifier decides distinct constructors by default" "lemma a: shows Blue ≠ Red by simp";
      proves "simp only cites the procedure" "lemma a: shows Red ≠ Blue ∧ Green ≠ Red by (simp only: colour.distinct)";
      proves "an unqualified section offers it to the rewrites" "lemma a: shows Red ≠ Green by (auto simp only: colour.distinct)";
      refuses "deleted, it decides nothing" "nothing to simplify" "lemma a: shows Red ≠ Blue by (simp del: colour.distinct)";
      refuses "a term that is not two of its constructors is left alone" "nothing to simplify"
        "lemma a: shows favourite ≠ Blue by (simp only: colour.distinct)";
      refuses "a variable against a constructor is left alone" "nothing to simplify"
        "lemma a: fixes c : colour shows c ≠ Red by (simp only: colour.distinct)";
      let named = "colour.distinct names the simplification procedure Colours.colour.distinct" in
      refuses "chaining it is refused by name" named "lemma a: shows Red ≠ Blue using colour.distinct by simp";
      refuses "a rule is refused by name" named "lemma a: shows Red ≠ Blue by (rule colour.distinct)";
      refuses "a transformation is refused by name" named "lemma a: shows Red ≠ Blue by (simp add: colour.distinct[symmetric])";
      refuses "another bucket is refused" "which only a simplifier section can cite"
        "lemma a: shows Red ≠ Blue by (auto intro: colour.distinct)";
      refuses "flip is refused" "which has no equations to turn round" "lemma a: shows Red ≠ Blue by (simp flip: colour.distinct)";
      refuses "deleting it twice removes nothing the second time" "del: removed no rule"
        "lemma a: shows Red ≠ Blue by (simp del: colour.distinct del: colour.distinct)");
  run "deleting a datatype's case equations removes every rule they gave" (fun () ->
      (* The simplifier has the case equations from their statements before
         they were generalised, not by specialising [T.case.simps]: the
         rules must still be those [T.case.simps] names, so that deleting
         it leaves no case of either datatype to rewrite. *)
      let outcome body =
        let text = "theory Cases where\n\ndata colour = Red | Green | Blue\n\ndata token = Word nat | Gap\n\n" ^ body ^ "\n" in
        let source = Source.make ~uri:"memory:///Cases.grd" ~version:0 text in
        match parse_theory source |> success |> Theory_document.check (Theory.import ~name:(Theory_name.of_string "Cases") foundation imports) with
        | Ok _ -> Ok ()
        | Error diagnostic -> Error diagnostic.Diagnostic.message in
      let every = "fixes x y z n : nat and f : nat → nat shows colour.case x y z Red = x ∧ colour.case x y z Green = y ∧ \
                   colour.case x y z Blue = z ∧ token.case f x (Word n) = f n ∧ token.case f x Gap = x" in
      check "the case equations rewrite every case" (outcome ("lemma a: " ^ every ^ " by simp") = Ok ());
      check "deleted, they rewrite none"
        (match outcome ("lemma a: " ^ every ^ " by (simp del: colour.case.simps token.case.simps)") with
         | Error message -> Check.contains message "nothing to simplify"
         | Ok () -> false));
  run "an imported enumeration's distinctness procedure is cited by name" (fun () ->
      (* A theory importing the enumeration's theory has its procedure by
         default and cites it by its qualified name or, opened, by its
         short one, as it would a fact of the theory. *)
      let check_source theory name text =
        Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text |> parse_theory |> success
        |> Theory_document.check theory in
      let colours = match check_source (Theory.import ~name:(Theory_name.of_string "Colours") foundation imports)
                            "Colours" "theory Colours where\n\ndata colour = Red | Green | Blue\n" with
        | Ok checked -> checked.Theory_document.theory
        | Error diagnostic -> failwith diagnostic.Diagnostic.message in
      let outcome body =
        match check_source (Theory.import ~name:(Theory_name.of_string "Palette") foundation (colours :: imports))
                "Palette" ("theory Palette where\n\n" ^ body ^ "\n") with
        | Ok _ -> Ok ()
        | Error diagnostic -> Error diagnostic.Diagnostic.message in
      check "by default" (outcome "lemma a: shows Colours.Blue ≠ Colours.Red by simp" = Ok ());
      check "by its qualified name"
        (outcome "lemma a: shows Colours.Red ≠ Colours.Green by (simp only: Colours.colour.distinct)" = Ok ());
      check "opened, by its short name"
        (outcome "open Colours\n\nlemma a: shows Green ≠ Blue by (simp only: colour.distinct)" = Ok ());
      check "refused by name where theorems are wanted"
        (match outcome "open Colours\n\nlemma a: shows Green ≠ Blue using colour.distinct by simp" with
         | Error message -> Check.contains message "names the simplification procedure Colours.colour.distinct"
         | Ok () -> false));
  let enumeration_theory k =
    let constructors = List.init k (fun i -> "E" ^ string_of_int i) in
    let name = "Enumeration" ^ string_of_int k in
    let source = "theory " ^ name ^ " where\n\ndata wide = " ^ String.concat " | " constructors in
    Numeral_prelude.checker foundation [name, source] name in
  let printed_index theory k =
    let name = "Enumeration" ^ string_of_int k ^ ".wide.index.simps" in
    List.map (fun th -> Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory) (conclusion th))
      (Theory.fact theory (Ident.of_string name)).theorems in
  run "enumeration index theorems print constructively proved numerals" (fun () ->
      let theory = enumeration_theory 10 in
      check "the index values print as numerals"
        (printed_index theory 10 = List.init 10 (fun i -> Printf.sprintf "wide.index E%d = %d" i i));
      let values = (Theory.fact theory (Ident.of_string "Enumeration10.wide.index.simps")).theorems in
      check "the index values are constructive" (List.for_all (fun th -> World_name.name (grade th) = "I") values));
  run "an enumeration of three hundred constructors is numbered in O(k log k) symbols" (fun () ->
      let printed = printed_index (enumeration_theory 300) 300 in
      let size = List.fold_left (fun total line -> total + String.length line) 0 printed in
      check "the largest index prints as a numeral" (List.nth printed 299 = "wide.index E299 = 299");
      (* Each value is [wide.index E<i> = <i>]: about 2 log₁₀ k digits and
         seventeen other characters, where successors would take [6 i]. *)
      check "their printed size is O(k log k)" (size <= 300 * 24));
  run "an enumeration numbers its constructors" (fun () ->
      let syntax () = Environment.syntax environment in
      let suit = List.hd (Package.define_types environment (Parser.parse_datatype (syntax ())
          "data suit = Clubs | Diamonds | Hearts | Spades")) in
      let enumeration = match Datatype_registry.as_enumeration suit with
        | Some enumeration -> enumeration | None -> failwith "no index" in
      let display th = Printer.string_of_term (Printer.options (syntax ())) (conclusion th) in
      check "the index is named beneath its datatype"
        (fst (Syntax.destruct_constant enumeration.index) = "suit.index");
      (* As the source reads them, where the prelude is opened. *)
      let cards = Numeral_prelude.check foundation "Cards" "theory Cards where\n\ndata suit = Clubs | Diamonds | Hearts | Spades\n" in
      let index_simps = (Theory.fact cards (Ident.of_string "Cards.suit.index.simps")).theorems in
      let shown th = Printer.string_of_term_in (Printer.options (Theory.syntax cards)) (Theory.scope cards) (conclusion th) in
      check "one value for each constructor, numerals from zero in declared order"
        (List.map shown index_simps
         = [ "suit.index Clubs = 0"; "suit.index Diamonds = 1"; "suit.index Hearts = 2"; "suit.index Spades = 3" ]
         || (List.iter (fun th -> prerr_endline (shown th)) index_simps; false));
      check "values of equal index are equal"
        (display enumeration.index_injective = "∀x y. suit.index x = suit.index y ⇔ x = y"
         || (prerr_endline (display enumeration.index_injective); false));
      check "the index is constructive"
        (List.for_all (fun th -> World_name.name (grade th) = "I" && hypotheses th = [])
           (enumeration.index_injective :: enumeration.values));
      check "the index is executable code"
        (Option.is_some (Code_registry.find (Environment.snapshot environment).code
                           (match enumeration.index with Constant (symbol, _) -> symbol | _ -> assert false)));
      (* A basis whose number is no successor form computes it by its laws,
         and only by them. *)
      let three = List.nth enumeration.values 3 in
      let number = Syntax.right_side (conclusion three) in
      let named = Environment.declare environment (fun signature ->
          new_basic_definition signature (Syntax.make_equation (make_variable ("Test.three", type_of number), number))) in
      let renamed = transitivity three (Conversion.sym named) in
      let constructors = List.map (fun (constructor : Datatype.constructor) -> constructor.constant) suit.constructors in
      let basis laws = Constructor_distinctness.make ~index:enumeration.index ~constructors
          ~values:(List.filteri (fun i _ -> i < 3) enumeration.values @ [ renamed ]) ~laws
          ~zero_not_suc:Nat_representation.zero_not_suc_eq ~suc_inj:Nat_representation.suc_inj in
      let numeral_laws = match suit.shape with
        | Enumeration { basis; _ } -> basis.laws
        | Indexed _ | General _ -> failwith "no enumeration basis" in
      let rule = Constructor_distinctness.differ (basis (numeral_laws @ [ named ])) 3 1 in
      check "a number its laws compute differs from the others"
        (display rule = "Spades = Diamonds ⇔ ⊥" && hypotheses rule = [] && World_name.name (grade rule) = "I"
         || (prerr_endline (display rule); false));
      let refused name expected f =
        check name (match f () with
            | _ -> false
            | exception Refusal.Refused {reason; _} -> reason = expected || (prerr_endline reason; false)) in
      refused "a number no law computes is refused"
        "constructor distinctness: no equation of Test.three computes a number to successors"
        (fun () -> Constructor_distinctness.differ (basis numeral_laws) 3 1);
      let looping = reflexivity (Syntax.left_side (conclusion named)) in
      refused "a law that rewrites forever is refused at the step bound"
        (Printf.sprintf "constructor distinctness: a number is not computed to successors within %d steps"
           Constructor_distinctness.step_bound)
        (fun () -> Constructor_distinctness.differ (basis (numeral_laws @ [ looping ])) 3 1);
      let mark = List.hd (Package.define_types environment (Parser.parse_datatype (syntax ()) "data mark α = Tick | Cross")) in
      check "a datatype with parameters is not numbered" (Option.is_none (Datatype_registry.as_enumeration mark));
      let pair = List.hd (Package.define_types environment (Parser.parse_datatype (syntax ()) "data pair = Pair nat nat")) in
      check "nor is one whose constructors take arguments" (Option.is_none (Datatype_registry.as_enumeration pair)));
  run "an equation's faults are named" (fun () ->
      let nat = Syntax.nat_type and alpha = make_type_variable "α" and make_function_type = Syntax.make_function_type and make_equation = Syntax.make_equation in
      let n = make_variable ("n", nat) in
      let define name signature clauses =
        Definition.define environment
          { Definition_spec.name = Ident.of_string name; signature; context = [];
            clauses = List.map (fun (quantified, arguments, body) -> { Definition_spec.quantified; arguments; body }) clauses } in
      let variable (name, ty) = Definition_spec.Variable (name, ty) in
      refused_with "a name already declared" "define: constant Suc is already declared" (fun () ->
          define "Suc" (make_function_type (nat, nat)) [ [], [ variable ("n", nat) ], n ]);
      refused_with "equations of different lengths"
        "define: equation 2 has 1 argument, but equation 1 has 2" (fun () ->
          let m = make_variable ("m", nat) in
          define "ragged" (make_function_type (nat, make_function_type (nat, nat)))
            [ [], [ variable ("n", nat); variable ("m", nat) ], m; [], [ variable ("n", nat) ], make_abstraction (m, m) ]);
      refused_with "the function as its own pattern variable"
        "define: equation 1 uses selfish, the function being defined, as a pattern variable" (fun () ->
          define "selfish" (make_function_type (nat, nat)) [ [], [ variable ("selfish", make_function_type (nat, nat)) ], n ]);
      refused_with "a quantified variable no pattern binds"
        "define: equation 1 quantifies k, which is not one of its pattern variables" (fun () ->
          define "loose" (make_function_type (nat, nat)) [ [ ("k", nat) ], [ variable ("n", nat) ], n ]);
      refused_with "patterns that do not fit the type"
        "define: the arguments of equation 1 do not fit the type of misfit" (fun () ->
          define "misfit" (make_function_type (nat, nat)) [ [], [ variable ("n", prop_type) ], make_variable ("n", prop_type) ]);
      refused_with "a right side of another type"
        "define: the right side of equation 1 has another type than its left side" (fun () ->
          define "proposition" (make_function_type (nat, nat)) [ [], [ variable ("n", nat) ], make_equation (n, n) ]);
      refused_with "a type variable the function's type does not mention"
        "define: equation 1 mentions the type variable α, which the type of hidden does not" (fun () ->
          let x = make_variable ("x", alpha) and g = make_variable ("g", make_function_type (alpha, nat)) in
          define "hidden" (make_function_type (nat, nat))
            [ [], [ variable ("n", nat) ], make_application (make_abstraction (g, n), make_abstraction (x, n)) ]));
  run "a function definition that fails leaves nothing declared" (fun () ->
      let spec = Parser.parse_definition (Environment.syntax environment)
          "fun interrupted : nat → nat where interrupted Zero = Zero | interrupted (Suc n) = interrupted n" in
      let declared () = match constant_type_opt (Environment.signature environment) "interrupted" with
        | Some _ -> true | None -> false in
      (* The poll runs at every kernel step, so it interrupts the definition
         at the first step after the constant is declared. *)
      let interrupted = match Work_budget.with_limit ~steps:max_int ~poll:(fun () -> if declared () then raise Exit)
          (fun () -> Definition.define_function environment spec) with
        | _ -> false | exception Exit -> true in
      check "the definition is interrupted after its declaration" interrupted;
      check "the interrupted definition's constant is rolled back" (not (declared ())));
  run "an observational stream is conditionally inhabited" (fun () ->
      let stream = Codata_package.define environment
          {Codata_spec.name=Ident.of_string "stream";parameters=["α"];
           observations=[{name=Ident.of_string "head";result=Value (make_type_variable "α")};
                         {name=Ident.of_string "tail";result=Recursive []}]} in
      check "stream inhabitance is conditional" (Syntax.is_implication (conclusion stream.inhabited)));
  run "copattern preparation checks coverage and circular observations" (fun () ->
      let syntax = Environment.syntax environment in
      let prepared = Corec.prepare syntax (Parser.parse_cofun syntax
          "cofun repeat : α → stream α where head (repeat x) = x | tail (repeat x) = repeat x") in
      let equations = Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment prepared.presentation in
      check "both observation equations reconstruct" (List.length equations = 2);
      check "observation equations are closed" (List.for_all (fun theorem -> hypotheses theorem = []) equations);
      let snapshot = Environment.snapshot environment in
      refused_with "a name already declared is refused before anything is declared" "cofun: constant repeat is already declared"
        (fun () -> Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple
            environment prepared.presentation);
      check "the refused cofun declares nothing" (Environment.snapshot environment == snapshot);
      ignore (Corec.computation_rules (Environment.syntax environment) prepared.presentation equations);
      let unobserved = reflexivity (make_constant (Environment.signature environment) ("repeat", [])) in
      refused_with "an unobserved value cannot enter the computation rules"
        "cofun: an unobserved value cannot be a computation rule"
        (fun () -> Corec.computation_rules (Environment.syntax environment) prepared.presentation [unobserved]);
      refused_with "a missing observation is named" "cofun: missing observation tail"
        (fun () -> Corec.prepare syntax (Parser.parse_cofun syntax
            "cofun incomplete : α → stream α where head (incomplete x) = x"));
      refused_with "an observation is not its own productive guard"
        "cofun: a value observation depends circularly on the function being defined"
        (fun () -> Corec.prepare syntax (Parser.parse_cofun syntax
            "cofun circular : α → stream α where head (circular x) = head (circular x) | tail (circular x) = circular x")));
  run "a cofun retains its unfolding and its copatterns as corecursive code" (fun () ->
      let syntax = Environment.syntax environment in
      let stream = Codata_registry.find syntax.codata (Ident.of_string "stream") in
      let retained source =
        let presentation = Parser.parse_cofun syntax source in
        let equations = Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation in
        let signature = Environment.signature environment in
        let entry = Option.get (Code_registry.find (Environment.snapshot environment).code
            (constant_symbol signature (Ident.to_string presentation.name))) in
        (match entry.kind with
         | Corecursive copatterns ->
             check "the copatterns are the published observation equations"
               (List.equal (fun a b -> Syntax.compare_thm a b = 0) copatterns equations)
         | Plain | Structural | Well_founded _ -> check "the entry is corecursive" false);
        (match entry.presentation.clauses with
         | [clause] ->
             let head, arguments = Syntax.strip_applications clause.body in
             let name term = fst (Syntax.destruct_constant term) in
             check "the clause applies the codata unfold" (Syntax.is_constant head && name head = name stream.unfold);
             check "the unfold reads one state" (List.length arguments = 2)
         | _ -> check "the presentation is one clause" false);
        check "the retained equations are closed" (hypotheses entry.equations = []);
        signature, entry in
      ignore (retained "cofun echo : α → stream α where head (echo x) = x | tail (echo x) = echo x");
      let signature, entry = retained "cofun push : α → stream α → stream α where head (push x s) = x | tail (push x s) = s" in
      let extra = make_variable ("extra_context", prop_type) in
      let weaken theorem = instantiate_variables ~context:(Context.of_terms [extra]) [] theorem in
      refused_with "defining equations must have empty context"
        "code registry: equations have a nonempty context"
        (fun () -> Code_registry.make signature ~presentation:entry.presentation ~equations:(weaken entry.equations)
            ~kind:entry.kind ~witnesses:[]);
      let copatterns = match entry.kind with Corecursive equations -> equations | _ -> assert false in
      refused_with "copattern equations must have empty context"
        "code registry: copattern equations have a nonempty context"
        (fun () -> Code_registry.make signature ~presentation:entry.presentation ~equations:entry.equations
            ~kind:(Corecursive (List.map weaken copatterns)) ~witnesses:[]);
      refused_with "a copattern must observe the function"
        "code registry: a copattern equation does not observe the function"
        (fun () -> Code_registry.make signature ~presentation:entry.presentation ~equations:entry.equations
            ~kind:(Corecursive [entry.equations]) ~witnesses:[]));
  run "general corecursion produces a closed unique-solution obligation" (fun () ->
      let syntax = Environment.syntax environment in
      let presentation = Parser.parse_cofun syntax
          "cofun observed : stream α → stream α where head (observed s) = head s | tail (observed s) = tail s" in
      let before = Environment.snapshot environment in
      let specification = Corec.specification environment presentation in
      let goal = Specification_spec.goal (Environment.classes environment) specification in
      check "general productivity needs unique existence" (Syntax.is_unique_exists goal);
      check "the predicate has no free variables" (free_variables specification.predicate = []);
      check "preparing the proof does not extend the signature" (Environment.snapshot environment == before));
  run "a looping observation has a singleton carrier" (fun () ->
      let loop = Codata_package.define environment
          {Codata_spec.name=Ident.of_string "colooping";parameters=[];
           observations=[{name=Ident.of_string "next";result=Recursive []}]} in
      check "cyclic codata is inhabited" (Syntax.is_exists (conclusion loop.inhabited)));
  run "invalid codata restores its signature and metadata" (fun () ->
      let before = Environment.snapshot environment in
      let signature, _ = Subtype.define (Environment.signature environment)
          {Subtype_spec.name=Ident.of_string "codata_empty";representation=Ident.of_string "codata_empty_rep";
           parameters=[];predicate=make_abstraction (make_variable ("n", Syntax.nat_type), Syntax.falsity_term)} in
      let isolated = Environment.create (Environment.validated (Environment.with_signature signature before)) in
      let empty = make_type signature ("codata_empty",[]) in
      let broken = Codata_package.define isolated
          {Codata_spec.name=Ident.of_string "broken_codata";parameters=[];
           observations=[{name=Ident.of_string "unavailable";result=Value empty};
                         {name=Ident.of_string "unavailable_next";result=Recursive []}]} in
      check "a concrete empty observation is a premise of inhabitance, not assumed inhabited"
        (match Syntax.strip_implications (conclusion broken.inhabited) with
         | [ premise ], _ -> type_equal (type_of (fst (Syntax.destruct_exists premise))) empty
         | _ -> false);
      let clashing ?(name="clashing_codata") observations = {Codata_spec.name=Ident.of_string name;parameters=[];observations} in
      let observed = {Codata_spec.name=Ident.of_string "observed";result=Value Syntax.nat_type} in
      let snapshot = Environment.snapshot isolated in
      List.iter (fun (reason, expected, presentation) ->
          refused_with reason expected (fun () -> Codata_package.define isolated presentation);
          check (reason ^ " before anything is declared") (Environment.snapshot isolated == snapshot))
        [ "an observation named after a declared constant is refused", "codata: constant head is already declared",
          clashing [ {name=Ident.of_string "head";result=Value Syntax.nat_type} ];
          "a type name already declared is refused", "codata: type stream is already declared",
          clashing ~name:"stream" [ observed ];
          "an observation named as the corecursor is refused",
          "codata: unfold_clashing_codata names both an observation and the corecursor",
          clashing [ observed; {name=Ident.of_string "unfold_clashing_codata";result=Recursive []} ] ];
      (* A name the construction itself takes, declared beforehand, is
         refused by the kernel only after the path datatype, the carrier and
         the observations are declared, all of which the failure undoes. *)
      let evaluation = Generated_name.internal "evaluate_0" (Ident.of_string "clashing_codata") in
      let taken = Environment.create (Environment.validated (Environment.with_signature
          (fst (new_basic_definition signature
                  (Syntax.make_equation (make_variable (Ident.to_string evaluation, Syntax.nat_type), Syntax.zero_term))))
          before)) in
      let snapshot = Environment.snapshot taken in
      refused_by_kernel "a late kernel refusal fails the declaration"
        ("new_specification: constant " ^ Ident.to_string evaluation ^ " is already declared")
        (fun () -> Codata_package.define taken (clashing
            [ observed; {name=Ident.of_string "observed_next";result=Recursive []} ]));
      check "failed codata restores its signature and metadata" (Environment.snapshot taken == snapshot);
      check "the caller's snapshot remains unchanged" (Environment.snapshot environment == before);
      refused_at "negative recursive observations are rejected" ~at:"1:33"
        "codata: recursive occurrences in observation argument types are not strictly positive [declaration.failed]"
        (fun () -> Parser.parse_codata (Environment.syntax environment)
          "codata negative where observe : (negative → nat) → negative"));
  run "container certificates require both exact representation proofs" (fun () ->
      let open Syntax in
      let open Conversion in
      let open Logic in
      let alpha = make_type_variable "α" in
      let n = make_variable ("n",nat_type) and p = make_variable ("p",prop_type) and x = make_variable ("x",alpha) in
      let prepared = Container.prepare (Environment.signature environment)
          {parameter=alpha;value_type=nat_type;shape_type=nat_type;position_type=prop_type;
           shape=make_abstraction (n,n);contents=make_abstractions ([n;p;x],falsity_term);
           enabled=make_abstractions ([n;p],falsity_term)} in
      let admissibility_goal,representation_goal = Container.obligations prepared in
      let admissibility = Tactics.prove ~bound:World.choice admissibility_goal Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover []) in
      let s,body = destruct_forall representation_goal in
      let graph,body = destruct_forall body in
      let admissible,unique_goal = destruct_implication body in
      let v,property = destruct_unique_exists unique_goal in
      let at = make_applications (graph,[p;x]) in
      let no_content = Tactics.prove ~bound:World.choice (make_implication (admissible,make_iterated_forall ([p;x],make_negation at)))
          Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover []) in
      let empty = to_equals_falsity (specialise_list [p;x] (modus_ponens no_content (assumption admissible))) in
      let graph_empty = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence p (abstraction_congruence x empty)) in
      let by_beta expected theorem =
        equality_modus_ponens (sym (beta_normalise_conversion expected)) (conversion_rule beta_normalise_conversion theorem) in
      let member = by_beta (substitute [s,to_variable v] property) (conj (reflexive s) (sym graph_empty)) in
      let existence = exists (make_exists (v,property)) s member in
      let w = variant [v;s;graph] (make_variable ("w",nat_type)) in
      let both = make_conjunction (property,substitute [w,to_variable v] property) in
      let first,second = conjunct_pair (assumption both) in
      let left = beta_rule (left_conjunct first) and right = beta_rule (left_conjunct second) in
      let uniqueness = generalise_list [v;w] (discharge both (transitivity left (sym right))) in
      let representation = generalise_list [s;graph] (discharge admissible (uexists_intro existence uniqueness)) in
      let container = Container.certify (Environment.signature environment) prepared admissibility representation in
      let mapped = Container.map_unique container (make_abstraction (x,zero_term)) zero_term in
      check "mapping is justified by unique existence" (is_unique_exists (conclusion mapped));
      refused_reporting "a Boolean claim cannot replace a representation proof" "container representation"
        (fun () -> Container.certify (Environment.signature environment) prepared admissibility truth));
  run "identity containers transport actual recursive contents" (fun () ->
      let alpha = make_type_variable "α" in
      let container = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let separating = Container.separating container in
      check "lambda-defined identity observations separate values"
        (closed_constructive separating);
      let x = make_variable ("x",alpha) in
      let mapped = Container.map_unique container (make_abstraction (x,Syntax.zero_term)) x in
      check "identity contents have a unique mapped value" (Syntax.is_unique_exists (conclusion mapped));
      check "container mapping introduces no hypotheses" (hypotheses mapped = []);
      let related = Container.identity_related ~unit:Unit_representation.unit_tm container in
      check "identity containers lift exactly the original relation" (hypotheses related = []);
      check "identity relation lifting is constructive" (World.equal (grade related) World.intuitionistic);
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_identity_container") container in
      let equation = Container_map.identity_equation container mapping in
      let f = make_variable ("f",Syntax.make_function_type (alpha,mapping.target_parameter)) in
      let expected = Syntax.make_iterated_forall ([f;x],Syntax.make_equation
          (Syntax.make_applications (mapping.constant,[f;x]),make_application (f,x))) in
      check "identity-map computation is the supplied function" (Kernel.alpha_equal (conclusion equation) expected);
      check "the identity container maps by direct function application" (hypotheses equation = []);
      check "identity-container mapping is constructive" (World.equal (grade equation) World.intuitionistic));
  run "container-shaped carriers have a uniquely checked root shape" (fun () ->
      let alpha = make_type_variable "α" in
      let container = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let tree = Final_tree_package.create environment ~name:(Ident.of_string "container_tree")
          ~parameters:["α"] container in
      check "root shape law is closed" (hypotheses tree.root_shape_law = []);
      check "decoded observation law is closed" (hypotheses tree.out_law = []);
      check "container coinduction is closed" (hypotheses tree.coinduct = []);
      check "identity observation returns another carrier value"
        (type_equal (type_of tree.out) (Syntax.make_function_type (tree.subtype.ty,tree.subtype.ty)));
      let corecursor = Final_corec.define environment ~name:(Ident.of_string "unfold_container_tree") tree container in
      check "generic corecursor is closed" (hypotheses corecursor.representation = []);
      check "corecursor observation equations are closed" (hypotheses corecursor.computation = []);
      let inhabited = Final_corec.inhabited (Environment.syntax environment) ~parameters:[alpha]
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique tree container corecursor in
      check "identity-layer codata needs no inhabited phantom parameter" (Syntax.is_exists (conclusion inhabited)));
  run "constant container trees exclude ghost labels at disabled positions" (fun () ->
      let container = Container.constant (Environment.signature environment)
          ~position_type:Syntax.nat_type ~parameter:(make_type_variable "α") Syntax.nat_type in
      let related = Container.constant_related container in
      check "constant containers compare their fixed values" (hypotheses related = []);
      check "constant relation lifting is constructive" (World.equal (grade related) World.intuitionistic);
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_constant_container") container in
      let equation = Container_map.constant_equation mapping in
      let f = make_variable ("f",Syntax.make_function_type (make_type_variable "α",mapping.target_parameter)) in
      let value = make_variable ("value",Syntax.nat_type) in
      let expected = Syntax.make_iterated_forall ([f;value],Syntax.make_equation
          (Syntax.make_applications (mapping.constant,[f;value]),value)) in
      check "constant-map computation retains its argument" (Kernel.alpha_equal (conclusion equation) expected);
      check "constant-container mapping preserves the fixed field" (hypotheses equation = []);
      check "constant-container mapping is constructive" (World.equal (grade equation) World.intuitionistic);
      let tree = Final_tree_package.create environment ~name:(Ident.of_string "constant_tree")
          ~parameters:[] container in
      check "coinduction for a constant layer is closed" (hypotheses tree.coinduct = []);
      let value = make_variable ("value",tree.subtype.ty) in
      let forbidden = List.nth (Logic.conj_parts 3 (Logic.specialise value tree.root_shape_law)) 2 in
      let position,body = Syntax.destruct_forall (conclusion forbidden) in
      let path,body = Syntax.destruct_forall body in
      let label,body = Syntax.destruct_forall body in
      let labelled,_ = Syntax.destruct_implication body in
      let impossible = Logic.modus_ponens (Logic.specialise_list [position;path;label] forbidden) (Conversion.assumption labelled) in
      let no_ghosts = Logic.generalise_list [value;position;path;label] (Logic.not_intro (Logic.discharge labelled impossible)) in
      check "every child label is provably absent" (hypotheses no_ghosts = []);
      let corecursor = Final_corec.define environment ~name:(Ident.of_string "unfold_constant_tree") tree container in
      check "constant-layer corecursor is closed" (hypotheses corecursor.representation = []);
      check "constant-layer computation is closed" (hypotheses corecursor.computation = []));
  run "function containers preserve indexed recursive contents" (fun () ->
      let identity = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:(make_type_variable "α") in
      let indexed = Container_function.make ~tuple:bootstrap.tuple (Environment.signature environment)
          ~domain:Syntax.nat_type identity in
      check "indexed representation certificate is closed" (hypotheses indexed.representation = []);
      let related = Container_function.related_equation ~tuple:bootstrap.tuple ~domain:Syntax.nat_type identity in
      check "indexed relations are checked pointwise" (hypotheses related = []);
      check "indexed relations remain constructive" (World.equal (grade related) World.intuitionistic);
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_indexed_container") indexed in
      let component = Container_map.define environment ~name:(Ident.of_string "map_indexed_component") identity in
      let map_equation = Container_map.function_equation ~tuple:bootstrap.tuple indexed mapping ~component in
      check "indexed maps act pointwise on the component" (hypotheses map_equation = []);
      check "indexed maps remain constructive" (World.equal (grade map_equation) World.intuitionistic);
      let beta = make_type_variable "β" in
      let polymorphic = Container_function.make ~tuple:bootstrap.tuple (Environment.signature environment)
          ~domain:beta identity in
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_polymorphic_indexed_container") polymorphic in
      let equation = Container_map.function_equation ~tuple:bootstrap.tuple polymorphic mapping ~component in
      let f = make_variable ("f",Syntax.make_function_type (identity.presentation.parameter,mapping.target_parameter)) in
      let value = make_variable ("value",polymorphic.presentation.value_type) and index = make_variable ("index",beta) in
      let component = instantiate [mapping.target_parameter,to_type_variable component.target_parameter] component.constant in
      let expected = Syntax.make_iterated_forall ([f;value],Syntax.make_equation
          (Syntax.make_applications (mapping.constant,[f;value]),
           make_abstraction (index,Syntax.make_applications (component,[f;make_application (value,index)])))) in
      check "pointwise maps preserve the fixed index parameter" (Kernel.alpha_equal (conclusion equation) expected);
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "function_index_empty";representation=Ident.of_string "function_index_empty_rep";
           parameters=[];predicate=make_abstraction (make_variable ("n",Syntax.nat_type),Syntax.falsity_term)}) in
      let empty_indexed = Container_function.make ~tuple:bootstrap.tuple (Environment.signature environment)
          ~domain:empty.ty identity in
      let empty_related = Container_function.related_equation ~tuple:bootstrap.tuple ~domain:empty.ty identity in
      check "empty-index container representation is closed" (hypotheses empty_indexed.representation = []);
      check "empty indices need no witness for pointwise relations" (hypotheses empty_related = []);
      check "empty-index relation lifting remains constructive" (World.equal (grade empty_related) World.intuitionistic);
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_empty_indexed_container") empty_indexed in
      let component = Container_map.define environment ~name:(Ident.of_string "map_empty_indexed_component") identity in
      let equation = Container_map.function_equation ~tuple:bootstrap.tuple empty_indexed mapping ~component in
      check "empty indices need no witness for pointwise maps" (hypotheses equation = []);
      let tree = Final_tree_package.create environment ~name:(Ident.of_string "indexed_container_tree")
          ~parameters:["α"] indexed in
      let corecursor = Final_corec.define environment ~name:(Ident.of_string "unfold_indexed_container_tree") tree indexed in
      check "indexed corecursor computation is closed" (hypotheses corecursor.computation = []));
  run "products preserve independent recursive container positions" (fun () ->
      let alpha = make_type_variable "α" in
      let identity = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let product = Product_container.make environment ~name:(Ident.of_string "binary_container") identity identity in
      check "product position equations are closed"
        (List.for_all (fun theorem -> hypotheses theorem = []) product.equations);
      check "product positions do not depend on the live parameter"
        (not (List.exists (type_equal alpha) (type_variables product.positions.ty)));
      let related = Container_product.related_equation ~tuple:bootstrap.tuple product in
      check "componentwise product relations are checked and closed" (hypotheses related = []);
      check "componentwise product relations remain constructive" (World.equal (grade related) World.intuitionistic);
      let product = product.container in
      check "product admissibility is closed" (hypotheses product.admissibility = []);
      check "product realization is closed" (hypotheses product.representation = []);
      check "product certificates remain constructive"
        (World.equal (grade product.admissibility) World.intuitionistic
         && World.equal (grade product.representation) World.intuitionistic);
      check "product values retain both recursive fields"
        (type_equal product.presentation.value_type (Tuple.product_type alpha alpha));
      let tree = Final_tree_package.create environment ~name:(Ident.of_string "binary_container_tree")
          ~parameters:[] product in
      let corecursor = Final_corec.define environment ~name:(Ident.of_string "unfold_binary_container_tree") tree product in
      check "product corecursor computation is closed" (hypotheses corecursor.computation = []);
      check "product corecursor computation remains constructive" (World.equal (grade corecursor.computation) World.intuitionistic);
      check "product coinduction is closed" (hypotheses tree.coinduct = []));
  run "mapping a certified product transports its graph without unfolding factors" (fun () ->
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let identity = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let fixed = Container.constant (Environment.signature environment) ~position_type:Syntax.nat_type
          ~parameter:alpha beta in
      let product = Product_container.make environment ~name:(Ident.of_string "mapped_product_container") identity fixed in
      let mapping = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_map.define environment ~name:(Ident.of_string "map_certified_product") product.container) in
      check "product mapping is closed and constructive" (closed_constructive mapping.computation);
      check "mapping changes only the live factor"
        (type_equal (type_of mapping.constant)
          (Syntax.make_function_type (Syntax.make_function_type (alpha,mapping.target_parameter),
            Syntax.make_function_type (Tuple.product_type alpha beta,Tuple.product_type mapping.target_parameter beta)))));
  run "container product certificates compose without searching factor presentations" (fun () ->
      let alpha = make_type_variable "α" in
      let identity = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let inner = Product_container.make environment ~name:(Ident.of_string "nested_product_inner") identity identity in
      let outer = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Product_container.make environment ~name:(Ident.of_string "nested_product_outer") identity inner.container) in
      check "composed product certificates are closed and constructive"
        (closed_constructive outer.container.admissibility && closed_constructive outer.container.representation);
      let define name container = Container_map.define environment ~name:(Ident.of_string name) container in
      let component = define "map_nested_product_component" identity in
      let inner_map = define "map_nested_product_inner" inner.container in
      let outer_map = define "map_nested_product_outer" outer.container in
      let equation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_map.product_equation ~tuple:bootstrap.tuple outer outer_map ~left:component ~right:inner_map) in
      check "nested product maps have closed constructive componentwise equations" (closed_constructive equation));
  run "product certificates compose indexed and nested observation factors" (fun () ->
      let layer = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data product_list_step α σ = ProductDone | ProductNext α σ")) in
      let parameter = make_type_variable "σ" in
      let factor name body = Container_layers.create environment ~name:(Ident.of_string name) ~parameter body in
      let direct = factor "product_direct_factor" parameter in
      let indexed = factor "product_indexed_factor" (Syntax.make_function_type (Syntax.nat_type,Syntax.make_function_type (Syntax.nat_type,parameter))) in
      let nested = factor "product_nested_factor" layer.ty in
      let make name left right = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Product_container.make environment ~name:(Ident.of_string name) left right) in
      let tail = make "mixed_observation_tail" indexed.container nested.container in
      let product = make "mixed_observation_product" direct.container tail.container in
      List.iter (fun (named, product) ->
          check (named ^ ": mixed product certificates remain closed and constructive")
            (closed_constructive product.Container.admissibility && closed_constructive product.representation))
        ["the tail", tail.container; "the product", product.container];
      check "mixed product keeps fixed datatype parameters"
        (type_equal product.container.presentation.value_type
          (Tuple.product_type parameter (Tuple.product_type indexed.container.presentation.value_type layer.ty)));
      let define name container = Container_map.define environment ~name:(Ident.of_string name) container in
      let tail_map = define "map_mixed_observation_tail" tail.container in
      let product_map = define "map_mixed_observation_product" product.container in
      let equation product mapping left right = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_map.product_equation ~tuple:bootstrap.tuple product mapping ~left ~right) in
      let tail_equation = equation tail tail_map indexed.mapping nested.mapping in
      let product_equation = equation product product_map direct.mapping tail_map in
      check "mixed product maps have closed constructive componentwise equations"
        (closed_constructive tail_equation && closed_constructive product_equation));
  run "container products preserve empty fixed fields and reject mixed live types" (fun () ->
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "product_empty";representation=Ident.of_string "product_empty_rep";
           parameters=[];predicate=make_abstraction (make_variable ("n",Syntax.nat_type),Syntax.falsity_term)}) in
      let identity parameter = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter in
      let fixed = Container.constant (Environment.signature environment) ~position_type:Syntax.nat_type
          ~parameter:alpha empty.ty in
      let product = Product_container.make environment ~name:(Ident.of_string "empty_product_container")
          (identity alpha) fixed in
      let related = Container_product.related_equation ~tuple:bootstrap.tuple product in
      check "empty fixed fields need no witness for the product relation" (hypotheses related = []);
      let product = product.container in
      check "an empty fixed field is retained without an arbitrary inhabitant"
        (type_equal product.presentation.value_type (Tuple.product_type alpha empty.ty));
      check "empty-field representation is closed" (hypotheses product.representation = []);
      let nested = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Product_container.make environment ~name:(Ident.of_string "nested_empty_product_container")
            (identity alpha) product) in
      check "nested products preserve empty fixed fields without inhabitance"
        (type_equal nested.container.presentation.value_type
            (Tuple.product_type alpha (Tuple.product_type alpha empty.ty))
         && closed_constructive nested.container.admissibility
         && closed_constructive nested.container.representation);
      let before = Environment.snapshot environment in
      refused_with "factors with different live parameters are rejected"
        "container: product factors must have the same live parameter"
        (fun () -> Product_container.make environment ~name:(Ident.of_string "mixed_live_container")
          (identity alpha) (identity beta));
      check "a rejected product restores the whole snapshot" (Environment.snapshot environment == before));
  run "derived product maps preserve fixed parameters and map each live component" (fun () ->
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let identity = Container.identity (Environment.signature environment)
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique ~parameter:alpha in
      let fixed = Container.constant (Environment.signature environment) ~position_type:Syntax.nat_type
          ~parameter:alpha beta in
      let product = Product_container.make environment ~name:(Ident.of_string "componentwise_product_container") identity fixed in
      let define name container = Container_map.define environment ~name:(Ident.of_string name) container in
      let mapping = define "map_componentwise_product_container" product.container in
      let left = define "map_componentwise_product_left" identity in
      let right = define "map_componentwise_product_right" fixed in
      let equation = Container_map.product_equation ~tuple:bootstrap.tuple product mapping ~left ~right in
      check "product mapping has a closed componentwise equation" (hypotheses equation = []);
      check "product mapping remains constructive" (World.equal (grade equation) World.intuitionistic);
      check "the target parameter does not capture a fixed parameter"
        (not (type_equal mapping.target_parameter beta)));
  run "function maps compose with certified product contents" (fun () ->
      let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data indexed_map_step α σ = IndexedMapDone | IndexedMapNext α σ")) in
      let parameter = make_type_variable "σ" in
      let factor name body = Container_layers.create environment ~name:(Ident.of_string name) ~parameter body in
      let direct = factor "indexed_map_direct" parameter in
      let nested = factor "indexed_map_nested" datatype.ty in
      let product = Product_container.make environment ~name:(Ident.of_string "indexed_map_product")
          direct.container nested.container in
      let define name container = Container_map.define environment ~name:(Ident.of_string name) container in
      let component = define "map_indexed_map_product" product.container in
      List.iteri (fun i domain ->
        let indexed = Container_function.make ~tuple:bootstrap.tuple (Environment.signature environment)
            ~domain product.container in
        let mapping = define ("map_indexed_product_" ^ string_of_int i) indexed in
        let equation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
            Container_map.function_equation ~tuple:bootstrap.tuple indexed mapping ~component) in
        check (Printf.sprintf "function-over-product equation %d is closed and constructive" i) (closed_constructive equation))
        [Syntax.nat_type;make_type_variable "ι"]);
  run "product uniqueness composes product and function observation certificates" (fun () ->
      let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data uniqueness_step α σ = UniquenessDone | UniquenessNext α σ")) in
      let parameter = make_type_variable "σ" in
      let factor name body = Container_layers.create environment ~name:(Ident.of_string name) ~parameter body in
      let direct = factor "uniqueness_direct" parameter in
      let nested = factor "uniqueness_nested" datatype.ty in
      let left = Container_layers.product environment ~name:(Ident.of_string "uniqueness_left_product") direct nested in
      let right = Container_layers.function_ environment ~name:(Ident.of_string "uniqueness_right_function")
          ~domain:Syntax.nat_type nested in
      List.iteri (fun i (left,right) ->
        let product = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
            Product_container.make environment ~name:(Ident.of_string ("uniqueness_composed_product_" ^ string_of_int i))
              left right) in
        check (Printf.sprintf "composed product certificate %d is closed and constructive" i)
          (closed_constructive product.container.admissibility && closed_constructive product.container.representation))
        [left.container,right.container;right.container,left.container]);
  run "a singleton indexed finite layer reconstructs its unfolding theorem" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data singleton_step α σ = SingletonDone | SingletonNext α σ"));
      let codata = Work_budget.with_limit ~steps:80000000 ~poll:(fun () -> ()) (fun () ->
          Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
            "codata singleton_indexed α where singleton_view : nat → singleton_step α (singleton_indexed α)")) in
      check "singleton indexed observation laws are closed and constructive"
        (List.for_all closed_constructive (codata.coinduct :: codata.representation_coinduct :: codata.unfold_simps));
      check "singleton indexed layer has one unfolding equation" (List.length codata.unfold_simps = 1));
  run "finite layer relations preserve distinct live slots" (fun () ->
      let datatype = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data two_live_slots σ = NoLiveSlots | TwoLiveSlots σ σ")) in
      let parameter = make_type_variable "σ" in
      let prepared = Datatype_container.prepare environment ~name:(Ident.of_string "two_live_slots_container")
          ~parameter datatype in
      let preservation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_datatype.relation_preserves prepared) in
      check "multiple live fields have checked constructive preservation" (closed_constructive preservation);
      let layer = Container_layers.create environment ~name:(Ident.of_string "two_live_slots_observation")
          ~parameter datatype.ty in
      check "two-live-slot observation lifting is closed and constructive" (closed_constructive layer.preserves);
      let mixed = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data mixed_live_slots α σ = FixedLiveSlot α | MixedLiveSlots σ α σ | ThreeLiveSlots σ σ σ")) in
      let prepared = Datatype_container.prepare environment ~name:(Ident.of_string "mixed_live_slots_container")
          ~parameter mixed in
      let preservation = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Container_datatype.relation_preserves prepared) in
      check "slot separation handles fixed fields and multiple constructors" (closed_constructive preservation));
  run "sum-shaped datatype layers have checked admissible positions" (fun () ->
      let layer = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data list_step α σ = Done | Next α σ")) in
      let parameter = make_type_variable "σ" in
      let observations = List.mapi (fun i result ->
        let layer = Container_layers.create environment ~name:(Ident.of_string ("observation_factor_" ^ string_of_int i))
            ~parameter result in
        check "observation lifting has no free term parameters" (free_variables layer.lifting = []);
        check "observation preservation is closed and constructive"
          (hypotheses layer.preserves = [] && World.equal (grade layer.preserves) World.intuitionistic);
        check "observation maps have checked computation equations"
          (layer.map_equations <> [] && List.for_all (fun equation -> hypotheses equation = []) layer.map_equations);
        layer)
        [Syntax.nat_type;parameter;Syntax.make_function_type (Syntax.nat_type,Syntax.make_function_type (Syntax.nat_type,parameter));
         layer.ty] in
      let composed = Container_layers.product environment ~name:(Ident.of_string "product_observation_layer")
          (List.nth observations 1) (List.nth observations 3) in
      let indexed = Container_layers.function_ environment ~name:(Ident.of_string "indexed_product_observation_layer")
          ~domain:Syntax.nat_type composed in
      check "layer composition retains certified factors and constructor identities"
        (List.length composed.components = 2 && List.length composed.constructors = 1
         && List.length indexed.components = 1 && indexed.constructors = []);
      check "composed observation lifting remains closed and constructive"
        (List.for_all (fun (layer : Container_layer.t) ->
          free_variables layer.lifting = [] && closed_constructive layer.preserves
          && List.for_all closed_constructive layer.map_equations) [composed;indexed]);
      let body = Syntax.make_function_type (Syntax.nat_type,composed.container.presentation.value_type) in
      let inferred = Container_layers.create environment ~name:(Ident.of_string "composed_observation_from_type")
          ~parameter body in
      check "nested products and fixed domains are inferred from their checked types"
        (type_equal inferred.container.presentation.value_type body
         && List.length inferred.components = 1
         && List.length (List.hd inferred.components).components = 2
         && closed_constructive inferred.preserves
         && List.for_all closed_constructive inferred.map_equations);
      let aggregate = Container_layers.combine environment ~name:(Ident.of_string "mixed_observation_layers") observations in
      check "mixed observations retain the corecursor's tuple convention"
        (type_equal aggregate.container.presentation.value_type
          (Tuple.tuple_type (List.map (fun (layer : Container_layer.t) -> layer.container.presentation.value_type) observations)));
      check "mixed observation map decompositions are closed and constructive"
        (List.for_all (fun equation -> hypotheses equation = [] && World.equal (grade equation) World.intuitionistic) aggregate.equations);
      check "each mixed product has a checked relation decomposition"
        (List.length aggregate.related_equations = List.length observations - 1
         && List.for_all (fun equation -> hypotheses equation = []) aggregate.related_equations);
      let prepared = Datatype_container.prepare environment ~name:(Ident.of_string "list_step_container")
          ~parameter:(make_type_variable "σ") layer in
      check "layer admissibility is closed" (hypotheses prepared.admissibility = []);
      check "shapes and content separate layer values" (hypotheses (Container_datatype.separating prepared) = []);
      let preservation = Container_datatype.relation_preserves prepared in
      check "constructor-wise relations preserve checked observation positions"
        (hypotheses preservation = [] && context preservation = [] && grade preservation = World.intuitionistic);
      let certified = Datatype_container.certify (Environment.signature environment) prepared in
      check "sum-shaped layer representation is closed" (hypotheses certified.representation = []);
      let mapping = Container_map.define environment ~name:(Ident.of_string "map_list_step") certified in
      let equations = Container_map.datatype_equations prepared mapping in
      check "derived layer maps have one equation per constructor" (List.length equations = 2);
      check "derived layer maps need no inhabitance or choice hypotheses"
        (List.for_all (fun law -> hypotheses law = [] && context law = []) (mapping.computation :: equations));
      let tree = Final_tree_package.create environment ~name:(Ident.of_string "lazy_sequence")
          ~parameters:["α"] certified in
      let coinduction = Container_datatype.coinduction prepared ~observer:tree.out tree.coinduct in
      check "constructor-wise coinduction reconstructs a closed constructive principle"
        (hypotheses coinduction = [] && context coinduction = [] && grade coinduction = World.intuitionistic);
      let corecursor = Final_corec.define environment ~name:(Ident.of_string "unfold_lazy_sequence") tree certified in
      check "sum-shaped corecursor computes without hypotheses" (hypotheses corecursor.computation = []);
      let inhabited = Final_corec.inhabited (Environment.syntax environment) ~parameters:[make_type_variable "α"]
          ~unit:Unit_representation.unit_tm ~unit_unique:Unit_representation.unit_unique tree certified corecursor in
      check "lazy sequences are inhabited even over empty element types" (Syntax.is_exists (conclusion inhabited)));
  run "nested codata declarations derive a terminating or continuing layer" (fun () ->
      let declaration = Parser.parse_codata (Environment.syntax environment)
          "codata lazy_list α where view : list_step α (lazy_list α)" in
      let lazy_list = Codata_package.define environment declaration in
      check "the layer has one observation" (List.length lazy_list.observations = 1);
      check "nested codata is inhabited without an element" (Syntax.is_exists (conclusion lazy_list.inhabited));
      check "nested coinduction and corecursion reconstruct closed theorems"
        (List.for_all (fun theorem -> hypotheses theorem = [] && context theorem = [])
          (lazy_list.coinduct :: lazy_list.unfold_simps));
      let rec mentions_construction = function
        | Constant (symbol,_) -> Generated_name.is_internal symbol.name
        | Application (f,x,_) -> mentions_construction f || mentions_construction x
        | Abstraction (_,body,_) -> mentions_construction body
        | Kernel.Variable _ -> false in
      check "public coinduction uses only source observations and layer constructors"
        (not (mentions_construction (conclusion lazy_list.coinduct)));
      let observation = List.hd lazy_list.observations in
      let mapping = Option.get observation.mapping in
      check "nested observation metadata retains constructive map composition"
        (closed_constructive mapping.composition);
      let make_copy observation =
        Codata_registry.make ~ty:lazy_list.ty ~observations:[observation]
          ~coinduct:lazy_list.coinduct ~representation_coinduct:lazy_list.representation_coinduct
          ~inhabited:lazy_list.inhabited ~unfold:lazy_list.unfold
          ~unfold_simps:lazy_list.unfold_simps ~state_ty:lazy_list.state_ty ~layer_ty:lazy_list.layer_ty in
      let name = Ident.of_string "merge_test" in
      let state entry = Codata_registry.register Codata_registry.empty name entry in
      let copy = make_copy observation in
      check "identical codata metadata coalesces"
        (List.length (Codata_registry.entries (Codata_registry.merge [state lazy_list; state copy])) = 1);
      let renamed = Codata_registry.observation ~mapping:observation.mapping
          ~name:(Ident.of_string "different_observation") ~constant:observation.constant ~result:observation.result in
      conflicts_with "different observations with the same corecursor conflict"
        "conflicting imported codata merge_test"
        (fun () -> Codata_registry.merge [state lazy_list; state (make_copy renamed)]);
      let altered = Codata_registry.observation ~mapping:(Some {mapping with constructors = []})
          ~name:observation.name ~constant:observation.constant ~result:observation.result in
      conflicts_with "different nested mapping metadata conflicts"
        "conflicting imported codata merge_test"
        (fun () -> Codata_registry.merge [state lazy_list; state (make_copy altered)]);
      let open_law = Conversion.assumption Syntax.truth_term in
      List.iter (fun (field, mapping) ->
          let observation = Codata_registry.observation ~mapping:(Some mapping)
              ~name:observation.name ~constant:observation.constant ~result:observation.result in
          invalid_with ("mapping metadata cannot retain proof assumptions in its " ^ field)
            "codata registry: a generated theorem is not closed" (fun () ->
              Codata_registry.make ~ty:lazy_list.ty ~observations:[observation]
                ~coinduct:lazy_list.coinduct ~representation_coinduct:lazy_list.representation_coinduct
                ~inhabited:lazy_list.inhabited ~unfold:lazy_list.unfold
                ~unfold_simps:lazy_list.unfold_simps ~state_ty:lazy_list.state_ty ~layer_ty:lazy_list.layer_ty))
        ["computation", {mapping with computation=open_law}; "admissibility", {mapping with admissibility=open_law};
         "separating", {mapping with separating=open_law}; "equations", {mapping with equations=[open_law]};
         "composition", {mapping with composition=open_law};
         "reductions", {mapping with reductions=[open_law]};
         "components", {mapping with components=[{mapping with computation=open_law}]}]);
  run "mixed codata observations share one certified final coalgebra" (fun () ->
      let mixed = Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata mixed α where marker : α, next_layer : list_step α (mixed α), branch : nat → mixed α") in
      check "mixed observations retain their declaration order" (List.length mixed.observations = 3);
      check "a mandatory value retains conditional inhabitance" (Syntax.is_implication (conclusion mixed.inhabited));
      check "mixed generated laws are closed and constructive"
        (List.for_all closed_constructive (mixed.coinduct :: mixed.representation_coinduct :: mixed.unfold_simps));
      let rec internal = function
        | Constant (symbol,_) -> Generated_name.is_internal symbol.name
        | Application (f,x,_) -> internal f || internal x
        | Abstraction (_,body,_) -> internal body
        | Kernel.Variable _ -> false in
      check "mixed public coinduction hides all container construction"
        (not (internal (conclusion mixed.coinduct)));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun mixed_repeat : α → mixed α where marker (mixed_repeat x) = x | next_layer (mixed_repeat x) = Next x (mixed_repeat x) | branch (mixed_repeat x) n = mixed_repeat x" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "mixed copatterns reconstruct every observation"
        (List.length equations = 3 && List.for_all closed_constructive equations);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations));
  run "nested corecursion keeps map target variables apart from independent fields" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data independent_step α σ = IndependentDone | IndependentNext α σ"));
      ignore (Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata independent_mixed α β where independent_marker : β, independent_slot : independent_step α (independent_mixed α β)"));
      List.iter (fun source ->
          let presentation = Parser.parse_cofun (Environment.syntax environment) source in
          let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
              Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
          check (declared_name source ^ ": independent fixed fields retain both observation equations")
            (List.length equations = 2 && List.for_all closed_constructive equations);
          ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun independent_stop : α → independent_mixed α α where independent_marker (independent_stop x) = x | independent_slot (independent_stop x) = IndependentDone";
         "cofun independent_continue : α → independent_mixed α α where independent_marker (independent_continue x) = x | independent_slot (independent_continue x) = IndependentNext x (independent_continue x)";
         "cofun distinct_stop : β → independent_mixed α β where independent_marker (distinct_stop x) = x | independent_slot (distinct_stop x) = IndependentDone"]);
  run "several optional layers need no inhabited label parameter" (fun () ->
      let paired = Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata paired α where first_view : list_step α (paired α), second_view : list_step α (paired α)") in
      check "two terminating layers retain unconditional inhabitance" (Syntax.is_exists (conclusion paired.inhabited));
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun paired_end : paired α where first_view paired_end = Done | second_view paired_end = Done" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "several nested copatterns reconstruct closed constructive equations"
        (List.length equations = 2 && List.for_all closed_constructive equations));
  run "a concrete empty mixed observation is a premise of inhabitance" (fun () ->
      let isolated = Environment.create (Environment.snapshot environment) in
      ignore (Environment.declare isolated (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "mixed_empty_observation";
           representation=Ident.of_string "mixed_empty_observation_rep";parameters=[];
           predicate=make_abstraction (make_variable ("n",Syntax.nat_type),Syntax.falsity_term)}));
      let mixed = Codata_package.define isolated (Parser.parse_codata (Environment.syntax isolated)
          "codata impossible_mixed α where absent_value : mixed_empty_observation, optional_layer : list_step α (impossible_mixed α)") in
      check "mixed fields do not acquire a default element"
        (match Syntax.strip_implications (conclusion mixed.inhabited) with
         | [ premise ], _ -> type_equal (type_of (fst (Syntax.destruct_exists premise)))
                               (make_type (Environment.signature isolated) ("mixed_empty_observation", []))
         | _ -> false));
  run "uncertified nested layers restore the declaration transaction" (fun () ->
      ignore (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data unsupported_layer σ = UnsupportedLayer (σ → prop)"));
      let before = Environment.snapshot environment in
      refused_with "negative live occurrences remain unsupported after field-container inference"
        "container: an observation domain cannot contain the live parameter"
        (fun () -> Codata_package.define environment (Parser.parse_codata (Environment.syntax environment)
          "codata unsupported_nested α where inspect : unsupported_layer (unsupported_nested α)"));
      check "failed nested layers restore all generated declarations" (Environment.snapshot environment == before));
  run "copatterns guard recursive calls beneath finite layer constructors" (fun () ->
      let presentation = Parser.parse_cofun (Environment.syntax environment)
          "cofun lazy_repeat : α → lazy_list α where view (lazy_repeat x) = Next x (lazy_repeat x)" in
      let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
        Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
      check "a layer copattern reconstructs its source equation" (List.length equations = 1);
      check "a layer copattern is closed and constructive"
        (List.for_all (fun theorem -> hypotheses theorem = [] && context theorem = [] && grade theorem = World.intuitionistic) equations);
      ignore (Corec.computation_rules (Environment.syntax environment) presentation equations);
      List.iter (fun source ->
          let presentation = Parser.parse_cofun (Environment.syntax environment) source in
          let equations = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
              Corec.define ~datatype:bootstrap.datatype ~unit:bootstrap.unit_representation ~tuple:bootstrap.tuple environment presentation) in
          check (declared_name source ^ ": finite layers resume existing children and observations")
            (List.length equations = 1 && List.for_all closed_constructive equations);
          ignore (Corec.computation_rules (Environment.syntax environment) presentation equations))
        ["cofun lazy_empty : lazy_list α where view lazy_empty = Done";
         "cofun lazy_prepend : α → lazy_list α → lazy_list α where view (lazy_prepend x s) = Next x s";
         "cofun lazy_clone : lazy_list α → lazy_list α where view (lazy_clone s) = view s"];
      let inspected = Parser.parse_term (Environment.syntax environment) "view (lazy_repeat x)" in
      let reflexive = Logic.generalise_list (Kernel.free_variables inspected) (Conversion.reflexive inspected) in
      refused_with "recursive continuations cannot be inspected on the right"
        "cofun: a computation rule nests or inspects a recursive continuation"
        (fun () -> Corec.computation_rules (Environment.syntax environment) presentation [reflexive]));
  run "a record states its theorems as any datatype does" (fun () ->
      let record = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          "data record_pair α = Record_pair α nat (α → nat)")) in
      let display th = Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion th)
                       |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      let eliminator = record.eliminator in
      let stated = List.map display
          ([ record.induct; record.cases; record.recursion ] @ record.injective @ eliminator.equations
           @ [ Datatype.inhabited environment record ]) in
      (* The statements the construction by paths gives the same
         declaration, recorded from it. *)
      check "the theorems are those of the construction by paths"
        (stated = [ "∀p. (∀x1 x2 x3. p (Record_pair x1 x2 x3)) ⇒ (∀d. p d)";
                    "∀d. ∃x1 x2 x3. d = Record_pair x1 x2 x3";
                    "∀f1. ∃!fn. ∀x1 x2 x3. fn (Record_pair x1 x2 x3) = f1 x1 x2 x3";
                    "∀x1 x2 x3 x'1 x'2 x'3. Record_pair x1 x2 x3 = Record_pair x'1 x'2 x'3 ⇔ x1 = x'1 ∧ x2 = x'2 ∧ x3 = x'3";
                    "∀if_record_pair a n f. record_pair.case if_record_pair (Record_pair a n f) = if_record_pair a n f";
                    "(∃(x : α). ⊤) ⇒ (∃(x : record_pair α). ⊤)" ]
         || (List.iter prerr_endline stated; false));
      check "the recursion's result type is the next free variable"
        (Printer.string_of_type (Printer.options (Environment.syntax environment))
           (type_of (fst (Syntax.destruct_forall (conclusion record.recursion)))) = "α → nat → (α → nat) → β");
      check "the theorems are constructive"
        (List.for_all is_constructive ([ record.induct; record.cases; record.recursion ] @ record.injective @ eliminator.equations));
      check "a record is built without trees or a recursion graph"
        (List.for_all (fun role -> match constant_type_opt (Environment.signature environment) ("record_pair.internal." ^ role) with
             | Some _ -> false | None -> true) [ "tree"; "graph" ]));
  run "a datatype's declaration costs no more than quadratically in its constructors" (fun () ->
      (* Constructors take a natural, a child, two children, or a natural and
         a child, in turn. The work declaring the type charges, which no
         load changes, is measured at two sizes: with quadratic
         distinctness and linear everything else the dearer is about four
         times the cheaper, where a step cubic in the constructors, as
         injectivity once was, makes it nearer six. *)
      let declare constructors =
        let name = Printf.sprintf "wide%d" constructors in
        let field index = match index mod 4 with 0 -> "nat" | 1 -> name | 2 -> name ^ " " ^ name | _ -> "nat " ^ name in
        let text = Printf.sprintf "data %s = %s" name (String.concat " | " (List.init constructors (fun index ->
            Printf.sprintf "Wide%d_%d %s" constructors index (field index)))) in
        work (fun () -> List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) text))) in
      let small, small_work = declare 16 and _, large_work = declare 32 in
      check "the work grows less than 4.5-fold when the constructors double" (2 * large_work < 9 * small_work);
      let display th = Printer.string_of_term (Printer.options (Environment.syntax environment)) (conclusion th)
                       |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      let injective = List.filter_map (fun th -> if contains (display th) "Wide16_2 " then Some (display th) else None) small.injective in
      check "a constructor with two children is injective in both"
        (injective = [ "∀t1 t2 t'1 t'2. Wide16_2 t1 t2 = Wide16_2 t'1 t'2 ⇔ t1 = t'1 ∧ t2 = t'2" ]
         || (List.iter prerr_endline injective; false));
      check "the theorems are constructive" (List.for_all is_constructive (small.induct :: small.cases :: small.injective)));

  finish ()
