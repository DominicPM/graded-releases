(* Type classes: the shape of what a class declares, the grade an instance
   records, and what a class refuses to assume.  The mathematics is the
   smallest honest kind — the orders here are chosen to be cheap to prove, so
   that what is checked is the construction. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check
module Fixture = Fixture.Make (struct let theories = ["Prelude.Operations"; "Prelude.Nat"] end)
open Fixture

let ident = Ident.of_string

let alpha = make_type_variable "α"

let beta = make_type_variable "β"

let gamma = make_type_variable "γ"

let relation ty = make_function_type (ty, make_function_type (ty, prop_type))

let signature () = Environment.signature environment

let constant name = make_constant (signature ()) (name, [])

let law (class_ : Type_class.t) name = snd (List.find (fun (n, _) -> Ident.to_string n = name) class_.Type_class.laws)

let applied operation arguments = make_applications (operation, arguments)

(* ── The class [preorder]: one method, two laws. ─────────────────────── *)

let x = make_variable ("x", alpha) and y = make_variable ("y", alpha) and z = make_variable ("z", alpha)

(* The laws are stated over a variable standing for the method, because the
   method constant cannot exist until the class type does, and the class type
   is carved out by the laws. *)
let le_var = make_variable ("le", relation alpha)

let preorder =
  Class_package.define environment ~superclasses:[]
    {
      Type_class_spec.name = ident "Test.preorder";
      parameter = "α";
      superclasses = [];
      methods = [ { Type_class_spec.name = ident "Test.le"; ty = relation alpha } ];
      laws =
        [
          { Type_class_spec.name = ident "refl"; statement = make_forall (x, applied le_var [ x; x ]) };
          {
            Type_class_spec.name = ident "trans";
            statement =
              make_iterated_forall
                ( [ x; y; z ],
                  make_implication (applied le_var [ x; y ], make_implication (applied le_var [ y; z ], applied le_var [ x; z ]))
                );
          };
        ];
    }

let le = (Type_class.operation preorder (ident "Test.le")).Type_class.constant

let below dictionary a b = applied le [ dictionary; a; b ]

(* ── The class [order], whose superclass is a field of its bundle. ───── *)

let preorder_var = make_variable ("preorder", preorder.Type_class.ty)

let order =
  Class_package.define environment ~superclasses:[ preorder ]
    {
      Type_class_spec.name = ident "Test.order";
      parameter = "α";
      superclasses = [ { Type_class_spec.name = ident "Test.preorder"; ty = preorder.Type_class.ty } ];
      methods = [];
      laws =
        [
          {
            Type_class_spec.name = ident "antisym";
            statement =
              make_iterated_forall
                ( [ x; y ],
                  make_implication (below preorder_var x y, make_implication (below preorder_var y x, make_equation (x, y))) );
          };
        ];
    }

let order_super = (Type_class.operation order (ident "Test.preorder")).Type_class.constant

(* ── Instances. ──────────────────────────────────────────────────────── *)

let binary name ty definiens =
  let a = make_variable ("a", ty) and b = make_variable ("b", ty) in
  ( constant name,
    Definition.define environment ~simp:false
      {
        Definition_spec.name = ident name;
        context = [];
        signature = relation ty;
        clauses =
          [
            {
              Definition_spec.quantified = [];
              arguments = [ Definition_spec.Variable ("a", ty); Definition_spec.Variable ("b", ty) ];
              body = definiens a b;
            };
          ];
      } )

(* An instance, given a proof of its obligation in a reduced form: the rules
   supplied must carry the obligation to exactly what is proved. *)
let instance name (class_ : Type_class.t) ~head ?(context = []) ~superclasses ~methods rules reduced =
  let binding (field, value) = { Instance_spec.name = ident field; value } in
  let spec =
    {
      Instance_spec.name = ident name;
      type_class = class_.Type_class.name;
      head;
      context;
      superclasses = List.map binding superclasses;
      methods = List.map binding methods;
    }
  in
  let goal = Type_class.obligation class_ spec in
  let step = Conversion.try_conversion (Rewrite.pure_rewrite_conversion rules) goal in
  if not (alpha_equal (right_side (conclusion step)) (conclusion reduced)) then
    failwith ("the test's reduced statement is not what " ^ name ^ " must prove");
  Class_package.define_instance environment class_ spec (equality_modus_ponens (sym step) reduced)

(* The discrete order: cheap, and a genuine partial order. *)
let le_nat, le_nat_def = binary "Test.le_nat" nat_type (fun a b -> make_equation (a, b))

let preorder_nat =
  let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) and z = make_variable ("z", nat_type) in
  let chain = make_equation (x, y) and rest = make_equation (y, z) in
  instance "Test.preorder_nat" preorder ~head:nat_type ~superclasses:[]
    ~methods:[ ("Test.le", le_nat) ]
    [ le_nat_def ]
    (conj
       (generalise x (reflexive x))
       (generalise_list [ x; y; z ] (discharge chain (discharge rest (transitivity (assumption chain) (assumption rest))))))

(* Declared for its support, which the superclass test reads by name. *)
let _ =
  let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
  let chain = make_equation (x, y) in
  instance "Test.order_nat" order ~head:nat_type
    ~superclasses:[ ("Test.preorder", preorder_nat.Type_class.constant) ]
    ~methods:[]
    (le_nat_def :: preorder_nat.Type_class.unfoldings)
    (generalise_list [ x; y ] (discharge chain (discharge (make_equation (y, x)) (assumption chain))))

(* Propositions under material implication: a preorder only classically,
   because its reflexivity is excluded middle and nothing less. *)
let le_prop, le_prop_def = binary "Test.le_prop" prop_type (fun a b -> make_disjunction (make_negation a, b))

let preorder_prop =
  let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) and z = make_variable ("z", prop_type) in
  let first = make_disjunction (make_negation x, y) and second = make_disjunction (make_negation y, z) in
  let target = make_disjunction (make_negation x, z) in
  instance "Test.preorder_prop" preorder ~head:prop_type ~superclasses:[]
    ~methods:[ ("Test.le", le_prop) ]
    [ le_prop_def ]
    (conj
       (generalise x
          (disj_cases (Schemas.lem x) (right_disjunction (make_negation x) (assumption x)) (left_disjunction (assumption (make_negation x)) x)))
       (generalise_list [ x; y; z ]
          (discharge first
             (discharge second
                (disj_cases (assumption first)
                   (left_disjunction (assumption (make_negation x)) z)
                   (disj_cases (assumption second)
                      (contradiction target (modus_ponens (not_elim (assumption (make_negation y))) (assumption y)))
                      (right_disjunction (make_negation x) (assumption z))))))))

(* Functions into an ordered type, ordered pointwise: an instance that takes
   a dictionary, and so is a function of one. *)
let preorder_at ty = substitute_types [ (ty, to_type_variable alpha) ] preorder.Type_class.ty

let pointwise_host = make_function_type (gamma, beta)

let le_beta = at_type le (make_function_type (preorder_at beta, relation beta))

let le_fun, le_fun_def =
  let d = make_variable ("d", preorder_at beta) in
  let f = make_variable ("f", pointwise_host) and g = make_variable ("g", pointwise_host) in
  let w = make_variable ("w", gamma) in
  ( constant "Test.le_fun",
    Definition.define environment ~simp:false
      {
        Definition_spec.name = ident "Test.le_fun";
        context = [];
        signature = make_function_type (preorder_at beta, relation pointwise_host);
        clauses =
          [
            {
              Definition_spec.quantified = [];
              arguments =
                [
                  Definition_spec.Variable ("d", preorder_at beta);
                  Definition_spec.Variable ("f", pointwise_host);
                  Definition_spec.Variable ("g", pointwise_host);
                ];
              body = make_forall (w, applied le_beta [ d; make_application (f, w); make_application (g, w) ]);
            };
          ];
      } )

(* Using a class law at a dictionary.  The law speaks at the class's declared
   parameter and [spec] does not instantiate types, so the type moves before
   the dictionary is supplied — the step the elaborator will take for the
   user, and the step through which an instance's grade reaches a proof. *)
let at_dictionary dictionary rule =
  let bound, _ = destruct_forall (conclusion rule) in
  Logic.specialise dictionary (instantiate_type_variables (type_match (type_of bound) (type_of dictionary) []) rule)

let preorder_fun =
  let d = make_variable ("d", preorder_at beta) in
  let x = make_variable ("x", pointwise_host)
  and y = make_variable ("y", pointwise_host)
  and z = make_variable ("z", pointwise_host) in
  let w = make_variable ("w", gamma) in
  let pointwise a b = make_forall (w, applied le_beta [ d; make_application (a, w); make_application (b, w) ]) in
  let first = pointwise x y and second = pointwise y z in
  instance "Test.preorder_fun" preorder ~head:pointwise_host ~context:[ d ] ~superclasses:[]
    ~methods:[ ("Test.le", make_application (le_fun, d)) ]
    [ le_fun_def ]
    (conj
       (generalise x (generalise w (Logic.specialise (make_application (x, w)) (at_dictionary d (law preorder "refl")))))
       (generalise_list [ x; y; z ]
          (discharge first
             (discharge second
                (generalise w
                   (modus_ponens
                      (modus_ponens
                         (specialise_list
                            [ make_application (x, w); make_application (y, w); make_application (z, w) ]
                            (at_dictionary d (law preorder "trans")))
                         (Logic.specialise w (assumption first)))
                      (Logic.specialise w (assumption second))))))))

(* The instance applied to a dictionary for the codomain. *)
let pointwise_instance element dictionary =
  make_application
    ( at_type preorder_fun.Type_class.constant
        (make_function_type (preorder_at element, preorder_at (make_function_type (gamma, element)))),
      dictionary )

(* The options carry a signature snapshot, so they must be taken after the
   declarations they are meant to print. *)
let show th = Printer.string_of_thm (Printer.options (Environment.syntax environment)) th

let support name = constant_support (signature ()) name

let () =
  run "a dictionary spells its type variable by a fixed Latin letter" (fun () ->
      let name = Instance_spec.dictionary_name ~type_class:(ident "Test.preorder") in
      check "the Greek letters keep their places, omicron among them"
        (List.map name ["α"; "κ"; "μ"; "ο"; "π"; "σ"; "ω"] =
         ["preorder_a"; "preorder_j"; "preorder_k"; "preorder_n"; "preorder_o"; "preorder_q"; "preorder_w"]);
      check "a final sigma and a Latin letter are escaped"
        (List.map name ["ς"; "o"] = ["preorder_t_cf82"; "preorder_t_o"]));
  run "a superclass is a field, so its laws hold by typing" (fun () ->
      (* No proof is needed: the coercion is an element of [preorder α], so
         the preorder's laws hold of it by typing alone. *)
      let e = make_variable ("d", order.Type_class.ty) in
      let coerced = make_application (order_super, e) in
      let inherited = generalise e (Logic.specialise coerced (law preorder "refl")) in
      check "reflexivity at an order is the preorder law at its superclass"
        (alpha_equal (conclusion inherited) (make_iterated_forall ([ e; x ], below coerced x x)));
      check "and asks for no proof of its own" (is_constructive inherited);
      check "an instance of the subclass is built from the superclass's"
        (support "Test.order_nat" = World.intuitionistic));
  run "an instance carries the grade of its law proof" (fun () ->
      check "a constructively proved instance is constructive"
        (support "Test.preorder_nat" = World.intuitionistic && is_constructive preorder_nat.Type_class.defining);
      check "an instance proved by excluded middle is classical"
        (support "Test.preorder_prop" = World.classical
        && at World.classical preorder_prop.Type_class.defining);
      check "using a generic law at the constructive instance stays constructive"
        (is_constructive (at_dictionary preorder_nat.Type_class.constant (law preorder "refl")));
      check "using it at the classical instance does not"
        (at World.classical (at_dictionary preorder_prop.Type_class.constant (law preorder "refl")));
      check "and the instance's own operations are untouched by either"
        (support "Test.le_nat" = World.intuitionistic && support "Test.le_prop" = World.intuitionistic));
  run "a parametric instance passes on the grade it is given" (fun () ->
      check "the instance itself costs no more than its own law proof"
        (support "Test.preorder_fun" = World.intuitionistic && is_constructive preorder_fun.Type_class.defining);
      check "applied to a constructive dictionary it stays constructive"
        (is_constructive
           (at_dictionary (pointwise_instance nat_type preorder_nat.Type_class.constant) (law preorder "refl")));
      check "applied to a classical one it is classical"
        (at World.classical
           (at_dictionary
              (pointwise_instance prop_type preorder_prop.Type_class.constant)
              (law preorder "trans"))));
  run "a class refuses what it cannot carve" (fun () ->
      let method_ name ty = { Type_class_spec.name = ident name; ty } in
      let presentation name methods =
        { Type_class_spec.name = ident name; parameter = "α"; superclasses = []; methods; laws = [] }
      in
      refused_with "a class with no operations at all" "class: a class must declare at least one method or superclass" (fun () ->
          Class_package.define environment ~superclasses:[] (presentation "Test.bare" []));
      refused_with "a class no operation of which mentions its parameter" "class: no operation mentions the parameter α" (fun () ->
          Class_package.define environment ~superclasses:[]
            (presentation "Test.detached" [ method_ "Test.stray" nat_type ]));
      refused_with "a method mentioning a second type variable" "class: the operation Test.confused mentions β, which is not the class parameter" (fun () ->
          Class_package.define environment ~superclasses:[]
            (presentation "Test.mixed" [ method_ "Test.confused" (make_function_type (alpha, beta)) ]));
      refused_with "a law named as a generated coherence law"
        "class: the law name coherence_1 is reserved for the coherence laws the package generates; give the law another name"
        (fun () ->
          let point = make_variable ("point", alpha) in
          Class_package.define environment ~superclasses:[]
            { (presentation "Test.pointed" [ method_ "Test.point" alpha ]) with
              laws = [ { Type_class_spec.name = ident "coherence_1"; statement = make_equation (point, point) } ] });
      refused_with "a superclass held at another type"
        "class: the superclass Test.preorder must be held at Test.preorder α, its dictionary at the parameter, not at Test.preorder nat"
        (fun () ->
          Class_package.define environment ~superclasses:[ preorder ]
            { (presentation "Test.misheld" [ method_ "Test.misheld_op" alpha ]) with
              superclasses = [ { Type_class_spec.name = ident "Test.preorder";
                                 ty = substitute_types [ (nat_type, to_type_variable alpha) ] preorder.Type_class.ty } ] });
      refused_with "an instance at a compound head with a variable"
        "instance: fun is applied to a compound type and to a type variable, so the instance could not be found again" (fun () ->
          Class_package.define_instance environment preorder
            {
              Instance_spec.name = ident "Test.preorder_bad";
              type_class = preorder.Type_class.name;
              head = make_function_type (nat_type, alpha);
              context = [];
              superclasses = [];
              methods = [ { Instance_spec.name = ident "Test.le"; value = le_nat } ];
            }
            truth));
  run "a class registers what a parse and a print need" (fun () ->
      let names = List.map Ident.to_string in
      check "a method takes its own class's dictionary"
        (names (Type_class.dictionaries environment (ident "Test.le")) = [ "Test.preorder" ]);
      check "and so does a superclass coercion"
        (names (Type_class.dictionaries environment (ident "Test.order.super_preorder")) = [ "Test.order" ]);
      check "an ordinary constant takes none"
        (Type_class.dictionaries environment (ident "Test.le_nat") = []);
      check "an instance is found by its class and head constructor"
        (Option.map Ident.to_string
           (Type_class.declared_instance environment ~type_class:(ident "Test.preorder") ~head:"nat")
        = Some "Test.preorder_nat");
      check "and is absent where none was declared"
        (Type_class.declared_instance environment ~type_class:(ident "Test.order") ~head:"prop" = None);
      check "the registered instance carries the unfoldings the package proved"
        (match Class_registry.find_at (Environment.syntax environment).classes ~type_class:(ident "Test.preorder") nat_type with
         | Some registered ->
             List.equal (fun a b -> alpha_equal (conclusion a) (conclusion b))
               registered.unfoldings preorder_nat.Type_class.unfoldings
             && registered.unfoldings <> []
         | None -> false);
      (* Sorts are compared after closure, so naming a class and naming it
         with its superclasses are the same constraint. *)
      check "a sort is closed under superclasses"
        (names (Type_class.sort environment [ ident "Test.order" ])
        = [ "Test.order"; "Test.preorder" ]);
      check "so naming a superclass as well changes nothing"
        (Type_class.sort environment [ ident "Test.order" ]
        = Type_class.sort environment [ ident "Test.preorder"; ident "Test.order" ]));
  run "direct definition APIs publish their class dictionary arguments" (fun () ->
      let dictionary = make_variable ("dictionary", preorder.ty) in
      let variable term = Definition_spec.Variable (destruct_variable term) in
      let presentation name recursive =
        let signature = List.fold_right (fun argument result -> make_function_type (type_of argument, result))
            (dictionary :: (if recursive then [make_variable ("n",nat_type); x] else [x])) alpha in
        let function_ = make_variable (name,signature) in
        let clause arguments body = {Definition_spec.quantified=[];arguments;body} in
        let clauses = if not recursive then [clause [variable dictionary;variable x] x] else
          let n = make_variable ("n",nat_type) in
          [clause [variable dictionary;Constructor (zero_term,[]);variable x] x;
           clause [variable dictionary;Constructor (constant "Suc",[variable n]);variable x]
             (applied function_ [dictionary;n;x])] in
        {Definition_spec.name=ident name;signature;context=[preorder.name];clauses} in
      List.iter (fun (name,recursive,define) ->
          let spec = presentation name recursive in
          let equations = define spec in
          check (name ^ ": direct constrained definitions retain closed constructive equations") (closed_constructive equations);
          check (name ^ ": direct constrained definitions register the declared class context")
            (Type_class.dictionaries environment spec.name = [preorder.name]);
          let arguments = (if recursive then [zero_term] else []) @ [x] in
          let expected = applied (constant name) (dictionary :: arguments) in
          let written = name ^ (if recursive then " Zero x" else " x") in
          let syntax = Environment.syntax environment in
          check (name ^ ": direct constrained definitions elaborate an implicit fixed dictionary")
            (alpha_equal (Parser.parse_term syntax ~fixed:[dictionary;x] written) expected);
          let printed = Printer.string_of_term {(Printer.options syntax) with fixed=[dictionary;x]} expected in
          check (name ^ ": direct constrained definitions hide the inferred dictionary and round trip")
            (not (contains printed "dictionary")
             && alpha_equal (Parser.parse_term syntax ~fixed:[dictionary;x] printed) expected))
        ["Test.direct_plain",false,(fun spec -> Definition.define environment ~simp:false spec);
         "Test.direct_variable",false,(fun spec -> (Definition.define_function environment spec).equations);
         "Test.direct_recursive",true,(fun spec -> (Definition.define_function environment spec).equations);
         "Test.direct_rich",true,(fun spec ->
           (Definition.define_match_function environment (Match_spec.of_definition spec)).equations)];
      let before = Environment.snapshot environment in
      let spec = presentation "Test.rejected_context" true in
      refused_with "a rejected constrained definition still reports its missing case"
        "define: the equations do not cover rejected_context Zero x"
        (fun () -> Definition.define_function environment {spec with clauses=List.tl spec.clauses});
      check "rejected constrained definitions preserve the signature and dictionary registry"
        (Environment.snapshot environment == before));
  run "superclass diamonds require and expose checked coherence" (fun () ->
      let define name supers =
        Class_package.define environment ~superclasses:supers
          { Type_class_spec.name = ident name; parameter = "α";
            superclasses = List.map (fun (class_ : Type_class.t) ->
                ({Type_class_spec.name = class_.name; ty = class_.ty} : Type_class_spec.superclass)) supers;
            methods = []; laws = [] } in
      let left = define "DiamondLeft.left" [preorder] in
      let right = define "DiamondRight.right" [preorder] in
      let diamond = define "Diamond.joined" [left; right] in
      let reversed = define "DiamondReversed.joined" [right; left] in
      let direct = define "DiamondDirect.joined" [preorder; left] in
      let syntax = Environment.syntax environment in
      List.iter (fun (class_ : Type_class.t) ->
          let scope = ["d", class_.ty] in
          let named = Ident.to_string class_.name ^ ": " in
          check (named ^ "shared ancestor resolution is certified by a class law")
            (List.length class_.coherence = 1 &&
             match Dictionary.resolve syntax ~scope preorder.ty with
             | Ok term -> type_equal (type_of term) preorder.ty
             | Error _ -> false);
          List.iter (fun theorem ->
              check (named ^ "coherence is a closed constructive equality")
                (context theorem = [] && hypotheses theorem = [] && is_constructive theorem
                 && is_equation (snd (strip_forall (conclusion theorem))))) class_.coherence;
          check (named ^ "an explicit exact dictionary remains authoritative")
            (match Dictionary.resolve syntax ~scope:(("p", preorder.ty) :: scope) preorder.ty with
             | Ok term -> alpha_equal term (make_variable ("p", preorder.ty))
             | Error _ -> false)) [diamond; reversed; direct];
      let left_projection = (Type_class.operation diamond left.name).constant in
      let ancestor_projection = (Type_class.operation left preorder.name).constant in
      let expected = applied ancestor_projection [applied left_projection [make_variable ("d", diamond.ty)]] in
      check_eq "independent parent dictionaries remain ambiguous" ~show:Fun.id
        "more than one dictionary for Test.preorder α is in scope: l and r"
        (match Dictionary.resolve syntax ~scope:["l", left.ty; "r", right.ty] preorder.ty with
         | Error message -> message | Ok _ -> "resolved");
      check "the coherence law chooses the declared canonical route"
        (match Dictionary.resolve syntax ~scope:["d", diamond.ty] preorder.ty with
         | Ok term -> alpha_equal term expected | Error _ -> false);
      let l = make_variable ("l", substitute_types [nat_type, to_type_variable alpha_type] left.ty)
      and r = make_variable ("r", substitute_types [nat_type, to_type_variable alpha_type] right.ty) in
      let malformed = Instance_spec.{
        name = ident "Diamond.incompatible"; type_class = diamond.name;
        head = nat_type; context = [l; r];
        superclasses = [{name = left.name; value = l}; {name = right.name; value = r}];
        methods = []} in
      Instance_spec.check malformed;
      check "the missing obligation is precisely an ancestor equality"
        (is_equation (Type_class.obligation diamond malformed));
      let before = Environment.signature environment in
      refused_with "independent parent dictionaries do not automatically satisfy coherence" "instance: the proof does not establish the laws" (fun () ->
          Class_package.define_instance environment diamond malformed Logic.truth);
      check "a rejected incoherent instance leaves the signature untouched"
        (Signature.same_declarations before (Environment.signature environment));
      (* Explicit projections still expose either branch; the class law now
         proves these branches equal rather than relying on a registry guess. *)
      check "explicit superclass projections remain well typed"
        (type_of expected = preorder.ty);
      check "an unambiguous chain still resolves"
        (match Dictionary.resolve syntax ~scope:["l", left.ty] preorder.ty with
         | Ok term -> alpha_equal term (applied ancestor_projection [make_variable ("l", left.ty)])
         | Error _ -> false));
  run "the packages add nothing to the kernel" (fun () ->
      (* What makes the construction conservative is that it is a composite of
         term definition, unique specification and comprehension.  That is a
         property of the source, so it is checked against the source rather
         than asserted in a comment. *)
      let read path =
        let channel = open_in_bin path in
        let text = really_input_string channel (in_channel_length channel) in
        close_in channel;
        text
      in
      let sources directory =
        Sys.readdir directory |> Array.to_list
        |> List.filter (fun name -> Filename.check_suffix name ".ml" || Filename.check_suffix name ".mli")
        |> List.map (fun name -> (Filename.concat directory name, read (Filename.concat directory name)))
      in
      let principles =
        [ "new_basic_definition"; "new_specification"; "new_basic_type_definition" ]
      in
      List.iter
        (fun (path, text) ->
          List.iter
            (fun principle ->
              check (path ^ " does not call " ^ principle) (not (contains text principle)))
            principles)
        (sources "../src/packages/class" @ sources "../src/packages/structure"));
  run "class laws print as themselves" (fun () ->
      (* The printer re-parses everything it prints and falls back to explicit
         [@c(...)] syntax, silently, whenever the round trip fails.  A law
         carrying a dictionary argument is the case that will break first. *)
      let printed =
        List.map show
          (List.map snd (preorder.Type_class.laws @ order.Type_class.laws)
          @ [ preorder_nat.Type_class.defining; preorder_fun.Type_class.defining ]
          @ preorder_nat.Type_class.unfoldings)
      in
      check "no class law falls back to explicit constant syntax" (not (List.exists (fun text -> contains text "@c(") printed));
      check "nor to explicit type syntax" (not (List.exists (fun text -> contains text "@ty(") printed)));
  run "multiple class constraints require parentheses" (fun () ->
      let parse text = Parser.parse_class (Theory.syntax theory) text in
      let grouped = parse "class (Prelude.Operations.zero α, Prelude.Operations.plus α) ⇒ Combined α where" in
      check "both superclasses are retained" (List.length grouped.Type_class_spec.superclasses = 2);
      refused_reporting "an unparenthesized list is rejected"
        "multiple class constraints require parentheses: (C α, D β) ⇒ …"
        (fun () -> parse "class Prelude.Operations.zero α, Prelude.Operations.plus α ⇒ Combined α where");
      let single = parse "class Prelude.Operations.zero α ⇒ Single α where" in
      check "a single constraint needs no parentheses" (List.length single.Type_class_spec.superclasses = 1));
  run "class methods and laws are separated by commas" (fun () ->
      let syntax = Theory.syntax theory in
      let laws = Parser.parse_class syntax
          "class Laws α where op : α → α satisfying first: op x = x, second: op (op x) = x" in
      check "both laws are retained" (List.length laws.Type_class_spec.laws = 2);
      let methods = Parser.parse_class syntax
          "class Methods α where\n  /// The first.\n  first : α → α,\n  /// The second.\n  second : α\n  satisfying\n    /// Fixed.\n    fixed: first second = second,\n    /// Twice.\n    twice: first (first x) = first x" in
      check "both methods and both laws are retained"
        (List.length methods.Type_class_spec.methods = 2 && List.length methods.Type_class_spec.laws = 2);
      let scope = Namespace.open_namespace (ident "Prelude.Nat") Namespace.empty in
      let cases = Parser.parse_class syntax ~scope
          "class Cases α where op : α → α satisfying first: case n of Zero ⇒ op x = x | Suc k ⇒ op x = x, second: op x = x" in
      check "case alternatives remain inside a named law"
        (List.length cases.Type_class_spec.laws = 2);
      let header text = Parser.parse_instance_header_range syntax ~scope
          (Source.whole (Source.make ~uri:"Instance.grd" ~version:0 text)) |> success in
      let instance = header "instance Prelude.Operations.zero nat" in
      let notated = header "instance Prelude.Operations.zero ℕ" in
      check "an instance header may name its type by notation"
        (type_equal instance.instance_head notated.instance_head && instance.instance_name = notated.instance_name);
      refused_reporting "bars are alternatives, not class-law separators"
        "separate class laws with commas, not |"
        (fun () -> Parser.parse_class syntax
          "class Laws α where op : α → α satisfying first: op x = x | second: op (op x) = x");
      refused_reporting "structure fields reject bars"
        "separate structure fields with commas, not |"
        (fun () -> Parser.parse_command syntax "structure pair α = left : α | right : α");
      refused_reporting "structure fields reject conjunction separators"
        "separate structure fields with commas, not and"
        (fun () -> Parser.parse_command syntax "structure pair α = left : α and right : α");
      refused_reporting "codata observations reject conjunction separators"
        "separate codata observations with commas, not and"
        (fun () -> Parser.parse_codata syntax "codata sequence α where head : α and tail : sequence α");
      check "record is no longer a declaration keyword" (not (List.mem "record" Keywords.commands));
      refused_reporting "the retired record spelling is rejected" "expected alias"
        (fun () -> Parser.parse_command syntax "record pair α = left : α, right : α");
      refused_reporting "class methods reject bars"
        "separate class methods with commas, not |"
        (fun () -> Parser.parse_class syntax "class Operations α where first : α | second : α");
      refused_reporting "class methods reject conjunction separators"
        "separate class methods with commas, not and"
        (fun () -> Parser.parse_class syntax "class Operations α where first : α and second : α");
      refused_reporting "class laws reject conjunction separators"
        "separate class laws with commas, not and"
        (fun () -> Parser.parse_class syntax
          "class Laws α where op : α → α satisfying first: op x = x and second: op (op x) = x"));
  run "generic class conversions resolve without inventing dictionaries" (fun () ->
      let define name =
        Class_package.define environment ~superclasses:[]
          { Type_class_spec.name = ident name; parameter = "α"; superclasses = [];
            methods = [{Type_class_spec.name = ident (name ^ "_op"); ty = make_function_type (alpha, alpha)}];
            laws = [] } in
      let source = define "Conversion.source"
      and alternate = define "Conversion.alternate"
      and target = define "Conversion.target"
      and next = define "Conversion.next" in
      let operation (class_ : Type_class.t) = List.hd class_.methods in
      let convert name (from : Type_class.t) (into : Type_class.t) =
        let dictionary = make_variable ("d", from.ty) in
        instance name into ~head:alpha ~context:[dictionary] ~superclasses:[]
          ~methods:[Ident.to_string (operation into).name,
                    make_application ((operation from).constant, dictionary)] [] truth in
      let first = convert "Conversion.target_of_source" source target
      and second = convert "Conversion.next_of_target" target next in
      let syntax () = Environment.syntax environment in
      let d = make_variable ("d", source.ty) in
      let expected = make_application (first.constant, d) in
      check "an abstract carrier resolves a proved generic conversion"
        (match Dictionary.resolve (syntax ()) ~scope:["d", source.ty] target.ty with
         | Ok term -> alpha_equal term expected | Error _ -> false);
      check "generic conversion chains preserve their dictionary arguments"
        (match Dictionary.resolve (syntax ()) ~scope:["d", source.ty] next.ty with
         | Ok term -> alpha_equal term (make_application (second.constant, expected)) | Error _ -> false);
      check "an exact local dictionary remains authoritative"
        (match Dictionary.resolve (syntax ()) ~scope:["d", source.ty; "t", target.ty] target.ty with
         | Ok term -> alpha_equal term (make_variable ("t", target.ty)) | Error _ -> false);
      check "an absent prerequisite does not invent a dictionary"
        (match Dictionary.resolve (syntax ()) ~scope:[] target.ty with
         | Error _ -> true | Ok _ -> false);
      let identity = make_abstraction (x, x) in
      let head_operation = instantiate [nat_type, to_type_variable alpha] identity in
      let concrete = instance "Conversion.target_nat" target ~head:nat_type ~superclasses:[]
          ~methods:[Ident.to_string (operation target).name, head_operation] [] truth in
      let target_nat = substitute_types [nat_type, to_type_variable alpha] target.ty in
      check "a concrete instance takes precedence over generic conversions"
        (match Dictionary.resolve (syntax ()) ~scope:[] target_nat with
         | Ok term -> alpha_equal term concrete.constant | Error _ -> false);
      let competing = convert "Conversion.target_of_alternate" alternate target in
      check "two applicable conversions are reported as ambiguous"
        (match Dictionary.resolve (syntax ())
                 ~scope:["d", source.ty; "a", alternate.ty] target.ty with
         | Error message -> contains message "more than one generic instance"
         | Ok _ -> false);
      check "an unavailable conversion does not block the available one"
        (match Dictionary.resolve (syntax ()) ~scope:["d", source.ty] target.ty with
         | Ok term -> alpha_equal term expected | Error _ -> false);
      let _cycle = convert "Conversion.source_of_next" next source in
      check "cyclic generic contexts terminate with no fabricated dictionary"
        (match Dictionary.resolve (syntax ()) ~scope:[] next.ty with
         | Error _ -> true | Ok _ -> false);
      check "a cycle does not hide an available base dictionary"
        (match Dictionary.resolve (syntax ()) ~scope:["d", source.ty] next.ty with
         | Ok term -> alpha_equal term (make_application (second.constant, expected)) | Error _ -> false);
      check "both conversion proofs retain their constructive grade"
        (is_constructive first.defining && is_constructive competing.defining);
      let other = convert "Conversion.other_target_of_source" source target in
      check "generic conversions do not acquire unsupported leaf coherence"
        (not (Dictionary.coherent (syntax ()) expected (make_application (other.constant, d))));
      let spec context = Instance_spec.{
          name = ident "Conversion.invalid"; type_class = target.name;
          head = alpha; context; superclasses = [];
          methods = [{name = (operation target).name; value = identity}]} in
      refused_with "unconstrained generic heads are rejected"
        "instance: a variable-head instance requires a class context"
        (fun () -> Instance_spec.check (spec []));
      refused_with "generic prerequisites cannot mention an unrelated carrier"
        "instance: a variable-head context must constrain the head variable"
        (fun () -> Instance_spec.check (spec [make_variable ("d", substitute_types [beta, to_type_variable alpha] source.ty)]));
      let header text = Parser.parse_instance_header_range (syntax ())
          (Source.whole (Source.make ~uri:"Conversion.grd" ~version:0 text)) |> success in
      let written = header "instance Conversion.source α ⇒ Conversion.target α"
      and renamed = header "instance Conversion.source β ⇒ Conversion.target β" in
      check "generic instance names depend on prerequisite classes, not variable spelling"
        (written.instance_name = renamed.instance_name
         && Ident.basename written.instance_name = "target_of_source");
      fails_reporting "the parser rejects an unconstrained variable head"
        "a variable-head instance requires a class context"
        (fun () -> header "instance Conversion.target α"));
  finish ()
