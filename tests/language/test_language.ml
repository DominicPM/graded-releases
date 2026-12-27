(* The language boundary: scoped syntax, structured presentations, and execution. *)
open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Arithmetic.Natural.Addition"; "Data.List.Basic"; "Data.Maybe.Basic"; "Prelude.Unit"] end)
open Fixture

let id = Ident.of_string
let theory_name = Theory_name.of_string

let list_scope = Namespace.open_namespace (id "Data.List.Basic") Namespace.empty

let list_type = type_ "Data.List.Basic.list" [alpha_type]

let list elements = spine ~empty:"Data.List.Basic.Nil" ~cons:"Data.List.Basic.Cons" (type_ "Data.List.Basic.list" [nat_type]) elements

(* The datatypes by name: an entry holds facts proved when first cited,
   which no structural comparison may force or inspect. *)
let snapshot () = (types (Environment.signature environment), constants (Environment.signature environment),
                   List.map (fun (name, _) -> Ident.to_string name) (Datatype.datatypes environment))

let closed th = grade th = World.intuitionistic && context th = [] && hypotheses th = []

let define text = Definition.define environment (Parser.parse_definition (Environment.syntax environment) ~scope:list_scope text)

(* A definition rejected as not structurally recursive: its name, the
   equation of each offending call, and the rejection a theory reports. *)
let not_structural name ~function_ ~equations expected f =
  match f () with
  | _ -> check (name ^ " (no failure)") false
  | exception Definition.Not_structural {name = defined; calls; unfolding_limit} ->
      check (name ^ ": names the function") (defined = function_);
      check (name ^ ": the calls' equations") (List.map fst calls = equations);
      check (name ^ ": no map stopped unfolding") (not unfolding_limit);
      let actual = Definition.not_structural_message environment ~calls ~unfolding_limit in
      check (name ^ ": " ^ actual) (actual = expected)

let () =
  run "fragment scanning retains bracket semantics without quadratic allocation" (fun () ->
      let scan ?(squares = false) ?(unmatched_stops = false) words =
        let tokens = Array.of_list words in
        Fragment.scan ~squares ~unmatched_stops ~constructs:false
          ~spelling:(fun i -> if i < Array.length tokens then Some tokens.(i) else None)
          ~stop:(fun ~arms:_ _ -> false) 0 in
      check "nested square and parenthesis pairs close correctly"
        (scan ~squares:true ["["; "["; "("; "]"; ")"; "]"; "]"] = Fragment.Stopped 7);
      check "a mismatched closer is located" (scan ["("; "}"] = Fragment.Unexpected 1);
      check "unmatched closers can stop" (scan ~unmatched_stops:true [")"] = Fragment.Stopped 0);
      check "an unclosed opener is located"
        (scan ["("; "{"] = Fragment.Unclosed {opener = 1; closing = "}"; stop = 2});
      let count = 1_500 in
      let words = List.init count (fun _ -> "(") @ List.init count (fun _ -> ")") in
      let allocated = Gc.allocated_bytes () in
      let result = scan words in
      let allocated = Gc.allocated_bytes () -. allocated in
      check "deep balanced nesting reaches the end" (result = Fragment.Stopped (2 * count));
      check "nesting uses bounded allocation" (allocated < 5_000_000.);
      check "scanning observes its work limit"
        (try ignore (Work_budget.with_limit ~steps:10 ~poll:ignore (fun () -> scan words)); false
         with Work_budget.Exhausted -> true));
  run "hierarchical identifiers and lookup" (fun () ->
      check "declaration member path" (Ident.components (id "Data.List.Basic.list.induct") = ["Data"; "List"; "Basic"; "list"; "induct"]);
      check "path components" (Ident.components (id "Data.List.Basic.map") = ["Data"; "List"; "Basic"; "map"]);
      List.iter (fun bad -> refused_with ("reject identifier " ^ bad)
          ("“" ^ bad ^ "” is not a name: each dot-separated component begins with a letter or _ and continues with letters, digits, subscript digits, _, ' or combining marks")
          (fun () -> id bad))
        [""; ".List"; "Data.List.Basic."; "Data.List.Basic..map"; "Data.List.Basic.a-b"];
      check "qualified lookup" (type_equal (Parser.parse_type (Environment.syntax environment) "Data.List.Basic.list α") list_type);
      check "open type lookup" (type_equal (Parser.parse_type (Environment.syntax environment) ~scope:list_scope "list α") list_type);
      check "open constant lookup" (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:list_scope "Cons") (Parser.parse_term (Environment.syntax environment) "Data.List.Basic.Cons"));
      check "opens are local" (is_variable (Parser.parse_term (Environment.syntax environment) "Cons"));
      let both = Namespace.open_namespace (id "Data.Maybe.Basic") list_scope in
      refused_at "ambiguous constants" ~at:"1:1" "ambiguous identifier map: Data.List.Basic.map, Data.Maybe.Basic.map [elaboration.failed]" (fun () -> Parser.parse_term (Environment.syntax environment) ~scope:both "map");
      check "qualification removes ambiguity"
        (is_constant (Parser.parse_term (Environment.syntax environment) ~scope:both "Data.List.Basic.map"));
      let local = Namespace.enter (id "Data.Maybe.Basic") both in
      check "current namespace wins"
        (fst (destruct_constant (Parser.parse_term (Environment.syntax environment) ~scope:local "map")) = "Data.Maybe.Basic.map");
      let alias = Namespace.alias "L" (id "Data.List.Basic") both in
      check "type alias" (type_equal (Parser.parse_type (Environment.syntax environment) ~scope:alias "L.list α") list_type);
      check "open a namespace alias"
        (type_equal (Parser.parse_type (Environment.syntax environment) ~scope:(Namespace.open_namespace (id "L") alias) "list α") list_type);
      check "constant alias" (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:alias "L.Cons") (Parser.parse_term (Environment.syntax environment) "Data.List.Basic.Cons"));
      let rooted = Namespace.alias "Data" (id "Data.Maybe.Basic") Namespace.empty in
      check "an alias repeating a canonical root never captures a canonical name"
        (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:rooted "Data.List.Basic.Cons") (Parser.parse_term (Environment.syntax environment) "Data.List.Basic.Cons"));
      check "an alias repeating a canonical root abbreviates what only its expansion has"
        (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:rooted "Data.Just") (Parser.parse_term (Environment.syntax environment) "Data.Maybe.Basic.Just"));
      refused_at "qualified typos do not become variables" ~at:"1:1" "unknown qualified name Data.List.Basic.mpa [elaboration.unknown]" (fun () -> Parser.parse_term (Environment.syntax environment) "Data.List.Basic.mpa");
      refused_at "qualified type typos do not become type variables" ~at:"1:1" "unknown qualified name Data.List.Basic.lits [elaboration.type]" (fun () -> Parser.parse_type (Environment.syntax environment) "Data.List.Basic.lits α");
      check "bound variables shadow open constants"
        (alpha_equal (Parser.parse_term (Environment.syntax environment) ~scope:list_scope "λmap:nat. map")
           (make_abstraction (make_variable ("map", nat_type), make_variable ("map", nat_type))));
      check "qualified binder types retain the binder dot"
        (alpha_equal (Parser.parse_prop (Environment.syntax environment) "∀x:Prelude.Unit.unit.x = x") (Parser.parse_prop (Environment.syntax environment) "∀x:Prelude.Unit.unit. x = x"));
      check "capitalised binders retain the binder dot"
        (alpha_equal (Parser.parse_prop (Environment.syntax environment) "∀P.P ⇒ P") (Parser.parse_prop (Environment.syntax environment) "∀P. P ⇒ P")));

  run "parsing produces structured values without declarations" (fun () ->
      let before = snapshot () in
      let scope = Namespace.enter (id "SyntaxTest") Namespace.empty in
      let spec = Parser.parse_datatype (Environment.syntax environment) ~scope "data list α\n = Nil\n | Cons α (list α)" in
      check "datatype fields"
        (spec = { Datatype_spec.parameters = ["α"]; sorts = [ { name = id "SyntaxTest.list"; constructors = [
                    {name = id "SyntaxTest.Nil"; arguments = []};
                    {name = id "SyntaxTest.Cons"; arguments = [Field (make_type_variable "α"); Rec 0]}] } ] });
      let fun_spec = Parser.parse_definition (Environment.syntax environment) ~scope:list_scope
          "fun language_reverse : list α → list α where
             language_reverse Nil = Nil |
             language_reverse (Cons x xs) = language_reverse xs ++ [x]" in
      check "signature retained"
        (type_equal fun_spec.signature (Parser.parse_type (Environment.syntax environment) ~scope:list_scope "list α → list α"));
      check "two flat clauses" (List.length fun_spec.clauses = 2);
      check "parser has no declaration effects" (snapshot () = before);
      refused_at "single colon required" ~at:"1:10" "found “:” [parse.expected]" (fun () -> Parser.parse_definition (Environment.syntax environment) "fun bad :: nat → nat where bad x = x");
      refused_at "signature required" ~at:"1:9" "expected “:”, found “where” [parse.expected]" (fun () -> Parser.parse_definition (Environment.syntax environment) "fun bad where bad x = x");
      refused_at "result signature checked" ~at:"1:35" "cannot unify prop with nat [elaboration.failed]" (fun () -> Parser.parse_definition (Environment.syntax environment) "fun bad : nat → nat where bad x = ⊤");
      refused_at "header and clauses agree" ~at:"1:27" "the equations must define the function in the header [declaration.failed]" (fun () -> Parser.parse_definition (Environment.syntax environment) "fun bad : nat → nat where other x = x");
      (* Which keyword introduces a constant is not a matter of taste: the
         equations decide, and each command refuses the other's shape. *)
      refused_reporting "a simple equation is not a fun"
        "a definition without constructor patterns is introduced with def, not fun"
        (fun () -> Parser.parse_definition (Environment.syntax environment) "fun bad : nat → nat where bad x = x");
      refused_reporting "a constructor pattern is not a def"
        "a definition matching on a constructor is introduced with fun, not def"
        (fun () -> Parser.parse_definition (Environment.syntax environment) ~scope:list_scope
            "def bad : list α → nat where bad Nil = Zero | bad (Cons h t) = Zero");
      refused_at "nonuniform nested recursion" ~at:"1:42" "constructor Bad: the recursive occurrence bad nat must use the declared parameters, as bad α: a nonuniform occurrence is supported only as a field of its own, not inside another type [datatype.non_regular]" (fun () -> Parser.parse_datatype (Environment.syntax environment) "data bad α = Bad α (Data.List.Basic.list (bad nat))");
      refused_at "polymorphic recursion" ~at:"1:70" "polymorphic recursion is not supported: bad is declared at list α → nat but called here at list (list α) → nat; a recursive call is at the type of the header [elaboration.type]" (fun () -> Parser.parse_definition (Environment.syntax environment) ~scope:list_scope "fun bad : list α → nat where bad Nil = Zero | bad (Cons x xs) = Suc (bad (Cons (Cons x Nil) Nil))");
      refused_at "polymorphic recursion at another argument" ~at:"1:72" "polymorphic recursion is not supported: bad is declared at nat → list α → nat but called here at nat → list (list α) → nat; a recursive call is at the type of the header [elaboration.type]" (fun () -> Parser.parse_definition (Environment.syntax environment) ~scope:list_scope "fun bad : nat → list α → nat where bad n Nil = n | bad n (Cons x xs) = bad n (Cons (Cons x Nil) Nil)");
      refused_at "an ill-typed recursive call is not polymorphic recursion" ~at:"1:74" "cannot unify list α with α [elaboration.application]" (fun () -> Parser.parse_definition (Environment.syntax environment) ~scope:list_scope "fun bad : list α → nat where bad Nil = Zero | bad (Cons x xs) = Suc (bad x)");
      refused_at "recursion to the left of an arrow" ~at:"1:20" "a field may not take bad as an argument of a function [declaration.failed]" (fun () -> Parser.parse_datatype (Environment.syntax environment) "data bad α = Bad α (bad α → nat)");
      check "failed parses have no effects" (snapshot () = before));

  run "programmatic declarations need no parser" (fun () ->
      let dt = List.hd (Package.define_types environment { Datatype_spec.parameters = ["α"]; sorts = [ { name = id "Direct.box"; constructors = [{name = id "Direct.Box"; arguments = [Field alpha_type]}] } ] }) in
      check "direct datatype construction" (closed dt.recursion);
      let var = ("x", alpha_type) in
      let spec = {
        Definition_spec.name = id "Direct.identity";
        context = [];
        signature = make_function_type (alpha_type, alpha_type);
        clauses = [{quantified = []; arguments = [Variable var]; body = make_variable var}] } in
      let th = Definition.define environment spec in
      check "direct function construction" (closed th);
      check "identity equation"
        (alpha_equal (conclusion th) (Parser.parse_prop (Environment.syntax environment) "∀x:α. Direct.identity x = x"));
      let before = snapshot () in
      refused_with "unbound body variable" "define: the right side of equation 1 mentions y, which is neither bound by its patterns nor a constant in scope" (fun () ->
          Definition.define environment {spec with name = id "Direct.bad";
            clauses = [{quantified = []; arguments = [Variable var]; body = make_variable ("y", alpha_type)}]});
      refused_with "duplicate argument variables" "define: equation 1 binds x more than once in its patterns" (fun () ->
          Definition.define environment {Definition_spec.name = id "Direct.bad"; signature = make_function_type (alpha_type, spec.signature);
context = [];
            clauses = [{quantified = []; arguments = [Variable var; Variable var]; body = make_variable var}]});
      refused_with "empty equations" "define: expected at least one equation" (fun () -> Definition.define environment {spec with name = id "Direct.bad"; clauses = []});
      refused_with "duplicate datatype parameters" "data: the parameters must be distinct" (fun () -> List.hd (Package.define_types environment { Datatype_spec.parameters = ["α"; "α"]; sorts = [ { name = id "Direct.bad"; constructors = [{name = id "Direct.Bad"; arguments = [Field alpha_type]}] } ] }));
      check "invalid structured values leave no declarations" (snapshot () = before));

  run "structured datatype presentations preserve phantom parameter order" (fun () ->
      let datatype = List.hd (Package.define_types environment { Datatype_spec.parameters = ["β"; "α"]; sorts = [ { name = id "Direct.marker"; constructors = [{name = id "Direct.Marked"; arguments = []}] } ] }) in
      check "both phantom parameters survive in the type"
        (type_equal datatype.ty (make_type (Environment.signature environment)
           ("Direct.marker", [beta_type; alpha_type])));
      check "a nullary constructor needs no inhabitance of either parameter"
        (closed (Datatype.inhabited environment datatype)
         && is_exists (conclusion (Datatype.inhabited environment datatype))));

  run "function equations and capture avoidance" (fun () ->
      let identity = define "def use_map : nat → nat where use_map map = map" in
      check "patterns bind names that also denote open functions"
        (alpha_equal (conclusion identity) (Parser.parse_prop (Environment.syntax environment) "∀map:nat. use_map map = map"));
      let _ = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data Small.flag = Small.off | Small.on")) in
      let flag_scope = Namespace.open_namespace (id "Small") Namespace.empty in
      let flag = Definition.define environment (Parser.parse_definition (Environment.syntax environment) ~scope:flag_scope
          "fun flag_test : flag → prop where flag_test off = ⊥ | flag_test on = ⊤") in
      check "lowercase constructors are classified by the signature" (closed flag);
      let before = snapshot () in
      refused_with "all constructors required" "define: the equations do not cover incomplete (Data.List.Basic.Cons x l')" (fun () -> define "fun incomplete : list α → nat where incomplete Nil = Zero");
      not_structural "recursive calls descend" ~function_:"looping" ~equations:[2] "define: the recursive call looping (Data.List.Basic.Cons h t) in equation 2 is not on an immediate subterm of a pattern; for well-founded recursion, give a `termination` clause" (fun () -> define
          "fun looping : list α → nat where looping Nil = Zero | looping (Cons h t) = looping (Cons h t)");
      not_structural "shadowed field is not a recursive child" ~function_:"shadow" ~equations:[2] "define: the recursive call shadow Data.List.Basic.Nil in equation 2 is not on an immediate subterm of a pattern; for well-founded recursion, give a `termination` clause" (fun () -> define
          "fun shadow : list nat → nat where shadow Nil = Zero | shadow (Cons h t) = (λt:list nat. shadow t) Nil");
      check "failed functions roll back" (snapshot () = before));

  run "scoped printing and list notation" (fun () ->
      check "short type display" ((Printer.string_of_type_in (Printer.options (Environment.syntax environment))) list_scope list_type = "list α");
      check "qualified type display" ((Printer.string_of_type (Printer.options (Environment.syntax environment))) list_type = "Data.List.Basic.list α");
      let map = Parser.parse_term (Environment.syntax environment) "Data.List.Basic.map" in
      check "short constant display" ((Printer.string_of_term_in (Printer.options (Environment.syntax environment))) list_scope map = "map");
      let both = Namespace.open_namespace (id "Data.Maybe.Basic") list_scope in
      let shadowing = Namespace.alias "Data" (id "Data.Maybe.Basic") Namespace.empty in
      let explicit = (Printer.Round_trip.string_of_type_in (Printer.options (Environment.syntax environment))) shadowing list_type in
      check "printing survives a namespace alias that shadows a canonical path"
        (type_equal (Parser.parse_type (Environment.syntax environment) ~scope:shadowing explicit) list_type);
      check "ambiguous names stay qualified" ((Printer.string_of_term_in (Printer.options (Environment.syntax environment))) both map = "Data.List.Basic.map");
      let capture = Parser.parse_term (Environment.syntax environment) "λmap:nat. Data.List.Basic.map" in
      let printed = (Printer.string_of_term_in (Printer.options (Environment.syntax environment))) list_scope capture in
      check "display preserves constant identity" (String.contains printed '.');
      refused_at "unopened list notation" ~at:"1:1" "found “[” [parse.expected]" (fun () -> Parser.parse_term (Environment.syntax environment) "[Zero]");
      check "list literal" (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:list_scope "[Zero; Suc Zero]") (list [zero_term; make_successor zero_term]));
      check "list display" ((Printer.string_of_term_in (Printer.options (Environment.syntax environment))) list_scope (list [zero_term; make_successor zero_term]) = "[Zero; Suc Zero]");
      check "empty literal" (term_equal (Parser.parse_term (Environment.syntax environment) ~scope:list_scope "([]:Data.List.Basic.list nat)") (list []));
      refused_at "mixed list element types" ~at:"1:1" "cannot unify nat with prop [elaboration.application]" (fun () -> Parser.parse_term (Environment.syntax environment) ~scope:list_scope "[Zero; ⊤]");
      refused_at "missing list terminator" ~at:"1:1" "unclosed “[”: expected “]”, found the end of the input [parse.expected]" (fun () -> Parser.parse_term (Environment.syntax environment) ~scope:list_scope "[Zero");
      refused_at "trailing list separator" ~at:"1:7" "found “]” [parse.expected]" (fun () -> Parser.parse_term (Environment.syntax environment) ~scope:list_scope "[Zero;]");
      refused_at "missing list element" ~at:"1:2" "found “;” [parse.expected]" (fun () -> Parser.parse_term (Environment.syntax environment) ~scope:list_scope "[;Zero]"));

  run "language session scopes" (fun () ->
      let session, _ = Theory.execute (Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple (Environment.snapshot environment) ~name:(theory_name "SessionTest")) "namespace Nested where" in
      let session, _ = Theory.execute session "data switch = Off | On" in
      let session, result = Theory.execute session
          "fun enabled : switch → prop where enabled Off = ⊥ | enabled On = ⊤" in
      check "command evaluates through the definition package"
        (match result with Theory.Definition th -> closed th | _ -> false);
      let nested, _ = Theory.execute session "namespace Inner where" in
      let nested, _ = Theory.execute nested "open Data.List.Basic" in
      let nested, _ = Theory.execute nested "import Data.Maybe.Basic as M" in
      check "parent namespace lookup"
        (is_constant (Theory.parse_term nested "On"));
      let nested, _ = Theory.execute nested "def singleton : α → M.maybe α where singleton x = M.Just x" in
      let restored, _ = Theory.execute nested "end" in
      check "opens are restored" (is_variable (Theory.parse_term restored "Cons"));
      refused_at "aliases are restored" ~at:"1:1" "unknown qualified name M.Just [elaboration.unknown]" (fun () -> Theory.parse_term restored "M.Just");
      let root, _ = Theory.execute restored "end" in
      check "declarations survive namespace end" (is_constant (Theory.parse_term root "SessionTest.Nested.Inner.singleton"));
      check "scope returns to root" (is_variable (Theory.parse_term root "On"));
      refused_with "unmatched end" "end: no namespace is open" (fun () -> Theory.execute root "end"));

  run "structured relation declarations" (fun () ->
      let before = snapshot () in
      let spec = (Parser.parse_relation (Environment.syntax environment))
          "inductive Language.reach (q:nat→nat→prop) (p:nat→nat→prop) : nat→nat→prop where
           p x y ⇒ reach x y | q x y ∧ reach y z ⇒ reach x z" in
      check "relation parsing has no declaration effects" (snapshot () = before);
      check "explicit parameters keep header order" (List.map fst spec.parameters = ["q"; "p"]);
      let reach = List.hd (Inductive.define environment spec).relations in
      check "package preserves parameter order"
        (List.map (fun v -> fst (destruct_variable v)) reach.params = ["q"; "p"]);
      check "rule-local variables are generalised"
        (List.length (fst (strip_forall (conclusion (List.hd reach.rules)))) = 2);
      let _, result = Theory.execute (Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple (Environment.snapshot environment) ~name:(theory_name "SessionRelation"))
          "coinductive Language.forever (r:nat→prop) (a0:nat) : nat→prop where forever (Suc n) ⇒ forever n" in
      check "coinductive command avoids unused parameter capture"
        (match result with
         | Theory.Relation {relations = [ relation ]; _} ->
             relation.kind = Inductive.Coinductive
             && List.map (fun v -> fst (destruct_variable v)) relation.params = ["r"; "a0"]
             && snd (strip_applications relation.const) = relation.params
             && grade relation.cases = World.intuitionistic
             && hypotheses relation.cases = []
         | _ -> false);
      let before = snapshot () in
      refused_with "relation header must match the rules" "inductive: the rule ∀x y. p x y ⇒ Language.reach x y concludes reach, not wrong, the relation the header declares" (fun () ->
          Inductive.define environment {spec with relations = List.map (fun (relation : Relation_spec.relation) -> {relation with name = id "Language.wrong"}) spec.relations});
      refused_with "negative recursion is rejected" "inductive: the premise Language.negative n ⇒ ⊥ is not monotone in Language.negative: Language.negative n ⇒ ⊥ uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator" (fun () ->
          Inductive.define environment ((Parser.parse_relation (Environment.syntax environment))
            "inductive Language.negative : nat→prop where (negative n ⇒ ⊥) ⇒ negative n"));
      refused_at "repeated relation parameters" ~at:"1:74" "statement: fixed parameters must be distinct variables [parse.input]" (fun () ->
          Inductive.define environment ((Parser.parse_relation (Environment.syntax environment))
            "inductive Language.duplicate (p:nat) (p:nat) : nat→prop where duplicate p"));
      check "failed relation declarations roll back" (snapshot () = before));

  run "a declaration's members include those nested in the declarations it inherits" (fun () ->
      let names = ["L.P.y"; "L.P.Q.x"; "L.P.Q.w"; "L.P.w"; "L.P.Q.R.deep"; "L.S.T.same"; "L.P.Q.same"; "I.A.B.fact"; "I.A.own"; "I.Other.fact"; "J.fact"] in
      let exists name = List.mem name names in
      (* Whatever a scope resolves or refuses, the cheap test says it may. *)
      let resolve scope text =
        let may = Namespace.may_resolve scope ~exists (fun visit -> List.iter visit names) (id text) in
        match Namespace.resolve scope ~exists (id text) with
        | found -> check ("the cheap test admits " ^ text) (found = None || may); Option.map Ident.to_string found
        | exception (Refusal.Refused _ as refused) -> check ("the cheap test admits the ambiguous " ^ text) may; raise refused in
      let nest path inner = Namespace.nest_members (id path) (id inner) in
      let locale = Namespace.members (id "L") Namespace.empty
                   |> Namespace.inherit_members (id "L.P") |> Namespace.inherit_members (id "L.S")
                   |> nest "L.P" "L.P.Q" |> nest "L.P.Q" "L.P.Q.R" |> nest "L.S" "L.S.T" in
      let found what expected scope text = check_eq what ~show:(function Some name -> name | None -> "nothing") expected (resolve scope text) in
      found "a parent's own member" (Some "L.P.y") locale "y";
      found "a grandparent's member" (Some "L.P.Q.x") locale "x";
      found "a great grandparent's member" (Some "L.P.Q.R.deep") locale "deep";
      found "a nearer parent hides a farther one" (Some "L.P.w") locale "w";
      (match resolve locale "same" with
       | exception Refusal.Refused {reason = message; _} -> check_eq "the same level cannot choose" ~show:Fun.id
           "ambiguous identifier same: L.P.Q.same, L.S.T.same" message
       | _ -> check "a name the same level provides twice is ambiguous" false);
      let aliased = Namespace.alias "P" (id "L.P") locale in
      found "a qualifier may omit a nested declaration" (Some "L.P.Q.x") aliased "P.x";
      found "or keep it" (Some "L.P.Q.x") aliased "P.Q.x";
      found "and omit it only in part" (Some "L.P.Q.R.deep") aliased "P.Q.deep";
      found "a name nothing has stays unknown" None aliased "P.missing";
      let global = Namespace.empty |> nest "I" "I.A" |> nest "I.A" "I.A.B" in
      found "a canonical qualifier is elided too" (Some "I.A.B.fact") global "I.fact";
      found "and prefers the member it has" (Some "I.A.own") global "I.own";
      found "but not another declaration's" None global "J.nothing";
      found "the record belongs to no lexical scope" (Some "I.A.B.fact")
        (Namespace.keep_nested ~from:global (Namespace.enter (id "Other") Namespace.empty)) "I.fact";
      found "and is inherited with the exports of imports" (Some "I.A.B.fact")
        (Namespace.inherit_exports [global] Namespace.empty) "I.fact");

  finish ()
