(** Import joins retain nominal identities, facts and package registrations. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let id = Ident.of_string
let theory_name = Theory_name.of_string

(* The theories here import no prelude, so a datatype standing for any
   type gives a constructor an argument: an enumeration numbers its
   constructors by the prelude's natural numerals. *)
let base = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "Base")

let branch name command = Theory.import ~name:(Theory_name.of_string name) base [] |> fun theory -> fst (Theory.execute theory command)

let () =
  run "mutual relation labels export their own reconstructed introduction" (fun () ->
      let source = branch "Parity"
          "inductive even : nat → prop and odd : nat → prop where \
           even Zero | successor: even n ⇒ odd (Suc n) | successor: odd n ⇒ even (Suc n)" in
      let target = Theory.import ~name:(theory_name "Consumer") base [source] in
      let facts name = (Theory.fact target (id ("Parity." ^ name))).theorems in
      List.iter (fun (owner, index) ->
          let named = List.hd (facts (owner ^ ".successor")) in
          let indexed = List.nth (facts (owner ^ ".intros")) index in
          check (owner ^ " has the corresponding checked rule")
            (Kernel.alpha_equal (Kernel.conclusion named) (Kernel.conclusion indexed)))
        ["even", 1; "odd", 0]);
  run "printing recovers names shadowed by import namespace aliases" (fun () ->
      let names = ["Function.Basic.identity"; "Relation.Basic.identity"; "Target.N.value"; "Elsewhere.value"] in
      let exists name = List.mem name names in
      let scope = Namespace.empty |> Namespace.open_namespace (id "Function.Basic")
          |> Namespace.open_namespace (id "Relation.Basic")
          |> Namespace.alias "Function" (id "Function.Basic") in
      let identity = id "Function.Basic.identity" in
      let shown = Namespace.shorten scope ~exists identity in
      check_eq "the canonical name shadowed by Function prints through its alias" ~show:Fun.id
        "Function.identity" (Ident.to_string shown);
      check "the displayed spelling reads back" (Namespace.resolve scope ~exists shown = Some identity);
      let relative = Namespace.empty |> Namespace.open_namespace (id "Target")
          |> Namespace.open_namespace (id "Elsewhere") |> Namespace.alias "Target" (id "Elsewhere") in
      check_eq "a relative namespace also recovers a shadowed canonical name" ~show:Fun.id
        "N.value" (Ident.to_string (Namespace.shorten relative ~exists (id "Target.N.value"))));
  run "long cyclic public export graphs open each namespace" (fun () ->
      let count = 1500 in
      let name index = id ("Chain" ^ string_of_int index) in
      let scope = ref Namespace.empty in
      for index = 0 to count - 1 do
        let exporter = Namespace.members (name index) Namespace.empty
          |> Namespace.import ~opened:false ~public:true (name ((index + 1) mod count)) in
        scope := Namespace.inherit_exports [exporter] !scope
      done;
      let opened = Namespace.open_namespace (name 0) !scope in
      check "every re-export is visible, including through the cycle"
        (List.for_all (fun index -> Namespace.visible opened (name index)) (List.init count Fun.id)));

  run "a diamond join leaves its inputs unchanged" (fun () ->
      let left = branch "Left" "def identity : α → α where identity x = x" in
      let right = branch "Right" "data flag = Off | On nat" in
      let joined = Theory.import ~name:(theory_name "Join") base [left; right; left] in
      ignore (Theory.execute joined
          "fun invert : Right.flag → Right.flag where invert Right.Off = Right.On Zero | invert (Right.On n) = Right.Off");
      check "inputs remain unchanged" (not (List.mem_assoc "Join.invert" (Kernel.constants (Theory.signature left)))));

  run "import permutations, regrouping and duplicates have the same context" (fun () ->
      let left = branch "Alpha" "def identity : α → α where identity x = x" in
      let right = branch "Beta" "data flag = Off | On nat" in
      let third = branch "Gamma" "def truth : prop → prop where truth p = ⊤" in
      let join imports = Theory.import ~name:(theory_name "Join") base imports in
      (* Theorems, and so facts, by their structure, as the kernel compares
         them; a fact's values by their theorems and case names. *)
      let same_theorems = List.equal (fun left right -> Syntax.compare_thm left right = 0) in
      let same_named = List.equal (fun (name, left) (name', right) -> String.equal name name' && Syntax.compare_thm left right = 0) in
      let same_fact (left : Theory.fact) (right : Theory.fact) =
        Ident.equal left.name right.name && same_theorems left.theorems right.theorems
        && List.equal (fun (left : Fact_value.t) (right : Fact_value.t) ->
            Syntax.compare_thm left.theorem right.theorem = 0 && Fact_value.case_names left = Fact_value.case_names right)
          left.values right.values in
      let equivalent a b =
        let sa = Theory.environment a and sb = Theory.environment b in
        Kernel.constants sa.syntax.signature = Kernel.constants sb.syntax.signature
        && Kernel.types sa.syntax.signature = Kernel.types sb.syntax.signature
        && same_named (Kernel.definitions sa.syntax.signature) (Kernel.definitions sb.syntax.signature)
        && same_named (Kernel.axioms sa.syntax.signature) (Kernel.axioms sb.syntax.signature)
        && List.equal same_fact (Theory.facts a) (Theory.facts b)
        && List.equal Mixfix.equal (Notation.mixfixes sa.syntax.notation) (Notation.mixfixes sb.syntax.notation)
        && same_theorems (Simp.simp_rules sa.simplifier) (Simp.simp_rules sb.simplifier)
        && same_theorems (Simp.congruences sa.simplifier) (Simp.congruences sb.simplifier)
        && same_theorems (Simp.splits sa.simplifier) (Simp.splits sb.simplifier)
        && same_theorems (Rules.rules sa.reasoner) (Rules.rules sb.reasoner)
        (* The datatypes by name: an entry holds facts proved when first
           cited, which no structural comparison may force or inspect. *)
        && List.map fst (Datatype.datatypes (Environment.create sa))
           = List.map fst (Datatype.datatypes (Environment.create sb)) in
      let expected = join [left; right; third] in
      List.iteri (fun index imports ->
          check (Printf.sprintf "permutation %d preserves the whole visible context" index) (equivalent expected (join imports)))
        [[left; third; right]; [right; left; third]; [right; third; left];
         [third; left; right]; [third; right; left]; [third; right; left; right; third]];
      (* A regrouping theory passes its imports on only by re-exporting them. *)
      let reexport imports =
        let theory = join imports in
        Theory.with_scope theory (List.fold_left (fun scope imported ->
            Namespace.import ~opened:false ~public:true (Theory_name.to_ident (Theory.name imported)) scope) (Theory.scope theory) imports) in
      check "regrouped ancestors" (equivalent expected (join [reexport [third; left]; right]));
      check "a regrouping theory's private imports stay private"
        (not (equivalent expected (join [join [third; left]; right])));
      check "redundant base import" (equivalent (join []) (join [base])));

  (* A sort is compared after superclass closure and a dictionary is found
     by class and head, so neither may depend on the order the declaring
     theories were imported in. *)
  run "sort normalisation and dictionary metadata are import independent" (fun () ->
      let hierarchy =
        let theory = Theory.import ~name:(theory_name "Hierarchy") base [] in
        let theory, _ = Theory.execute theory
            "class preorder α where le : α → α → prop satisfying refl: le x x" in
        fst (Theory.execute theory
               "class preorder α ⇒ order α where satisfying antisym: le x y ⇒ le y x ⇒ x = y") in
      let other = branch "Other"
          "class semigroup α where op : α → α → α satisfying assoc: op (op x y) z = op x (op y z)" in
      let join imports = Theory.import ~name:(theory_name "Join") base imports in
      let sort theory names =
        Type_class.sort (Environment.create (Theory.environment theory)) (List.map id names) in
      let dictionaries theory name =
        Type_class.dictionaries (Environment.create (Theory.environment theory)) (id name) in
      let one = join [hierarchy; other] and two = join [other; hierarchy] in
      check "a subclass reaches its superclass whichever way round"
        (sort one ["Hierarchy.order"] = sort two ["Hierarchy.order"]
         && List.length (sort one ["Hierarchy.order"]) = 2);
      check "a sort is a set, not a sequence"
        (sort one ["Hierarchy.order"; "Other.semigroup"]
         = sort two ["Other.semigroup"; "Hierarchy.order"]);
      check "a method takes the same dictionaries under either order"
        (dictionaries one "Hierarchy.le" = dictionaries two "Hierarchy.le"
         && dictionaries one "Hierarchy.le" <> []));

  run "shared fact provenance is an unordered set" (fun () ->
      let origin uri = Source.whole (Source.make ~uri ~version:1 "lemma truth: shows ⊤ by truth") in
      let left = Theory.publish ~origin:(origin "file:///A.grd") base (id "Shared.truth") [Logic.truth] in
      let right = Theory.publish ~origin:(origin "file:///B.grd") base (id "Shared.truth") [Logic.truth] in
      let join imports = Theory.import ~name:(theory_name "Join") base imports in
      let a = Theory.fact (join [left; right]) (id "Shared.truth") in
      let b = Theory.fact (join [right; left]) (id "Shared.truth") in
      check "all source locations retained canonically" (a.origins = b.origins && List.length a.origins = 2));

  run "competing procedure order and resulting grades are import independent" (fun () ->
      let source = branch "Procedures" "def identity : prop → prop where identity p = p" in
      let equation = List.hd (Theory.fact source (id "Procedures.identity.def")).theorems in
      let equation = Logic.specialise Syntax.truth_term equation in
      let target = Syntax.left_side (Kernel.conclusion equation) in
      let procedure theorem _ term =
        if Kernel.alpha_equal term target then theorem else raise Simp.Not_applicable in
      let strong = Kernel.lift (World.classical) equation in
      let left = Simp.add_proc Simp.empty_ss "Alpha" (Some "Procedures.identity") (procedure equation) in
      let right = Simp.add_proc Simp.empty_ss "Zeta" (Some "Procedures.identity") (procedure strong) in
      let a = Simp.simp_conversion (Simp.merge [ left; right ]) target in
      let b = Simp.simp_conversion (Simp.merge [ right; left ]) target in
      check "same normal form and actual proof grade" (Syntax.compare_thm a b = 0 && World.equal (Kernel.grade a) (Kernel.grade b));
      check "canonical procedure selected" (Kernel.grade a = World.intuitionistic));

  run "conflicting nominal declarations are rejected" (fun () ->
      let left = branch "Collision" "data flag = Off | On nat" in
      let right = branch "Collision" "data flag = Off | On nat" in
      refused_with "same spelling does not unify branches"
        "theory Collision is reached through two separate checks of it, whose declarations are distinct: \
         join only theories loaded together, from the current sources"
        (fun () -> Theory.import ~name:(theory_name "Join") base [left; right]));

  (* A theory checked again after a change declares afresh, so a context
     holding the earlier check cannot join theories built on the later one,
     even where a class or datatype reads the same in both. *)
  run "two checks of one theory are not joined" (fun () ->
      let source = "class pointed α where point : α" in
      let earlier = branch "Pointed" source and later = branch "Pointed" source in
      let user = Theory.import ~name:(theory_name "User") base [later] in
      let context = Theory.import ~name:(theory_name "Research") base [earlier] in
      check "the same check joins again" (Theory_name.to_string (Theory.name (Theory.join context [earlier])) = "Research");
      check "a view of the same check joins"
        (Theory_name.to_string (Theory.name (Theory.join context [Theory.with_scope earlier (Theory.scope earlier)])) = "Research");
      refused_with "a later check is rejected by name"
        "theory Pointed is reached through two separate checks of it, whose declarations are distinct: \
         join only theories loaded together, from the current sources"
        (fun () -> Theory.join context [user]));

  (* Where several theories are reached through two checks, the refusal
     names the least of them, whichever is met first. *)
  run "of several theories checked twice, the least is named" (fun () ->
      let source = "class pointed α where point : α" in
      let alpha = branch "Alpha" source and alpha' = branch "Alpha" source in
      let zeta = branch "Zeta" source and zeta' = branch "Zeta" source in
      let earlier = Theory.import ~name:(theory_name "Earlier") base [zeta; alpha] in
      let later = Theory.import ~name:(theory_name "Later") base [alpha'; zeta'] in
      let refusal = "theory Alpha is reached through two separate checks of it, whose declarations are distinct: \
                     join only theories loaded together, from the current sources" in
      refused_with "whatever the order of the imports"
        refusal (fun () -> Theory.import ~name:(theory_name "Join") base [zeta; zeta'; alpha; alpha']);
      refused_with "whichever import holds which check" refusal (fun () -> Theory.join earlier [later]);
      refused_with "and from either side" refusal (fun () -> Theory.join later [earlier]));

  run "notation conflicts do not silently shadow" (fun () ->
      let diamond constant = Mixfix.make ~name:(id "diamond") ~precedence:1001
          ~pattern:[Literal ["◇"]] ~expansion:(Mixfix.term_expansion (Constant constant)) () in
      let left = Notation.add_mixfix Notation.empty (diamond "T") in
      let right = Notation.add_mixfix Notation.empty (diamond "F") in
      conflicts_with "conflicting declarations of one name rejected" "conflicting imported notation diamond" (fun () -> Notation.merge [ left; right ]));

  run "the printed notation is independent of registration and import order" (fun () ->
      let conjunction name spelling = Mixfix.make ~name:(id name) ~precedence:4
          ~pattern:[Argument ("left", 5); Literal [spelling]; Argument ("right", 4)]
          ~expansion:(Mixfix.term_expansion (Application (Application (Constant "/\\", Parameter "left"), Parameter "right"))) () in
      let wedge = conjunction "wedge" "\u{22CF}" and hat = conjunction "hat" "\u{2038}" in
      let context = (Theory.environment base).syntax in
      let register declarations = List.fold_left Notation.add_mixfix context.notation declarations in
      let forwards = register [wedge; hat] and backwards = register [hat; wedge] in
      check "registration order leaves the table unchanged"
        (Notation.mixfixes forwards = Notation.mixfixes backwards);
      let one = Notation.add_mixfix Notation.empty wedge and other = Notation.add_mixfix Notation.empty hat in
      check "import order leaves the table unchanged"
        (Notation.mixfixes (Notation.merge [ one; other ]) = Notation.mixfixes (Notation.merge [ other; one ]));
      let conjunction = Syntax.make_conjunction (Check.pv, Check.qv) in
      let print notation = Printer.string_of_term (Printer.options {context with notation}) conjunction in
      check_eq "whichever order it was registered in" ~show:Fun.id (print forwards) (print backwards));

  run "a code registry join is the registration of each registry's entries in turn" (fun () ->
      let count = 5 in
      let theory = List.fold_left (fun theory index ->
          fst (Theory.execute theory (Printf.sprintf "def f%d : prop → prop → prop where f%d p q = q" index index)))
          (Theory.import ~name:(theory_name "Registry") base []) (List.init count Fun.id) in
      let signature = Theory.signature theory in
      let declared = List.filter (fun (entry : Code_registry.entry) ->
          String.starts_with ~prefix:"Registry." entry.symbol.name) (Code_registry.entries (Theory.environment theory).code) in
      (* Equations of each function besides its definition's: the definition
         twice, and at ⊤ for its first parameter, once and twice. *)
      let equations (entry : Code_registry.entry) =
        let definition = entry.equations in
        let top = Logic.specialise Syntax.truth_term definition in
        definition, Logic.conj definition definition, top, Logic.conj top top in
      let symbols = List.map (fun (entry : Code_registry.entry) -> entry.symbol) declared in
      check_eq "every function is presented" ~show:string_of_int count (List.length declared);
      (* For each function, presentations that coalesce, prevail or conflict,
         and instance code equations at two calls, two conflicting sets at
         each. *)
      let presentations = List.map (fun (entry : Code_registry.entry) ->
          let variant ?origin ?oracle ?(witnesses = []) ?(equations = entry.equations) () =
            Code_registry.make ?origin ?oracle signature ~presentation:entry.presentation ~equations ~kind:entry.kind
              ~witnesses in
          let _, twice, _, _ = equations entry in
          Array.of_list [entry; variant ~oracle:true (); variant ~origin:Code_equations ();
                         variant ~origin:Code_equations ~witnesses:[twice] (); variant ~witnesses:[twice] ();
                         variant ~origin:Code_equations ~oracle:true ~equations:twice ()]) declared |> Array.of_list in
      let instances = List.map (fun (entry : Code_registry.entry) ->
          let definition, twice, top, top_twice = equations entry in
          let at_top = fst (Syntax.destruct_application (Syntax.left_side (snd (Syntax.strip_forall (Kernel.conclusion top))))) in
          Array.of_list (List.map (fun (call, equations) -> Code_registry.make_instance signature ~call ~equations)
                           [entry.constant, definition; entry.constant, twice; at_top, top; at_top, top_twice]))
          declared |> Array.of_list in
      let outcome join = match join () with
        | registry -> Ok registry
        | exception Refusal.Refused {reason; _} -> Error reason in
      let distinct states = List.rev (List.fold_left (fun distinct state ->
          if List.memq state distinct then distinct else state :: distinct) [] states) in
      let sequential states = match distinct states with
        | [] -> Code_registry.empty
        | first :: rest -> List.fold_left (fun joined state ->
            let joined = List.fold_left Code_registry.register joined (Code_registry.entries state) in
            List.fold_left (fun joined symbol ->
                List.fold_left Code_registry.register_instance joined (Code_registry.instances state symbol))
              joined symbols) first rest in
      let same_entry (left : Code_registry.entry) (right : Code_registry.entry) =
        Kernel.symbol_equal left.symbol right.symbol && left.origin = right.origin && left.oracle = right.oracle
        && left.equations == right.equations && List.equal ( == ) left.witnesses right.witnesses in
      let same left right =
        List.equal same_entry (Code_registry.entries left) (Code_registry.entries right)
        && List.for_all (fun symbol ->
            List.equal ( == ) (Code_registry.instances left symbol) (Code_registry.instances right symbol)) symbols in
      let random = random_state [|40503; 65537|] in
      let pick array = array.(Random.State.int random (Array.length array)) in
      for round = 1 to 60 do
        let pool = ref [|Code_registry.empty|] in
        let picks () = List.init (1 + Random.State.int random 4) (fun _ -> pick !pool) in
        for _ = 1 to 40 do
          let built = match Random.State.int random 3 with
            | 0 -> outcome (fun () -> Code_registry.register (pick !pool) (pick (pick presentations)))
            | 1 -> outcome (fun () -> Code_registry.register_instance (pick !pool) (pick (pick instances)))
            | _ -> outcome (fun () -> Code_registry.merge (picks ())) in
          Result.iter (fun state -> pool := Array.append !pool [|state|]) built
        done;
        for join = 1 to 40 do
          let states = picks () in
          let show = function Ok _ -> "a join" | Error reason -> reason in
          match outcome (fun () -> Code_registry.merge states), outcome (fun () -> sequential states) with
          | Ok joined, Ok expected ->
              check (Printf.sprintf "join %d of round %d holds the registered entries and instances" join round)
                (same joined expected)
          | joined, expected ->
              check_eq (Printf.sprintf "join %d of round %d refuses as registration does" join round) ~show
                ~equal:(fun left right -> match left, right with
                    | Error left, Error right -> String.equal left right
                    | (Ok _ | Error _), _ -> false) expected joined
        done
      done;
      (* Directly, the two cases a join could get wrong by its shortcuts or
         by the order in which its maps meet the keys. *)
      let first = List.hd symbols in
      let register_all = List.fold_left Code_registry.register_instance Code_registry.empty in
      let at_top = instances.(0).(2) and plain = instances.(0).(0) in
      let earlier = register_all [at_top] and later = register_all [plain; at_top] in
      check "a join that holds a registry's instances in another order keeps the first's order"
        (List.equal ( == ) (Code_registry.instances (Code_registry.merge [earlier; later]) first) [at_top; plain]);
      let conflicting = register_all [instances.(count - 1).(0); instances.(0).(0)]
      and against = register_all [instances.(count - 1).(1); instances.(0).(1)] in
      refused_with "of two conflicting instance presentations, the least symbol's is refused"
        ("code registry: conflicting instance presentations for " ^ first.name)
        (fun () -> Code_registry.merge [against; conflicting]));

  run "a join keeps the code registry or rule bucket that holds all it joins" (fun () ->
      let source = branch "Executable" "def identity : prop → prop where identity p = p" in
      let dependant = fst (Theory.execute (Theory.import ~name:(theory_name "Dependant") base [source])
                             "def constant : prop → prop where constant p = ⊤") in
      let code theory = (Theory.environment theory).code in
      let smaller = code source and larger = code dependant in
      check "the dependant registers more than it imported"
        (List.length (Code_registry.entries larger) > List.length (Code_registry.entries smaller));
      check "a registry holding the other's entries is the join, in either order"
        (Code_registry.merge [smaller; larger] == larger && Code_registry.merge [larger; smaller] == larger);
      let prop text = Parser.parse_prop ~scope:Namespace.empty (Theory.syntax base) text in
      let rules = List.init 64 (fun i -> Conversion.assumption (prop (Printf.sprintf "(f:α → α) (a%d:α) = (b:α)" i))) in
      (* Joined buckets are in canonical order, as imported ones are. *)
      let joined rules = Simp.merge [Simp.addsimps Simp.empty_ss rules] in
      let smaller = joined (List.filteri (fun i _ -> i mod 2 = 0) rules) and larger = joined rules in
      let words value = Obj.reachable_words (Obj.repr value) in
      let extra merged = words (smaller, larger, merged) - words (smaller, larger) in
      check "joining a bucket into one that holds its rules copies none of them"
        (extra (Simp.merge [smaller; larger]) < 3 * List.length rules);
      check "the joined simpset has every rule"
        (List.length (Simp.simp_rules (Simp.merge [smaller; larger])) = List.length (Simp.simp_rules larger)));

  run "joining canonical simplifier heads shares the table and preserves rule order" (fun () ->
      let theory = branch "RuleHeads" "def rule0 : prop → prop where rule0 p = p" in
      let count = 64 in
      let theory = List.init (count - 1) (fun i -> i + 1) |> List.fold_left (fun theory i ->
          fst (Theory.execute theory (Printf.sprintf "def rule%d : prop → prop where rule%d p = p" i i))) theory in
      let rules = List.concat_map (fun i ->
          (Theory.fact theory (id (Printf.sprintf "RuleHeads.rule%d.def" i))).theorems) (List.init count Fun.id) in
      let canonical rules = Simp.merge [Simp.addsimps Simp.empty_ss rules] in
      let full = canonical rules in
      let merged = Simp.merge [Simp.empty_ss; full] in
      check "all distinct rule heads are present" (List.length (Simp.simp_rules full) = count);
      check "the exact same theorems are offered in the same order"
        (List.equal ( == ) (Simp.simp_rules full) (Simp.simp_rules merged));
      let words value = Obj.reachable_words (Obj.repr value) in
      let excess held joined = words (held, joined) - words held in
      let overhead = excess Simp.empty_ss (Simp.merge [Simp.empty_ss; Simp.empty_ss]) in
      check "the joined head map has no copy proportional to the number of heads"
        (excess full merged - overhead < 3 * count));

  run "importers of a regrouping theory share what it exports" (fun () ->
      let facts = 24 and importers = 8 in
      let words value = Obj.reachable_words (Obj.repr value) in
      (* The words each importer of a theory regrouping [count] others
         holds beyond what the regrouping theory and its exports hold. *)
      let held count =
        let contributions = List.init count (fun index ->
            let name = Printf.sprintf "Part%02d" index in
            let theory = Theory.import ~name:(theory_name name) base [] in
            List.fold_left (fun theory fact -> Theory.publish theory (id (Printf.sprintf "%s.fact%02d" name fact)) [Logic.truth])
              theory (List.init facts Fun.id)) in
        let regrouping =
          let theory = Theory.import ~name:(theory_name "Regrouping") base contributions in
          Theory.with_scope theory (List.fold_left (fun scope imported ->
              Namespace.import ~opened:false ~public:true (Theory_name.to_ident (Theory.name imported)) scope)
              (Theory.scope theory) contributions) in
        let users = List.init importers (fun index ->
            Theory.import ~name:(theory_name (Printf.sprintf "User%d" index)) base [regrouping]) in
        check (Printf.sprintf "an importer of %d theories sees all their facts" count)
          (List.for_all (fun user -> List.length (Theory.facts user) >= count * facts) users);
        (words (regrouping, users) - words regrouping) / importers in
      (* A map regrouping n theories, joined anew by an importer, holds a
         spine of some log n nodes for each, some 70 words over 768 facts. *)
      let small = held 4 and large = held 32 in
      check (Printf.sprintf "an importer holds fewer than 20 words more for each further theory regrouped (%d for 4, %d for 32)"
               small large)
        (large - small < 20 * (32 - 4)));
  run "a theory's public imports joined from several scopes are their union in increasing order" (fun () ->
      let holder = id "Holder" in
      let scope targets = List.fold_left (fun scope target -> Namespace.import ~opened:false ~public:true (id target) scope)
          (Namespace.enter holder Namespace.empty) targets in
      let exported scope = match List.assoc_opt (theory_name "Holder") (Namespace.exports scope) with
        | Some targets -> List.map Theory_name.to_string targets | None -> [] in
      let union lists = List.sort_uniq String.compare (List.concat lists) in
      List.iter (fun lists ->
          let joined = Namespace.inherit_exports (List.map scope lists) Namespace.empty in
          check_eq ("the union of " ^ String.concat " and " (List.map (String.concat ",") lists))
            ~show:(String.concat ",") (union lists) (exported joined))
        [[["P1"; "P3"; "P5"]; ["P2"; "P3"; "P6"]];
         [["P1"; "P3"]; ["P1"; "P2"; "P3"; "P4"]];
         [["P1"; "P2"; "P3"; "P4"]; ["P2"; "P4"]];
         [["P5"; "P6"]; ["P1"; "P2"]];
         [["Q.A"; "P.B"]; ["P.B"; "Q"; "P"]; ["Q.A"; "R"]]];
      (* A scope that already holds the other's imports is kept itself. *)
      let large = scope ["P1"; "P2"; "P3"] and small = scope ["P2"] in
      let joined = Namespace.inherit_exports [small] large in
      check "a join adding nothing keeps the larger scope's imports"
        (Namespace.exports joined = Namespace.exports large));
  finish ()
