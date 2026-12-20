(** Transparent aliases keep kernel types unchanged and readable everywhere. *)
open Graded
open Check

let base = Foundation.create (Bootstrap.create ())

(* The theories here import no prelude, so a datatype standing for any
   type gives a constructor an argument: an enumeration numbers its
   constructors by the prelude's natural numerals. *)
let theory name = Theory.import ~name:(Theory_name.of_string name) base []
let execute theory text = fst (Theory.execute theory text)
let parse theory = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory)
let print theory = Printer.string_of_type_in (Printer.options (Theory.syntax theory)) (Theory.scope theory)

let () =
  run "transparent aliases bind explicit parameters simultaneously" (fun () ->
      let initial = theory "Aliases" in
      let signature = Theory.signature initial in
      let t = initial
        |> fun t -> execute t "alias truth = prop"
        |> fun t -> execute t "alias swap α β = β → α"
        |> fun t -> execute t "alias nested α β = swap β (swap α β)"
        |> fun t -> execute t "alias named input output = input → output"
        |> fun t -> execute t "alias ignored α = prop" in
      check "no kernel declarations" (signature == Theory.signature t);
      List.iter (fun (left, right) -> check (left ^ " expands") (equal_type (parse t left) (parse t right)))
        ["truth", "prop"; "swap α β", "β → α";
         "nested α β", "(β → α) → β"; "named α β", "α → β"; "ignored α", "prop"];
      let t = execute t "def same : swap α α where same x = x" in
      check "definition uses the underlying type"
        (equal_type (Kernel.constant_type (Theory.signature t) "Aliases.same") (parse t "α → α")));

  run "bad aliases are rejected without publishing state" (fun () ->
      let t = theory "Bad" in
      List.iter (fun (source, message) -> refused_reporting source message (fun () -> execute t source))
        ["alias duplicate α α = α", "duplicate parameters";
         "alias missing α = β", "undeclared type variable β";
         "alias recursive = recursive", "undeclared type variable recursive";
         "alias forward = Later", "undeclared type variable Later"];
      let constrained = execute t "class chosen α where choice : α" in
      refused_reporting "constraints cannot be dropped" "cannot constrain a type variable"
        (fun () -> execute constrained "alias hidden α = (α : chosen)");
      let t = execute t "alias unary α = α → prop" in
      List.iter (fun text -> refused_reporting text "expects 1 arguments" (fun () -> parse t text))
        ["unary"; "unary α β"];
      refused_reporting "duplicate alias" "already declared" (fun () -> execute t "alias unary α = α");
      refused_reporting "constructor cannot replace alias" "already declared"
        (fun () -> execute t "data unary α = U α");
      let t = execute t "data carrier = C nat" in
      refused_reporting "alias cannot replace constructor" "already declared" (fun () -> execute t "alias carrier = prop");
      check "failed declarations keep alias" (equal_type (parse t "unary α") (parse t "α → prop")));

  run "aliases share type namespaces and import merging" (fun () ->
      let left = execute (theory "Left") "alias item = prop" in
      let right = execute (theory "Right") "data item = R nat" in
      let joined = Theory.import ~name:(Theory_name.of_string "Joined") base [left; right]
        |> fun t -> execute t "open Left" |> fun t -> execute t "open Right" in
      check "qualified alias" (equal_type (parse joined "Left.item") Kernel.prop_type);
      refused_reporting "ambiguous type name" "ambiguous" (fun () -> parse joined "item");
      let diamond = Theory.import ~name:(Theory_name.of_string "Diamond") base
          [execute (Theory.import ~name:(Theory_name.of_string "A") base [left]) "import Left public";
           execute (Theory.import ~name:(Theory_name.of_string "B") base [left]) "import Left public"] in
      check "diamond keeps alias" (equal_type (parse diamond "Left.item") Kernel.prop_type);
      let first = execute (theory "Shared") "alias t α = α → prop" in
      let same = execute (theory "Shared") "alias t β = β → prop" in
      ignore (Theory.import ~name:(Theory_name.of_string "Equal") base [first; same]);
      let conflict = execute (theory "Shared") "alias t α = prop → α" in
      refused_reporting "conflicting imports" "conflicting imported type alias" (fun () ->
          Theory.import ~name:(Theory_name.of_string "Conflict") base [first; conflict]);
      let constructor = execute (theory "Constructor") "data Shared.t α = T α" in
      refused_reporting "cross-import constructor collision" "already declared" (fun () ->
          Theory.import ~name:(Theory_name.of_string "Collision") base [first; constructor]));

  run "printing is faithful, deterministic and terminating" (fun () ->
      let t = theory "Display"
        |> fun t -> execute t "alias continuation α = (α → prop) → prop"
        |> fun t -> execute t "alias identity α = α"
        |> fun t -> execute t "alias phantom α = prop" in
      let ty = parse t "(α → prop) → prop" in
      check_eq "compound alias beats generic arrows" ~show:Fun.id "continuation α" (print t ty);
      List.iter (fun text ->
          let ty = parse t text in
          check ("round trip " ^ text) (equal_type ty (parse t (print t ty))))
        ["α"; "prop"; "continuation (β → γ)"; "continuation α → continuation β"];
      let expanded = Printer.string_of_type_in {(Printer.options (Theory.syntax t)) with expand_aliases=true}
          (Theory.scope t) ty in
      check_eq "hover expansion bypasses all aliases" ~show:Fun.id "(α → prop) → prop" expanded;
      let (text, occurrences) = Printer.annotated_type_in (Printer.options (Theory.syntax t)) (Theory.scope t) ty in
      check_eq "annotated printing contracts" ~show:Fun.id "continuation α" text;
      check "printed occurrence retains arguments" (List.exists (fun (o : Parser.occurrence) -> match o.kind with
          | Type_alias ("Display.continuation", Some [argument]) -> equal_type argument (Kernel.make_type_variable "α")
          | _ -> false) occurrences);
      let t = execute t "namespace Inner where"
        |> fun t -> execute t "alias local α = (α → prop) → prop" in
      check_eq "nearest namespace wins" ~show:Fun.id "local α" (print t ty);
      let t = execute t "end" in
      check_eq "out-of-scope aliases do not print" ~show:Fun.id "continuation α" (print t ty));

  run "aliases expand inside type notation and datatype fields" (fun () ->
      let t = theory "Uses"
        |> fun t -> execute t "alias predicate α = α → prop"
        |> fun t -> execute t {|notation type predicates : "Pred" argument:1001 at 1001 = predicate argument|}
        |> fun t -> execute t "data box α = Box (predicate α)" in
      check "type notation expands aliases" (equal_type (parse t "Pred α") (parse t "α → prop"));
      check "datatype constructor carries expanded field"
        (equal_type (Kernel.constant_type (Theory.signature t) "Uses.Box") (parse t "(α → prop) → box α"));
      let t = execute t "alias transparent α = α" in
      check_ok "recursive datatype arguments do not break occurrence collection"
        (check_document t {|theory Recursive where
alias transparent α = α
data chain = End | Next (transparent chain)
|}));

  run "documents expose aliases as types and share expansion descriptions" (fun () ->
      let checked = check_document base {|theory Doc where
/// A continuation carrier.
alias continuation α = (α → prop) → prop
/// The identity at this carrier.
def identity : continuation α → continuation α where identity x = x
|} |> success in
      let entity = {Documentation.kind=Type;name=Ident.of_string "Doc.continuation"} in
      check "documented type entity" (Option.is_some (Theory.documentation checked.theory entity));
      check_eq "declaration keyword" ~show:(Option.value ~default:"") (Some "alias") (Theory.keyword checked.theory entity);
      let description = Option.get (Graded_editor.Entity_signature.alias_occurrence checked.theory "Doc.continuation" [Kernel.prop_type])
        |> Graded_editor.Entity_signature.text in
      check "substituted expansion" (Text.contains description "(prop → prop) → prop");
      check "generic declaration" (Text.contains description "alias Doc.continuation α ="));
  run "alias meanings are captured at declaration time" (fun () ->
      let original = execute (theory "Original") "alias item = prop" in
      let consumer = Theory.import ~name:(Theory_name.of_string "Consumer") base [original]
        |> fun t -> execute t "open Original"
        |> fun t -> execute t "alias captured = item"
        |> fun t -> execute t "namespace Local where"
        |> fun t -> execute t "data item = LocalItem nat" in
      check "local shadow does not change captured expansion"
        (equal_type (parse consumer "captured") Kernel.prop_type));

  run "edited aliases invalidate dependent checked theories" (fun () ->
      let revision = ref 0 in
      let read name =
        let text = match Theory_name.to_string name with
          | "Names" -> "theory Names where\nalias carrier = " ^
                       (if !revision = 0 then "prop" else "prop → prop") ^ "\n"
          | "User" -> {|theory User where
open import Names
def same : carrier → carrier where same x = x
|}
          | _ -> "" in
        if text = "" then Error "no source" else
          Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:!revision text) in
      let loader, before = Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (Theory_name.of_string "User") |> success in
      let first = Kernel.constant_type (Theory.signature before.theory) "User.same" in
      revision := 1;
      let _, after = Theory_loader.load ~jobs:1 loader ~read (Theory_name.of_string "User") |> success in
      let second = Kernel.constant_type (Theory.signature after.theory) "User.same" in
      check "an alias edit changes the dependent type" (not (equal_type first second));
      check "the old snapshot retains its meaning"
        (equal_type first (Syntax.make_function_type (Kernel.prop_type, Kernel.prop_type))));

  run "aliases reject foreign signatures" (fun () ->
      let foreign = Check.empty_type (Theory.signature base) ("foreign", 0) in
      let body = Kernel.make_type foreign ("foreign", []) in
      let range = Source.whole (Source.make ~uri:"memory:///foreign" ~version:0 "alias foreign_alias = foreign") in
      let entry = {Type_alias.name=Ident.of_string "foreign_alias"; parameters=[]; body; range} in
      refused_with "foreign type body" "type alias belongs to another signature" (fun () ->
          Type_alias.add (Theory.signature base) entry Type_alias.empty));
  run "repeated parameters count toward printing specificity" (fun () ->
      let t = execute (theory "Specificity") "alias endo α = α → α" in
      check_eq "endomorphisms beat generic arrows" ~show:Fun.id "endo α" (print t (parse t "α → α"));
      check "different arguments do not match endo"
        (equal_type (parse t (print t (parse t "α → β"))) (parse t "α → β"));
      let t = execute t {|notation type endomorphism : "End" carrier:1001 at 1001 = endo carrier|} in
      check_eq "equally specific notation keeps priority" ~show:Fun.id "End α" (print t (parse t "endo α"));
      let entry = Option.get (Type_alias.find "Specificity.endo" (Theory.syntax t).type_aliases) in
      check "specificity traversal respects work limits"
        (try ignore (Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> Type_alias.specificity entry)); false
         with Work_budget.Exhausted -> true));
  run "the innermost alias wins independently of its spelling" (fun () ->
      let t = theory "Nearest"
        |> fun t -> execute t "namespace Outer where"
        |> fun t -> execute t "alias A α = (α → prop) → prop"
        |> fun t -> execute t "namespace Inner where"
        |> fun t -> execute t "alias local α = (α → prop) → prop" in
      check_eq "scope distance precedes canonical name" ~show:Fun.id "local α"
        (print t (parse t "(α → prop) → prop")));
  run "type-name suggestions use bounded space and observe work limits" (fun () ->
      List.iter (fun (a, b, expected) ->
          check_eq (Printf.sprintf "distance %s / %s" a b) ~show:string_of_int expected (Spelling.distance a b);
          check_eq (Printf.sprintf "distance %s / %s is symmetric" a b) ~show:string_of_int expected (Spelling.distance b a))
        ["", "abc", 3; "truht", "truth", 1; "CA", "ABC", 3;
         "α₁", "₁α", 1; "kitten", "sitting", 3; "abcd", "badc", 2];
      check_eq "ordinary suggestions retain ordering" ~show:(String.concat ", ") ["list"]
        (Spelling.nearest "lsit" ["unit"; "list"; "lsit"]);
      check_eq "names of other lengths, however many, leave the near one found" ~show:(String.concat ", ")
        ["zeta_function"]
        (Spelling.nearest "zeta_functoin" (List.init 5000 (Printf.sprintf "a%039d") @ ["zeta_function"]));
      let long = String.make 10000 'a' in
      check "huge similar names do not enter an unbounded matrix"
        (Work_budget.with_limit ~steps:10 ~poll:ignore (fun () ->
           Spelling.nearest long [long ^ "b"] = []));
      let polls = ref 0 in
      check "distance cells poll cancellation after decoding the names"
        (try ignore (Spelling.distance ~poll:(fun () -> incr polls; if !polls > 3000 then raise Exit)
                       (String.make 1000 'a') (String.make 1000 'b')); false
         with Exit -> !polls = 3001);
      check "distance respects the ambient work budget"
        (try ignore (Work_budget.with_limit ~steps:100 ~poll:ignore (fun () ->
             Spelling.distance (String.make 30 'a') (String.make 30 'b'))); false
         with Work_budget.Exhausted -> true);
      let t = execute (theory "LongNames") ("alias " ^ long ^ " = prop") in
      check "parsing an enormous near miss remains a type variable"
        (equal_type (parse t (long ^ "b")) (Kernel.make_type_variable (long ^ "b"))));
  finish ()
