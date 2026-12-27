(** Datatype presentations are checked against the actual declaration. *)
open Graded
open Check
module P = Native_datatype_package
let header = {|theory DatatypeMappingExample where
open import Data.Boolean.Basic
open import Data.Maybe.Basic
open import Data.List.Basic
import Foundations.DecidableEquality
data signal = Red | Amber | Green
data box = Box bool
data fake_list α = FakeNil | FakeCons α α
fun backwards : bool → prop where
  backwards True = ⊥ |
  backwards False = ⊤
fun moves : signal → prop where
  moves Red = ⊥ |
  moves Amber = ⊥ |
  moves Green = ⊤
|}
let foundation = Foundation.create (Bootstrap.create ())
let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation)
let load text =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "DatatypeMappingExample" -> Ok (Source.make ~uri:"memory:///DatatypeMappingExample.grd" ~version:0 text)
    | _ -> Graded_editor.Workspace.read workspace name in
  let result = Theory_loader.load !loader ~read (Theory_name.of_string "DatatypeMappingExample") in
  (match result with Ok (current, _) -> loader := current | Error _ -> ());
  result
let loaded_entry = function Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let entries theory = List.filter_map P.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let refused expected text = match load text with
  | Ok _ -> false
  | Error diagnostic ->
      let message = Diagnostic.to_string diagnostic in
      let rec includes at = at + String.length expected <= String.length message &&
        (String.sub message at (String.length expected) = expected || includes (at + 1)) in
      (* A refusal for another reason is reported, so a failure is diagnosable. *)
      includes 0 || (Printf.printf "refused without %S: %s\n" expected message; false)
let name term = fst (Syntax.destruct_constant term)
(* The header with further imports, before its declarations. *)
let with_imports imports =
  let marker = "import Foundations.DecidableEquality" in
  let rec at index = if String.sub header index (String.length marker) = marker then index else at (index + 1) in
  let index = at 0 in
  String.sub header 0 index ^ String.concat "" (List.map (fun theory -> "open import " ^ theory ^ "\n") imports)
  ^ String.sub header index (String.length header - index)
let library imports = loaded_entry (load (String.concat "" ("theory DatatypeMappingExample where\n"
    :: List.map (fun theory -> "import Language.Extraction.Mappings." ^ theory ^ "\n") imports)))
let kind_of kind theory = List.find (fun (entry : P.entry) -> P.kind entry.presentation = kind) (entries theory)
let () =
  run "the library's Boolean, option and tuple presentations are checked packages" (fun () ->
      let checked = library ["Boolean"; "Maybe"; "Product"] in
      let find kind = match List.filter (fun (entry : P.entry) -> P.kind entry.presentation = kind) (entries checked.theory) with
        | [entry] -> entry | _ -> failwith ("one " ^ kind ^ " package is declared") in
      let boolean = find "boolean" and option = find "option" and tuple = find "tuple" in
      check "canonical package names"
        (List.map (fun (entry : P.entry) -> Ident.to_string entry.name) [boolean; option; tuple]
         = ["Language.Extraction.Mappings.Boolean.boolean"; "Language.Extraction.Mappings.Maybe.option";
            "Language.Extraction.Mappings.Product.tuple"]);
      check "the Boolean polarity is the written one" (match boolean.presentation with
        | Boolean {falsity; truth; _} -> name falsity = "Data.Boolean.Basic.False" && name truth = "Data.Boolean.Basic.True"
        | _ -> false);
      check "the Boolean evidence is exhaustion, distinctness both ways and both reflection laws"
        (List.length boolean.evidence = 5);
      check "option constructors are instantiated at the source type" (match option.presentation with
        | Option {none; some} -> Kernel.type_equal (Kernel.type_of none) option.source_type
            && Kernel.type_equal (snd (Syntax.destruct_function_type (Kernel.type_of some))) option.source_type
        | _ -> false);
      check "the tuple constructor builds the product" (match tuple.presentation with
        | Tuple {constructor} ->
            let _, rest = Syntax.destruct_function_type (Kernel.type_of constructor) in
            Kernel.type_equal (snd (Syntax.destruct_function_type rest)) tuple.source_type
        | _ -> false);
      check "every package keeps its targets in order" (List.for_all (fun (entry : P.entry) ->
          List.map (fun (target : P.target) -> target.backend) entry.targets = ["rust"; "ocaml"]
          && List.for_all (fun (target : P.target) -> Option.is_some target.origin) entry.targets) [boolean; option; tuple]);
      check "a target is found by backend" (Option.is_some (P.target option ~backend:"ocaml")
          && Option.is_none (P.target option ~backend:"c"));
      check "documentation is retained" (Option.is_some
          (Theory.documentation checked.theory {Documentation.kind = Mapping; name = boolean.name}));
      check "packages revalidate in their signature" (List.for_all (fun entry ->
          try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false) [boolean; option; tuple]);
      (* Exhaustion alone does not make the presented constants free
         constructors, which native constructors are. *)
      let restated evidence =
        match P.make (Theory.signature checked.theory) ~name:option.name ~source_type:option.source_type
                ~presentation:option.presentation ~evidence ~laws:[] ~answers:None ~targets:option.targets
                ~origin:option.origin with
        | _ -> false
        | exception Refusal.Refused _ -> true in
      let cases, freeness = match option.evidence with
        | cases :: freeness -> cases, freeness
        | [] -> failwith "an option carries its exhaustion" in
      check "an option carries distinctness both ways and injectivity" (List.length freeness = 3);
      check "an entry without its constructors' freeness is refused" (restated [cases]);
      check "freeness laws out of order are refused" (restated (cases :: List.rev freeness)));
  run "list presentations retain checked constructors" (fun () ->
      let entry = kind_of "list" (library ["List"]).theory in
      check "the list constructors and exhaustion are retained" (match entry.presentation with
        | List {nil; cons} -> name nil = "Data.List.Basic.Nil" && name cons = "Data.List.Basic.Cons"
            && List.length entry.evidence = 4
        | _ -> false);
      check "a list cannot reverse empty and cons" (refused "empty constructor must be nullary"
          (header ^ "native_mapping wrong : list α where\n  list Cons Nil\n  target ocaml list\n"));
      check "a nonrecursive second field cannot present a list" (refused "recursive tail"
          (header ^ "native_mapping wrong : fake_list α where\n  list FakeNil FakeCons\n  target ocaml list\n")));
  run "the correspondence is checked against the declaration" (fun () ->
      let mapping clauses = header ^ "native_mapping wrong : " ^ clauses in
      check "a repeated Boolean constructor is refused"
        (refused "exactly once" (mapping "bool where\n  boolean False False\n  reflection lift\n  target rust boolean\n"));
      check "the reflection must prove the polarity"
        (refused "reflection law is not proved" (mapping "bool where\n  boolean False True\n  reflection backwards\n  target rust boolean\n"));
      check "reversed polarity is refused by the reflection"
        (refused "reflection law is not proved" (mapping "bool where\n  boolean True False\n  reflection lift\n  target rust boolean\n"));
      check "option roles follow the constructors' shapes"
        (refused "nullary" (mapping "maybe α where\n  option Just Nothing\n  target rust option\n"));
      check "every constructor is presented"
        (refused "exactly once" (mapping "signal where\n  boolean Red Green\n  reflection moves\n  target rust boolean\n"));
      check "the reflection is stated over the source type"
        (refused "not stated over the source type" (mapping "signal where\n  boolean Red Green\n  reflection lift\n  target rust boolean\n"));
      check "a native tuple has at least two fields"
        (refused "at least two fields" (mapping "box where\n  tuple Box\n  target rust tuple\n"));
      check "a target restates the presentation"
        (refused "boolean" (mapping "bool where\n  boolean False True\n  reflection lift\n  target rust option\n"));
      check "targets name distinct backends"
        (refused "distinct" (mapping "maybe α where\n  option Nothing Just\n  target rust option\n  target rust option\n"));
      check "a presentation needs a target" (refused "at least one target" (mapping "maybe α where\n  option Nothing Just\n"));
      check "a presentation has no class context"
        (refused "no class context" (mapping "Foundations.DecidableEquality.eq α ⇒ maybe α where\n  option Nothing Just\n  target rust option\n")));
  run "a Boolean binds its connectives by their short-circuit laws" (fun () ->
      let laws = {|def falsifies : (bool → bool → bool) → prop where
  falsifies conjoin = (∀b. conjoin False b = False)
lemma conjunction_falsifies:
  shows falsifies (&&)
by (simp add: falsifies.def conjunction.def)
|} in
      let mapping clauses = with_imports ["Language.Extraction.Connectives"] ^ laws
        ^ "native_mapping connectives : bool where\n  boolean False True\n  reflection lift\n"
        ^ clauses ^ "  target rust boolean\n" in
      let checked = library ["Boolean"] in
      let entry = kind_of "boolean" checked.theory in
      check "both connectives are bound, in order"
        (List.map (fun (law : P.law) -> P.keyword law.operation) entry.laws = ["conjunction"; "disjunction"]);
      check "each law binds the library connective"
        (Option.map name (P.find entry (Connective Conjunction)) = Some "Data.Boolean.Basic.conjunction"
         && Option.map name (P.find entry (Connective Disjunction)) = Some "Data.Boolean.Basic.disjunction");
      check "the package revalidates with its laws"
        (try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false);
      check "a connective may be left unbound"
        (Option.is_none (P.find (List.find (fun (entry : P.entry) -> P.kind entry.presentation = "boolean")
            (entries (loaded_entry (load (mapping "  conjunction boolean_conjunction\n"))).theory)) (Connective Disjunction)));
      check "a law for the other connective is refused"
        (refused "short-circuit definition" (mapping "  conjunction boolean_disjunction\n"));
      check "a weaker law is refused" (refused "short-circuit definition" (mapping "  conjunction conjunction_falsifies\n"));
      check "an unknown law fact is refused" (refused "unknown conjunction law" (mapping "  conjunction missing\n")));
  run "a list binds its scans by their short-circuit laws" (fun () ->
      let laws = {|def empty_false : ((α → bool) → list α → bool) → prop where
  empty_false scan = (∀P. scan P [] = False)
lemma anyb_empty_false:
  shows empty_false anyb
by (simp add: empty_false.def)
|} in
      let scanned clauses = laws ^ "native_mapping scanned_list : list α where\n  list Nil Cons\n" ^ clauses
        ^ "  target rust list\n  target ocaml list\n" in
      let mapping clauses = with_imports ["Language.Extraction.Mappings.Boolean"; "Language.Extraction.Scans"]
        ^ scanned clauses in
      let presented = (library ["List"]).theory in
      let entry = kind_of "list" presented in
      check "the library package revalidates with its laws"
        (try P.validate (Theory.signature presented) entry; true with Refusal.Refused _ -> false);
      check "the library list binds both scans, in order"
        (List.map (fun (law : P.law) -> P.keyword law.operation) entry.laws = ["exists"; "for_all"]);
      check "each law binds the library scan"
        (Option.map name (P.find entry (Scan Exists)) = Some "Data.List.Basic.anyb"
         && Option.map name (P.find entry (Scan For_all)) = Some "Data.List.Basic.allb");
      check "the scans answer in the presented Boolean's values"
        (match entry.answers with
         | Some (falsity, truth) -> name falsity = "Data.Boolean.Basic.False" && name truth = "Data.Boolean.Basic.True"
         | None -> false);
      check "a scan may be left unbound"
        (Option.is_none (P.find (List.find (fun (entry : P.entry) -> P.kind entry.presentation = "list")
            (entries (loaded_entry (load (mapping "  exists list_exists\n"))).theory)) (Scan For_all)));
      check "a law for the other scan is refused" (refused "short-circuit definition" (mapping "  exists list_for_all\n"));
      check "a weaker law is refused" (refused "short-circuit definition" (mapping "  exists anyb_empty_false\n"));
      check "the scans need the Boolean they answer in to be presented"
        (refused "no boolean presentation" (with_imports ["Language.Extraction.Scans"] ^ scanned "  exists list_exists\n"));
      check "a Boolean binds no scan" (Result.is_error (load (with_imports ["Language.Extraction.Scans"] ^ laws
        ^ "native_mapping scanned_boolean : bool where\n  boolean False True\n  reflection lift\n  exists list_exists\n"
        ^ "  target rust boolean\n"))));
  run "an option binds its alternative by its short-circuit law" (fun () ->
      let header = with_imports ["Data.Maybe.Combination"; "Language.Extraction.Alternative"] in
      let laws = {|def keeps_absent : (maybe α → maybe α → maybe α) → prop where
  keeps_absent choose = (∀b. choose Nothing b = b)
lemma or_else_keeps_absent:
  shows keeps_absent or_else
by (simp add: keeps_absent.def)
|} in
      let mapping clauses = header ^ laws ^ "native_mapping chosen : maybe α where\n  option Nothing Just\n" ^ clauses
        ^ "  target rust option\n  target ocaml option\n" in
      let entry = kind_of "option" (library ["Maybe"]).theory in
      check "the library option binds the alternative"
        (List.map (fun (law : P.law) -> P.keyword law.operation) entry.laws = ["or_else"]);
      check "the law binds the library alternative"
        (Option.map name (P.find entry Alternative) = Some "Data.Maybe.Combination.or_else");
      check "a weaker law is refused" (refused "short-circuit definition" (mapping "  or_else or_else_keeps_absent\n"));
      check "a Boolean binds no alternative" (Result.is_error (load (header ^ laws
        ^ "native_mapping chosen_boolean : bool where\n  boolean False True\n  reflection lift\n  or_else maybe_or_else\n"
        ^ "  target rust boolean\n"))));
  finish ()
