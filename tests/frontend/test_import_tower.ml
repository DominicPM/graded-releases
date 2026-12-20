(** An umbrella tower joins what a flat import of its leaves joins.

    Leaves over a shared root add constants, rewrite rules, a datatype, facts
    in the root's locale and interpretations of it, which meet for the first
    time in the umbrellas. Three levels of umbrellas re-export the leaves
    publicly; their top must hold exactly what one theory importing every
    leaf directly holds. Timings are printed, never asserted. *)
open Graded
open Check

let id = Ident.of_string
let theory_name = Theory_name.of_string

(* [GRADED_TOWER_SCALE] multiplies the tower's size, for measuring. *)
let scale = Option.fold ~none:1 ~some:int_of_string (Sys.getenv_opt "GRADED_TOWER_SCALE")

let leaves = 200 * scale

let time label f =
  let start = Unix.gettimeofday () and processor = Sys.time () in
  let result = f () in
  Printf.printf "  %s: %.3f s (processor %.3f s)\n%!" label (Unix.gettimeofday () -. start) (Sys.time () -. processor);
  result

let checked ?(imports = []) base text = (success (check_document ~imports base text)).Theory_document.theory

let root base =
  let constants = List.init (300 * scale) (fun index -> Printf.sprintf "def root%d : prop where root%d = ⊤" index index) in
  checked base (String.concat "\n" ("theory Root where" :: constants @ [
      "locale Base = fixes p : prop assumes h : p where";
      "  lemma first: shows p by exact h";
      "end"]))

let leaf base root index =
  let name = Printf.sprintf "Leaf%d" index in
  let interpretation = if index mod 20 = 0 then [Printf.sprintf "interpretation Instance%d: Root.Base (⊤) by truth" index] else [] in
  checked ~imports:[root] base (String.concat "\n" ([
      "theory " ^ name ^ " where";
      "import Root";
      Printf.sprintf "data shade%d = Dark%d | Light%d" index index index;
      Printf.sprintf "fun flip%d : shade%d → shade%d where flip%d Dark%d = Light%d | flip%d Light%d = Dark%d"
        index index index index index index index index index;
      Printf.sprintf "def value%d : prop where value%d = ⊤" index index;
      Printf.sprintf "context Root.Base where lemma later%d: shows p ∧ p by (split; exact h) end" index;
      Printf.sprintf "lemma own%d: shows value%d by (simp add: value%d.def)" index index index] @ interpretation))

(* A theory re-exporting each of [imports] publicly. *)
let umbrella base name imports =
  let header = List.map (fun theory -> "import " ^ Theory_name.to_string (Theory.name theory) ^ " public") imports in
  checked ~imports base (String.concat "\n" (("theory " ^ name ^ " where") :: header))

let rec chunks size = function
  | [] -> []
  | values ->
      let chunk = List.filteri (fun index _ -> index < size) values in
      chunk :: chunks size (List.filteri (fun index _ -> index >= size) values)

let same_theorems left right = List.equal (fun a b -> Syntax.compare_thm a b = 0) left right

let sorted_theorems theorems = List.sort Syntax.compare_thm theorems

let same_facts (left : Theory.t) (right : Theory.t) =
  let facts theory = List.map (fun (fact : Theory.fact) -> Ident.to_string fact.name, fact.theorems) (Theory.facts theory) in
  List.equal (fun (name, theorems) (name', theorems') -> String.equal name name' && same_theorems theorems theorems')
    (facts left) (facts right)

let () =
  run "an umbrella tower joins exactly what a flat import joins" (fun () ->
      (* The leaves' enumerations number their constructors by the prelude's numerals. *)
      let base = Numeral_prelude.fresh () in
      let root = time "root" (fun () -> root base) in
      let leaves = time "leaves" (fun () -> List.init leaves (leaf base root)) in
      let level name theories size = List.mapi (fun index imports -> umbrella base (Printf.sprintf "%s%d" name index) imports)
          (chunks size theories) in
      let first = time "first umbrella level" (fun () -> level "Group" leaves 10) in
      let second = time "second umbrella level" (fun () -> level "Section" first 5) in
      let top = time "top umbrella" (fun () -> umbrella base "Top" second) in
      let tower = time "import of the tower" (fun () -> Theory.import ~name:(theory_name "Tower") base [top]) in
      let flat = time "flat import" (fun () -> Theory.import ~name:(theory_name "Flat") base leaves) in
      check "the signatures declare the same identities"
        (Kernel.Signature.same_declarations (Theory.signature tower) (Theory.signature flat));
      check "the facts are the same statements under the same names" (same_facts tower flat);
      check "a fact met first in an umbrella is transported"
        (Option.is_some (Theory.find_fact tower (id "Leaf20.Instance20.later7")));
      check "a fact both joins transport is derived once, and shared by both"
        (match Theory.find_fact tower (id "Leaf20.Instance20.later7"), Theory.find_fact flat (id "Leaf20.Instance20.later7") with
         | Some left, Some right -> List.equal ( == ) left.theorems right.theorems
         | _ -> false);
      let tower_state = Theory.environment tower and flat_state = Theory.environment flat in
      check "the rewrite rules are the same, in the same order"
        (same_theorems (Simp.simp_rules tower_state.simplifier) (Simp.simp_rules flat_state.simplifier));
      check "the reasoner rules are the same"
        (same_theorems (sorted_theorems (Rules.rules tower_state.reasoner)) (sorted_theorems (Rules.rules flat_state.reasoner)));
      check "the datatypes are the same"
        (List.equal (fun (a, x) (b, y) -> Ident.to_string a = Ident.to_string b && x == y)
           (Datatype_registry.datatypes tower_state.syntax.datatypes) (Datatype_registry.datatypes flat_state.syntax.datatypes));
      check "the definition views are the same"
        (List.equal String.equal (List.map fst (Term_alias.bindings tower_state.syntax.aliases))
           (List.map fst (Term_alias.bindings flat_state.syntax.aliases)));
      check "the code presentations are the same"
        (List.equal ( == ) (Code_registry.entries tower_state.code) (Code_registry.entries flat_state.code));
      (* Joining every state's whole registries agrees with joining those
         of the one that contains them. *)
      let states = List.map Theory.environment (top :: leaves) in
      let reference = Environment.merge states and joined = Environment.merge ~whole:[List.hd states] states in
      check "joining the containing state's registries alone gives the same signature"
        (Kernel.Signature.same_declarations reference.syntax.signature joined.syntax.signature);
      check "and the same datatypes"
        (List.equal (fun (a, x) (b, y) -> Ident.to_string a = Ident.to_string b && x == y)
           (Datatype_registry.datatypes reference.syntax.datatypes) (Datatype_registry.datatypes joined.syntax.datatypes));
      check "and the same code presentations"
        (List.equal ( == ) (Code_registry.entries reference.code) (Code_registry.entries joined.code));
      check "and the same rewrite rules"
        (same_theorems (Simp.simp_rules reference.simplifier) (Simp.simp_rules joined.simplifier));
      (* Joining every contribution's whole registries agrees with joining
         those of the direct imports, which contain them. *)
      check "every leaf's signature is contained in the top umbrella's"
        (List.for_all (fun leaf -> Kernel.Signature.same_declarations
                          (Kernel.Signature.merge (Theory.signature top) (Theory.signature leaf)) (Theory.signature top)) leaves));
  finish ()
