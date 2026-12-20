(** Scoped discovery must preserve nominal evidence, provenance and budgets. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end)

let theory = (success (check_document Fixture.theory {|theory RegistryFixture where
open import Data.Boolean.Basic
data box α = Box α
def denotes : bool → prop where denotes p = lift p
def accepts : bool → bool → prop where accepts p c = lift (p && c)
lemma sound:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)
|})).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let soundness = List.hd (Theory.fact theory (Ident.of_string "RegistryFixture.sound")).theorems
let boolean = type_of (parse "True")
let checker = parse "RegistryFixture.accepts"
let interpretation = parse "RegistryFixture.denotes"
let make ?(name = "RegistryFixture.procedure") ?(handler = "fixture") ?(carrier = boolean)
    ?(terms = []) ?(facts = []) ?(equations = []) ?origin ?control () =
  Reflection_registry.entry ?control ~equations signature ~name:(Ident.of_string name) ~handler ~carrier
    ~checker ~interpretation ~soundness ~terms ~facts ?origin ()

let () =
  run "vocabulary admission counts metadata roles across terms and facts" (fun () ->
      let half = Reflection_spec.max_roles / 2 in
      let terms = List.init half (fun index -> "term_" ^ string_of_int index, parse "True")
      and facts = List.init (Reflection_spec.max_roles - half)
          (fun index -> "fact_" ^ string_of_int index, soundness) in
      let entry = make ~terms ~facts () in
      check "the complete finite vocabulary retains all explicit evidence"
        (List.length entry.terms + List.length entry.facts = Reflection_spec.max_roles);
      refused_with "one excess fact cannot bypass the combined role count"
        "reflection interface: more than 128 vocabulary roles"
        (fun () -> make ~terms ~facts:(("one_more", soundness) :: facts) ());
      refused_with "one excess term cannot bypass the combined role count"
        "reflection interface: more than 128 vocabulary roles"
        (fun () -> make ~terms:(("one_more", parse "True") :: terms) ~facts ()));
  run "explicit interfaces retain checked evidence and lookup by actual carrier" (fun () ->
      let entry = make ~terms:["truth", parse "True"] ~facts:["soundness", soundness] () in
      let registry = Reflection_registry.register Reflection_registry.empty entry in
      check "indexed lookup finds exactly this interface"
        (match Reflection_registry.select registry ~handler:"fixture" boolean with
         | Some (found, []) -> found == entry | _ -> false);
      check "roles retain their actual declaration identities"
        (term_equal (Reflection_registry.term entry "truth") (parse "True"));
      check "the actual soundness grade is retained" (grade entry.soundness = World.intuitionistic);
      check "unknown handlers do not choose another interface"
        (Reflection_registry.select registry ~handler:"another" boolean = None);
      check "same registration is an identity-preserving no-op"
        (Reflection_registry.register registry entry == registry);
      check "diamond import preserves the registry object"
        (Reflection_registry.merge [registry; registry; Reflection_registry.empty] == registry);
      check "reservation includes retained metadata" (Reflection_registry.reserved_bytes registry > 0));
  run "carrier patterns match without erasing nominal identities" (fun () ->
      let parameter = make_type_variable "α" in
      let pattern = make_type signature ("RegistryFixture.box", [parameter]) in
      let entry = make ~carrier:pattern () in
      let registry = Reflection_registry.register Reflection_registry.empty entry in
      let actual = make_type signature ("RegistryFixture.box", [boolean]) in
      check "a ground carrier gets its checked type substitution"
        (match Reflection_registry.select registry ~handler:"fixture" actual with
         | Some (found, substitution) -> found == entry && type_equal (substitute_types substitution pattern) actual
         | None -> false);
      let other_signature = empty_type Signature.initial ("RegistryFixture.box", 1) in
      let foreign = make_type other_signature ("RegistryFixture.box", [prop_type]) in
      check "same-spelled foreign heads cannot select this interface"
        (Reflection_registry.select registry ~handler:"fixture" foreign = None);
      refused_with "an unconstrained type variable cannot index every carrier"
        "reflection interface: the carrier needs a type-constructor head"
        (fun () -> make ~carrier:parameter ());
      refused_with "another overlapping interface is explicitly ambiguous"
        "reflection interface: the handler has overlapping carrier interfaces"
        (fun () -> Reflection_registry.register registry (make ~name:"RegistryFixture.other" ~carrier:pattern ())));
  run "disjoint function carriers coexist without import-order selection" (fun () ->
      let parameter = make_type_variable "α" in
      let natural = Syntax.make_function_type (Syntax.nat_type, parameter)
      and binary = Syntax.make_function_type (boolean, parameter) in
      let left = make ~name:"RegistryFixture.natural_arrays" ~carrier:natural ()
      and right = make ~name:"RegistryFixture.boolean_arrays" ~carrier:binary () in
      let first = Reflection_registry.register Reflection_registry.empty left
      and second = Reflection_registry.register Reflection_registry.empty right in
      let merged = Reflection_registry.merge [first; second] in
      let reverse = Reflection_registry.merge [second; first] in
      let selected registry domain expected =
        let actual = Syntax.make_function_type (domain, prop_type) in
        match Reflection_registry.select registry ~handler:"fixture" actual with
        | Some (found, substitution) -> found == expected
            && type_equal (substitute_types substitution found.carrier) actual
        | None -> false in
      List.iter (fun registry ->
          check "the natural carrier keeps its exact evidence" (selected registry Syntax.nat_type left);
          check "the Boolean carrier keeps its exact evidence" (selected registry boolean right)) [merged; reverse];
      check "both interfaces retain their metadata reservation"
        (Reflection_registry.reserved_bytes merged = Reflection_registry.reserved_bytes first
          + Reflection_registry.reserved_bytes second);
      let difference = Reflection_registry.difference merged first in
      check "private-import difference retains the other same-head scheme"
        (selected difference boolean right && not (selected difference Syntax.nat_type left));
      let box = make_type signature ("RegistryFixture.box", [prop_type]) in
      let concrete = make ~name:"RegistryFixture.box_functions"
          ~carrier:(Syntax.make_function_type (box, parameter)) () in
      let registry = Reflection_registry.register Reflection_registry.empty concrete in
      let foreign_signature = empty_type Signature.initial ("RegistryFixture.box", 1) in
      let foreign = make_type foreign_signature ("RegistryFixture.box", [prop_type]) in
      check "a same-spelled foreign nested constructor cannot select a function interface"
        (Reflection_registry.select registry ~handler:"fixture" (Syntax.make_function_type (foreign, prop_type)) = None));
  run "carrier overlap keeps independent variables and repeated-variable constraints" (fun () ->
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let function_ = Syntax.make_function_type in
      let registered name carrier = Reflection_registry.register Reflection_registry.empty (make ~name ~carrier ()) in
      let natural = registered "RegistryFixture.natural" (function_ (Syntax.nat_type, alpha)) in
      refused_with "same-spelled scheme variables cannot hide a common ground instance"
        "reflection interface: the handler has overlapping carrier interfaces" (fun () ->
          Reflection_registry.register natural (make ~name:"RegistryFixture.crossed" ~carrier:(function_ (alpha, boolean)) ()));
      let diagonal = make ~name:"RegistryFixture.diagonal" ~carrier:(function_ (alpha, alpha)) () in
      let registry = Reflection_registry.register Reflection_registry.empty diagonal in
      refused_with "alpha-renamed overlapping schemes remain ambiguous"
        "reflection interface: the handler has overlapping carrier interfaces" (fun () ->
          Reflection_registry.register registry (make ~name:"RegistryFixture.renamed" ~carrier:(function_ (beta, beta)) ()));
      let concrete = make ~name:"RegistryFixture.natural_boolean" ~carrier:(function_ (Syntax.nat_type, boolean)) () in
      let registry = Reflection_registry.register registry concrete in
      check "a repeated parameter does not independently match unequal components"
        (match Reflection_registry.select registry ~handler:"fixture" concrete.carrier with
         | Some (found, []) -> found == concrete | _ -> false);
      check "actual query variables stay rigid rather than being inferred"
        (Reflection_registry.select registry ~handler:"fixture" (function_ (Syntax.nat_type, beta)) = None);
      check "same-named actual variables retain one-way instantiation"
        (match Reflection_registry.select registry ~handler:"fixture" (function_ (alpha, alpha)) with
         | Some (found, substitution) -> found == diagonal
             && type_equal (substitute_types substitution diagonal.carrier) (function_ (alpha, alpha))
         | None -> false);
      let box value = make_type signature ("RegistryFixture.box", [value]) in
      let forward = make ~name:"RegistryFixture.forward" ~carrier:(function_ (alpha, box alpha)) ()
      and backward = make ~name:"RegistryFixture.backward" ~carrier:(function_ (box beta, beta)) () in
      let registry = Reflection_registry.register (Reflection_registry.register Reflection_registry.empty forward) backward in
      List.iter (fun (carrier, expected) ->
          check "an occurs-check obstruction keeps genuinely disjoint schemes usable"
            (match Reflection_registry.select registry ~handler:"fixture" carrier with
             | Some (found, substitution) -> found == expected
                 && type_equal (substitute_types substitution found.carrier) carrier
             | None -> false))
        [function_ (boolean, box boolean), forward; function_ (box boolean, boolean), backward]);
  run "invalid vocabulary and erased axiom dependencies remain visible" (fun () ->
      refused_with "a role cannot silently select the second binding"
        "reflection interface: duplicate term role truth"
        (fun () -> make ~terms:["truth", parse "True"; "truth", parse "False"] ());
      refused_with "quotation terms cannot hide a free variable"
        "reflection interface: quotation terms must be closed"
        (fun () -> make ~terms:["open", make_variable ("escaped", boolean)] ());
      refused_with "quotation facts cannot hide a hypothesis"
        "reflection interface: facts must be closed without hypotheses"
        (fun () -> make ~facts:["assumed", assume Syntax.truth_term] ());
      let plain = reflexivity Syntax.truth_term in
      let axiom = Option.get (axiom signature "excluded_middle") in
      let hidden = equality_modus_ponens (deduction_antisymmetry axiom plain) axiom in
      let same_grade = lift (grade hidden) plain in
      let registry = Reflection_registry.register Reflection_registry.empty (make ~facts:["evidence", same_grade] ()) in
      refused_with "equal visible facts and grades cannot erase actual axiom support"
        "reflection interface: conflicting evidence for RegistryFixture.procedure"
        (fun () -> Reflection_registry.register registry (make ~facts:["evidence", hidden] ()));
      refused_with "a receiving signature must admit the actual declarations"
        "reflection interface: the carrier is foreign to this signature"
        (fun () -> Reflection_registry.validate Signature.initial (make ())));
  run "equation bundles participate in exact evidence and reservation identity" (fun () ->
      let equation = List.hd (Theory.fact theory (Ident.of_string "RegistryFixture.accepts.def")).theorems in
      let entry = make ~equations:[equation] () in
      let registry = Reflection_registry.register Reflection_registry.empty entry in
      check "the procedure carries the same ordered source evidence"
        (match Reflective.equations entry.procedure with [found] -> found == equation | _ -> false);
      check "equation syntax is included in the metadata reservation"
        (Reflection_registry.reserved_bytes registry > Reflection_registry.reserved_bytes
           (Reflection_registry.register Reflection_registry.empty (make ())));
      refused_with "same-named interfaces cannot drop computation evidence"
        "reflection interface: conflicting evidence for RegistryFixture.procedure"
        (fun () -> Reflection_registry.register registry (make ()));
      let axiom = Option.get (axiom signature "excluded_middle") in
      let hidden = equality_modus_ponens (deduction_antisymmetry axiom equation) axiom in
      let same_grade = lift (grade hidden) equation in
      let registry = Reflection_registry.register Reflection_registry.empty (make ~equations:[same_grade] ()) in
      refused_with "same visible equation and grade cannot erase foundational support"
        "reflection interface: conflicting evidence for RegistryFixture.procedure"
        (fun () -> Reflection_registry.register registry (make ~equations:[hidden] ())));
  run "snapshot ownership, rollback and private import differences include interfaces" (fun () ->
      let builder = Environment.create (Theory.environment theory) in
      let entry = make () in
      let before = Environment.snapshot builder in
      fails_with "transaction abort" "abort registry" (fun () ->
          Environment.transaction builder (fun () -> Environment.register_reflection builder entry; failwith "abort registry"));
      check "failed publication restores the exact registry" ((Environment.snapshot builder).reflections == before.reflections);
      Environment.register_reflection builder entry;
      let state = Environment.snapshot builder in
      let joined = Environment.merge [state; state] in
      check "import diamonds share the registry" (joined.reflections == state.reflections);
      check "subtracting imported interfaces does not leak them"
        (Reflection_registry.entries (Environment.difference state state).reflections = []);
      let foreign = Domain.spawn (fun () ->
          try Environment.register_reflection builder entry; false
          with Invalid_argument message -> message = "environment: operation outside the owning domain") in
      check "another domain cannot mutate this builder" (Domain.join foreign));
  run "relocation and source accounting retain only the new provenance" (fun () ->
      let source = Source.make ~uri:"file:///registry-origin" ~version:1 "old" in
      let next = Source.make ~uri:"file:///registry-origin" ~version:2 "new" in
      let registry = Reflection_registry.register Reflection_registry.empty (make ~origin:(Source.whole source) ()) in
      check "identity relocation keeps the same registry"
        (Reflection_registry.map_origins Fun.id registry == registry);
      let mapped = Reflection_registry.map_origins (fun _ -> Source.whole next) registry in
      check "metadata relocation keeps its reservation" (Reflection_registry.reserved_bytes mapped = Reflection_registry.reserved_bytes registry);
      check "only the current origin is retained"
        (match Reflection_registry.sources mapped with [found] -> found == next | _ -> false);
      let annotated, () = Theory.run theory (fun builder -> Environment.register_reflection builder
          (make ~origin:(Source.whole source) ())) in
      let relocated = Theory.map_origins (fun range -> if range.source == source then Source.whole next else range) annotated in
      check "theory relocation includes the registry"
        (match Reflection_registry.sources (Theory.reflections relocated) with
         | [found] -> found == next | _ -> false));
  run "relocation preserves every disjoint same-head profile and releases old sources" (fun () ->
      let old = Weak.create 1 in
      let next = Source.make ~uri:"file:///carrier-origin" ~version:2 "current" in
      let populate () =
        let source = Source.make ~uri:"file:///carrier-origin" ~version:1 (String.make 65536 'x') in
        Weak.set old 0 (Some source);
        let parameter = make_type_variable "α" in
        let natural = make ~name:"RegistryFixture.origin_natural" ~origin:(Source.whole source)
            ~carrier:(Syntax.make_function_type (Syntax.nat_type, parameter)) ()
        and binary = make ~name:"RegistryFixture.origin_boolean" ~origin:(Source.whole source)
            ~carrier:(Syntax.make_function_type (boolean, parameter)) () in
        let registry = Reflection_registry.register (Reflection_registry.register Reflection_registry.empty natural) binary in
        Reflection_registry.map_origins (fun _ -> Source.whole next) registry in
      let relocated = populate () in
      Gc.full_major (); Gc.full_major ();
      check "same-head buckets retain no old origin through their indexed entries" (not (Weak.check old 0));
      List.iter (fun domain ->
          check "both indexed entries carry exactly the current origin"
            (match Reflection_registry.select relocated ~handler:"fixture" (Syntax.make_function_type (domain, prop_type)) with
             | Some (found, _) -> (match found.origin with Some origin -> origin.source == next | None -> false)
             | None -> false)) [Syntax.nat_type; boolean];
      check "source accounting includes both relocated interfaces"
        (match Reflection_registry.sources relocated with [left; right] -> left == next && right == next | _ -> false));
  run "metadata admission obeys budgets before structural proof comparison" (fun () ->
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation propagates" (match make ~control () with _ -> false | exception Search_control.Cancelled -> true);
      let limited = Search_control.start {Search_control.default with max_steps = 1} in
      check "work exhaustion propagates" (match make ~control:limited () with _ -> false | exception Search_control.Resource_limit _ -> true);
      let shared = ref Syntax.truth_term in
      for _ = 1 to 30 do shared := Syntax.make_conjunction (!shared, !shared) done;
      check "a compact DAG cannot trigger an unbounded structural comparison"
        (match make ~terms:["shared", !shared] () with _ -> false | exception Search_control.Resource_limit _ -> true));
  run "carrier comparison preserves cancellation and compact type sharing" (fun () ->
      let alpha = make_type_variable "α" in
      let rec shared depth value = if depth = 0 then value
        else let child = shared (depth - 1) value in Syntax.make_function_type (child, child) in
      let left = make ~name:"RegistryFixture.shared_pattern" ~carrier:(shared 14 alpha) ()
      and right = make ~name:"RegistryFixture.shared_instance" ~carrier:(shared 14 boolean) () in
      let registry = Reflection_registry.register Reflection_registry.empty left in
      let control = Search_control.start {Search_control.default with max_steps = 10_000} in
      refused_with "overlap is found without expanding a unified compact type"
        "reflection interface: the handler has overlapping carrier interfaces" (fun () ->
          Reflection_registry.register ~control registry right);
      let stopped = ref false in
      let cancelled = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      stopped := true;
      check "comparison cancellation remains a caller cancellation"
        (match Reflection_registry.register ~control:cancelled registry right with
         | _ -> false | exception Search_control.Cancelled -> true);
      check "failed admission leaves the original indexed evidence intact"
        (match Reflection_registry.select registry ~handler:"fixture" left.carrier with
         | Some (found, _) -> found == left | _ -> false));
  finish ()
