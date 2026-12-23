(** Source registration is scoped, checked, located and incrementally immutable. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"; "Data.Nat.Equality"; "Foundations.DecidableEquality"] end)

let definitions = {|theory ReflectionSource where
open import Data.Boolean.Basic
open import Data.Nat.Equality
open import Foundations.DecidableEquality

/// The proposition denoted by a Boolean problem.
def denotes : bool → prop where denotes p = lift p

/// A certificate accepts only a true problem and a true witness.
def accepts : bool → bool → prop where accepts p c = lift (p && c)

/// The complete closed checker-to-interpretation interface.
lemma soundness:
  shows ∀p c. accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: accepts.def denotes.def)

|}

let registration ?(name = "words") ?(handler = "fixture") ?(carrier = "bool") ?(checker = "accepts")
    ?(interpretation = "denotes") ?(soundness = "soundness") ?(extra = "term truth = True, fact law = soundness") () =
  "/// An explicit checked procedure and its quotation vocabulary.\nreflection " ^ name ^ " : " ^ carrier ^ " by " ^ handler
  ^ " where { checker = " ^ checker ^ ", interpretation = " ^ interpretation ^ ", soundness = " ^ soundness
  ^ (if extra = "" then "" else ", " ^ extra) ^ " }\n"

let source ?registration:reg () = definitions ^ Option.value reg ~default:(registration ())
let check text = check_document Fixture.theory text
let find theory = Option.get (Reflection_registry.find (Theory.reflections theory) (Ident.of_string "ReflectionSource.words"))
let rejects name code text = match check text with
  | Error diagnostic -> check_eq name ~show:Fun.id code (Diagnostic.code_name diagnostic.Diagnostic.code)
  | Ok _ -> Check.check name false

let () =
  run "a source declaration installs only explicitly named checked evidence" (fun () ->
      let checked = check (source () ^ {|
/// The checked interface is available as [`reflection@words`].
lemma following: shows ⊤ by truth
|}) |> success in
      let entry = find checked.theory in
      Check.check "the handler and carrier come from the source" (entry.handler = "fixture");
      Check.check "the source checker theorem remains constructive" (Kernel.grade entry.soundness = World.intuitionistic);
      Check.check "the explicit term role retains its actual identity"
        (Kernel.term_equal (Reflection_registry.term entry "truth")
           (Parser.parse_term (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory) "True"));
      Check.check "source occurrences include the exact soundness and vocabulary facts"
        (List.exists (fun (result : Theory_document.result) -> List.exists (fun occurrence ->
             occurrence.Parser.kind = Fact "ReflectionSource.soundness") result.occurrences) checked.results);
      let entity = Documentation.{kind = Reflection; name = Ident.of_string "ReflectionSource.words"} in
      Check.check "the named interface owns checked documentation and a definition anchor"
        (Option.is_some (Theory.documentation checked.theory entity)
         && Theory.resolve_entities checked.theory (Some Reflection) (Ident.of_string "words") = [entity]);
      Check.check "all reference and declaration documentation resolves" (checked.warnings = []));

  run "disjoint source carrier schemes coexist in one handler" (fun () ->
      let natural = registration ~name:"natural" ~carrier:"ℕ → α" ()
      and binary = registration ~name:"binary" ~carrier:"bool → α" () in
      List.iter (fun declarations ->
          let checked = check (definitions ^ declarations) |> success in
          let registry = Theory.reflections checked.theory in
          let boolean = Kernel.type_of (Parser.parse_term (Theory.syntax checked.theory)
              ~scope:(Theory.scope checked.theory) "True") in
          List.iter (fun (domain, name) ->
              Check.check "source registration selects the exact disjoint interface"
                (match Reflection_registry.select registry ~handler:"fixture"
                         (Syntax.make_function_type (domain, Kernel.prop_type)) with
                 | Some (entry, _) -> Ident.to_string entry.name = "ReflectionSource." ^ name
                 | None -> false)) [Syntax.nat_type, "natural"; boolean, "binary"])
        [natural ^ binary; binary ^ natural];
      Check.check "a generic source carrier cannot overlap either admitted scheme"
        (match check (definitions ^ natural ^ registration ~name:"generic" ~carrier:"α → β" ()) with
         | Error diagnostic -> contains diagnostic.message "overlapping carrier interfaces"
         | Ok _ -> false));

  run "unsound, open, missing and duplicate source fields are rejected precisely" (fun () ->
      rejects "an unknown fact is located as an evidence error" "reflection.fact"
        (source ~registration:(registration ~soundness:"not_here" ()) ());
      rejects "an open checker is never installed" "reflection.interface"
        (source ~registration:(registration ~checker:"free_checker" ()) ());
      rejects "a theorem of the wrong shape is never installed" "reflection.interface"
        (source ~registration:(registration ~soundness:"Data.Boolean.Basic.lift_conjunction" ()) ());
      let duplicate = source ~registration:(registration ~extra:"term truth = True, term truth = False" ()) () in
      Check.check "duplicate fields fail during source elaboration rather than internal execution"
        (match check duplicate with Error diagnostic -> contains diagnostic.message "duplicate field or role" | Ok _ -> false);
      let vocabulary count = String.concat ", " (List.init count (fun n ->
          if n mod 2 = 0 then "term role_" ^ string_of_int n ^ " = True"
          else "fact role_" ^ string_of_int n ^ " = soundness")) in
      let accepted = success (check (source ~registration:(registration
          ~extra:(vocabulary Reflection_spec.max_roles) ()) ())) in
      let entry = find accepted.theory in
      Check.check "a full vocabulary admits independently checked terms and facts"
        (List.length entry.terms + List.length entry.facts = Reflection_spec.max_roles);
      let many = vocabulary (Reflection_spec.max_roles + 1) in
      Check.check "source role parsing has the same finite vocabulary cap as the registry"
        (match check (source ~registration:(registration ~extra:many ()) ()) with
         | Error diagnostic -> contains diagnostic.message
             ("at most " ^ string_of_int Reflection_spec.max_roles) | Ok _ -> false));

  run "an oracle may serve a search, but nothing checked or concluded may reach one" (fun () ->
      let oracle = definitions ^ {|
/// A hint whose exported code need not agree with it.
def hint [oracle] : bool → bool where hint p = p

/// A search that consults the hint.
def search : bool → bool where search p = hint p

/// A checker that reaches the hint through its definition.
def hinted_accepts : bool → bool → prop where hinted_accepts p c = accepts (hint p) c

/// An interpretation that mentions the hint.
def hinted_denotes : bool → prop where hinted_denotes p = denotes (hint p)

/// The checker reaching the hint is sound.
lemma hinted_soundness: shows ∀p c. hinted_accepts p c ⇒ denotes p
by (intro; cases p; cases c; auto simp: hinted_accepts.def hint.def accepts.def denotes.def)

/// The interpretation mentioning the hint is sound.
lemma denoted_soundness: shows ∀p c. accepts p c ⇒ hinted_denotes p
by (intro; cases p; cases c; auto simp: hint.def accepts.def hinted_denotes.def denotes.def)
|} in
      ignore (check (oracle ^ registration ~extra:"term search = search" ()) |> success);
      rejects "a checker reaching an oracle through its definition is refused" "reflection.oracle"
        (oracle ^ registration ~checker:"hinted_accepts" ~soundness:"hinted_soundness" ());
      rejects "an interpretation reaching an oracle is refused" "reflection.oracle"
        (oracle ^ registration ~interpretation:"hinted_denotes" ~soundness:"denoted_soundness" ());
      Check.check "a fun takes no oracle mark"
        (match check (definitions ^ "/// A function.\nfun f [oracle] : bool → bool where f p = p\n") with
         | Error diagnostic -> contains diagnostic.message "[simp del]" | Ok _ -> false));

  run "named equation packets expand with exact source occurrences and total bounds" (fun () ->
      let checked = check (source ~registration:(registration ~extra:"equations = (accepts.def, denotes.def)" ()) ()) |> success in
      let entry = find checked.theory in
      Check.check "all explicit equation references are retained in source order" (List.length entry.equations = 2);
      Check.check "equation references retain checked source fact links"
        (List.for_all (fun name -> List.exists (fun (result : Theory_document.result) ->
             List.exists (fun occurrence -> occurrence.Parser.kind = Fact name) result.occurrences) checked.results)
           ["ReflectionSource.accepts.def"; "ReflectionSource.denotes.def"]);
      rejects "arbitrary closed facts cannot masquerade as computation equations" "reflection.interface"
        (source ~registration:(registration ~extra:"equations = (soundness)" ()) ());
      let many = String.concat ", " (List.init 129 (fun _ -> "accepts.def")) in
      Check.check "the equation source parser refuses oversized reference lists"
        (match check (source ~registration:(registration ~extra:("equations = (" ^ many ^ ")") ()) ()) with
         | Error _ -> true | Ok _ -> false);
      let packets = definitions ^ {|
/// A finite two-clause computation packet.
fun choose : bool → bool where
  choose True = True
| choose False = False

/// Explicit source equation packets may contain several checked facts.
lemmas computation = choose.simps denotes.def
|} in
      let checked = check (packets ^ registration ~extra:"equations = (computation)" ()) |> success in
      let entry = find checked.theory in
      Check.check "a plural named packet includes its conjoined simp equations and second fact"
        (List.length entry.equations = 2);
      let many = String.concat ", " (List.init 65 (fun _ -> "computation")) in
      rejects "expanded theorem count is bounded independently of reference count" "reflection.equations"
        (packets ^ registration ~extra:("equations = (" ^ many ^ ")") ()));

  run "a registration exports the own equations its checker reaches, and only those" (fun () ->
      let helper = check_document Fixture.theory {|theory PrivateHelper where
open import Data.Boolean.Basic
/// A step of the checker, reached only through its definition.
def inner : bool → prop where inner p = ⊤
/// A checker implementation hidden behind the public profile.
def accepts : bool → bool → prop where accepts p c = inner p
/// A definition the checker never reaches.
def unused : bool → prop where unused p = ⊤
|} |> success in
      let owner equations = check_document ~imports:[helper.theory] Fixture.theory
          ({|theory PublicProfile where
open import Data.Boolean.Basic
import PrivateHelper
/// The public semantic target.
def denotes : bool → prop where denotes p = ⊤
/// The private checker is sound for the public interpretation.
lemma soundness: shows ∀p c. PrivateHelper.accepts p c ⇒ denotes p
by (simp add: denotes.def)
|} ^ registration ~name:"profile" ~checker:"PrivateHelper.accepts" ~extra:("term witness = True" ^ (if equations = "" then "" else ", " ^ equations)) ()) |> success in
      let exercise equations succeeds =
        let owner = owner equations in
        let client = check_document ~imports:[owner.theory] Fixture.theory {|theory Client where
import PublicProfile
|} |> success in
        let theory = client.theory in
        let entry = Option.get (Reflection_registry.find (Theory.reflections theory) (Ident.of_string "PublicProfile.profile")) in
        let syntax = Theory.syntax theory in
        let witness = Reflection_registry.term entry "witness" in
        let target = Tactics.mk_goal ~bound:World.intuitionistic (Kernel.make_application (entry.interpretation, witness)) in
        let control = Search_control.start Search_control.default in
        let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
        let environment = Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
        Check.check "private helper equations are not visible to the client"
          (environment.visible_definitions "PrivateHelper.accepts.def" = []);
        let exported = List.map fst (Reflective.definitions entry.procedure) in
        Check.check "the checker's definition and the helper it reaches are exported"
          (List.mem "PrivateHelper.accepts.def" exported && List.mem "PrivateHelper.inner.def" exported);
        Check.check "a definition the checker does not reach is not exported"
          (not (List.mem "PrivateHelper.unused.def" exported));
        let candidate : Reflective.candidate = {problem = witness; certificate = witness;
                                               reification = Conversion.reflexive target.w} in
        Check.check "the client computes the hidden checker by importing the registration alone"
          ((try ignore (Reflective.reconstruct environment entry.procedure candidate target); true with Refusal.Refused _ -> false) = succeeds) in
      exercise "equations = (PrivateHelper.accepts.def)" true;
      exercise "" true);

  run "polymorphic source evidence is instantiated independently of type-variable spelling" (fun () ->
      let generic = definitions ^ {|
/// A polymorphic public interpretation.
def generic_denotes : α → prop where generic_denotes p = ⊤

/// A polymorphic checked predicate.
def generic_accepts : α → bool → prop where generic_accepts p c = ⊤

/// The actual independently quantified source evidence.
lemma generic_soundness: shows ∀p c. generic_accepts p c ⇒ generic_denotes p
by (simp add: generic_denotes.def)
|} in
      let owner = check generic |> success in
      let original = List.hd (Theory.fact owner.theory (Ident.of_string "ReflectionSource.generic_soundness")).theorems in
      List.iter (fun parameter ->
          let checked = check (generic ^ registration ~carrier:("bool → " ^ parameter)
              ~checker:("(generic_accepts : " ^ parameter ^ " → bool → prop)")
              ~interpretation:("(generic_denotes : " ^ parameter ^ " → prop)")
              ~soundness:"generic_soundness" ~extra:"" ()) |> success in
          let entry = find checked.theory in
          let inferred = Reflective.of_soundness ~signature:(Theory.signature checked.theory) entry.soundness in
          Check.check "the stored evidence has the exact declared interpretation type instance"
            (Kernel.term_equal (Reflective.interpretation inferred) entry.interpretation);
          Check.check "type instantiation preserves source grades and actual foundational support"
            (Kernel.grade entry.soundness = Kernel.grade original
             && Kernel.axiom_dependencies entry.soundness = Kernel.axiom_dependencies original)) ["β"; "ε"; "bool"]);

  run "source replacement preserves the prior snapshot and invalidates its own registration" (fun () ->
      let first_source = source () in
      let first = check first_source |> success in
      let next_source = source ~registration:(registration ~extra:"term truth = False, fact law = soundness" ()) () in
      let document = parse_theory (Source.make ~uri:"memory:///Example.grd" ~version:1 next_source) |> success in
      let initial = Theory.import ~name:document.name Fixture.theory [] in
      let next = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some first} initial document |> success in
      let old_entry = find first.theory and new_entry = find next.theory in
      Check.check "an earlier immutable snapshot keeps its own role value"
        (not (Kernel.term_equal (Reflection_registry.term old_entry "truth") (Reflection_registry.term new_entry "truth")));
      Check.check "the changed command is replayed under ordinary source authority" (first.theory != next.theory));

  run "source interfaces follow private and public import visibility" (fun () ->
      let owner = check (source ()) |> success in
      let import_mid public =
        let name = if public then "Visible" else "Hidden" in
        let text = "theory " ^ name ^ " where\nimport ReflectionSource" ^ (if public then " public" else "") in
        let middle = check_document ~imports:[owner.theory] Fixture.theory text |> success in
        check_document ~imports:[middle.theory] Fixture.theory
          ("theory Client where\nimport " ^ name) |> success in
      Check.check "a private ancestor does not export its procedure"
        (Reflection_registry.entries (Theory.reflections (import_mid false).theory) = []);
      Check.check "an explicit public re-export retains the checked procedure"
        (List.length (Reflection_registry.entries (Theory.reflections (import_mid true).theory)) = 1));

  run "source provenance and caller faults survive entry construction" (fun () ->
      let base = check definitions |> success in
      let text = Source.make ~uri:"memory:///reflection-command" ~version:0
          ("theory ReflectionSource where\n" ^ registration ()) in
      let document = parse_theory text |> success in
      let range = (List.hd document.commands).Theory_syntax.range in
      let command = Parser.parse_command_range (Theory.syntax base.theory) ~scope:(Theory.scope base.theory)
          ~registered:(Theory.registered_fact base.theory) range |> success in
      let spec = match command with Command.Reflection spec -> spec | _ -> failwith "expected reflection request" in
      let foreign = Source.make ~uri:"memory:///another-command" ~version:0 "True" in
      let bad = {spec with Reflection_spec.checker = fst spec.checker, Source.whole foreign} in
      Check.check "field spans cannot claim a different source snapshot"
        (try ignore (Reflection_check.declare base.theory bad); false
         with Diagnostic.Rejected diagnostic -> (Diagnostic.code_name diagnostic.code) = "reflection.source");
      let polls = ref 0 in
      let polling limit = polls := 0; Search_control.start {Search_control.default with cancelled = (fun () ->
          incr polls; if !polls > limit then failwith "foreign reflection poll" else false)} in
      ignore (Reflection_check.declare ~control:(polling max_int) base.theory spec);
      let last = !polls - 1 in
      Check.check "a callback failure inside registry validation is not a source-interface rejection"
        (try ignore (Reflection_check.declare ~control:(polling last) base.theory spec); false
         with Failure message -> message = "foreign reflection poll"));

  run "ordinary reflection labels and registered datatype clauses remain usable" (fun () ->
      check_ok "the contextual declaration word preserves ordinary labels and definitions"
        (check (definitions ^ {|
/// A mathematical function may still use the ordinary name reflection.
def reflection : prop → prop where reflection p = p

/// The ordinary premise label remains usable in proof citations.
lemma ordinary:
  assumes reflection: P
    shows P
using reflection
by assumption

/// The contextual declaration word remains an ordinary fixed variable.
lemma local_name:
  fixes reflection : prop
  shows reflection ⇒ reflection
by (intro; assumption)

/// An ordinary typed application is not a registration header.
lemma application: shows (reflection P : prop) = P
by (simp add: reflection.def)
|}));
      check_ok "a prior datatype derivation's reflection role still parses and checks"
        (check (definitions ^ {|
/// The imported structural equality derivation is still available.
data signal = Red | Green deriving eq
|})));
  finish ()
