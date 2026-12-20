(** Comprehension types become subtypes of the functional IR: reading an
    element is a representation, and building one from a characterised
    callee is a checked restriction. *)
open Graded
open Graded_codegen
open Check
open Kernel
module I = Functional_ir

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"subtype IR" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "SubtypeIR" {|theory SubtypeIR where
open import Data.Boolean.Basic

/// Three colours.
data colour = Red | Green | Blue

/// The colours, each tagged.
type tagged = {c : colour | ⊤} via untag

/// Every colour has exactly one tag.
lemma tagged_unique:
  fixes c : colour
  shows ∃!t : tagged. untag t = c
proof (unique)
  show ∃t : tagged. untag t = c
    using tagged.range[of c]
    by auto
next
  show ∀r s : tagged. untag r = c ∧ untag s = c ⇒ r = s
    by (auto intro: tagged.injective)
qed

/// The tag of a colour.
specification tag : colour → tagged where
  untag (tag c) = c
proof -
  have ∀c : colour. ∃!t : tagged. untag t = c
    by (intro; rule tagged_unique)
  then show ?thesis
    by (rule unique_function)
qed

/// Every colour is the colour of exactly one tag, read the other way round.
lemma tagged_unique_flipped:
  fixes c : colour
  shows ∃!t : tagged. c = untag t
proof (unique)
  show ∃t : tagged. c = untag t
    using tagged.range[of c]
    by auto
next
  show ∀r s : tagged. c = untag r ∧ c = untag s ⇒ r = s
    by (auto intro: tagged.injective)
qed

/// A tag whose specification states its colour on the left.
specification other_tag : colour → tagged where
  c = untag (other_tag c)
proof -
  have ∀c : colour. ∃!t : tagged. c = untag t
    by (intro; rule tagged_unique_flipped)
  then show ?thesis
    by (rule unique_function)
qed

/// The next colour.
fun next : colour → colour where
  next Red = Green |
  next Green = Blue |
  next Blue = Red

/// Move a tag on to the next colour.
def advance : tagged → tagged where advance t = tag (next (untag t))

/// Whether a colour is red.
fun is_red : colour → bool where
  is_red Red = True |
  is_red Green = False |
  is_red Blue = False

/// Whether a tag is red.
def red : tagged → bool where red t = is_red (untag t)

/// A pair of tags.
data couple = Couple tagged tagged

/// Tag two colours.
def both : colour → colour → couple where both first second = Couple (tag first) (tag second)

/// A tag built without a characterisation of its representation.
def opaque : colour → tagged where opaque c = other_tag c
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let program names =
  let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
      (List.map (fun name -> "SubtypeIR." ^ name) names) in
  plan, Functional_program.build theory (Plan.functional_selection plan)
let code (built : Functional_program.t) name =
  let item = List.find (fun (item : Functional_program.item) -> match item.symbol.constant with
      | Constant (symbol, _) -> symbol.name = "SubtypeIR." ^ name | _ -> false) built.items in
  Option.map (fun (definition : Functional_program.definition) -> definition.code) item.definition
let rec nodes (expression : I.expression) = expression :: List.concat_map nodes (I.children expression)
let restrictions (code : I.t) = List.filter_map (fun (expression : I.expression) ->
    match expression.node with I.Restrict restriction -> Some restriction | _ -> None) (nodes code.body)
let represents (code : I.t) = List.length (List.filter (fun (expression : I.expression) ->
    match expression.node with I.Represent _ -> true | _ -> false) (nodes code.body))
let globals (code : I.t) = List.filter_map (function Constant (symbol, _) -> Some symbol.name | _ -> None) code.globals
let parse text = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) text
let term text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text
let generate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let roots = List.map (fun name -> "SubtypeIR." ^ name) ["advance"; "red"; "both"] in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let parsed = match Profile.parse (Source.make ~uri:"memory:///subtype.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"SubtypeIR\"]\nroots = [%s]\n[targets.test]\nprofile = %S\n"
         (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile)) with
    | Ok parsed -> parsed
    | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate
let problems (plan : Plan.t) = plan.problems @ List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) plan.symbols

let () =
  run "a comprehension type is a subtype over its carrier" (fun () ->
      let tagged = parse "tagged" in
      check "a user comprehension is found" (Option.is_some (Source_subtype.find theory tagged));
      check "a datatype is not a subtype" (Source_subtype.find theory (parse "colour") = None);
      check "a structure-free product is not a subtype" (Source_subtype.find theory (parse "colour × colour") = None);
      check "the carrier is the host type"
        (Option.equal type_equal (Some (parse "colour"))
           (Option.map (fun (subtype : Subtype.t) -> snd (Syntax.destruct_function_type (type_of subtype.rep)))
              (Source_subtype.find theory tagged))));
  run "reading and building elements" (fun () ->
      let plan, built = program ["advance"; "red"; "both"] in
      check "the plan is admitted without the specification or the representation map"
        (Plan.successful plan && List.for_all (fun (symbol : Plan.symbol) -> match symbol.constant with
             | Constant (symbol, _) -> not (List.mem symbol.name ["SubtypeIR.tag"; "SubtypeIR.untag"])
             | _ -> true) plan.symbols);
      check "the program is lowered" (Functional_program.successful built);
      check "execution validation rechecks the evidence" (Result.is_ok (Functional_program.validate_execution built));
      let advance = Option.get (code built "advance") in
      check "advance reads its argument once" (represents advance = 1);
      check "advance builds one element" (List.length (restrictions advance) = 1);
      check "the callee of a restriction is no global" (not (List.mem "SubtypeIR.tag" (globals advance)));
      check "the next colour remains a call" (List.mem "SubtypeIR.next" (globals advance));
      let restriction = List.hd (restrictions advance) in
      check "the restriction keeps the source element"
        (fst (Syntax.destruct_constant (fst (Syntax.strip_applications restriction.element))) = "SubtypeIR.tag");
      check "its evidence is closed" (hypotheses restriction.characterisation = [] && hypotheses restriction.membership = []);
      check "its subtype is the tagged instance" (type_equal restriction.subtype.ty (parse "tagged"));
      check "the IR lists the subtype once" (List.length advance.subtypes = 1);
      check "the subtype is found by its instance type" (Option.is_some (I.subtype advance (parse "tagged")));
      check "instances share their declaration"
        (type_equal restriction.subtype.declaration.ty restriction.subtype.ty);
      let red = Option.get (code built "red") in
      check "a representation is an ordinary operand" (represents red = 1);
      let both = Option.get (code built "both") in
      check "subtypes may be constructor fields" (List.length (restrictions both) = 2));
  run "both backends present a subtype as its carrier" (fun () ->
      Native_client.ocaml ~client:{|let () =
  assert (advance Red = Green && advance Blue = Red);
  assert (red Red = True && red Green = False);
  assert (both Blue Red = Couple (Blue, Red))|} (generate "ocaml");
      Native_client.rust ~external_client:true ~client:{|fn main() {
    assert!(matches!(advance(Colour::Red), Colour::Green));
    assert!(matches!(advance(Colour::Blue), Colour::Red));
    assert!(matches!(red(Colour::Red), Bool::True));
    assert!(matches!(red(Colour::Green), Bool::False));
    assert!(matches!(both(Colour::Blue, Colour::Red), Couple(Colour::Blue, Colour::Red)));
}|} (generate "rust"));
  run "evidence is rechecked against its guards" (fun () ->
      match Source_subtype.restrict theory (term "tag Red") with
      | None -> failwith "tag Red is a restriction"
      | Some restriction ->
          check "a closed restriction validates without guards"
            (Result.is_ok (Source_subtype.validate theory ~guards:[] ~element:restriction.element ~value:restriction.value
               ~characterisation:restriction.characterisation ~membership:restriction.membership));
          check "evidence for another value is refused"
            (Result.is_error (Source_subtype.validate theory ~guards:[] ~element:restriction.element ~value:(term "Green")
               ~characterisation:restriction.characterisation ~membership:restriction.membership));
          check "the two theorems cannot be exchanged"
            (Result.is_error (Source_subtype.validate theory ~guards:[] ~element:restriction.element ~value:restriction.value
               ~characterisation:restriction.membership ~membership:restriction.characterisation));
          let assumed = Kernel.assume ~context:(Context.of_terms []) (term "Red = Red") in
          let guarded = Logic.conj assumed restriction.characterisation |> Logic.right_conjunct in
          check "a hypothesis outside the guards is refused"
            (Result.is_error (Source_subtype.validate theory ~guards:[] ~element:restriction.element ~value:restriction.value
               ~characterisation:guarded ~membership:restriction.membership));
          check "the same hypothesis among the guards is accepted"
            (Result.is_ok (Source_subtype.validate theory ~guards:[term "Red = Red"] ~element:restriction.element
               ~value:restriction.value ~characterisation:guarded ~membership:restriction.membership));
          check "the value is the characterised carrier value"
            (alpha_compare restriction.value (term "Red") = 0));
  run "only exact characterisations restrict" (fun () ->
      check "a specification of another shape is no restriction" (Source_subtype.restrict theory (term "other_tag Red") = None);
      check "a representation that is not applied is no representation" (Source_subtype.represent theory (term "untag") = None);
      let plan, _ = program ["opaque"] in
      check "an uncharacterised callee stays a call without an implementation"
        (List.exists (fun (problem : Problem.t) -> problem.code = Problem.Implementation) (problems plan)));
  finish ()
