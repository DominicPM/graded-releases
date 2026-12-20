(** Codata types are presented to the functional IR through their
    observations: an observation applied to its value and indices is an
    observation node, found by registry identity, and an observation used as
    a function value is refused. *)
open Graded
open Graded_codegen
open Check
open Kernel
module I = Functional_ir

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"codata IR" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "CodataIR" {|theory CodataIR where
import Codata.LazyList.Basic as LazyList
open import Codata.Stream.Basic
open import Codata.Tree.Basic

/// A datatype of the same shape as a lazy list's layer, but no codata.
data step α σ = Stop | Go α σ

/// The second element of a stream.
def second : stream α → α where
  second s = head (tail s)

/// The label of the child at an index.
def child_label : tree α ι → ι → α where
  child_label t i = label (child t i)

/// The element of a layer, or a default when it ends.
fun peek_layer : α → LazyList.lazy_list.layer α σ → α where
  peek_layer d LazyList.lazy_list.layer.Done = d |
  peek_layer d (LazyList.lazy_list.layer.More x s) = x

/// The first element of a lazy list, or a default when it is empty.
def peek : α → LazyList.lazy_list α → α where
  peek d xs = peek_layer d (LazyList.lazy_list.view xs)

/// Apply a function to a stream.
def apply : (stream α → α) → stream α → α where
  apply f s = f s

/// The head of a stream, through a function value.
def indirect : stream α → α where
  indirect s = apply head s
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
(* A name of this theory, unless it is already qualified. *)
let qualified name = if String.contains name '.' then name else "CodataIR." ^ name
let plan names = Plan.build ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
    (List.map qualified names)
let program names = let plan = plan names in plan, Functional_program.build theory (Plan.functional_selection plan)
let name = function Constant (symbol, _) -> symbol.name | _ -> ""
let code (built : Functional_program.t) wanted =
  let item = List.find (fun (item : Functional_program.item) -> name item.symbol.constant = qualified wanted) built.items in
  Option.map (fun (definition : Functional_program.definition) -> definition.code) item.definition
let rec nodes (expression : I.expression) = expression :: List.concat_map nodes (I.children expression)
let observations (code : I.t) = List.filter_map (fun (expression : I.expression) ->
    match expression.node with I.Observe call -> Some call | _ -> None) (nodes code.body)
let parse text = Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) text
let term text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text
let refused code problems = List.exists (fun (problem : Problem.t) -> problem.code = code) problems
let observed = Option.map (fun (_, (observation : Source_codata.observation), _, indices) -> observation.name, List.length indices)

let () =
  run "a codata type is found by its registry entry" (fun () ->
      let stream = Source_codata.find theory (parse "stream bool") in
      check "a declared codata type is found" (Option.is_some stream);
      check "a datatype is not codata" (Source_codata.find theory (parse "step bool bool") = None);
      let stream = Option.get stream in
      check "its observations keep their order and kinds"
        (List.map (fun (observation : Source_codata.observation) -> observation.name, observation.kind) stream.observations
         = ["head", Source_codata.Value; "tail", Source_codata.Recursive]);
      check "observations are instantiated"
        (List.for_all (fun (observation : Source_codata.observation) ->
             type_equal (fst (Syntax.destruct_function_type (type_of observation.constant))) (parse "stream bool"))
           stream.observations);
      let tree = Option.get (Source_codata.find theory (parse "tree bool (step bool bool)")) in
      check "an indexed observation has its index type and result"
        (List.exists (fun (observation : Source_codata.observation) -> observation.name = "child"
           && List.equal type_equal observation.indices [parse "step bool bool"]
           && type_equal observation.result (parse "tree bool (step bool bool)")) tree.observations);
      let lazy_list = Option.get (Source_codata.find theory (parse "LazyList.lazy_list bool")) in
      check "a layer observation is nested"
        (List.map (fun (observation : Source_codata.observation) -> observation.kind, observation.result) lazy_list.observations
         |> function [Source_codata.Nested, result] -> type_equal result (parse "LazyList.lazy_list.layer bool (LazyList.lazy_list bool)") | _ -> false));
  run "observations are recognised applied to their value and indices" (fun () ->
      check "a field observation" (observed (Source_codata.observe theory (term "head (s : stream bool)")) = Some ("head", 0));
      check "an indexed observation"
        (observed (Source_codata.observe theory (term "child (t : tree bool bool) True")) = Some ("child", 1));
      check "a partial application is no observation call"
        (Source_codata.observe theory (term "child (t : tree bool bool)") = None);
      check "a bare observation is no observation call"
        (Source_codata.observe theory (term "(head : stream bool → bool)") = None);
      check "but it is an observation"
        (Option.is_some (Source_codata.observation theory (term "(head : stream bool → bool)")));
      check "a further argument applies to the saturated call"
        (Source_codata.observe theory (term "head (s : stream (bool → bool)) True") = None
         && observed (Source_codata.observe theory (term "head (s : stream (bool → bool))")) = Some ("head", 0)));
  run "observations are no calls" (fun () ->
      let plan, built = program ["second"; "child_label"; "peek"] in
      check "the plan is admitted" (Plan.successful plan);
      check "observations are not planned as symbols"
        (List.for_all (fun (symbol : Plan.symbol) ->
             not (List.mem (name symbol.constant) ["Codata.Stream.Basic.head"; "Codata.Stream.Basic.tail";
                 "Codata.Tree.Basic.label"; "Codata.Tree.Basic.child"; "Codata.LazyList.Basic.lazy_list.view"]))
           plan.symbols);
      check "the program is lowered" (Functional_program.successful built);
      check "execution validation accepts it" (Result.is_ok (Functional_program.validate_execution built));
      let second = Option.get (code built "second") in
      check "second observes twice and calls nothing"
        (List.map (fun (call : I.observation_call) -> call.observation.name) (observations second) = ["head"; "tail"]
         && second.globals = []);
      check "the IR lists the stream instance once"
        (List.map (fun (codata : I.codata) -> codata.ty) second.codata |> List.equal type_equal [parse "stream α"]);
      let instance = List.hd second.codata in
      check "instances share their declaration" (type_equal instance.declaration.ty instance.ty);
      check "its evidence is the coinduction principle and the corecursor laws"
        (List.length instance.evidence = 3 && List.for_all (fun theorem -> hypotheses theorem = []) instance.evidence);
      let child_label = Option.get (code built "child_label") in
      check "an indexed observation keeps its index"
        (List.map (fun (call : I.observation_call) -> call.observation.name, List.length call.indices) (observations child_label)
         = ["label", 0; "child", 1]);
      let peek = Option.get (code built "peek") in
      check "a layer observation is an operand of an ordinary call"
        (List.map (fun (call : I.observation_call) -> call.observation.kind) (observations peek) = [Source_codata.Nested]
         && List.map name peek.globals = ["CodataIR.peek_layer"]);
      check "the program lists every codata instance"
        (List.length built.codata = 3));
  run "an observation as a function value is its own function" (fun () ->
      check "in a plan" (Plan.successful (plan ["indirect"]));
      check "as a root" (Plan.successful (plan ["Codata.Stream.Basic.head"]));
      let plan, built = program ["indirect"] in
      check "the plan selects the observation" (List.exists (fun (symbol : Plan.symbol) ->
          name symbol.constant = "Codata.Stream.Basic.head") plan.symbols);
      check "the program is lowered" (Functional_program.successful built);
      check "the observation's function observes its argument"
        (List.map (fun (call : I.observation_call) -> call.observation.name) (observations (Option.get (code built "Codata.Stream.Basic.head")))
         = ["head"]));
  run "external contracts bind the actual stream observations" (fun () ->
      let actual, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "RealStream" {|theory RealStream where
open import Codata.Stream.Basic
open import Data.Boolean.Basic
import Language.Extraction.Mappings.Boolean

/// The second element of a stream.
def second : stream α → α where second s = head (tail s)

/// The second Boolean in a stream.
def second_bool : stream bool → bool where second_bool s = head (tail s)

/// Observe the first two Boolean values.
def adjacent : stream bool → bool × bool where adjacent s = (head s, head (tail s))

/// A stream produced by the library corecursive repeat.
def repeating : bool → stream bool where repeating x = repeat x
|} in
      let parse text = Parser.parse_type (Theory.syntax actual) ~scope:(Theory.scope actual) text in
      let stream = Option.get (Source_codata.find actual (parse "stream α")) in
      let head, tail = match stream.observations with [head; tail] -> head, tail | _ -> assert false in
      let contract = Mapping.{label = "stream host"; statement = "Pure total coherent stream observations"; source = None} in
      let mapped = Codata_external.[{source = head.constant; target = ["Host"; "head"]};
          {source = tail.constant; target = ["Host"; "tail"]}] in
      let make observers = Codata_external.make actual ~backend:"ocaml" ~source_type:stream.ty ~target_type:["Host"; "stream"] ~observers ~contract in
      let entry = match make mapped with Ok entry -> entry | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems)) in
      check "registered source laws retained" (List.length (Mapping_entry.evidence entry) = 3);
      let mappings = match Mapping.make_entries [entry] with Ok mappings -> mappings | Error _ -> failwith "mapping" in
      let selected = Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts actual ["RealStream.second"] in
      check "observation mapping preserves source planning" (Plan.successful selected);
      let program = Functional_program.build actual (Plan.functional_selection selected) in
      check "observation mapping preserves source IR" (Functional_program.successful program);
      let real = List.find_map (fun (item : Functional_program.item) -> Option.map (fun definition -> definition.Functional_program.code) item.definition) program.items |> Option.get in
      check "mapped stream observations stay explicit" (List.length (observations real) = 2);
      check "head target bound by exact identity" (match Codata_external.project entry with
          | Some value -> Codata_external.observer value head.constant = Some ["Host"; "head"]
          | None -> false);
      check "missing observation rejected" (Result.is_error (make [List.hd mapped]));
      check "duplicate observation rejected" (Result.is_error (make [List.hd mapped; List.hd mapped]));
      let ground = Option.get (Source_codata.find actual (parse "stream bool")) in
      let foreign = Codata_external.{source = (List.hd ground.observations).constant; target = ["Host"; "head"]} in
      check "wrong instance rejected" (Result.is_error (make [foreign; List.nth mapped 1]));
      check "an external contract is required" (Result.is_error (Codata_external.make actual ~backend:"ocaml" ~source_type:stream.ty
          ~target_type:["Host"; "stream"] ~observers:mapped ~contract:Mapping.{contract with statement = ""}));
      check "overlong contract rejected" (Result.is_error (Codata_external.make actual ~backend:"ocaml" ~source_type:stream.ty
          ~target_type:["Host"; "stream"] ~observers:mapped ~contract:Mapping.{contract with statement = String.make 65537 'x'}));
      check "overlong target path rejected" (Result.is_error (Codata_external.make actual ~backend:"ocaml" ~source_type:stream.ty
          ~target_type:["Host"; String.make 201 'x'] ~observers:mapped ~contract));
      let generate backend =
        let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
        let prefix = if backend = "rust" then ["crate"; "host"] else ["Host"] in
        let target_type = prefix @ [if backend = "rust" then "Stream" else "stream"] in
        let mapped = List.map (fun (observation : Source_codata.observation) -> Codata_external.{source = observation.constant;
            target = prefix @ [observation.name]}) ground.observations in
        let entry = match Codata_external.make actual ~backend ~source_type:ground.ty ~target_type ~observers:mapped ~contract with
          | Ok entry -> entry | Error errors -> failwith (String.concat "\n" (List.map Problem.text errors)) in
        let parsed = match Profile.parse (Source.make ~uri:"memory:///codata-native.toml" ~version:0
            (Printf.sprintf "version = 1\ntheories = [\"RealStream\"]\nroots = [\"RealStream.second_bool\", \"RealStream.adjacent\"]\n[targets.test]\nprofile = %S\n" profile)) with
          | Ok parsed -> parsed | Error errors -> failwith (String.concat "\n" (List.map Problem.text errors)) in
        let target = List.hd parsed.targets in
        let boolean, target = Presentations.assemble ~backend actual target ["Language.Extraction.Mappings.Boolean.boolean"] in
        let codata = match Mapping.make_entries [entry] with Ok value -> value | Error _ -> failwith "codata map" in
        let mappings = match Mapping.merge [boolean; codata] with Ok value -> value | Error _ -> failwith "merge maps" in
        let invalid_entry = match Codata_external.make actual ~backend ~source_type:ground.ty ~target_type:["invalid"] ~observers:mapped ~contract with
          | Ok value -> value | Error _ -> failwith "invalid path must be checked by the backend" in
        let invalid_mapping = match Mapping.make_entries [invalid_entry] with Ok value -> value | Error _ -> failwith "invalid map" in
        let invalid_mapping = match Mapping.merge [boolean; invalid_mapping] with Ok value -> value | Error _ -> failwith "invalid merge" in
        let invalid_plan = Plan.build ~mappings:invalid_mapping ~registry:Backend.defaults ~profile ~contexts actual ["RealStream.second_bool"] in
        if not (Plan.successful invalid_plan) then failwith (Plan.text invalid_plan);
        let invalid = Generation.build ~registry:Backend.defaults ~target actual invalid_plan in
        check "invalid native carrier path is refused" (not (Generation.successful invalid) && refused Problem.MappingPath invalid.problems);
        let other_backend = if backend = "rust" then "ocaml" else "rust" in
        let other = match Codata_external.make actual ~backend:other_backend ~source_type:ground.ty ~target_type ~observers:mapped ~contract with
          | Ok value -> value | Error _ -> failwith "other backend contract" in
        let other = match Mapping.make_entries [other] with Ok value -> value | Error _ -> failwith "other backend mapping" in
        let other = match Mapping.merge [boolean; other] with Ok value -> value | Error _ -> failwith "other backend merge" in
        let other_plan = Plan.build ~mappings:other ~registry:Backend.defaults ~profile ~contexts actual ["RealStream.second_bool"] in
        if not (Plan.successful other_plan) then failwith (Plan.text other_plan);
        let other_generation = Generation.build ~registry:Backend.defaults ~target actual other_plan in
        check "cross-backend codata contract is refused" (not (Generation.successful other_generation) && refused Problem.CodataBackend other_generation.problems);
        let module J = Graded_wire.Json in
        let metadata = J.member "entries" (Mapping.json mappings) |> J.as_array
          |> List.find (fun item -> J.member "provider" item = J.String "external codata observation contract")
          |> J.member "metadata" in
        check "provenance carries backend and target carrier" (J.member "backend" metadata = J.String backend &&
          J.member "targetType" metadata = J.Array (List.map (fun name -> J.String name) target_type));
        let recorded = J.member "observers" metadata |> J.as_array in
        check "provenance carries exact observer identities and targets"
          (List.for_all2 (fun (observer : Codata_external.observer) item ->
              J.member "source" item = J.String (fst (Syntax.destruct_constant observer.source)) &&
              J.member "target" item = J.Array (List.map (fun name -> J.String name) observer.target)) mapped recorded);
        check "provenance carries the external assumption" (J.member "statement" (J.member "contract" metadata) = J.String contract.statement);
        let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts actual ["RealStream.second_bool"; "RealStream.adjacent"] in
        if not (Plan.successful plan) then failwith (Plan.text plan);
        let repeat_plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts actual ["RealStream.repeating"] in
        check "a corecursive construction is selected by its observation equations" (Plan.successful repeat_plan);
        let repeat_generated = Generation.build ~registry:Backend.defaults ~target actual repeat_plan in
        check "an externally contracted codata value is not constructed natively"
          (not (Generation.successful repeat_generated) && refused Problem.FunctionalCodata repeat_generated.problems);
        let generated = Generation.build ~registry:Backend.defaults ~target actual plan in
        if not (Generation.successful generated) then failwith (String.concat "\n" (List.map Problem.text generated.problems));
        let candidate = Option.get generated.candidate in
        check "native assumptions retain the external observation contract"
          (List.mem (Mapping.obligation contract) candidate.assumptions);
        check "native assumptions retain the fixed codata semantics"
          (List.exists (fun text -> String.starts_with ~prefix:"External codata values and observers" text) candidate.assumptions);
        candidate in
      Native_client.ocaml ~support:["host", "type stream = bool\nval head : stream -> bool\nval tail : stream -> stream", "type stream = bool\nlet head s = s\nlet tail s = not s"]
        ~client:"let () = assert (second_bool true = false); assert (second_bool false = true); assert (adjacent true = Pair (true, false))" (generate "ocaml");
      Native_client.rust ~client:{|mod host {
    #[derive(Clone)]
    pub struct Stream(pub bool);
    pub fn head(s: Stream) -> bool { s.0 }
    pub fn tail(s: Stream) -> Stream { Stream(!s.0) }
}
fn main() {
    assert!(!second_bool(host::Stream(true)));
    assert!(second_bool(host::Stream(false)));
    match adjacent(host::Stream(true)) { Product::Pair(first, second) => assert!(first && !second) }
}
|} (generate "rust"));
  finish ()
