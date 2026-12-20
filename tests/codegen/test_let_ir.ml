(** Local definitions become let nodes of the functional IR, recognised by
    the checked definition of their combinator rather than by its name. A
    case in a local definition's value or a lambda's body is a match, and a
    tuple pattern is the let of a fresh value with a case on it. *)
open Graded
open Graded_codegen
open Check
module I = Functional_ir

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 600.)
        ~description:"let IR" ~program:Sys.executable_name
        ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end
let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let loaded = Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "LetIR" {|theory LetIR where
import Arithmetic.Natural.Addition
open import Arithmetic.Natural.Basic
open import Data.Word.Ring
open import Data.Word.Type
open import Function.Basic
import Language.Extraction.Mappings.UnsignedWord
open import Sets.Finite.Dimension

/// Two colours.
data colour = Red | Green

/// Swap the colours.
fun swap : colour → colour where
  swap Red = Green |
  swap Green = Red

/// Swap a colour twice through a local definition.
def again : colour → colour where again c = (let d = swap c in swap d)

/// Double a sum through a local definition.
def double_sum : word 12 → word 12 → word 12 where double_sum x y = (let s = x + y in s + s)

/// Local definitions that shadow a parameter and each other.
def shadow : word 12 → word 12 where shadow x = (let x = x + x in let x = x + x in x)

/// Apply a function twice: not a local definition.
def twice : α → (α → α) → α where twice value f = f (f value)

/// Apply a function, taking it first: not a local definition either.
def apply_first : (α → β) → α → β where apply_first f value = f value

/// A local definition of a function applied later.
def eta : colour → colour where eta c = let_in c swap

/// A local definition whose value cases on a parameter.
def choose : colour → colour → colour where
  choose c d = (let e = (case c of Red ⇒ d | Green ⇒ swap d) in swap e)

/// A tuple pattern whose handler cases on a component.
def pick : colour × colour → colour where
  pick p = (let (a, b) = p in (case a of Red ⇒ b | Green ⇒ swap b))

/// A nested tuple pattern.
def triple : colour × colour × colour → colour where
  triple p = (let (a, b, c) = p in (case a of Red ⇒ b | Green ⇒ c))

/// A tuple pattern nested in its first field.
def leading : (colour × colour) × colour → colour where
  leading p = (let ((a, b), c) = p in (case a of Red ⇒ b | Green ⇒ c))

/// A callback that cases on its argument.
def recolour : colour → colour where
  recolour c = twice c (λd. (case d of Red ⇒ Green | Green ⇒ Red))
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let profile = chosen (Profile.parse (Source.make ~uri:"memory:///let-ir.toml" ~version:0 {|version = 1
theories = ["LetIR"]
roots = ["LetIR.again"]
[targets.native]
profile = "rust-2024-v1"
mappings = ["Language.Extraction.Mappings.UnsignedWord.word_view"]
|}))
let mappings, target = chosen (Mapping_configuration.assemble ~backend:"rust" theory (List.hd profile.targets))
let plan names =
  Plan.build ~mappings ~registry:Backend.defaults ~profile:Compatibility.rust.id ~contexts theory
    (List.map (fun name -> "LetIR." ^ name) names)
let program plan = Functional_program.build theory (Plan.functional_selection plan)
let code (built : Functional_program.t) name =
  let item = List.find (fun (item : Functional_program.item) -> match item.symbol.constant with
      | Kernel.Constant (symbol, _) -> symbol.name = "LetIR." ^ name | _ -> false) built.items in
  (Option.get item.definition).code
let rec nodes (expression : I.expression) = expression :: List.concat_map nodes (I.children expression)
let lets (code : I.t) = List.filter_map (fun (expression : I.expression) ->
    match expression.node with I.Let definition -> Some definition | _ -> None) (nodes code.body)
let operations (code : I.t) = List.length (List.filter (fun (expression : I.expression) ->
    match expression.node with I.Operation _ -> true | _ -> false) (nodes code.body))
let globals (code : I.t) = List.filter_map (function Kernel.Constant (symbol, _) -> Some symbol.name | _ -> None) code.globals
let term text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text

let () =
  run "a local definition is a let node" (fun () ->
      let built = plan ["again"; "double_sum"; "shadow"] in
      check "the plan is admitted without the combinator"
        (Plan.successful built && List.for_all (fun (symbol : Plan.symbol) -> match symbol.constant with
             | Kernel.Constant (symbol, _) -> symbol.name <> "Function.Basic.let_in" | _ -> true) built.symbols);
      let lowered = program built in
      check "the program is lowered" (Functional_program.successful lowered);
      check "execution validation accepts it" (Result.is_ok (Functional_program.validate_execution lowered));
      let again = code lowered "again" in
      check "one let binds the swapped colour" (List.length (lets again) = 1);
      check "the combinator is no global" (globals again = ["LetIR.swap"]);
      let definition = List.hd (lets again) in
      check "the binding keeps its source name" (definition.binding.name = "d");
      check "the bound value is the call" (match definition.bound.node with I.Apply _ -> true | _ -> false);
      check "the body reads the binding" (List.exists (fun (expression : I.expression) -> match expression.node with
          | I.Local binding -> binding.id = definition.binding.id | _ -> false) (nodes definition.within));
      let double_sum = code lowered "double_sum" in
      check "additions inside a let are operations" (List.length (lets double_sum) = 1 && operations double_sum = 2);
      let shadow = code lowered "shadow" in
      let ids = List.map (fun (definition : I.local_definition) -> definition.binding.id) (lets shadow) in
      check "shadowing definitions have distinct bindings"
        (List.length ids = 2 && List.length (List.sort_uniq compare ids) = 2
         && List.for_all (fun (parameter : I.binding) -> not (List.mem parameter.id ids)) shadow.parameters));
  run "a case in a local definition's value is a match" (fun () ->
      let lowered = program (plan ["choose"]) in
      check "the program is lowered" (Functional_program.successful lowered);
      check "the bound value is the case, keeping its eliminator"
        (match lets (code lowered "choose") with
         | [{bound = {node = I.Match matching; _}; _}] -> Option.is_some matching.eliminator
         | _ -> false));
  run "a tuple pattern is the let of a fresh value and a case on it" (fun () ->
      let lowered = program (plan ["pick"; "triple"; "leading"]) in
      check "the program is lowered" (Functional_program.successful lowered);
      let lambdas name = List.exists (fun (expression : I.expression) -> match expression.node with
          | I.Lambda _ -> true | _ -> false) (nodes (code lowered name).body) in
      check "the pattern binds a value, cases on it by its eliminator, and the handler's case is a match"
        (match lets (code lowered "pick") with
         | [{pattern = true; binding; within = {node = I.Match {scrutinee = {node = I.Local scrutinee; _};
               eliminator = Some _; branches = [{applied = 0; body = {node = I.Match inner; _}; _}]; _}; _}; _}] ->
             scrutinee.id = binding.id && Option.is_some inner.eliminator
         | _ -> false);
      check "a nested pattern cases on its last field in turn"
        (match lets (code lowered "triple") with
         | [{pattern = true; within = {node = I.Match {branches = [{applied = 1; fields = [_; last];
               body = {node = I.Match {scrutinee = {node = I.Local component; _}; eliminator = Some _; _}; _}; _}]; _}; _}; _}] ->
             component.id = last.id
         | _ -> false);
      check "a pattern nested in its first field cases on that field, its case taking the second"
        (match lets (code lowered "leading") with
         | [{pattern = true; within = {node = I.Match {branches = [{applied = 2; fields = [first; second];
               body = {node = I.Match {scrutinee = {node = I.Local component; _}; eliminator = Some _;
                 operands = [{node = I.Local operand; _}]; branches = [{applied = 0; _}]; _}; _}; _}]; _}; _}; _}] ->
             component.id = first.id && operand.id = second.id
         | _ -> false);
      check "no handler is a lambda" (not (lambdas "pick" || lambdas "triple" || lambdas "leading")));
  run "a case in a lambda's body is a match" (fun () ->
      let lowered = program (plan ["recolour"]) in
      check "the program is lowered" (Functional_program.successful lowered);
      check "the callback's body is the case, keeping its eliminator"
        (List.exists (fun (expression : I.expression) -> match expression.node with
             | I.Lambda (_, {node = I.Match matching; _}) -> Option.is_some matching.eliminator
             | _ -> false) (nodes (code lowered "recolour").body)));
  run "the combinator is recognised by its definition" (fun () ->
      let local = Option.get (Local_definition.recognise (Theory.signature theory) (term "let d = swap Red in swap d")) in
      check "its parts are the source's"
        (Kernel.alpha_equal local.value (term "swap Red") && fst (Syntax.destruct_variable local.variable) = "d");
      check "the term is rebuilt exactly"
        (Kernel.alpha_equal (Local_definition.term local) (term "let d = swap Red in swap d"));
      check "a combinator with another definition is no let"
        (Local_definition.recognise (Theory.signature theory) (term "twice Red (λc. swap c)") = None);
      check "a combinator taking the function first is no let"
        (Local_definition.recognise (Theory.signature theory) (term "apply_first (λc. swap c) Red") = None);
      check "a definition whose body is no abstraction is no let"
        (Local_definition.recognise (Theory.signature theory) (term "let_in Red swap") = None));
  run "the Rust backend presents a let under its source name" (fun () ->
      let built = plan ["again"] in
      let generated = Generation.build ~registry:Backend.defaults ~target theory built in
      check "Rust generation succeeds" (Generation.successful generated);
      let source = match generated.candidate with
        | Some candidate -> (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents
        | None -> "" in
      check "the binding is a Rust local of the same name"
        (List.exists (fun line -> String.trim line = "let d = swap(c);") (String.split_on_char '\n' source)));
  finish ()
