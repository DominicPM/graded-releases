(** A nonuniform datatype, whose recursive occurrence is at other arguments
    than its parameters, is refused with a stable diagnostic that names it,
    where inspecting its ever larger instances once did not end. *)
open Graded
open Graded_codegen
open Check

let fixture = {|theory Nonuniform where
import Language.Extraction.Mappings.Product

/// Sequences of two to the power of their depth elements.
data seq α = Nil | Cons α (seq (α × α))

/// A sequence of one element.
def single : α → seq α where single value = Cons value Nil
|}

let theory, contexts =
  let loader, entry = Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "Nonuniform" fixture in
  entry.theory, List.map (fun (_, (entry : Theory_loader.entry)) -> entry.theory) (Theory_loader.entries loader)

(* Planning a root at [seq] must end, within a budget that a search through
   the instances of [seq] exhausted, with the plan's problems. *)
let plan profile =
  let control = Search_control.start {Search_control.default with max_steps = 100_000} in
  Plan.build ~control ~registry:Backend.defaults ~profile ~contexts theory ["Nonuniform.single"]

let () =
  List.iter (fun profile ->
      run ("a nonuniform datatype is refused when planning for " ^ profile) (fun () ->
          let plan = plan profile in
          check "the plan is refused" (not (Plan.successful plan));
          check "the refusal has its own code and names the datatype and its constructor"
            (List.exists (fun (problem : Problem.t) ->
                 String.equal (Problem.code_name problem.code) "export.type.nonuniform"
                 && contains (Problem.text problem) "Nonuniform.seq(α) is nonuniform: its constructor Nonuniform.Cons holds")
               (List.concat_map (fun (symbol : Plan.symbol) -> symbol.problems) plan.symbols))))
    [Compatibility.ocaml.id; Compatibility.rust.id];
  finish ()
