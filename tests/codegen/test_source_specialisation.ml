(** Saturation preserves original choices and cannot erase recursive strict calls. *)
open Graded
open Graded_codegen
open Check
open Kernel
open Syntax
module S = Source_specialisation

let () =
  if not (Array.length Sys.argv = 2 && Sys.argv.(1) = "--bounded-child") then begin
    let result = Graded_host.Process_run.run ~limit:(Graded_host.Process_run.processor 120.)
        ~description:"selected dictionary equation saturation tests"
        ~program:Sys.executable_name ~arguments:["--bounded-child"] () in
    print_string result.output;
    exit (match result.status with Unix.WEXITED code -> code | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> 1)
  end

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))
let base = Foundation.create (Bootstrap.create ())
let loaded = Library_fixture.load_text base "SelectedSaturation" {|theory SelectedSaturation where
open import Data.Word.Ring
open import Language.Extraction.Mappings.UnsignedWord
data bit = Off | On
class action α where transform : α → α
instance action bit where
  def transform : bit → bit where transform value = value
by truth
def saturated : action α ⇒ α → α where saturated value = transform value
def point_free : action α ⇒ α → α where point_free = λvalue. transform value
def partial : action α ⇒ α → α → α where partial argument = λvalue. transform argument
def callback_partial : action α ⇒ (α → α) → α → α where callback_partial f = λvalue. f (transform value)
def callback_full : action α ⇒ (α → α) → α → α where callback_full f value = f (transform value)
|}
let theory = loaded.theory
let contexts = List.map snd loaded.dependencies
let signature = Theory.signature theory
let bit = make_type signature ("SelectedSaturation.bit", [])
let dictionary = make_constant signature ("SelectedSaturation.action_bit", [])
let arrow = make_function_type
let helper name rest = make_constant_at_type signature ("SelectedSaturation." ^ name, arrow (type_of dictionary, rest))
let unary name = helper name (arrow (bit, bit))
let source ?(implementations = Equation_bundle.empty) constant =
  chosen (Source_selection.resolve (Source_selection.create ~implementations ~contexts theory) constant)
let catalog ?world ?implementations () = S.create ?world ?implementations ~contexts theory
let choose constant name origin equations =
  let entry = chosen (Equation_bundle.entry signature ~constant ~equations ~origin) in
  chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name [entry])])
let specialise catalog helper = S.specialise catalog (make_application (helper, dictionary))

let () =
  run "selected point-free and partial equations become saturated by kernel rules" (fun () ->
      let catalog = catalog () in
      List.iter (fun (constant, arity) ->
          let receipt = chosen (specialise catalog constant) in
          let original = source constant in
          check "exact unsaturated source proof retained"
            (List.equal (fun first second -> compare_thm first second = 0)
                original.equations (S.source receipt).equations);
          let variables, equation = Logic.specialise_all_variables [] (List.hd (S.entry receipt).equations) in
          let head, arguments = strip_applications (left_side (conclusion equation)) in
          check "actual dictionary prefix and distinct remaining input binders"
            (term_equal head constant && List.length arguments = arity + 1
             && term_equal (List.hd arguments) dictionary && List.length variables = arity
             && List.length (List.sort_uniq term_compare variables) = arity);
          if arity = 2 then
            check "fresh saturation input cannot capture the existing argument"
              (List.exists (term_equal (List.hd variables)) (free_variables (right_side (conclusion equation)))
               && not (List.exists (term_equal (List.nth variables 1)) (free_variables (right_side (conclusion equation)))));
          check "closed constructive proof revalidates"
            (closed_constructive (List.hd (S.entry receipt).equations) && S.validate catalog receipt = Ok ()))
        [unary "point_free", 1; helper "partial" (arrow (bit, arrow (bit, bit))), 2]);
  run "callable helpers cannot erase source evaluation during specialisation" (fun () ->
      let callback_type = arrow (arrow (bit, bit), arrow (bit, bit)) in
      check "a partially applied callable helper remains refused"
        (Result.is_error (specialise (catalog ()) (helper "callback_partial" callback_type)));
      let constant = helper "callback_full" callback_type in
      let original = source constant in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let left, right = destruct_equation (conclusion equation) in
      let ignored = variant (conclusion equation :: variables) (make_variable ("unused", type_of left)) in
      let trap = make_application (make_abstraction (ignored, right), right) in
      let equation = transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let implementations = choose constant "callable-trap" original.origin [equation] in
      let receipt = chosen (specialise (catalog ~implementations ()) constant) in
      let specialised = Logic.specialise_all (List.hd (S.entry receipt).equations) in
      let _, retained = destruct_equation (conclusion specialised) in
      check "source beta redex and its discarded argument remain present"
        (match retained with Application (Abstraction _, _, _) -> true | _ -> false);
      check "the retained source choice revalidates"
        (S.validate (catalog ~implementations ()) receipt = Ok ()));
  run "callable helper self-use hidden in a closure is refused" (fun () ->
      let constant = helper "callback_full" (arrow (arrow (bit, bit), arrow (bit, bit))) in
      let original = source constant in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let left, right = destruct_equation (conclusion equation) in
      let ignored = variant (conclusion equation :: variables) (make_variable ("unused", type_of left)) in
      let hidden_self = make_application (make_abstraction (ignored, left), right) in
      let trap = make_application (make_abstraction (ignored, right), hidden_self) in
      let equation = transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let implementations = choose constant "callable-self" original.origin [equation] in
      match specialise (catalog ~implementations ()) constant with
      | Ok _ -> failwith "self-use hidden in a callable closure was admitted"
      | Error problems -> check "closure self-use has the explicit refusal"
          (List.exists (fun (problem : Problem.t) -> problem.code = Problem.Specialisation
              && String.starts_with ~prefix:"selected helper equation refers to its own declaration" problem.message) problems));
  run "actual word instance uses its registered dimension prefix" (fun () ->
      let entry = Word_views.instance (Word_views.library_view loaded) 32 in
      let dimension = match snd (strip_applications entry.decode) with
        | [dimension] -> dimension | _ -> failwith "checked word abstraction has no single dimension prefix" in
      let binary = arrow (entry.source_type, arrow (entry.source_type, entry.source_type)) in
      let constant = make_constant_at_type signature ("Data.Word.Ring.plus_word.add", arrow (type_of dimension, binary)) in
      let original = source constant in
      let original_equation = Logic.specialise_all (List.hd original.equations) in
      check "actual selected equation exercises missing operand saturation"
        (List.length (snd (strip_applications (left_side (conclusion original_equation)))) < 3);
      let call = make_application (constant, dimension) in
      let receipt = chosen (S.specialise (catalog ()) call) in
      check "the supplied dictionary has actual registration evidence"
        (match S.dictionaries receipt with [proof] -> Source_dictionary.instances proof <> [] | _ -> false);
      let variables, equation = Logic.specialise_all_variables [] (List.hd (S.entry receipt).equations) in
      check "actual source call remains at the equation head"
        (match variables with [first; second] ->
           term_equal (left_side (conclusion equation)) (make_applications (call, [first; second])) | _ -> false);
      check "actual instance proof is closed and current"
        (closed_constructive (List.hd (S.entry receipt).equations) && S.validate (catalog ()) receipt = Ok ()));
  run "beta conversion cannot hide a dead recursive strict-call argument" (fun () ->
      let constant = unary "saturated" in
      let original = source constant in
      let variables, equation = Logic.specialise_all_variables [] (List.hd original.equations) in
      let left, right = destruct_equation (conclusion equation) in
      let ignored = variant (conclusion equation :: variables) (make_variable ("unused", type_of left)) in
      let trap = make_application (make_abstraction (ignored, right), left) in
      let equation = transitivity equation (Conversion.sym (Conversion.beta_conversion trap))
          |> Logic.generalise_list variables in
      let implementations = choose constant "strict-trap" original.origin [equation] in
      match specialise (catalog ~implementations ()) constant with
      | Ok _ -> failwith "beta erased the actual source self-call before inspection"
      | Error problems -> check "original self-use is the explicit refusal"
          (List.exists (fun (problem : Problem.t) -> problem.code = Problem.Specialisation
              && String.starts_with ~prefix:"selected helper equation refers to its own declaration" problem.message) problems));
  run "saturation retains exact choices and registered dictionary authority" (fun () ->
      let constant = unary "point_free" in
      let original = source constant in
      let implementations = choose constant "point-free" original.origin original.equations in
      let receipt = chosen (specialise (catalog ~implementations ()) constant) in
      check "same explicit source choice validates" (S.validate (catalog ~implementations ()) receipt = Ok ());
      check "default source choice cannot replace explicit provenance"
        (Result.is_error (S.validate (catalog ()) receipt));
      let other = choose constant "other" {original.origin with label = "other selected origin"} original.equations in
      check "equal proof under different provenance refuses" (Result.is_error (S.validate (catalog ~implementations:other ()) receipt));
      let variable = make_variable ("dictionary", type_of dictionary) in
      let identity = make_abstraction (variable, variable) in
      let disguised = make_application (identity, dictionary) in
      check "arbitrary closed beta-equivalent dictionary is not registered authority"
        (Result.is_error (S.specialise (catalog ()) (make_application (constant, disguised))));
      check "open dictionary refuses" (Result.is_error (S.specialise (catalog ()) (make_application (constant, variable))));
      let overapplied = make_applications (constant, [dictionary; make_constant signature ("SelectedSaturation.Off", [])]) in
      check "ordinary operand cannot become another fixed prefix"
        (Result.is_error (S.specialise (catalog ()) overapplied)));
  run "world, extra binders and request controls remain enforced" (fun () ->
      let constant = unary "point_free" in
      let original = source constant in
      let higher = choose constant "higher" original.origin
          (List.map (lift (World.classical)) original.equations) in
      check "higher source proof refuses in I" (Result.is_error (specialise (catalog ~implementations:higher ()) constant));
      let receipt = chosen (specialise (catalog ~world:World.classical ~implementations:higher ()) constant) in
      check "higher source remains valid in C" (S.validate (catalog ~world:World.classical ~implementations:higher ()) receipt = Ok ());
      check "higher receipt cannot lower" (Result.is_error (S.validate (catalog ~implementations:higher ()) receipt));
      check "foreign signature cannot admit the retained source or dictionary"
        (Result.is_error (S.validate (S.create ~contexts:[] base) receipt));
      let ghost = make_variable ("ghost", make_type_variable "Empty") in
      let extra = choose constant "extra" original.origin (List.map (Logic.generalise ghost) original.equations) in
      check "an unused potentially empty binder cannot disappear"
        (Result.is_error (specialise (catalog ~implementations:extra ()) constant));
      let control = Search_control.start Search_control.default in
      let limited = S.create ~control ~contexts theory in
      let before = Search_control.used control in
      ignore (chosen (specialise limited constant));
      check "same allowance is charged by saturation" (Search_control.used control > before);
      let exhausted = Search_control.start {Search_control.default with max_steps = before + 1} in
      let exhausted_catalog = S.create ~control:exhausted ~contexts theory in
      check "specialisation cannot restart the precharged allowance" (try
          ignore (specialise exhausted_catalog constant); false with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let controlled = S.create ~control ~contexts theory in
      cancelled := true;
      check "cancellation remains distinct" (try ignore (specialise controlled constant); false with Search_control.Cancelled -> true));
  run "checked locale views specialise their selected closed parameters" (fun () ->
      let loaded = Library_fixture.load_text base "LocaleSelected" {|theory LocaleSelected where
data bit = Off | On
def computed : bit where computed = On
fun flip : bit → bit where flip Off = On | flip On = Off
specification unknown : bit → bit where unknown value = value
  by (unique; auto; witness (λvalue : bit. value); auto)
locale Pick = fixes choice : bit where
  def pick : bit → bit where pick value = choice
end
locale Apply = fixes operation : bit → bit where
  def apply : bit → bit where apply value = operation value
end
interpretation AtOn: Pick On by truth
interpretation AtOff: Pick Off by truth
interpretation AtComputed: Pick computed by truth
interpretation WithFlip: Apply flip by truth
interpretation WithUnknown: Apply unknown by truth
|} in
      let theory = loaded.theory in
      let contexts = List.map snd loaded.dependencies in
      let catalog = S.create ~contexts theory in
      let on = chosen (S.specialise_view catalog "LocaleSelected.AtOn.pick") in
      let off = chosen (S.specialise_view catalog "LocaleSelected.AtOff.pick") in
      check "the checked view identity is retained"
        (S.view on = Some "LocaleSelected.AtOn.pick");
      check "different interpretations retain different actual calls"
        (not (term_equal (S.call on) (S.call off)));
      check "source equations remain closed and constructive"
        (List.for_all closed_constructive (S.entry on).equations);
      check "the exact view and selected equation revalidate" (S.validate catalog on = Ok ());
      check "unknown views do not fall back to a source constant"
        (Result.is_error (S.specialise_view catalog "LocaleSelected.AtOn.missing"));
      check "an unevaluated fixed argument does not acquire execution authority"
        (Result.is_error (S.specialise_view catalog "LocaleSelected.AtComputed.pick"));
      let callback = chosen (S.specialise_view catalog "LocaleSelected.WithFlip.apply") in
      check "a named function retains its exact selected source"
        (match S.callbacks callback with
         | [selected] -> (match selected.Source_selection.constant with
             | Constant (symbol, _) -> symbol.name = "LocaleSelected.flip"
             | _ -> false)
         | _ -> false);
      check "the fixed named function and selected equation revalidate" (S.validate catalog callback = Ok ());
      let callback_source = List.hd (S.callbacks callback) in
      let raised_callback = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:callback_source.constant
          ~equations:(List.map (lift (World.classical)) callback_source.equations) ~origin:callback_source.origin) in
      let raised_selection = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"callback-higher" [raised_callback])]) in
      let selected_world world = S.create ~world ~implementations:raised_selection ~contexts theory in
      check "a higher-grade callback choice is refused in I"
        (Result.is_error (S.specialise_view (selected_world World.intuitionistic) "LocaleSelected.WithFlip.apply"));
      let selected_callback = chosen (S.specialise_view (selected_world World.classical) "LocaleSelected.WithFlip.apply") in
      check "the higher-grade callback choice cannot be reused in I"
        (Result.is_error (S.validate (selected_world World.intuitionistic) selected_callback));
      check "a specified function is not a checked callable value"
        (Result.is_error (S.specialise_view catalog "LocaleSelected.WithUnknown.apply"));
      let helper, _ = strip_applications (S.call on) in
      let original = S.source on in
      let higher_entry = chosen (Equation_bundle.entry (Theory.signature theory) ~constant:helper
          ~equations:(List.map (lift (World.classical)) original.equations) ~origin:original.origin) in
      let higher = chosen (Equation_bundle.select [chosen (Equation_bundle.make ~name:"locale-higher" [higher_entry])]) in
      let in_world world = S.create ~world ~implementations:higher ~contexts theory in
      check "a stronger selected source equation is refused in I"
        (Result.is_error (S.specialise_view (in_world World.intuitionistic) "LocaleSelected.AtOn.pick"));
      let classical = chosen (S.specialise_view (in_world World.classical) "LocaleSelected.AtOn.pick") in
      check "the stronger specialised proof retains its grade"
        (List.for_all (fun theorem -> grade theorem = World.classical) (S.entry classical).equations);
      check "a stronger view receipt cannot be reused in I"
        (Result.is_error (S.validate (in_world World.intuitionistic) classical));
      check "a foreign signature cannot reuse a view receipt"
        (Result.is_error (S.validate (S.create ~contexts:[] base) on)));
  finish ()
