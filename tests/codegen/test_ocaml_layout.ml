(** Generated OCaml is laid out as ocamlformat's default profile lays it out,
    as the corpus gate requires of every unit. Each case writes the forms
    whose layout ocamlformat decides in a way of its own, at the widths where
    the decision changes, and checks that ocamlformat leaves the unit and its
    interface as they are. *)
open Graded
open Graded_codegen
open Check
open Codegen_check
open Ocaml_ir

let theory = (success (check_document (Foundation.create (Bootstrap.create ())) {|theory OcamlLayout where
def identity : α → α where identity value = value
|})).theory

(* A program lowered from a checked theory, whose units each case replaces
   with declarations of its own. *)
let program =
  let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts:[theory] theory
      ["OcamlLayout.identity"] in
  let source = Functional_program.build theory (Plan.functional_selection plan) in
  let constants = List.map (fun (definition : Functional_program.definition) -> definition.code.source) source.order in
  let rules = List.map (fun constant -> {Layout.constant; name = None; file = None; modules = None; source = None;
                                         visibility = Some Layout.Public}) constants in
  let values = chosen (Layout.allocate ~policy:Ocaml_backend.policy ~default_file:"graded.ml" ~rules constants) in
  chosen (Ocaml_functional.lower Ocaml_backend.defaults
            {Functional_native.source; values; datatypes = []; codata = []; parameters = []; mappings = Mapping.empty})

let destination ?(modules = []) name = {Layout.file = "graded.ml"; modules; name; visibility = Layout.Public}

let value ?modules ?(parameters = []) ?(signature = Variable "a") name body =
  Ocaml_scope.Declaration (Definitions [{name; parameters; signature; body; recursive = false; documentation = None;
                                         destination = destination ?modules name}])

let variant name constructors =
  Ocaml_scope.Declaration (Datatypes [{name; parameters = ["a"]; form = Variant; documentation = None;
                                       destination = destination name;
                                       constructors = List.map (fun (name, fields) -> name, fields, None) constructors}])

(* The unit and interface of these declarations, which ocamlformat must
   leave as they are. GRADED_LAYOUT_SHOW prints them, beside the layout
   ocamlformat gives the first that differs. *)
let formatted declarations =
  let candidate = chosen (Ocaml_functional.serialize Ocaml_backend.defaults ~linker:(fun _ -> None)
                            {program with units = [{file = "graded.ml"; prefix = []; declarations}]; datatypes = []}) in
  let sources = List.filter_map (fun (artifact : Native.artifact) ->
      if artifact.role = Documentation then None else Some (artifact.path, artifact.contents)) candidate.artifacts in
  if Sys.getenv_opt "GRADED_LAYOUT_SHOW" <> None then List.iter (fun (_, text) -> print_string text) sources;
  succeeds "ocamlformat leaves the unit and its interface as they are" (fun () -> Native_client.formatted sources)

let () =
  (* ocamlformat breaks a qualified type name too wide for its line before
     its last components, as it breaks a value's name. *)
  run "a qualified type name breaks before the components past the margin" (fun () ->
      let long = "Algebra_part_9.Semiring.Semiring_without_zero_divisors_or_units.operations" in
      formatted [
        variant "operations" ["Mk_operations", [Named ("Ring.operations", [Variable "a"]); Named (long, [Variable "a"])]];
        (let decimal = Named ("Prelude.Product.product", [Named ("Arithmetic_part_2.Integer.Basic.int", []);
                                                            Named ("Graded_rational.natural", [])]) in
         value ~signature:(Named ("Algebra_part_7.OrderedSemiring.Ordered_additive_cancel_comm_monoid_with_units.operations",
                                  [decimal]))
           "ordered_semiring" (Global "Decimal.ordered_semiring"));
        (* A label that ends at the margin keeps its [=] past it; one that
           does not fit breaks, and its value then follows it. *)
        (let calendar = "Data_part_9.Calendar.Basic_with_a_considerably_longer_name_to_be_bytes" in
         value "date" (Construct (Record_constructor (["year"; "month"; "day"], Named (calendar ^ ".date", [])),
                                  [Global "operand_1"; Global "operand"; Apply (Global (calendar ^ ".of_nat"), Global "d")])))]);
  (* A broken arrow in parentheses continues at the column of its
     parenthesis, and the first of a broken tuple of type arguments may end
     a column past the margin. *)
  run "a type in parentheses or leading a tuple breaks as ocamlformat breaks it" (fun () ->
      let a = Variable "a" and bool = Named ("bool", []) in
      let maybe = Named ("Data_part_14.Maybe.Basic.maybe_value", [Named ("Root_arithmetic.Rational.Basic.rat", [])])
      and operations = Named ("Finite_encoding.operations", [a]) in
      formatted [
        value ~signature:(Arrow (Arrow (Arrow (a, maybe), Arrow (Arrow (a, bool), Variable "b")), Arrow (operations, Variable "b")))
          "case_operations" (Global "Encoding.case_operations");
        value ~signature:(Arrow (operations, Named ("Prelude.Product.product", [Arrow (a, maybe); Arrow (a, bool)])))
          "rep_operations" (Global "Encoding.rep_operations")]);
  (* The [=] after a definition's parameters moves alone to the next line,
     four columns in, when the last parameter fits on the line but it does
     not. *)
  run "a definition's = breaks after its parameters as ocamlformat breaks it" (fun () ->
      let definition last =
        let parameters = ["first_output_1"; "first_advance"; "second_advance"; "product"; last] in
        value ~parameters "compose_advance" (Construct (Tuple_constructor, List.map (fun name -> Local name) parameters)) in
      formatted [definition "action"]; formatted [definition "actions"]);
  (* A tuple on one line may end a column past the margin with its closing
     parenthesis, but not when a nested tuple's parenthesis already ends
     there; it is then broken. *)
  run "a tuple's closing parenthesis overruns the margin by one column at most" (fun () ->
      let insert element =
        value ~parameters:["order"; element; "heap"] "insert"
          (Apply (Apply (Apply (Global "Ranked.insert_tree", Apply (Global "Rose.link", Local "order")),
                         Construct (Tuple_constructor,
                                    [Apply (Global "Graded_rational.natural_of_small", Integer_literal "0");
                                     Construct (Named_constructor "Data_part_8.Tree.Rose.Node",
                                                [Local element; Construct (List_constructor false, [])])])),
                  Local "heap")) in
      formatted [insert "member"]; formatted [insert "element"]);
  (* The argument of a broken call read through an annotation is indented
     from the call's first column, after the parenthesis. *)
  run "a broken call in an annotated field read indents its arguments from the call" (fun () ->
      let layer = Named ("Codata_part_5.LazyList.Basic.lazy_list_layer", [Variable "a"]) in
      let appended = Apply (Apply (Global "Codata_part_5.LazyList.Basic.append",
                                   Apply (Global "Codata_part_5.LazyList.Finite.of_list",
                                          Apply (Global "Data_part_11.List.Basic.reverse", Local "reversed"))),
                            Local "front") in
      formatted [value ~parameters:["front"; "reversed"] "view" (Force (appended, "view", layer))]);
  (* A parenthesised local definition applied to an argument spans lines,
     and the argument then starts a line of its own. *)
  run "an argument after a function spanning lines starts a line of its own" (fun () ->
      let call name argument = Apply (Global name, argument) in
      let semiring = call "Ring.Basic.super_comm_semiring" (Local "ring") in
      let head = Let_tuple (["operand"], call "Monoid.super_zero" (call "Monoid.super_additive_monoid" semiring),
                            Apply (Apply (Global "Basic.one_value", Local "operand"),
                                   call "Monoid.super_one" (call "Monoid.super_multiplicative_monoid"
                                                              (call "Semiring.super_multiplicative_comm_monoid" semiring)))) in
      formatted [value ~parameters:["ring"; "n"] "power" (Apply (head, Local "n"))]);
  (* [with] ends a scrutinee, so a local definition or a conditional there
     has no parentheses. *)
  run "a scrutinee that is a local definition or a conditional is bare" (fun () ->
      let constant name = Construct (Named_constructor name, []) and truth value = Construct (Boolean_literal value, []) in
      let cases equal = [Named_constructor "Less", [], truth true; Named_constructor "Equal", [], equal;
                         Named_constructor "Greater", [], truth false] in
      let compared = Let_tuple (["operand"], Apply (Local "priority", Local "x"),
                                Apply (Apply (Global "Order_part_2.Comparison.comparison_nat", Local "operand"),
                                       Apply (Local "priority", Local "y"))) in
      formatted [
        value ~parameters:["order"; "priority"; "x"; "y"] "outranks"
          (Match (compared, cases (Apply (Apply (Apply (Global "Order_part_1.Linear.compare_less", Local "order"),
                                                    Local "x"), Local "y"))));
        value ~parameters:["flag"] "chosen"
          (Match (Conditional (Local "flag", constant "Less", constant "Greater"), cases (truth true)))]);
  (* A module placed in pieces includes its earlier piece, and an alias of
     a module that a nested one hides follows that [include] directly, as
     ocamlformat keeps one-line module items together. *)
  run "an include and a module alias are not set apart" (fun () ->
      formatted [
        Ocaml_scope.Part ("Stream", "Stream_part_1",
                          [Module ("Basic", [value ~modules:["Stream"; "Basic"] "one" (Integer_literal "1")])]);
        Module ("Stream", [Module ("Calculus", [
            Module ("Basic", [value ~modules:["Stream"; "Calculus"; "Basic"] "two" (Integer_literal "2")]);
            value ~modules:["Stream"; "Calculus"] "three" (Global "Stream.Basic.one")])])]);
  finish ()
