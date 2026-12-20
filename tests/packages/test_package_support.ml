(* Datatypes and subtypes: parameter order, binder freshness and laws for
   predicates that are not abstractions. *)

open Graded
open Kernel
open Syntax
open Conversion
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Data.Word.Type"; "Sets.Finite.Dimension"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty
let dimension_scope = Namespace.open_namespace (Ident.of_string "Sets.Finite.Dimension") Namespace.empty

let () =
  run "applied word fields use their constructive factory and finite instances" (fun () ->
      List.iter (fun width ->
          let datatype = List.hd (Package.define_types environment (Parser.parse_datatype ~scope:dimension_scope (Environment.syntax environment)
              (Printf.sprintf "data word_box_%d = Word_box_%d (Data.Word.Type.word %d)" width width width))) in
          let inhabited = Datatype.inhabited environment datatype in
          check (Printf.sprintf "word %d supplies closed constructive inhabitance" width)
            (closed_constructive inhabited && is_exists (conclusion inhabited))) [5; 12; 64]);
  run "many datatype parameters retain declaration order" (fun () ->
      let params = List.init 25 (fun i -> "p" ^ string_of_int i) in
      let args = String.concat " " params in
      let parameter_types = List.map make_type_variable params in
      let validity = Logic.list_conj (List.map (fun ty ->
          let variable = make_variable ("parameter",ty) in Logic.generalise variable (reflexive variable)) parameter_types) in
      let proposition = make_variable ("p",prop_type) in
      let host = Environment.declare environment (fun signature -> Subtype.define signature
          {Subtype_spec.name=Ident.of_string "host25";representation=Ident.of_string "host25_rep";
           parameters=params;predicate=make_abstraction (proposition,make_conjunction (make_equation (proposition,truth_term),conclusion validity))}) in
      let witness = Subtype.unique_element host truth_term (Logic.conj (reflexive truth_term) validity) in
      ignore (Environment.declare environment (fun signature -> new_specification signature "host25_value" witness));
      let dt = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment)
          ("data many_parameters " ^ args ^ " = Many (host25 " ^ args ^ ")"))) in
      check "all parameters in order" (List.equal equal_type (snd (destruct_type dt.ty)) (List.map make_type_variable params)));
  run "subtype binder freshness" (fun () ->
      let p = make_variable ("p", prop_type) in
      let st = Environment.declare environment (fun signature -> Subtype.define signature
        (Subtype_spec.of_predicate ~name:(Ident.of_string "fresh_subtype")
           ~representation:(Ident.of_string "fresh_rep") (make_abstraction (p, truth_term)))) in
      let s = make_variable ("s", st.ty) in
      let th = Subtype.member_rep st s in
      check "membership at s" (alpha_equal (conclusion th) truth_term && List.equal equal_term (context th) [s] && List.is_empty (hypotheses th)));
  run "subtype laws for a predicate that is not an abstraction" (fun () ->
      (* Definition accepts any closed predicate; the laws reduce only a redex. *)
      let predicate = Parser.parse_term ~scope:set_scope (Environment.syntax environment) "(=) ⊤" in
      let st = Environment.declare environment (fun signature -> Subtype.define signature
        (Subtype_spec.of_predicate ~name:(Ident.of_string "unreduced_subtype")
           ~representation:(Ident.of_string "unreduced_rep") predicate)) in
      let range = Subtype.range_at st truth_term in
      check "range law keeps the application" (alpha_equal (left_side (conclusion range)) (make_application (predicate, truth_term)));
      let s = make_variable ("s", st.ty) in
      check "membership of a representation"
        (alpha_equal (conclusion (Subtype.member_rep st s)) (make_application (predicate, make_application (st.rep, s))));
      let unique = Subtype.unique_element st truth_term (reflexive truth_term) in
      check "a unique element from a membership proof"
        (alpha_equal (conclusion unique) (make_unique_exists (make_variable ("s", st.ty), make_equation (make_application (st.rep, make_variable ("s", st.ty)), truth_term)))));
  finish ()
