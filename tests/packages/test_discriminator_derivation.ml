(** The discriminators of a datatype's constructors: their equations and
    characterisations at recursive and parametric datatypes, their use by
    the simplifier, and the refusals of enumerations, of a datatype of one
    constructor, and of a registration of the wrong shape. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base, imports =
  match Library_fixture.load_all (Foundation.create bootstrap) [ "Data.Boolean.Basic" ] with
  | base :: imports -> base, imports
  | [] -> assert false

(* The registration of Data.Boolean.Basic, made in the example theory. *)
let registered = {|open Data.Boolean.Basic

derivation discriminators by discriminators where
  truth = True,
  falsity = False,
  reflection = lift
using lift.simps

|}

let declared text = check_document ~imports base ("theory Example where\n\n" ^ text)

let checked text = declared (registered ^ text)

let fact theory name = Option.map (fun (fact : Theory.fact) -> fact.theorems) (Theory.find_fact theory (Ident.of_string name))

let shown theory theorem =
  String.concat " " (List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n'
    (Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory)
       (Kernel.conclusion theorem)))))

let states theory name expected =
  match fact theory name with
  | Some theorems ->
      check (name ^ " is closed and intuitionistic") (List.for_all closed_constructive theorems);
      check_eq (name ^ " states its facts") ~show:(String.concat "\n") expected (List.map (shown theory) theorems)
  | None -> check (name ^ " is published") false

let () =
  run "a recursive datatype with a parameter" (fun () ->
      let theory = (success (checked {|data shape α = Point | Segment α α | Ring (shape α)
  deriving discriminators

lemma not_point: shows ¬lift (shape.is_point (Segment a b))
by simp

lemma segment: assumes lift (shape.is_segment s) shows ∃a b. s = Segment a b
by (simp add: shape.is_segment_iff[symmetric] assms)
|})).theory in
      states theory "Example.shape.is_point.simps"
        [ "shape.is_point Point = True";
          "∀x1 x2. shape.is_point (Segment x1 x2) = False";
          "∀x1. shape.is_point (Ring x1) = False" ];
      states theory "Example.shape.is_segment_iff"
        [ "∀d. lift (shape.is_segment d) ⇔ (∃x1 x2. d = Segment x1 x2)" ];
      states theory "Example.shape.is_point_iff" [ "∀d. lift (shape.is_point d) ⇔ d = Point" ];
      check "every constructor has its discriminator"
        (Option.is_some (fact theory "Example.shape.is_ring.simps")));
  run "discriminators are named in lower snake case, numbered where they coincide" (fun () ->
      let theory = (success (checked {|data tag = ABC | Abc tag | Leaf
  deriving discriminators
|})).theory in
      let names = [ "is_abc1"; "is_abc2"; "is_leaf" ] in
      List.iter (fun name ->
          check ("Example.tag." ^ name ^ ".simps is published")
            (Option.is_some (fact theory ("Example.tag." ^ name ^ ".simps")));
          check ("Example.tag." ^ name ^ "_iff is published")
            (Option.is_some (fact theory ("Example.tag." ^ name ^ "_iff")))) names;
      states theory "Example.tag.is_abc1.simps"
        [ "tag.is_abc1 ABC = True"; "∀x1. tag.is_abc1 (Abc x1) = False"; "tag.is_abc1 Leaf = False" ];
      states theory "Example.tag.is_abc2_iff" [ "∀d. lift (tag.is_abc2 d) ⇔ (∃x1. d = Abc x1)" ]);
  run "an enumeration is told apart by its equality" (fun () ->
      fails_reporting "the enumeration is refused" "use x == C"
        (fun () -> success (checked "data suit = Clubs | Hearts\n  deriving discriminators\n")));
  run "one constructor has nothing to tell apart" (fun () ->
      fails_reporting "the datatype of one constructor is refused" "a datatype of one constructor"
        (fun () -> success (checked "data box α = Box α\n  deriving discriminators\n")));
  run "a registration of the wrong shape" (fun () ->
      fails_reporting "falsity of another type is refused" "falsity must have type"
        (fun () -> success (declared {|open Data.Boolean.Basic

derivation discriminators by discriminators where
  truth = True,
  falsity = ⊥,
  reflection = lift
using lift.simps
|}));
      fails_reporting "a missing reflection fact is refused" "no fact given rewrites"
        (fun () -> success (declared {|open Data.Boolean.Basic

derivation discriminators by discriminators where
  truth = True,
  falsity = False,
  reflection = lift
using true_iff
|})));
  finish ()
