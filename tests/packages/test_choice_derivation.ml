(** The structural choice of UNKNOWN values: an enumeration's constructor
    selected from the list of its constructors, a structure's fields taken
    from the choice at their product, the refusals of every other shape, and
    the work a large enumeration charges. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

(* The derivation is registered by the Sail library with its class. *)
let base, imports =
  match Library_fixture.load_all (Foundation.create bootstrap)
          [ "Arithmetic.Integer.Basic"; "Data.Boolean.Basic"; "Data.Nat.Equality"; "Data.Word.Type";
            "Foundations.DecidableEquality"; "Language.Sail.Basic"; "Sets.Finite.Dimension" ] with
  | base :: imports -> base, imports
  | [] -> assert false

let checked text = check_document ~imports base ({|theory Example where

open Arithmetic.Integer.Basic
open Data.Boolean.Basic
open Data.List.Basic
open Data.Nat.Equality
open Data.Word.Type
open Foundations.DecidableEquality
open Language.Sail.Basic
open Sets.Finite.Dimension

|} ^ text)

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

let refused name expected text = fails_reporting name expected (fun () -> success (checked text))

let () =
  run "an enumeration selects its constructor from their list" (fun () ->
      let theory = (success (checked {|data colour = Red | Green | Blue
  deriving (eq, unspecified)
|})).theory in
      states theory "Example.unspecified_colour.choice.def"
        [ "∀digits. unspecified_colour.choice digits = choose_from Red (Cons Red (Cons Green (Cons Blue Nil))) digits" ]);
  run "a structure's fields come from the choice at their product" (fun () ->
      let theory = (success (checked {|data colour = Red | Green | Blue
  deriving unspecified

structure point =
  across : word 8,
  up : bool,
  shade : colour
  deriving unspecified

structure wrapper =
  inner : ℤ
  deriving unspecified
|})).theory in
      states theory "Example.unspecified_point.choice.def"
        [ "∀digits. (unspecified_point.choice : list bool → point) digits = (mk_point : word 8 → bool → colour → point) ((fst : word 8 × bool × colour → word 8) (choice digits)) ((fst : bool × colour → bool) ((snd : word 8 × bool × colour → bool × colour) (choice digits))) ((snd : bool × colour → colour) ((snd : word 8 × bool × colour → bool × colour) (choice digits)))" ];
      states theory "Example.unspecified_wrapper.choice.def"
        [ "∀digits. unspecified_wrapper.choice digits = mk_wrapper (choice digits)" ]);
  run "only enumerations and datatypes of one constructor are chosen" (fun () ->
      refused "a recursive datatype is refused" "deriving unspecified for numbers: it is recursive"
        "data numbers = Empty | Push bool numbers\n  deriving unspecified\n";
      refused "several constructors with fields are refused" "it has several constructors with fields"
        "data reading = Missing | Level ℕ | Pair bool bool\n  deriving unspecified\n";
      refused "a field without an instance is refused"
        "deriving unspecified for holder: Holder has a field of type list bool: there is no instance unspecified"
        "data holder = Holder (list bool)\n  deriving unspecified\n");
  run "an enumeration's choice costs work at most quadratic in its constructors" (fun () ->
      (* Membership of the list of constructors is unfolded once and then
         instantiated, rather than once per constructor; each constructor's
         witness still names the whole list. The work the derivation
         charges, which no load changes, then grows about elevenfold when
         the constructors quadruple, short of the sixteenfold of a quadratic
         cost, where unfolding per constructor is cubic. *)
      let derived count =
        let constructors = String.concat " | " (List.init count (fun index -> Printf.sprintf "Feature%d" index)) in
        let declared = "data feature = " ^ constructors ^ "\n" in
        let _, without = work (fun () -> success (checked declared)) in
        let result, with_choice = work (fun () -> success (checked (declared ^ "  deriving unspecified\n"))) in
        check (Printf.sprintf "the choice of %d constructors is declared" count)
          (Option.is_some (fact result.theory "Example.unspecified_feature.choice.def"));
        with_choice - without in
      let small = derived 40 and large = derived 160 in
      check (Printf.sprintf "160 constructors cost %d units of work, against %d for a quarter of them" large small)
        (large <= 16 * small));
  finish ()
