(** Named fields of datatypes: their selectors and updates, the equations
    and procedures that compute them, the eta law of a record, and the
    refusal of a field that is not total. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

(* The Booleans, with the derivation of equality a structure may ask for. *)
let base =
  let foundation = Foundation.create bootstrap in
  Theory.import ~name:(Theory_name.of_string "Booleans") foundation
    (Library_fixture.load_all foundation [ "Data.Boolean.Basic"; "Foundations.DecidableEquality" ])

let declared text =
  check_document base ("theory Example where\nopen Data.Boolean.Basic\nopen Foundations.DecidableEquality\n\n" ^ text)

let fact theory name = Theory.find_fact theory (Ident.of_string name)

let statements theory name =
  match fact theory name with
  | Some (found : Theory.fact) ->
      List.map (fun theorem ->
          Printer.string_of_term (Printer.options (Theory.syntax theory)) (Kernel.conclusion theorem)
          |> String.split_on_char '\n' |> List.map String.trim |> String.concat " ") found.theorems
  | None -> failwith ("no fact " ^ name)

(* Two statements alike up to the names of their bound variables, their
   constants and types compared by name, as statements in two contexts
   that declare the same names are. *)
let similar first second =
  let show_type = Printer.string_of_type (Printer.options (Theory.syntax base)) in
  let rec alike bound a b = match a, b with
    | Kernel.Constant _, Kernel.Constant _ ->
        fst (Syntax.destruct_constant a) = fst (Syntax.destruct_constant b) && show_type (Kernel.type_of a) = show_type (Kernel.type_of b)
    | Kernel.Variable _, Kernel.Variable _ ->
        (match List.find_opt (fun (x, _) -> Kernel.term_equal x a) bound with
         | Some (_, y) -> Kernel.term_equal y b
         | None -> fst (Syntax.destruct_variable a) = fst (Syntax.destruct_variable b))
    | Kernel.Application (f, x, _), Kernel.Application (g, y, _) -> alike bound f g && alike bound x y
    | Kernel.Abstraction (v, body, _), Kernel.Abstraction (w, other, _) ->
        show_type (v.Kernel.var_ty) = show_type (w.Kernel.var_ty) && alike ((Kernel.var_term v, Kernel.var_term w) :: bound) body other
    | _ -> false in
  alike [] (Kernel.conclusion first) (Kernel.conclusion second)

let () =
  run "a structure publishes what the structure package published" (fun () ->
      let result = success (declared {|structure point α =
  /// The first coordinate.
  x : α,
  /// The second coordinate.
  y : bool
|}) in
      let environment = Environment.create (Theory.environment base) in
      let module Package = Structure.Make ((val bootstrap.tuple)) in
      let field name ty = { Structure_spec.name = Ident.of_string name; ty } in
      let package = Package.define_structure environment
          { Structure_spec.name = Ident.of_string "Example.point"; parameters = [ "α" ];
            fields = [ field "Example.x" (Kernel.make_type_variable "α");
                       field "Example.y" (Kernel.make_type (Theory.signature base) ("Data.Boolean.Basic.bool", [])) ] } in
      let published name = match fact result.theory ("Example.point." ^ name) with
        | Some (found : Theory.fact) -> found.theorems
        | None -> failwith ("no fact point." ^ name) in
      List.iter (fun (name, expected) ->
          check ("point." ^ name ^ " is stated as before")
            (List.length (published name) = List.length expected && List.for_all2 similar (published name) expected
             || (List.iter (fun th -> prerr_endline (Printer.string_of_term (Printer.options (Theory.syntax result.theory)) (Kernel.conclusion th)))
                   (published name); false)))
        [ "simps", package.simps; "eta", [ package.eta ]; "injective", [ package.injective ]; "cases", [ package.cases ] ];
      check "a case split on it names the parts by their fields"
        (match published "cases" with
         | [ cases ] ->
             let _, body = Syntax.destruct_forall (Kernel.conclusion cases) in
             let first, body = Syntax.destruct_exists body in
             let second, _ = Syntax.destruct_exists body in
             List.map (fun v -> fst (Syntax.destruct_variable v)) [ first; second ] = [ "x"; "y" ]
         | _ -> false);
      check "the selectors are published by field as well"
        (Option.is_some (fact result.theory "Example.x.simps") && Option.is_some (fact result.theory "Example.with_x.simps"));
      check "and the constructor has its eliminator"
        (Option.is_some (fact result.theory "Example.point.case.simps")));
  run "a record is as inhabited as its fields" (fun () ->
      let result = success (declared {|type nothing = {b : bool | ⊥} via nothing_value

structure holder α = held : α, empty : nothing
|}) in
      let premises = match fact result.theory "Example.holder.inhabited" with
        | Some (found : Theory.fact) ->
            List.map (fun theorem ->
                let rec premises term = match Syntax.as_implication term with
                  | Some (premise, rest) -> Kernel.type_of (fst (Syntax.destruct_exists premise)) :: premises rest
                  | None -> [] in
                Printer.string_of_type (Printer.options (Theory.syntax result.theory))
                |> fun show -> List.map show (premises (Kernel.conclusion theorem))) found.theorems
        | None -> failwith "no fact holder.inhabited" in
      check "the empty field's type is a premise beside the parameter's"
        (premises = [ [ "α"; "Example.nothing" ] ]
         || (List.iter (fun p -> prerr_endline (String.concat ", " p)) premises; false)));
  run "a record is written as a structure" (fun () ->
      fails_reporting "a datatype of one constructor whose fields are all named"
        "a datatype of one constructor whose fields are all named is a record: write it as a structure"
        (fun () -> success (declared "data pair = Pair (first : bool) (second : bool)\n")));
  run "a field named in every constructor has a selector and an update" (fun () ->
      let result = success (declared {|data shape α = Circle (centre : α) bool | Square bool (centre : α) bool

lemma circle: shows centre (Circle True False) = True by simp

lemma square: shows with_centre False (Square True True True) = Square True False True by simp
|}) in
      check "the selector's equations, one for each constructor"
        (statements result.theory "Example.centre.simps"
         = [ "∀x1 x2. Example.centre (Example.Circle x1 x2) = x1"; "∀x1 x2 x3. Example.centre (Example.Square x1 x2 x3) = x2" ]
         || (List.iter prerr_endline (statements result.theory "Example.centre.simps"); false));
      check "the update's equations"
        (statements result.theory "Example.with_centre.simps"
         = [ "∀e x1 x2. Example.with_centre e (Example.Circle x1 x2) = Example.Circle e x2";
             "∀e x1 x2 x3. Example.with_centre e (Example.Square x1 x2 x3) = Example.Square x1 e x3" ]
         || (List.iter prerr_endline (statements result.theory "Example.with_centre.simps"); false));
      check "every selector law together" (List.length (statements result.theory "Example.shape.selectors") = 2);
      check "the laws are constructive"
        (List.for_all (fun name -> match fact result.theory name with
             | Some (found : Theory.fact) -> List.for_all is_constructive found.theorems
             | None -> false) [ "Example.centre.simps"; "Example.with_centre.simps" ]);
      check "no eta law for several constructors" (Option.is_none (fact result.theory "Example.shape.eta")));
  run "a field must be total" (fun () ->
      fails_reporting "a field missing from a constructor"
        "data: field centre is missing from constructor Dot: selectors are total; use a case expression"
        (fun () -> success (declared "data figure = Disc (centre : bool) | Dot bool\n"));
      fails_reporting "a field named twice in a constructor" "data: field side is named twice in constructor Pair"
        (fun () -> success (declared "data pair = Pair (side : bool) (side : bool) bool\n"));
      fails_reporting "a field of two types"
        "data: field item has type bool in constructor One and α in constructor Other"
        (fun () -> success (declared "data either α = One (item : bool) | Other (item : α)\n")));
  finish ()
