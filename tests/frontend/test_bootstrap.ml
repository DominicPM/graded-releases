(** Explicit bootstrap instances share foundations and isolate derived declarations. *)
open Graded
open Kernel
open Check

let () =
  run "Peano bootstrap declares only the eliminator" (fun () ->
      let environment = Environment.create Environment.initial in
      let before = Environment.signature environment in
      let module E = struct let environment = environment end in
      let module N = Nat_representation.Make (E) in
      let added = List.filter (fun (name, _) -> not (List.mem_assoc name (constants before)))
          (constants (Environment.signature environment)) in
      check "local recursion witnesses introduce no constants beside nat.case"
        (List.map fst added = [ "nat.case" ]);
      List.iteri (fun index theorem ->
          check (Printf.sprintf "constructor law %d is closed over the initial signature" index)
            (Signature.admits before theorem && grade theorem = World.intuitionistic
             && hypotheses theorem = [] && context theorem = []))
        (N.cases :: N.peano_rewrites));
  run "independent derived bootstrap" (fun () ->
      let first = Bootstrap.create () and second = Bootstrap.create () in
      let signature = first.state.syntax.signature in
      let module U = (val first.unit_representation) in
      check "unit law is checked" (Signature.admits signature U.unit_unique);
      let unit_interface = Datatype_registry.datatype first.state.syntax.datatypes (Ident.of_string "Prelude.Unit.unit") in
      check "unit has a nullary matching constructor"
        (match unit_interface.constructors with
         | [{constant; arguments = []; _}] -> term_equal constant U.unit_tm
         | _ -> false);
      List.iter (fun (law, theorem) ->
          check ("unit " ^ law ^ " is a closed constructive certificate")
            (closed_constructive theorem && Signature.admits signature theorem);
          check ("independent bootstrap rejects the unit " ^ law ^ " certificate")
            (not (Signature.admits second.state.syntax.signature theorem)))
        ["induction", unit_interface.induct; "cases", unit_interface.cases; "recursion", unit_interface.recursion];
      check "independent instance rejects law" (not (Signature.admits second.state.syntax.signature U.unit_unique));
      let theory = Foundation.create first in
      List.iter (fun fact -> List.iter (fun theorem ->
          check ("published foundation fact " ^ Ident.to_string fact.Theory.name ^ " is closed and admitted")
            (Signature.admits signature theorem && context theorem = [] && hypotheses theorem = [])) fact.Theory.theorems)
        (Theory.facts theory);
      check "type-member induction is published"
        (Option.is_some (Theory.find_fact theory (Ident.of_string "nat.induct")));
      (* One convention, the one source datatypes use: a theorem published
         under two names would double every completion and search result. *)
      List.iter (fun name ->
          check (name ^ " is published") (Option.is_some (Theory.find_fact theory (Ident.of_string name))))
        ["nat.cases"; "Prelude.Product.product.induct"; "Prelude.Product.product.cases"; "Prelude.Unit.unit.cases"];
      List.iter (fun name ->
          check (name ^ " is not published twice") (Option.is_none (Theory.find_fact theory (Ident.of_string name))))
        ["Prelude.Nat.cases"; "Bool.induction"; "Bool.bool_cases"; "Prelude.Product.induction"; "Prelude.Product.cases"; "Prelude.Unit.unit.unique"];
      List.iter (fun name ->
          check (name ^ " belongs to the source library")
            (not (List.mem_assoc name (constants signature))))
        ["Prelude.Addition.plus_nat.add"; "Prelude.Nat.pred"; "Sets.Set.Basic.collect"; "set_of"; "Data.Boolean.Basic.True"; "True"; "drop"; "pre"; "is_zero"];
      let environment = Environment.create first.state in
      let module D = (val first.datatype) in
      let datatype = List.hd (D.define_types environment
          (Parser.parse_datatype (Environment.syntax environment) "data Explicit.box = Box prop")) in
      (* Counted by name, not by total: the numbers are registered too, so
         that a function on them can be written by its equations. *)
      check "datatype registered locally"
        (List.exists (fun (name, _) -> Ident.to_string name = "Explicit.box")
           (Datatype.datatypes environment));
      check "parent rejects child theorem" (not (Signature.admits signature datatype.induct));
      check "child accepts theorem" (Signature.admits (Environment.signature environment) datatype.induct));

  run "failed builder updates are isolated" (fun () ->
      let environment = Environment.create Environment.initial in
      let before = Environment.snapshot environment in
      fails_with "failed registration" "abort" (fun () -> Environment.transaction environment (fun () ->
          Environment.add_mixfixes environment
            [Mixfix.make ~name:(Ident.of_string "failed") ~precedence:1001
               ~pattern:[Literal ["∗"]] ~expansion:(Mixfix.term_expansion (Constant "T")) ()];
          Environment.add_simps environment [Logic.truth];
          failwith "abort"));
      check "builder restored" (Environment.snapshot environment == before));
  finish ()
