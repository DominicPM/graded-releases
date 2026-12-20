[@@@warning "+4"]

open Graded
open Kernel

type t = {test : term; enumeration : simple_type; law : thm}

let problem code message = Problem.make code message

let enumeration theory ty =
  List.exists (fun (_, (datatype : Datatype_registry.t)) ->
      type_equal datatype.ty ty && Option.is_some (Datatype_registry.as_enumeration datatype))
    (Datatype_registry.datatypes (Theory.syntax theory).datatypes)

(* The reflection of a type presented as the target's own Boolean. *)
let reflection context mappings ty =
  Result.map (function
      | Some (Native_datatype_package.Boolean {reflection; _}) -> Some reflection
      | Some (Option _ | List _ | Tuple _) | None -> None)
    (Mapping_presentation.find context mappings ty)

(* A target's equality on the enumeration is constructor identity when the
   enumeration is a generated fieldless variant or the target's own
   Boolean. *)
let natively_compared context mappings ty =
  Result.map (function
      | Some (Native_datatype_package.Boolean _) -> true
      | Some (Option _ | List _ | Tuple _) -> false
      | None -> Option.is_none (Mapping.representation mappings ty))
    (Mapping_presentation.find context mappings ty)

(* [∀x y. r (f x y) = (x = y)] with [f] closed, at a type [T] of [x] and
   [y]; the test, the type and the reflection [r]. *)
let shape law =
  match Syntax.strip_forall (conclusion law) with
  | [x; y], body when Syntax.is_equation body ->
      (* Only this reflection law is the expected one. *)
      (match[@warning "-4"] Syntax.destruct_equation body with
       | Application (reflection, test, _), equation when Syntax.is_equation equation ->
           let left, right = Syntax.destruct_equation equation in
           (match Syntax.strip_applications test with
            | (Constant _ as head), [x'; y'] when term_equal x x' && term_equal y y'
                && term_equal left x && term_equal right y && type_equal (type_of x) (type_of y) ->
                Some (head, type_of x, reflection, type_of test)
            | _ -> None)
       | _ -> None)
  | _ -> None

let admit context mappings theory law =
  match shape law with
  | None -> Ok None
  | Some (test, ty, reflected, result) ->
      if not (enumeration theory ty) then Ok None else
      Result.bind (reflection context mappings result) (function
        | Some selected when term_equal selected reflected ->
            Result.map (fun native -> if native then Some {test; enumeration = ty; law} else None)
              (natively_compared context mappings ty)
        | Some _ | None -> Ok None)

(* An instance publishes each law of its class at itself as the fact
   [instance.law], an unconditional statement of its operations. *)
let find context mappings theory =
  let instances = Hashtbl.create 64 in
  List.iter (fun (reduction : Theory.instance_reduction) ->
      Hashtbl.replace instances (Ident.components reduction.instance_name) ()) (Theory.instance_reductions theory);
  let laws = List.concat_map (fun (name, _) ->
      match List.rev (Ident.components name) with
      | _ :: prefix when Hashtbl.mem instances (List.rev prefix) ->
          Option.fold ~none:[] ~some:(fun (fact : Theory.fact) -> fact.theorems) (Theory.find_fact theory name)
      | _ -> []) (Theory.fact_index theory) in
  List.fold_left (fun found law -> Result.bind found (fun found ->
      Result.map (function
          | Some admitted when not (List.exists (fun known -> term_equal known.test admitted.test) found) ->
              admitted :: found
          | Some _ | None -> found) (admit context mappings theory law))) (Ok []) laws
  |> Result.map List.rev

let validate context mappings theory admitted =
  let refused = Error [problem Problem.FunctionalOperationEquality
      "an enumeration's equality test no longer reflects equality through the selected Boolean presentation"] in
  match shape admitted.law with
  | Some (test, ty, reflected, result) when term_equal test admitted.test && type_equal ty admitted.enumeration
                                             && enumeration theory ty ->
      Result.bind (reflection context mappings result) (function
        | Some selected when term_equal selected reflected ->
            Result.bind (natively_compared context mappings ty) (fun native -> if native then Ok () else refused)
        | Some _ | None -> refused)
  | _ -> refused
