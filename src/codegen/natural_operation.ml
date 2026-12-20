[@@@warning "+4"]

open Graded
open Kernel
open Syntax

type kind = Add | Subtract | Multiply | Equal | Compare | Divide_remainder | Successor | Predecessor | Literal of string
type t = {kind : kind; source : term; arity : int; law : thm option; evidence : thm list}
type numeral = {prefix : term; digits : term * term * term; numeral_law : thm; numeral_evidence : thm list}
type catalogue = {binary : t list; numeral : numeral option; predecessor : t option; literals : t list}

let kind operation = operation.kind
let source operation = operation.source
let arity operation = operation.arity
let law operation = operation.law
let evidence operation = operation.evidence
let constructors = {binary = []; numeral = None; predecessor = None; literals = []}
let operations catalogue = catalogue.binary
let bound catalogue = catalogue.binary <> [] || Option.is_some catalogue.numeral || catalogue.literals <> []
let literals catalogue = catalogue.literals

let successor_constant = fst (strip_applications (make_successor zero_term))

exception Refused of string
exception Problems of Problem.t list
let refuse message = raise (Refused message)

(* The number a closed successor form [Suc (… (Suc Zero))] denotes. *)
let successors control term =
  let rec count total term =
    Search_control.step control;
    if term_equal term zero_term then Some total
    else match strip_applications term with
      | head, [operand] when term_equal head successor_constant -> count (total + 1) operand
      | _ -> None in
  count 0 term

let admissible control signature bound theorem =
  Search_control.step control;
  List.is_empty (hypotheses theorem) && List.is_empty (context theorem)
  && Signature.admits signature theorem && World.leq (grade theorem) bound

let check control signature bound theorem =
  if not (admissible control signature bound theorem) then
    refuse "natural law evidence is open, foreign or unavailable in the selected world"

(* Decimal digits of a closed binary numeral, least significant digit first
   in the working list. *)
let decimal control (one, bit0, bit1) digits =
  let double carry number =
    let rec go carry = function
      | [] -> if carry = 0 then [] else [carry]
      | digit :: rest -> let value = 2 * digit + carry in (value mod 10) :: go (value / 10) rest in
    go carry number in
  let rec bits count term =
    Search_control.step control;
    if count > 4096 then raise (Search_control.Resource_limit "natural literal exceeds 4096 binary digits");
    if term_equal term one then Some [1]
    (* Only binary digits are read. *)
    else match[@warning "-4"] term with
      | Application (digit, rest, _) when term_equal digit bit0 -> Option.map (fun higher -> 0 :: higher) (bits (count + 1) rest)
      | Application (digit, rest, _) when term_equal digit bit1 -> Option.map (fun higher -> 1 :: higher) (bits (count + 1) rest)
      | _ -> None in
  Option.map (fun low_first ->
      let value = List.fold_left (fun number bit -> double bit number) [] (List.rev low_first) in
      String.concat "" (List.rev_map string_of_int value)) (bits 0 digits)

let create ?control ?(world = World.intuitionistic) ?(contexts = []) theory mappings =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let context = Mapping_entry.context ~control ~world theory in
  match Mapping_natural.find context mappings with
  | Error problems -> Error problems
  | Ok None -> Ok constructors
  | Ok (Some view) ->
  let signature = Theory.signature theory and bound = world in
  let package = Mapping_natural.entry view in
  try
    (* The equality's truth value and the division's pair are those of the
       presentations selected for their result types, so a backend presents
       each result as the type it computes natively. *)
    let presented ty = match Mapping_presentation.find context mappings ty with
      | Ok presentation -> presentation
      | Error problems -> raise (Problems problems) in
    (* Any other truth value is not the presentation's. *)
    Option.iter (fun truth -> match presented (type_of truth) with
      | Some presentation when Native_datatype_package.is_boolean_with ~truth presentation -> ()
      | _ -> refuse "the natural equality's truth value is not that of the selected Boolean presentation of its result")
      package.truth;
    (* Any other pair is not the presentation's constructor. *)
    Option.iter (fun pair -> match presented (snd (destruct_function_type (snd (destruct_function_type (type_of pair))))) with
      | Some presentation when Native_datatype_package.is_tuple_of ~constructor:pair presentation -> ()
      | _ -> refuse "the natural division's pair is not the constructor of the selected tuple presentation of its result")
      package.pair;
    let normalisation = lazy (Source_normalisation.create ~control ~world ~contexts theory) in
    (* Bind one checked law: dispatch its operands to the canonical instance
       computations, keeping the law, its definitions and the dispatch. *)
    let bind role =
      Option.map (fun (law : Native_natural_package.law) ->
          let original = law.theorem in
          check control signature bound original;
          let conversion = match Source_normalisation.dispatch_conversion (Lazy.force normalisation) (conclusion original) with
            | Ok conversion -> conversion
            | Error problems -> refuse (String.concat "; " (List.map (fun (problem : Problem.t) -> problem.message) problems)) in
          let dispatched = Option.fold ~none:original ~some:(fun conversion -> equality_modus_ponens conversion original) conversion in
          let _, arguments = strip_applications (conclusion dispatched) in
          let evidence = original :: Option.to_list conversion @ [dispatched; law.definition] @ law.auxiliary in
          List.iter (check control signature bound) evidence;
          dispatched, arguments, evidence) (Native_natural_package.find package role) in
    let operation kind source law evidence = {kind; source; arity = 2; law = Some law; evidence} in
    let same_addition role (addition : t option) actual = match addition with
      | Some addition when term_equal addition.source actual -> addition
      | _ -> refuse ("the natural " ^ Native_natural_package.role_keyword role ^ " law is not stated over the bound natural addition") in
    let addition = bind Addition |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [source] -> operation Add source law evidence
        | _ -> refuse "the natural addition law has one operand") in
    let subtraction = bind Subtraction |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [source] -> operation Subtract source law evidence
        | _ -> refuse "the natural subtraction law has one operand") in
    let multiplication = bind Multiplication |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [plus; source] ->
            let addition = same_addition Multiplication addition plus in
            operation Multiply source law (evidence @ addition.evidence)
        | _ -> refuse "the natural multiplication law has two operands") in
    let equality = bind Equality |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [source] -> operation Equal source law evidence
        | _ -> refuse "the natural equality law has one operand") in
    let comparison = bind Comparison |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [plus; source] ->
            let addition = same_addition Comparison addition plus in
            operation Compare source law (evidence @ addition.evidence)
        | _ -> refuse "the natural comparison law has two operands") in
    let division = bind Division |> Option.map (fun (law, arguments, evidence) -> match arguments, multiplication with
        | [plus; times; source], Some multiplication when term_equal multiplication.source times ->
            let addition = same_addition Division addition plus in
            operation Divide_remainder source law (evidence @ multiplication.evidence @ addition.evidence)
        | _ -> refuse "the natural division law is not stated over the bound natural addition and multiplication") in
    let numeral = bind Numeral |> Option.map (fun (law, arguments, evidence) -> match arguments with
        | [plus; prefix] ->
            let addition = same_addition Numeral addition plus in
            (* The binary digits are the ones the law's checked definition
               interprets: value One = 1, value (Bit0 n) = ..., value (Bit1 n) = .... *)
            let digits = try
                let definition = match Native_natural_package.find package Numeral with
                  | Some law -> law.definition
                  | None -> refuse "the natural package has no numeral law" in
                let _, body = strip_abstractions (right_side (conclusion definition)) in
                let one, rest = destruct_conjunction body in
                let zero, one_more = destruct_conjunction rest in
                let digit equation = snd (destruct_application (left_side (snd (strip_forall equation)))) in
                let head equation = fst (strip_applications (digit equation)) in
                digit one, head zero, head one_more
              with Kernel.Refused _ | Refusal.Refused _ -> refuse "the natural numeral law does not interpret binary digits" in
            {prefix; digits; numeral_law = law; numeral_evidence = evidence @ addition.evidence}
        | _ -> refuse "the natural numeral law has two operands") in
    (* The source's own literals 0 and 1 at ℕ, the values its zero and one
       instances supply, are the decimal literals they compute to: the
       numerals package finds them by class and carrier, the instances'
       registered unfoldings and their operations' code equations compute
       each to its successor form, and the dispatch to the canonical instance
       computation is the form the functional IR reads. A literal whose
       computation the selected world does not admit stays a call. *)
    let literals = match Natural_numeral.resolve (Theory.environment theory) with
      | Error _ -> []
      | Ok numerals ->
          let laws = Constructor_distinctness.computing (Natural_numeral.laws numerals) in
          List.filter_map (fun value ->
              let spelled = Natural_numeral.numeral numerals value in
              let computed = try Constructor_distinctness.successor_form ~laws spelled
                with Refusal.Refused reason -> refuse ("the natural literal does not compute to its successor form: " ^ reason) in
              (* The digits are those of the computed form, not of the request. *)
              let digits = match successors control (right_side (conclusion computed)) with
                | Some number -> string_of_int number
                | None -> refuse "the natural literal does not compute to a successor form" in
              let conversion = match Source_normalisation.dispatch_conversion (Lazy.force normalisation) spelled with
                | Ok conversion -> conversion
                | Error problems -> raise (Problems problems) in
              let law = Option.fold ~none:computed
                  ~some:(fun conversion -> transitivity (Conversion.sym conversion) computed) conversion in
              let evidence = computed :: Option.to_list conversion @ [law] in
              if not (List.for_all (admissible control signature bound) evidence) then None
              else Some {kind = Literal digits; source = left_side (conclusion law); arity = 0; law = Some law; evidence})
            [0; 1] in
    (* The predecessor subtracts the numeral one, so it needs both laws and
       carries their evidence; only a match lowering, which proves its
       operand nonzero, builds one. *)
    let predecessor = match subtraction, numeral with
      | Some subtraction, Some numeral ->
          let one, _, _ = numeral.digits in
          let n = make_variable ("n", nat_type) in
          let source = make_abstraction (n, make_applications (subtraction.source, [n; make_application (numeral.prefix, one)])) in
          Some {kind = Predecessor; source; arity = 1; law = subtraction.law;
                evidence = subtraction.evidence @ numeral.numeral_evidence}
      | _ -> None in
    Ok {binary = List.filter_map Fun.id [addition; subtraction; multiplication; equality; comparison; division]; numeral;
        predecessor; literals}
  with Refused message | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make ?primary:package.origin Problem.NaturalLaw message]
     | Problems problems -> Error problems

let predecessor catalogue = match catalogue.predecessor with
  | Some operation -> Ok operation
  | None -> Error [Problem.make Problem.NaturalLaw
      "a natural predecessor needs the selected presentation's subtraction and numeral laws"]

let same_operation first second =
  first.kind = second.kind && term_equal first.source second.source
  && List.equal (fun left right -> compare_thm left right = 0) first.evidence second.evidence

let validate ?control ?world ?contexts theory mappings catalogue =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  match create ~control ?world ?contexts theory mappings with
  | Error problems -> Error problems
  | Ok current ->
      let numeral = match current.numeral, catalogue.numeral with
        | None, None -> true
        | Some current, Some retained -> term_equal current.prefix retained.prefix
            && List.equal (fun left right -> compare_thm left right = 0) current.numeral_evidence retained.numeral_evidence
        | _ -> false in
      if numeral && List.equal same_operation current.binary catalogue.binary
         && List.equal same_operation current.literals catalogue.literals
         && Option.equal same_operation current.predecessor catalogue.predecessor then Ok ()
      else Error [Problem.make Problem.NaturalLaw "natural operations differ from their current checked reconstruction"]

let match_call ?control ?(allow_partial = false) catalogue term =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let partial () = Error [Problem.make Problem.FunctionalOperationArity
      "a natural source operation must be applied to all of its operands"] in
  let head, arguments = strip_applications term in
  let rec drop_prefix prefix arguments = match prefix, arguments with
    | [], remaining -> Some remaining
    | expected :: prefix, actual :: arguments when term_equal expected actual -> drop_prefix prefix arguments
    | _ -> None in
  let natural operands = List.for_all (fun operand -> type_equal (type_of operand) nat_type) operands in
  match List.find_opt (fun literal -> term_equal term literal.source) catalogue.literals with
  | Some literal -> Ok (Some (literal, []))
  | None ->
  if term_equal term zero_term then
    Ok (Some ({kind = Literal "0"; source = zero_term; arity = 0; law = None; evidence = []}, []))
  else if term_equal head successor_constant then
    let successor = {kind = Successor; source = successor_constant; arity = 1; law = None; evidence = []} in
    (match arguments with
     | [operand] -> Ok (Some (successor, [operand]))
     | [] when allow_partial -> Ok (Some (successor, []))
     | _ -> Ok None)
  else
    let literal = match catalogue.numeral with
      | None -> None
      | Some numeral ->
          let numeral_head, prefix = strip_applications numeral.prefix in
          if not (term_equal head numeral_head) then None else
          match drop_prefix prefix arguments with
          | None -> None
          | Some [] -> Some (partial ())
          | Some [digits] -> Some (match decimal control numeral.digits digits with
              | None -> Error [Problem.make Problem.NaturalLiteral
                  "a natural numeral needs a closed binary digit term"]
              | Some value -> Ok (Some ({kind = Literal value; source = term; arity = 0;
                  law = Some numeral.numeral_law; evidence = numeral.numeral_evidence}, [])))
          | Some _ -> Some (partial ()) in
    match literal with Some result -> result | None ->
    let rec choose = function
      | [] -> Ok None
      | operation :: rest ->
          Search_control.step control;
          let operation_head, prefix = strip_applications operation.source in
          if not (term_equal head operation_head) then choose rest else
          match drop_prefix prefix arguments with
          | None -> choose rest
          | Some [left; right] when natural [left; right] -> Ok (Some (operation, [left; right]))
          | Some [_; _] -> Error [Problem.make Problem.FunctionalOperationType
              "a natural source operation is applied to operands of another type"]
          | Some operands when allow_partial && List.length operands < operation.arity && natural operands ->
              Ok (Some (operation, operands))
          | Some _ -> partial () in
    choose catalogue.binary
