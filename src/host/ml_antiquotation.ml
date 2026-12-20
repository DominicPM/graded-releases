(** Resolution publishes references to checked host values. No theorem is
    serialised into generated OCaml code or accepted back from it. *)
open Graded

type value =
  | Type_reference of Kernel_request.reference
  | Term_reference of Kernel_request.reference
  | Theorem_reference of Kernel_request.reference
  | Theorem_references of Kernel_request.reference list

let references = function
  | Type_reference reference | Term_reference reference | Theorem_reference reference -> [reference]
  | Theorem_references references -> references

exception Rejected of Diagnostic.t

let resolve ?cancelled ~service ~theory (quote : Ocaml_fragment.quotation) =
  let parse = function Ok value -> value | Error diagnostic -> raise (Rejected diagnostic) in
  let publish = function
    | Ok reference -> reference
    | Error (error : Kernel_service.error) ->
        raise (Rejected (Diagnostic.error ~code:(Diagnostic.code_of_name error.code) ~phase:Diagnostic.Extension quote.range error.message)) in
  try
    let context = Theory.syntax theory and scope = Theory.scope theory in
    match quote.kind with
    | Term ->
        let term = Parser.parse_term_range ?cancelled context ~scope quote.body |> parse in
        Ok (Term_reference (Kernel_service.publish_term service term |> publish))
    | Type ->
        let ty = Parser.parse_type_range ?cancelled context ~scope quote.body |> parse in
        Ok (Type_reference (Kernel_service.publish_type service ty |> publish))
    | Theorem | Theorems ->
        let tokens = Lexer.scan quote.body |> Array.to_list in
        let rec suffix components = function
          | [] -> Ident.make components
          | {Lexer.kind = Symbol "."; _} :: {kind = Name name; _} :: rest ->
              suffix (components @ Ident.components (Ident.of_string name)) rest
          | _ -> failwith "expected one qualified fact name" in
        let name = match tokens with
          | {Lexer.kind = Name name; _} :: rest -> suffix (Ident.components (Ident.of_string name)) rest
          | _ -> failwith "expected a fact name" in
        let theorems = (Theory.fact theory name).theorems in
        if quote.kind = Theorem then (
          match theorems with
          | [theorem] -> Ok (Theorem_reference (Kernel_service.publish_theorem service theorem |> publish))
          | _ -> failwith "thm needs one theorem; use thms for a fact bundle")
        else Ok (Theorem_references (List.map (fun theorem -> Kernel_service.publish_theorem service theorem |> publish) theorems))
  with
  | Rejected diagnostic | Diagnostic.Rejected diagnostic | Lexer.Error diagnostic -> Error diagnostic
  | Failure message | Kernel.Refused message | Refusal.Refused message ->
      Error (Diagnostic.error ~code:Diagnostic.Extension_antiquotation ~phase:Diagnostic.Elaboration quote.body message)
