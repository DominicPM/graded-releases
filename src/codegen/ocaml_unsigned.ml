[@@@warning "+4"]

open Graded
open Native_lowering
open Ocaml_ir

type t = {
  control : Search_control.t;
  input : Functional_native.input;
  mutable admitted : (Functional_operation.t * Ocaml_word.expression) list;
  mutable converted : bool;
}

let create ~control input = {control; input; admitted = []; converted = false}

let addition unsigned operation storage =
  match List.find_opt (fun (selected, _) -> selected == operation) unsigned.admitted with
  | Some (_, expression) -> expression
  | None ->
      let operand index = match Ocaml_word.operand storage ~index with
        | Ok operand -> operand | Error problems -> raise (Refused problems) in
      let source = unsigned.input.source in
      let reference = match Functional_operation.addition operation with
        | Some reference -> reference
        | None -> refuse Problem.FunctionalOperation "this OCaml backend lowers only selected unsigned additions" in
      match Unsigned_addition_native.ocaml ~control:unsigned.control ~world:source.world ?implementations:source.implementations
          ~contexts:source.contexts source.theory ~mappings:unsigned.input.mappings ~left:(operand 0) ~right:(operand 1)
          reference with
      | Error problems -> raise (Refused problems)
      | Ok native ->
          let expression = Unsigned_addition_native.expression native in
          unsigned.admitted <- (operation, expression) :: unsigned.admitted; expression

let encode_natural unsigned model storage operand =
  unsigned.converted <- true;
  let call path arguments = External_call (path, arguments) in
  let small = match Ocaml_word.storage_bits storage, Ocaml_word.narrowing storage with
    | 63, _ -> Some operand
    | 32, Ocaml_word.Mask -> Some (call ["Stdlib"; "Int32"; "to_int"] [operand])
    | 32, Exact -> Some (call ["Stdlib"; "Int"; "logand"] [call ["Stdlib"; "Int32"; "to_int"] [operand]; Integer_literal "0xFFFF_FFFF"])
    | _, (Exact | Mask) when Ocaml_word.logical_bits storage <= 62 -> Some (call ["Stdlib"; "Int64"; "to_int"] [operand])
    | _, (Exact | Mask) -> None in
  match Natural_model.path model Small_literal, small, Natural_model.path model Literal with
  | Some path, Some value, _ -> call path [value]
  | _, _, Some path ->
      let digits = match Ocaml_word.storage_bits storage with
        | 63 -> call ["Stdlib"; "string_of_int"] [operand]
        | 32 -> call ["Stdlib"; "Printf"; "sprintf"] [Decimal_string "%lu"; operand]
        | _ -> call ["Stdlib"; "Printf"; "sprintf"] [Decimal_string "%Lu"; operand] in
      call path [digits]
  | _, _, None -> refuse Problem.MappingNaturalOperation
      "encoding an unsigned view needs the OCaml natural model's literal or small literal"

let decode_natural unsigned storage operand =
  match Natural_lowering.literal operand with
  | None -> refuse Problem.FunctionalOperation
      "decoding a computed natural into an unsigned view needs a native reading of the natural model"
  | Some decimal ->
      unsigned.converted <- true;
      match Ocaml_word.literal storage ~decimal with
      | Ok literal -> Word (literal, [])
      | Error problems -> raise (Refused problems)

let arithmetic unsigned = unsigned.admitted <> []
let conversions unsigned = unsigned.converted
