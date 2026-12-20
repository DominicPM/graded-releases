[@@@warning "+4"]

open Graded
open Native_lowering
open Rust_ir

type t = {
  control : Search_control.t;
  input : Functional_native.input;
  natural_path : Natural_model.t -> string list -> string;
  mutable admitted : (Functional_operation.t * Rust_word.expression) list;
  mutable converted : bool;
}

let create ~control ~natural_path input = {control; input; natural_path; admitted = []; converted = false}

let addition unsigned operation storage =
  match List.find_opt (fun (selected, _) -> selected == operation) unsigned.admitted with
  | Some (_, expression) -> expression
  | None ->
      let operand index = match Rust_word.operand storage ~index with
        | Ok operand -> operand | Error problems -> raise (Refused problems) in
      let source = unsigned.input.source in
      let reference = match Functional_operation.addition operation with
        | Some reference -> reference
        | None -> refuse Problem.FunctionalOperation "this Rust backend lowers only selected unsigned additions" in
      match Unsigned_addition_native.rust ~control:unsigned.control ~world:source.world ?implementations:source.implementations
          ~contexts:source.contexts source.theory ~mappings:unsigned.input.mappings ~left:(operand 0) ~right:(operand 1)
          reference with
      | Error problems -> raise (Refused problems)
      | Ok native ->
          let expression = Unsigned_addition_native.expression native in
          unsigned.admitted <- (operation, expression) :: unsigned.admitted; expression

let encode_natural unsigned model storage operand =
  unsigned.converted <- true;
  match Natural_model.path model Small_literal, Natural_model.path model Literal with
  | Some path, _ ->
      let value = if Rust_word.storage_bits storage = 64 then operand else Call ("u64::from", [operand]) in
      Call (unsigned.natural_path model path, [value])
  | None, Some path -> Call (unsigned.natural_path model path, [Borrow (Call ("ToString::to_string", [Borrow operand]))])
  | None, None -> refuse Problem.MappingNaturalOperation
      "encoding an unsigned view needs the Rust natural model's literal or small literal"

let decode_natural unsigned storage operand =
  match Natural_lowering.literal operand with
  | None -> refuse Problem.FunctionalOperation
      "decoding a computed natural into an unsigned view needs a native reading of the natural model"
  | Some decimal ->
      unsigned.converted <- true;
      match Rust_word.literal storage ~decimal with
      | Ok literal -> Word (literal, [])
      | Error problems -> raise (Refused problems)

let arithmetic unsigned = unsigned.admitted <> []
let conversions unsigned = unsigned.converted
