[@@@warning "+4"]

open Graded
module U = Unsigned_addition_reference

type 'a t = {receipt : U.t; target : Native_mapping_registry.target; expression : 'a}
let receipt value = value.receipt
let target value = value.target
let expression value = value.expression

let admit ?control ?(world = World.intuitionistic) ?implementations ?(contexts = [])
    theory ~mappings ~backend receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let original_selection = Source_selection.create ~control ~world ?implementations ~contexts theory in
  let context = Mapping_entry.context ~control ~world ~original_selection theory in
  let entry = U.entry receipt in
  let refuse message = Error [Problem.make ?primary:entry.origin
      Problem.UnsignedAddition message] in
  Result.bind (Mapping.validate context mappings) (fun () ->
    Result.bind (Mapping_unsigned.resolve context mappings entry.source_type) (function
      | None -> refuse "Unsigned addition needs an actual selected unsigned source view"
      | Some view when Mapping_unsigned.entry view != entry ->
          refuse "Unsigned addition must retain its receipt's same immutable source package"
      | Some view ->
          let target = Mapping_unsigned.target view in
          if target.backend <> backend then
            refuse ("Unsigned addition target request belongs to " ^ target.backend ^ ", not " ^ backend)
          else Result.map (fun () -> target)
              (U.validate ~control ~world ?implementations ~contexts theory ~entry receipt)))

let same_storage logical_bits storage_bits narrowing expected actual =
  logical_bits expected = logical_bits actual && storage_bits expected = storage_bits actual
  && narrowing expected = narrowing actual

let emit ~admitted ~request ~storage_equal ~add receipt ~left ~right =
  Result.bind admitted (fun target ->
    Result.bind (request (U.entry receipt) target) (fun storage ->
      if not (storage_equal storage left && storage_equal storage right) then
        Error [Problem.make ?primary:(U.entry receipt).origin Problem.UnsignedAddition
            "Unsigned addition operands must use the receipt's selected target storage"]
      else Result.map (fun expression -> {receipt; target; expression}) (add left right)))

let rust ?control ?world ?implementations ?contexts theory ~mappings ~left ~right receipt =
  emit ~admitted:(admit ?control ?world ?implementations ?contexts theory ~mappings ~backend:"rust" receipt)
    ~request:Rust_word.storage_request
    ~storage_equal:(fun storage operand -> same_storage Rust_word.logical_bits Rust_word.storage_bits
        Rust_word.narrowing storage (Rust_word.expression_storage operand))
    ~add:(Rust_word.binary Rust_word.Add_modulo) receipt ~left ~right

let ocaml ?control ?world ?implementations ?contexts theory ~mappings ~left ~right receipt =
  emit ~admitted:(admit ?control ?world ?implementations ?contexts theory ~mappings ~backend:"ocaml" receipt)
    ~request:Ocaml_word.storage_request
    ~storage_equal:(fun storage operand -> same_storage Ocaml_word.logical_bits Ocaml_word.storage_bits
        Ocaml_word.narrowing storage (Ocaml_word.expression_storage operand))
    ~add:(Ocaml_word.binary Ocaml_word.Add_modulo) receipt ~left ~right
