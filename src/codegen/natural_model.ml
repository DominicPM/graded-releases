[@@@warning "+4"]

type role = Literal | Small_literal | Successor | Add | Subtract | Multiply | Equal | Compare | Divide_remainder | Predecessor
  | Low_bits | Index | Of_index | Slot | Decimal

type representation = External | Hybrid
type t = {target_type : string list; operations : (role * string list) list; representation : representation;
          contract : Mapping.contract}
let path model role = List.assoc_opt role model.operations
let role_name = function
  | Literal -> "literal" | Small_literal -> "small_literal" | Successor -> "successor" | Add -> "add"
  | Subtract -> "subtract" | Multiply -> "multiply" | Equal -> "equal"
  | Compare -> "compare" | Divide_remainder -> "divrem" | Predecessor -> "predecessor"
  | Low_bits -> "low_bits" | Index -> "index" | Of_index -> "of_index" | Slot -> "slot"
  | Decimal -> "decimal"
let representation_name = function External -> "external" | Hybrid -> "hybrid"
let validate model =
  let failure message = Error [Problem.make ?primary:model.contract.source Problem.MappingNaturalModel message] in
  if External_contract.problems model.contract (model.target_type :: List.map snd model.operations) <> [] then
    failure "natural target models require a bounded external contract and identifier paths"
  else if List.length model.operations <> List.length (List.sort_uniq Stdlib.compare (List.map fst model.operations)) then
    failure "natural target operation roles must be distinct"
  else Ok ()
