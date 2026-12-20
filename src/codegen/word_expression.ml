[@@@warning "+4"]

type narrowing = Exact | Mask
type unary = Complement | Negate_modulo
type binary = Add_modulo | Subtract_modulo | Multiply_modulo | Bit_and | Bit_or | Bit_xor
  | Divide_zero_is_zero | Remainder_zero_is_dividend
  | Shift_left_zero_if_large | Shift_right_zero_if_large
type comparison = Equal | Less | Less_equal

type codes = {
  backend : Problem.code; storage : Problem.code; width : Problem.code; narrowing : Problem.code;
  operand : Problem.code; input : Problem.code; literal : Problem.code; expression_limit : Problem.code;
}

module type Target = sig
  val name : string
  val backend : string
  val codes : codes
  val container : storage_bits:int -> string option
  val plan : logical_bits:int -> storage_bits:int -> narrowing:narrowing -> string option
  val identifier : string -> bool
end

module type S = sig
  type storage
  val storage : logical_bits:int -> storage_bits:int -> narrowing:narrowing -> (storage, Problem.t list) result
  val capacity : storage_bits:int -> int option
  val logical_bits : storage -> int
  val storage_bits : storage -> int
  val narrowing : storage -> narrowing
  val mask : storage -> int64
  val storage_request : Graded.Native_mapping_registry.entry ->
    Graded.Native_mapping_registry.target -> (storage, Problem.t list) result
  type expression
  val expression_storage : expression -> storage
  val input : storage -> name:string -> (expression, Problem.t list) result
  val operand : storage -> index:int -> (expression, Problem.t list) result
  val operand_count : expression -> int
  val literal : storage -> decimal:string -> (expression, Problem.t list) result
  val unary : unary -> expression -> (expression, Problem.t list) result
  val binary : binary -> expression -> expression -> (expression, Problem.t list) result
  type predicate
  val compare : comparison -> expression -> expression -> (predicate, Problem.t list) result
  type view = Input of string | Operand of int | Literal of int64 | Unary of unary * expression
    | Binary of binary * expression * expression
  val view : expression -> view
  val comparison : predicate -> comparison * expression * expression
end

module Make (Target : Target) = struct
  type storage = {logical : int; physical : int; narrowing : narrowing}
  let logical_bits storage = storage.logical
  let storage_bits storage = storage.physical
  let narrowing storage = storage.narrowing
  let refuse code message = Error [Problem.make code message]
  let codes = Target.codes

  let storage ~logical_bits ~storage_bits ~narrowing =
    match Target.container ~storage_bits with
    | Some message -> refuse codes.storage message
    | None when logical_bits <= 0 || logical_bits > storage_bits ->
        refuse codes.width "logical unsigned width must be positive and fit its selected storage"
    | None -> match Target.plan ~logical_bits ~storage_bits ~narrowing with
      | Some message -> refuse codes.narrowing message
      (* Only an exact narrowing of different width is refused. *)
      | None -> match narrowing with
        | Exact when logical_bits <> storage_bits ->
            refuse codes.narrowing "Exact unsigned storage requires equal logical and storage widths"
        | Mask when logical_bits = storage_bits ->
            refuse codes.narrowing "Mask unsigned storage requires a strictly smaller logical width"
        | Exact | Mask -> Ok {logical = logical_bits; physical = storage_bits; narrowing}

  let capacity ~storage_bits =
    let fits logical = Result.is_ok (storage ~logical_bits:logical ~storage_bits
        ~narrowing:(if logical = storage_bits then Exact else Mask)) in
    let rec widest logical = if logical <= 0 then None else if fits logical then Some logical else widest (logical - 1) in
    if storage_bits > 64 then None else widest storage_bits

  let storage_request (entry : Graded.Native_mapping_registry.entry) (target : Graded.Native_mapping_registry.target) =
    if not (String.equal target.backend Target.backend) then
      Error [Problem.make ?primary:target.origin codes.backend
        (Printf.sprintf "%s unsigned storage cannot consume a request for backend %s" Target.name target.backend)]
    else storage ~logical_bits:entry.width ~storage_bits:target.storage_bits
        ~narrowing:(match target.narrowing with Graded.Native_mapping_registry.Exact -> Exact | Mask -> Mask)
      |> Result.map_error (List.map (fun (problem : Problem.t) -> {problem with primary = target.origin}))

  let mask storage = Int64.shift_right_logical Int64.minus_one (64 - storage.logical)

  type expression = {storage : storage; node : view; depth : int; nodes : int}
  and view = Input of string | Operand of int | Literal of int64 | Unary of unary * expression
    | Binary of binary * expression * expression
  let expression_storage expression = expression.storage
  let view expression = expression.node

  let operand storage ~index =
    if index < 0 || index >= 1024 then refuse codes.operand "unsigned operand slots are numbered from 0 to 1023"
    else Ok {storage; node = Operand index; depth = 1; nodes = 1}

  let rec operand_count value = match value.node with
    | Input _ | Literal _ -> 0
    | Operand index -> index + 1
    | Unary (_, value) -> operand_count value
    | Binary (_, left, right) -> max (operand_count left) (operand_count right)

  let input storage ~name =
    if not (Target.identifier name) || String.starts_with ~prefix:"__graded_word_" name then
      refuse codes.input (Printf.sprintf "unsigned input needs a nonreserved %s local identifier" Target.name)
    else Ok {storage; node = Input name; depth = 1; nodes = 1}

  let literal storage ~decimal =
    let length = String.length decimal in
    if length = 0 || length > 4096 then
      refuse codes.literal "unsigned decimal literal requires between 1 and 4096 digits"
    else if not (String.for_all (fun digit -> digit >= '0' && digit <= '9') decimal) then
      refuse codes.literal "unsigned decimal literal accepts only ASCII decimal digits"
    else
      let value = String.fold_left (fun value digit ->
          Int64.add (Int64.mul value 10L) (Int64.of_int (Char.code digit - Char.code '0'))) 0L decimal in
      Ok {storage; node = Literal (Int64.logand value (mask storage)); depth = 1; nodes = 1}

  let make storage node depth nodes =
    if depth > 64 || nodes > 1024 then
      refuse codes.expression_limit "unsigned target expression exceeds depth 64 or 1024 expanded nodes"
    else Ok {storage; node; depth; nodes}

  let unary operation value = make value.storage (Unary (operation, value)) (value.depth + 1) (value.nodes + 1)

  let same_storage left right =
    left.storage.logical = right.storage.logical && left.storage.physical = right.storage.physical &&
    left.storage.narrowing = right.storage.narrowing

  let binary operation left right =
    if not (same_storage left right) then
      refuse codes.operand
        (Printf.sprintf "unsigned operands require the same logical width and %s storage plan" Target.name)
    else make left.storage (Binary (operation, left, right))
        (1 + max left.depth right.depth) (1 + left.nodes + right.nodes)

  type predicate = {comparison : comparison; left : expression; right : expression}
  let compare comparison left right =
    if not (same_storage left right) then
      refuse codes.operand
        (Printf.sprintf "unsigned comparison requires the same logical width and %s storage plan" Target.name)
    else if 1 + left.nodes + right.nodes > 1024 || 1 + max left.depth right.depth > 64 then
      refuse codes.expression_limit "unsigned comparison exceeds depth 64 or 1024 expanded nodes"
    else Ok {comparison; left; right}
  let comparison predicate = predicate.comparison, predicate.left, predicate.right
end
