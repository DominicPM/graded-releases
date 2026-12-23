(** The named worlds and their order; see the interface for documentation.
    The order is computed from the two coordinates of the rectangle below
    [Ch], so it is a product of chains with [Ch] adjoined as a top. *)

[@@@warning "+4"]

type level = I | Kp | W | D | Sm | C | C_bpi

type choice = Plain | Cc | Dc

type t = Below of level * choice | Ch

(** The logical coordinates, in order. *)
let levels = [ I; Kp; W; D; Sm; C; C_bpi ]

(** The choice coordinates, in order. *)
let choices = [ Plain; Cc; Dc ]

let all =
  List.concat_map (fun l -> List.map (fun c -> Below (l, c)) choices) levels
  @ [ Ch ]

(** The position of a logical coordinate in its chain. *)
let level_rank = function
  | I -> 0
  | Kp -> 1
  | W -> 2
  | D -> 3
  | Sm -> 4
  | C -> 5
  | C_bpi -> 6

(** The position of a choice coordinate in its chain. *)
let choice_rank = function Plain -> 0 | Cc -> 1 | Dc -> 2

(** The larger of two logical coordinates. *)
let max_level a b = if level_rank a >= level_rank b then a else b

(** The larger of two choice coordinates. *)
let max_choice a b = if choice_rank a >= choice_rank b then a else b

let equal a b = match a, b with
  | Below (l, c), Below (m, d) -> Int.equal (level_rank l) (level_rank m) && Int.equal (choice_rank c) (choice_rank d)
  | Ch, Ch -> true
  | Below _, Ch | Ch, Below _ -> false

(* [Ch] first, then by logical coordinate and then by choice coordinate: the
   order in which grades, and so theorems, have always been sorted. *)
let compare a b = match a, b with
  | Below (l, c), Below (m, d) ->
      (match Int.compare (level_rank l) (level_rank m) with 0 -> Int.compare (choice_rank c) (choice_rank d) | n -> n)
  | Ch, Ch -> 0
  | Ch, Below _ -> -1
  | Below _, Ch -> 1

let leq a b =
  match (a, b) with
  | _, Ch -> true
  | Ch, Below _ -> false
  | Below (l, c), Below (l', c') ->
      level_rank l <= level_rank l' && choice_rank c <= choice_rank c'

(* [Ch] is above every world, so a join with it is the [Ch] itself. *)
let join a b =
  match (a, b) with
  | Ch, _ -> a
  | _, Ch -> b
  | Below (l, c), Below (l', c') ->
      if leq b a then a
      else if leq a b then b
      else Below (max_level l l', max_choice c c')

let intuitionistic = Below (I, Plain)

let kreisel_putnam = Below (Kp, Plain)

let weak_excluded_middle = Below (W, Plain)

let prelinearity = Below (D, Plain)

let smetanich = Below (Sm, Plain)

let classical = Below (C, Plain)

let countable_choice = Below (I, Cc)

let dependent_choice = Below (I, Dc)

let boolean_prime_ideal = Below (C_bpi, Plain)

let choice = Ch
