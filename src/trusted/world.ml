(** The named worlds and their order; see the interface for documentation.
    Each coordinate is a chain coded by its position's count of low bits, so
    a point of the rectangle is a pair of such codes, the order is inclusion
    of bits and the least upper bound is union, and [Ch], which has every
    bit, is the top. *)

[@@@warning "+4"]

type level = I | Kp | W | D | Sm | C | C_bpi

type choice = Plain | Cc | Dc

type t = int

(** The logical coordinates, in order. *)
let levels = [| I; Kp; W; D; Sm; C; C_bpi |]

(** The choice coordinates, in order. *)
let choices = [| Plain; Cc; Dc |]

(** [Ch]: bit 8, which no point of the rectangle has, and every bit below. *)
let top = 0x1ff

let make level choice =
  let level = match level with I -> 0 | Kp -> 1 | W -> 3 | D -> 7 | Sm -> 15 | C -> 31 | C_bpi -> 63 in
  let choice = match choice with Plain -> 0 | Cc -> 1 | Dc -> 3 in
  (level lsl 2) lor choice

let all = List.concat_map (fun level -> List.map (make level) (Array.to_list choices)) (Array.to_list levels) @ [ top ]

(** The position in its chain of a coordinate's code, its count of bits. *)
let rec rank code = if code = 0 then 0 else 1 + rank (code lsr 1)

let coordinates world = if world = top then None else Some (levels.(rank (world lsr 2)), choices.(rank (world land 3)))

let index world = if world = top then 21 else 3 * rank (world lsr 2) + rank (world land 3)

let of_index position = if position < 0 then None else List.nth_opt all position

let equal = Int.equal

(* [Ch] first, then by logical coordinate and then by choice coordinate: the
   order in which grades, and so theorems, have always been sorted.  The
   codes of the rectangle are ordered so, and adding one wraps [Ch] to 0. *)
let compare a b = Int.compare ((a + 1) land top) ((b + 1) land top)

let leq a b = Int.equal (a lor b) b

let join a b = a lor b

let intuitionistic = make I Plain

let kreisel_putnam = make Kp Plain

let weak_excluded_middle = make W Plain

let prelinearity = make D Plain

let smetanich = make Sm Plain

let classical = make C Plain

let countable_choice = make I Cc

let dependent_choice = make I Dc

let boolean_prime_ideal = make C_bpi Plain

let choice = top
