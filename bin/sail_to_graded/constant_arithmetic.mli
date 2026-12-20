(** Exact arithmetic on natural numeral text produced by the translator. *)

(** [add a b] returns their decimal sum when both texts are natural numerals. *)
val add : string -> string -> string option

(** [subtract a b] returns the natural difference, truncated at zero. *)
val subtract : string -> string -> string option

(** [power_of_two exponent] folds small nonnegative exponents exactly. Larger
    exponents remain symbolic to avoid producing unbounded literal text. *)
val power_of_two : string -> string option

(** Parse a natural numeral only when it is representable by a host integer. *)
val nonnegative_int : string -> int option
