(** The vocabulary of the naturals' native presentation, as a
    [native_mapping] declaration writes it: the operations it binds by law
    facts. Nothing here is checked; {!Native_natural_package} checks each law
    against its constructor-anchored definition. *)

type role =
  | Addition  (** [addition_law add]: recursion on the first argument. *)
  | Subtraction
      (** [subtraction_law subtract]: truncated at zero, by recursion on both
          arguments. *)
  | Multiplication  (** [multiplication_law add multiply], over the bound addition. *)
  | Equality  (** [equality_law equal]: [equal m n = truth] exactly when [m = n]. *)
  | Comparison
      (** [comparison_law add compare]: [compare m n = truth] exactly when
          [add k m = n] for some [k], over the bound addition. *)
  | Division
      (** [division_law add multiply divide]: [divide n d = pair q r] gives the
          Euclidean quotient and remainder, with [(0, n)] at divisor zero. *)
  | Numeral  (** [numeral_law add value]: the binary reading of numerals. *)

val roles : role list
(** Every role, in the order a declaration lists its laws. *)

val role_keyword : role -> string
(** The declaration keyword of a role: [addition], [subtraction],
    [multiplication], [equality], [comparison], [division] or [numeral]. *)
