(** The vocabulary of an array's native presentation, as a [native_mapping]
    declaration writes it: the operations it binds by law facts. Nothing here
    is checked; {!Native_array_package} checks each law against its role's
    definition over the wrapped list. *)

type role =
  | Index
      (** [index_law wrap get]: [get (wrap xs) n] is the [n]th entry of [xs]
          as an option, absent beyond the end. *)
  | Length  (** [length_law wrap length]: the number of entries. *)
  | Update
      (** [update_law wrap set]: [set (wrap xs) n y] replaces the [n]th entry
          by [y], leaving an index beyond the end unchanged. *)
  | Push  (** [push_law wrap push]: [push (wrap xs) y] appends [y]. *)
  | Make  (** [make_law wrap make]: [make n y] holds [n] copies of [y]. *)
  | Fold
      (** [fold_law wrap fold]: [fold f e (wrap xs)] combines the entries of
          [xs] with [f] from the left, starting from [e]. *)

val roles : role list
(** Every role, in the order a declaration lists its laws. *)

val role_keyword : role -> string
(** The declaration keyword of a role: [index], [length], [update], [push],
    [make] or [fold]. *)
