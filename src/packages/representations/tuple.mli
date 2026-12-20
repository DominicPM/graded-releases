(** Right-nested tuples over the binary products of
    {!Product_representation}, shared by the packages that represent several
    values as one: datatypes, records and well-founded recursion.  Every
    theorem is derived from the product's own laws. *)
module type S = Tuple_intf.S

module Make (P : Product_representation.S) : S with module Product = P
