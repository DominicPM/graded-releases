(** A group of datatypes declared together, independent of concrete syntax:
    sorts sharing their parameters, each with its constructors. A single
    datatype is a group of one sort. *)

(** An argument of a constructor. *)
type argument =
  | Field of Kernel.simple_type
      (** A field of an existing type, which mentions no sort of the group. *)
  | Rec of int
      (** Sort [i] of the group, at exactly the declared parameters. *)
  | Instance of instance
      (** A sort of the group at other arguments than its declared
          parameters: a nonuniform recursive occurrence. *)
  | Nested of nested
      (** A sort of the group stored inside an existing type. *)

(** A nonuniform recursive occurrence: sort [instance_of] of the group
    applied to [arguments], one for each declared parameter, which mention
    declared parameters only and are not all those parameters themselves,
    as [α × α] in [seq (α × α)] within the declaration of [seq α]. *)
and instance = { instance_of : int; arguments : Kernel.simple_type list }

(** A nested argument: the type [body], in which the type variable [hole]
    stands for sort [sort] of the group at the declared parameters, and
    which otherwise mentions declared parameters only. *)
and nested = { body : Kernel.simple_type; hole : Kernel.simple_type; sort : int }

type constructor = { name : Ident.t; arguments : argument list }

(** A sort of the group: its canonical name and its constructors. *)
type sort = { name : Ident.t; constructors : constructor list }

type t = { parameters : string list; sorts : sort list }
(** Names are canonical, not relative to a parser scope. Parameters must be
    distinct; constructor fields may mention only those parameters.
    Parameters absent from all fields are phantom indices. Validation
    precedes declaration. *)
