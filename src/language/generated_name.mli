(** The names the definitional packages give the constants they generate.

    A package generates two kinds of constant. Some belong to the
    declaration's interface and sit beside it, named by their role: a structure
    [point] has the constructor [mk_point] and the representation
    [rep_point], and its field [x] the update [with_x] beside it too.
    Others exist only to build the declaration, such as a datatype's raw
    trees, the inductive set of them and its recursion graph; those sit in
    the reserved namespace [internal] beneath the declaration, as
    [list.internal.tree], out of the way of anything a theory might call
    [tree_list]. An interface constant can also sit beneath its declaration,
    as a datatype's eliminator [maybe.case] sits beside its theorems
    [maybe.cases] and [maybe.induct]. *)

val sibling : ?beside:Ident.t -> string -> Ident.t -> Ident.t
(** [sibling role name] is [role_b], where [b] is the basename of [name],
    in the namespace of [beside], which is [name] itself unless given:
    [sibling "mk" point] is [mk_point], and [sibling ~beside:point "with"
    x] the update of a field [x] beside its structure [point]. *)

val member : string -> Ident.t -> Ident.t
(** [member role name] is [name.role], the interface constant in the given
    role beneath the declaration [name]: [member "case" maybe] is
    [maybe.case]. *)

val internal : string -> Ident.t -> Ident.t
(** [internal role name] is [name.internal.role], the constant in the given
    role of the construction of [name]. *)

val is_internal : string -> bool
(** Whether a canonical constant name lies in the reserved namespace of
    some declaration, so belongs to a construction rather than to any
    interface. *)
