(** Theory image records of a builder's registrations ({!Environment.operation})
    and of the values facts hold.  A registration the format cannot record,
    such as a procedure with no description, raises
    {!Image_codec.Unsupported} when written; reading rebuilds each value
    from its recorded parts, whose theorems the kernel image admits. *)

val operation : Image_codec.writer -> Environment.operation -> unit
val read_operation : Image_codec.reader -> Environment.operation
(** A described procedure is read with a conversion that applies nowhere:
    {!Environment.replay} computes the real one from its description. *)

val attribute : Image_codec.writer -> Attribute.t -> unit
val read_attribute : Image_codec.reader -> Attribute.t

val mixfix : Image_codec.writer -> Mixfix.t -> unit
val read_mixfix : Image_codec.reader -> Mixfix.t

val fact_value : Image_codec.writer -> Fact_value.t -> unit
val read_fact_value : Image_codec.reader -> Fact_value.t

val read_fact_value_deferred : Image_codec.reader -> unit -> Fact_value.t
(** {!read_fact_value}, its theorems admitted when the result is first
    applied ({!Image_codec.read_thm_deferred}). *)

val type_class : Image_codec.writer -> Type_class.t -> unit
val read_type_class : Image_codec.reader -> Type_class.t

val quotient : Image_codec.writer -> Quotient.t -> unit
val read_quotient : Image_codec.reader -> Quotient.t
