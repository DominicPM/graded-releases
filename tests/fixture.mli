(** A fresh kernel and only the focused theories required by an API test. *)

open Graded

(** A fixture: its own bootstrap and foundation, and a theory over the
    theories [imports] checks over that foundation. *)
module type S = sig
  (** The fixture's own bootstrap. *)
  val bootstrap : Bootstrap.t

  (** The foundation over {!bootstrap}. *)
  val foundation : Theory.t

  (** The requested theories, checked over {!foundation}. *)
  val imports : Theory.t list

  (** A theory named [Fixture] importing {!imports}. *)
  val theory : Theory.t

  (** A builder over {!theory}, owned by the domain that applied [Make]. *)
  val environment : Environment.t

  (** The single theorem of the fact of {!theory} with the given name. *)
  val fact : string -> Kernel.thm

  (** A declared type constructor applied to its arguments. *)
  val type_ : string -> Kernel.simple_type list -> Kernel.simple_type

  (** [application name arguments result] applies the constant [name], at
      the instance its arguments and [result] type give it, to [arguments]. *)
  val application : string -> Kernel.term list -> Kernel.simple_type -> Kernel.term

  (** [spine ~empty ~cons ty elements] is the finite spine of [elements]
      built from the constructors [empty] and [cons] of type [ty], through
      checked applications. *)
  val spine : empty:string -> cons:string -> Kernel.simple_type -> Kernel.term list -> Kernel.term

  (** The representations and packages of {!bootstrap}. *)
  module Nat_representation : Nat_representation.S

  module Unit_representation : Unit_representation.S

  module Product_representation : Product_representation.S

  module Package : Datatype.Package

  module Structure_package : Structure.Package

  module Class_package : Type_class.Package
end

(** The fixture over the library theories [theories], loaded from the
    library's sources with their closure, and the prelude; none when the
    list is empty. *)
module Make (_ : sig val theories : string list end) : S

(** The fixture over the synthetic prelude of {!Numeral_prelude}, whose
    natural numerals an enumeration needs, and nothing of the library. *)
module Numerals () : S
