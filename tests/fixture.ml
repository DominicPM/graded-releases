(** A fresh kernel and only the focused theories required by an API test. *)
open Graded

(* The signature, as the interface documents it. *)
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

module Over (Imports : sig val imports : Theory.t -> Theory.t list end) = struct

let bootstrap = Bootstrap.create ()

let foundation = Foundation.create bootstrap

let imports = Imports.imports foundation

let theory = Theory.import ~name:(Theory_name.of_string "Fixture") foundation imports

let environment = Environment.create (Theory.environment theory)

let fact name =
  match (Theory.fact theory (Ident.of_string name)).theorems with
  | [theorem] -> theorem
  | _ -> failwith ("expected one theorem in " ^ name)

let type_ name arguments = Kernel.make_type (Environment.signature environment) (name, arguments)

let application name arguments result =
  let signature = List.fold_right (fun term result -> Syntax.make_function_type (Kernel.type_of term, result)) arguments result in
  let constant = Kernel.make_constant_at_type (Environment.signature environment) (name, signature) in
  Syntax.make_applications (constant, arguments)

(** Construct an expected finite spine directly through checked applications. *)
let spine ~empty ~cons ty elements =
  List.fold_right (fun head tail -> application cons [head; tail] ty)
    elements (application empty [] ty)

module Nat_representation = (val bootstrap.nat_representation)

module Unit_representation = (val bootstrap.unit_representation)

module Product_representation = (val bootstrap.product_representation)

module Package = (val bootstrap.datatype)

module Structure_package = (val bootstrap.structure)

module Class_package = (val bootstrap.type_class)

end

module Make (Imports : sig val theories : string list end) =
  Over (struct let imports foundation = Library_fixture.load_all foundation Imports.theories end)

module Numerals () = Over (struct let imports foundation = [ Numeral_prelude.load foundation ] end)
