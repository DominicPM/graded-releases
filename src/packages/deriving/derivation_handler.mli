(** The contract between the deriving driver and a built-in derivation
    scheme, its handler.

    A handler is reached only through a library [derivation] declaration,
    which binds a name to it and supplies the vocabulary it needs: terms for
    the roles it names, and facts about them. The handler checks each by
    its statement's shape when the declaration is read, so that it applies
    to any vocabulary of that shape and identifies nothing by its library
    name. Asked for a derivation at a datatype, it builds values only from
    the datatype's constructors applied to their inputs, proves what it
    declares from the datatype's own theorems, the checked vocabulary and
    the laws of the field instances, and returns what is to be published. *)

open Kernel

type role = { role : string; description : string }
(** A role a [derivation] declaration binds a term to, and what the term
    must be. *)

(** The container interface a request registers at a datatype, once the
    derivations of its map, membership, universal predicate and relation
    lift have made it. *)
type container = {
  spec : Container_interface_spec.t;  (** Its operations, with those the request adopts. *)
  equations : thm list;  (** The facts it is recertified from, its operations' equations among them. *)
  offer : Container_interface_registry.kind -> term -> thm list -> unit;
      (** [offer kind operation laws] records an optional operation a
          derivation defines, such as [equal_by], with the interface, which
          is registered once every derivation of the request is made. *)
}

type context = {
  environment : Environment.t;
  datatype : Datatype.t;
  name : Ident.t;  (** The datatype's name. *)
  scope : Namespace.t;  (** The namespace derived declarations are named in. *)
  derivation : Ident.t;  (** The name the derivation is registered under. *)
  type_class : Type_class.t option;
  type_class_of : Ident.t -> Type_class.t;  (** A class by name, as the theory knows it. *)
  bound : World.t;  (** The grade the derived facts may reach. *)
  define_instance : Type_class.t -> Instance_spec.t -> thm -> Type_class.instance;
      (** The class package's instance declaration, given a proof of the
          instance's obligation. *)
  tuple : (module Tuple.S);  (** The Prelude's products, for fields of product type. *)
  adopted : term option;
      (** An existing operation the request binds to this derivation, which
          the handler adopts in place of defining one, checking it against
          [facts]; a handler that defines nothing adoptable refuses it. *)
  facts : thm list;  (** The facts the request cites, in the order written. *)
  register_container : (name:Ident.t -> Container_interface_spec.t -> facts:thm list -> unit) option;
      (** The codata package's registration of a datatype's map and relator
          as a certified container interface, which recertifies them from
          their equations; absent where the theory has no codata package.
          [name] names the internal constants of the certificate. *)
  container_operations : (Container_interface_registry.kind * term) list;
      (** The optional operations of a container interface the request
          adopts, as [equal_by = …], recorded with the interface when one
          is registered. *)
  container : container option;
      (** The container interface the request registers, where the
          derivations that make it come before this one, as the driver
          orders them. *)
  containers : (name:Ident.t -> hole:simple_type -> simple_type -> Datatype_registry.nesting) option;
      (** The theory's resolution of a type to its certified container in
          the type variable [hole], as for a nested argument of a
          datatype, declaring what it needs under [name]'s internal
          namespace; absent where the theory resolves no containers. A
          field such as [list α] holds the parameter [α] through it. *)
}

type product = {
  instances : (Type_class.t * Type_class.instance) list;
      (** The instances declared, a superclass before its subclasses; the
          derivation's own class, if it has one, is last. *)
  operations : (string * term) list;
      (** The constants an operations derivation defined, by role, recorded
          with the result for later derivations at the datatype. *)
  laws : (string * thm) list;  (** Their equations, by role, recorded likewise. *)
  facts : (Ident.t * thm list * Attribute.t list) list;
      (** Further facts to publish, with the attributes they are
          registered under. *)
}

module type S = sig
  type vocabulary
  (** The checked vocabulary, field by field. The roles are spelt only by
      {!encode} and {!decode}, for the registry's stored form. *)

  val name : string
  (** The name a [derivation] declaration writes after [by]. *)

  val roles : role list
  (** The roles a declaration binds, each exactly once. *)

  val accept : Environment.t -> scope:Namespace.t -> type_class:Type_class.t option -> terms:(string * term) list ->
    facts:thm list -> vocabulary
  (** Check a declaration's terms and facts by their shapes, given the class
      the declaration names, if any, and return the checked vocabulary. A
      mismatch fails, naming the role and the shape expected as [scope]
      spells them. *)

  val encode : vocabulary -> Derivation_registry.bindings
  (** The vocabulary under its roles, as the registry stores it. *)

  val decode : Derivation_registry.registration -> vocabulary
  (** The vocabulary of a registration this handler accepted. *)

  val derive : vocabulary -> context -> product
  (** Make the derivation at a datatype, failing legibly where the datatype
      or the grade bound does not admit it. *)
end

val rule : thm list -> left:term -> right:term -> thm option
(** The first rewrite rule among those of the facts ({!Rewrite.make_rewrites})
    that rewrites [left], at its top, to [right]. The variables of [left]
    and [right] stand for arbitrary terms: a rule for them is a rule of that
    shape. *)
