(** The resolution of nested datatype arguments to certified containers.

    A nested argument stores the datatype being declared inside another
    type, as [list (rose α)] does. Its body, the type with a hole for the
    datatype, is certified as a container layer in the hole, as codata
    observations are: a registered public interface, a fixed-domain function
    space, a product or a composite of these. The datatype package then
    reasons with the layer's map and its generic laws, and states its
    theorems with the layer's public map, universal predicate and membership.

    A layer is public when its map, once its unfolding rules and map
    equations have been applied, also to inner maps passed unapplied, and
    beta and eta reduction, and its universal predicate and membership, with
    the truth values of fixed fields simplified away, mention no constant of
    a construction's internal namespace. A layer that
    is not, such as one over an unregistered recursive datatype, is refused,
    as is a body with no certified container at all. Where the resolution's
    providers name a theory, not imported here, that registers a container
    interface for a type constructor of the body, as [Data.List.Container]
    does for lists, the refusal names that import; otherwise it says to
    derive or register the container.

    Each theory certifies its own container layers. *)

module Make (_ : Datatype.Package) (_ : Unit_representation.S) (_ : Tuple.S) : sig
  include Datatype.Nesting
  (** Certifies a layer afresh at each call. *)

  val scoped : unit -> (module Datatype.Nesting)
  (** A resolution for one theory's elaboration, made when the theory starts
      and reachable from it alone. It reuses a layer it has certified for a
      body, keyed by the body up to the name of the hole and the optional
      operations registered for it, while the signature still admits every
      law recorded for the layer, and otherwise certifies one. Which layer a
      declaration reuses is therefore a function of the theory's own source
      and imports, never of what else its domain has checked, nor of whether
      the imports were checked or loaded from their images. *)
end
