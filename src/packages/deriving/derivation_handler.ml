[@@@warning "+4"]

open Kernel

type role = { role : string; description : string }

type container = {
  spec : Container_interface_spec.t;
  equations : thm list;
  offer : Container_interface_registry.kind -> term -> thm list -> unit;
}

type context = {
  environment : Environment.t;
  datatype : Datatype.t;
  name : Ident.t;
  scope : Namespace.t;
  derivation : Ident.t;
  type_class : Type_class.t option;
  type_class_of : Ident.t -> Type_class.t;
  bound : World.t;
  define_instance : Type_class.t -> Instance_spec.t -> thm -> Type_class.instance;
  tuple : (module Tuple.S);
  adopted : term option;
  facts : thm list;
  register_container : (name:Ident.t -> Container_interface_spec.t -> facts:thm list -> unit) option;
  container_operations : (Container_interface_registry.kind * term) list;
  container : container option;
  containers : (name:Ident.t -> hole:simple_type -> simple_type -> Datatype_registry.nesting) option;
}

type product = {
  instances : (Type_class.t * Type_class.instance) list;
  operations : (string * term) list;
  laws : (string * thm) list;
  facts : (Ident.t * thm list * Attribute.t list) list;
}

module type S = sig
  type vocabulary
  val name : string
  val roles : role list
  val accept : Environment.t -> scope:Namespace.t -> type_class:Type_class.t option -> terms:(string * term) list ->
    facts:thm list -> vocabulary
  val encode : vocabulary -> Derivation_registry.bindings
  val decode : Derivation_registry.registration -> vocabulary
  val derive : vocabulary -> context -> product
end

let rule facts ~left ~right =
  List.find_opt (fun rule ->
      match Rewrite.top_rewrite_conversion rule left with
      | rewritten -> Kernel.alpha_equal (Syntax.right_side (conclusion rewritten)) right
      | exception Refusal.Refused _ -> false)
    (List.concat_map Rewrite.make_rewrites facts)
