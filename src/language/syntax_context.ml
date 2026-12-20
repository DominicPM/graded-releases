[@@@warning "+4"]

(** An immutable environment for elaborating mathematical syntax. *)
type t = {
  signature : Kernel.signature;
  notation : Notation.t;
  datatypes : Datatype_registry.state;
  codata : Codata_registry.state;
  views : Codata_view.state;
  classes : Class_registry.state;
  aliases : Term_alias.t;
  type_aliases : Type_alias.t;
  patterns : Pattern_alias.t;
  type_defaults : Type_default.t;
  derivations : Derivation_registry.state;
}

let empty = { signature = Kernel.Signature.initial; notation = Notation.empty; codata = Codata_registry.empty; views = Codata_view.empty;
  datatypes = Datatype_registry.empty; classes = Class_registry.empty; aliases = Term_alias.empty; patterns = Pattern_alias.empty; type_aliases = Type_alias.empty;
  type_defaults = Type_default.empty; derivations = Derivation_registry.empty }

let is_constructor context name =
  Datatype_registry.is_constructor context.datatypes name
  || Option.is_some (Codata_view.of_constructor context.views (Ident.of_string name))

let constructor_arity context name =
  match Codata_view.of_constructor context.views (Ident.of_string name) with
  | Some view -> List.assoc name (List.combine (Codata_view.constructor_names view) view.arities)
  | None ->
      let datatype = Datatype_registry.datatype_of_constructor context.datatypes (Ident.of_string name) in
      List.length
        (List.find (fun (constructor : Datatype_registry.constructor) -> Ident.to_string constructor.name = name)
           datatype.constructors).arguments
