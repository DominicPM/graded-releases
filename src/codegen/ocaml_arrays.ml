[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering

type t = {
  native : bool;
  ownership : Functional_ownership.t option;
  in_place : bool;
  owning : bool;
  slot : string list option;
}

let native_array context source = match Datatype_layout.find (datatype_layout context) source with
  | Some {binding = {representation = Some (Native_array _); _}; _} -> true
  | Some {binding = {representation = Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _
                                            | Native_list _) | None; _}; _}
  | None -> false

let create context eliminations ~persistent ~natural ~runtime_order =
  let control = control context and input = input context in
  let native = List.exists (fun (group : Datatype_layout.group) -> match group.binding.representation with
      | Some (Native_array _) -> true
      | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _ | Native_list _) | None -> false)
      (Datatype_layout.groups (datatype_layout context)) in
  let ownership = if persistent || not native then None
    else Some (Functional_ownership.analyse ~control ~array:(native_array context) ~carrier:(carrier context)
                 ~external_:(fun constant -> Option.is_some (Mapping.operation input.mappings constant))
                 ~matched:(fun head arguments -> Option.map (fun (handlers, scrutinee, constructors) ->
                     {Functional_ownership.handlers; scrutinee; constructors})
                     (Ocaml_eliminations.eliminated eliminations head arguments))
                 input.source runtime_order) in
  let in_place = Option.fold ~none:false ~some:Functional_ownership.in_place ownership in
  let takes_arguments root = match type_of root with
    | Type_application (symbol, [_; _], _) -> symbol_equal symbol Syntax.function_symbol
    | Type_application _ | Type_variable _ -> false in
  let owning = not in_place && List.exists takes_arguments input.source.roots in
  let slot = Option.bind natural (fun model -> Natural_model.path model Natural_model.Slot) in
  {native; ownership; in_place; owning; slot}

let native arrays = arrays.native
let ownership arrays = arrays.ownership
let copies arrays = Option.fold ~none:[] ~some:Functional_ownership.copies arrays.ownership
let in_place arrays = arrays.in_place
let owning arrays = arrays.owning
let representation arrays = if arrays.in_place then Ocaml_array.Linear else Ocaml_array.Persistent
let path arrays name = Ocaml_array.path (representation arrays) name
let slot arrays = arrays.slot

let owned_site decide arrays (site : Functional_ir.expression) =
  arrays.owning && Option.fold ~none:false ~some:(fun analysis -> decide analysis site) arrays.ownership

let owns = owned_site Functional_ownership.owns
let claims = owned_site Functional_ownership.claims

let reads arrays = Option.map (fun _ -> path arrays "get", path arrays "within", path arrays "entry", path arrays "entry_or")
    arrays.slot

let renewed arrays constant = arrays.in_place && Option.fold ~none:false ~some:(fun analysis ->
    Functional_ownership.holds analysis (type_of constant)) arrays.ownership
