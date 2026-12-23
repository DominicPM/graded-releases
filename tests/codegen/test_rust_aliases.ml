(** Callable fields of the same name and type in datatypes of one module share
    one alias, where each had its own numbered copy. *)
open Graded
open Graded_codegen
open Check

let destination ?(modules = []) name = {Layout.file = "lib.rs"; modules; name; visibility = Layout.Public}

let predicate = Rust_ir.Callable ([Rust_ir.Parameter "T"], Rust_ir.Tuple [])
let measure = Rust_ir.Callable ([predicate], Rust_ir.Named ("Natural", []))
let test = Rust_ir.Callable ([Rust_ir.Callable ([Rust_ir.Parameter "T"], Rust_ir.Named ("bool", []))], Rust_ir.Named ("Natural", []))

(* A record of one callable field named [selector]. *)
let record ?modules name selector field =
  {Rust_ir.name; parameters = ["T"]; copy = false; debug = false; ordered = false; equated = false; tuple = false;
   alias = None; record_fields = None; selectors = [selector]; lazy_layer = None; field_documentation = [None];
   constructors = [(name, [field], None)]; destination = destination ?modules name; phantom = None; linked = false;
   documentation = None}

(* A definition that writes the field's type, at [u8], within a tuple beside the datatype. *)
let definition ~modules owner field =
  let u8 = Rust_ir.Named ("u8", []) in
  let at_u8 = function
    | Rust_ir.Callable ([Rust_ir.Callable ([_], result)], answer) -> Rust_ir.Callable ([Rust_ir.Callable ([u8], result)], answer)
    | other -> other in
  {Rust_ir.destination = destination ~modules ("use_" ^ owner); constant = false; parameters = []; generics = [];
   clone_variables = Rust_ir.Names.empty; static_variables = Rust_ir.Names.empty;
   result = Rust_ir.Tuple [Rust_ir.Tuple [at_u8 field]; Rust_ir.Named (owner, [u8])];
   callables = []; conversions = []; body = Rust_ir.List_empty; documentation = None}

let aliases datatypes =
  let definitions = List.map (fun (datatype : Rust_ir.datatype) ->
      let _, fields, _ = List.hd datatype.constructors in
      definition ~modules:datatype.destination.modules datatype.name (List.hd fields)) datatypes in
  let names = Rust_aliases.name ~control:(Search_control.resolve None) ~reserved:[] datatypes definitions in
  List.map (fun ((destination : Layout.destination), _, _) -> destination.name) names.field_aliases

let () =
  run "datatypes of one module whose callable fields agree share an alias" (fun () ->
      check "the second field reuses the first's alias"
        (aliases [record "Narrow" "exponent_width" measure; record "Wide" "exponent_width" measure] = ["ExponentWidth"]));
  run "fields of the same name and different types keep their own aliases" (fun () ->
      check "each type is named, the later one numbered"
        (List.sort String.compare (aliases [record "Narrow" "exponent_width" measure;
                                            record "Wide" "exponent_width" test]) = ["ExponentWidth"; "ExponentWidth1"]));
  run "fields in different modules are not shared" (fun () ->
      check "each module declares its own alias"
        (List.length (aliases [record ~modules:["left"] "Narrow" "exponent_width" measure;
                               record ~modules:["right"] "Wide" "exponent_width" measure]) = 2));
  finish ()
