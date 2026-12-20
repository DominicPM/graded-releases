[@@@warning "+4"]

open Graded
open Kernel
open Rust_ir

type naming = {
  requested : string Locals.t;
  locals : local Locals.t ref;
  used : Names.t ref;
  synthetic : int ref;
  destructured : (int * int, local) Hashtbl.t;
}

type ownership = {
  clone_variables : Names.t ref;
  static_variables : Names.t ref;
  forced_repeated : bool Locals.t ref;
  escaping_callbacks : unit Locals.t ref;
  clone_callbacks : unit Locals.t ref;
}

type callbacks = {
  lending : (int, int list) Hashtbl.t;
  fixed : (int, int list) Hashtbl.t;
  found_lending : bool ref;
  reference_parameters : local list ref;
}

type calls = {
  callees : (string, term) Hashtbl.t;
  common : (Functional_ir.expression * local) list ref;
}

type signature = {
  code : Functional_ir.t;
  generics : (string * string) list;
  destination : Layout.destination;
  parameters : local list;
  callable_names : string Locals.t;
  shared : unit Locals.t;
  unsigned_parameter : simple_type option;
}

type t = {
  signature : signature;
  naming : naming;
  ownership : ownership;
  callbacks : callbacks;
  calls : calls;
}

let naming ~requested ~used =
  {requested; locals = ref Locals.empty; used = ref used; synthetic = ref (-1); destructured = Hashtbl.create 4}

let ownership () =
  {clone_variables = ref Names.empty; static_variables = ref Names.empty; forced_repeated = ref Locals.empty;
   escaping_callbacks = ref Locals.empty; clone_callbacks = ref Locals.empty}

let callbacks () =
  {lending = Hashtbl.create 4; fixed = Hashtbl.create 4; found_lending = ref false; reference_parameters = ref []}

let calls () = {callees = Hashtbl.create 16; common = ref []}

let bind ~control ~valid naming ?(boxed = false) (binding : Functional_ir.binding) =
  match Locals.find_opt binding.id !(naming.locals) with
  | Some local -> local
  | None ->
      let hint = Layout.snake_case binding.name in
      let hint = if valid hint then hint else "argument" in
      let rec fresh index =
        Search_control.step control;
        let name = Layout.numbered hint index in
        if Names.mem name !(naming.used) then fresh (index + 1) else name in
      let name = match Locals.find_opt binding.id naming.requested with Some name -> name | None -> fresh 0 in
      naming.used := Names.add name !(naming.used);
      let local = {id = binding.id; name; ty = binding.ty; boxed} in
      naming.locals := Locals.add binding.id local !(naming.locals);
      local

let named_local ~control naming hint source =
  let rec choose index =
    Search_control.step control;
    let name = if index = 0 then hint else hint ^ "_" ^ string_of_int index in
    if Names.mem name !(naming.used) then choose (index + 1) else name in
  let name = choose 0 in
  naming.used := Names.add name !(naming.used);
  let local = {id = !(naming.synthetic); name; ty = source; boxed = false} in
  decr naming.synthetic;
  naming.locals := Locals.add local.id local !(naming.locals);
  local

let shared_callback definition (local : local) = Locals.mem local.id definition.signature.shared

let store_callback definition (local : local) =
  let {fixed; _} = definition.callbacks in
  if Option.value ~default:[] (Hashtbl.find_opt fixed local.id) <> [] then
    Native_lowering.refuse Problem.FunctionalHigherOrder
      "a Rust stored callback is passed on to a callee receiving different arguments by reference";
  Hashtbl.replace fixed local.id []

let rec bound_instance definition = function
  | Parameter name when not (List.exists (fun (_, bound) -> String.equal bound name) definition.signature.generics) -> Tuple []
  | Parameter _ as kind -> kind
  | Named (name, types) -> Named (name, List.map (bound_instance definition) types)
  | Tuple types -> Tuple (List.map (bound_instance definition) types)
  | Boxed kind -> Boxed (bound_instance definition kind)
  | Shared kind -> Shared (bound_instance definition kind)
  | Slice kind -> Slice (bound_instance definition kind)
  | Callable (arguments, result) -> Callable (List.map (bound_instance definition) arguments, bound_instance definition result)
  | Opaque (arguments, result) -> Opaque (List.map (bound_instance definition) arguments, bound_instance definition result)
