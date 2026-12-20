[@@@warning "+4"]

module J = Graded_wire.Json
module type S = sig
  type settings
  val id : string
  val profiles : Compatibility.t list
  val toolchain : Toolchain.driver
  val settings : profile:Compatibility.t -> (string * J.t) list -> (settings, Problem.t list) result
  val requirements : profile:Compatibility.t -> Graded.Code_registry.entry -> string list
  val reserved : string list
  val unsigned_capacity : profile:Compatibility.t -> storage_bits:int -> int option
  val document : settings -> linker:Doc_ir.linker -> Doc_ir.t -> Doc_ir.rendering
  val generator : (module Generator.S with type settings = settings) option
end
module Names = Map.Make (String)
type t = {backends : (module S) Names.t; profiles : Compatibility.t Names.t}
let empty = {backends = Names.empty; profiles = Names.empty}
let register registry ((module B : S) as backend) =
  if String.equal B.id "" || Names.mem B.id registry.backends then invalid_arg ("duplicate or empty backend " ^ B.id);
  if not (String.equal (Toolchain.backend B.toolchain) B.id) then invalid_arg "toolchain belongs to another backend";
  let profiles = List.fold_left (fun profiles profile ->
      if not (String.equal profile.Compatibility.backend B.id) then invalid_arg "profile belongs to another backend";
      if Names.mem profile.id profiles then invalid_arg ("duplicate profile " ^ profile.id);
      Names.add profile.id profile profiles) registry.profiles B.profiles in
  {backends = Names.add B.id backend registry.backends; profiles}
let find registry name = Names.find_opt name registry.backends
let profile registry name = Names.find_opt name registry.profiles
let names registry = List.map fst (Names.bindings registry.backends)

module Ocaml = struct
  type settings = Ocaml_backend.settings
  let id = "ocaml"
  let profiles = [Compatibility.ocaml]
  let toolchain = Toolchain.ocaml
  let settings ~profile options =
    if List.mem profile profiles then Ocaml_backend.settings options else
      Error [Problem.make Problem.Profile "OCaml backend received an unsupported compatibility profile"]
  let requirements ~profile:_ _ = ["algebraic-data"; "polymorphism"]
  let reserved = Ocaml_backend.reserved
  let unsigned_capacity ~profile ~storage_bits =
    if List.mem profile profiles then Ocaml_word.capacity ~storage_bits else None
  let document _ ~linker document = Doc_ir.odoc ~linker document
  let generator = Some (module Ocaml_functional : Generator.S with type settings = settings)
end
module Rust = struct
  type settings = Rust_backend.settings
  let id = "rust"
  let profiles = [Compatibility.rust]
  let toolchain = Toolchain.rust
  let settings ~profile options =
    if List.mem profile profiles then Rust_backend.settings options else
      Error [Problem.make Problem.Profile "Rust backend received an unsupported compatibility profile"]
  let requirements ~profile:_ _ = ["algebraic-data"; "generics"]
  let reserved = Rust_backend.reserved
  let unsigned_capacity ~profile ~storage_bits =
    if List.mem profile profiles then Rust_word.capacity ~storage_bits else None
  let document _ ~linker document = Doc_ir.markdown ~target_language:"rust" ~linker document
  let generator = Some (module Rust_functional : Generator.S with type settings = settings)
end
let defaults = register (register empty (module Ocaml)) (module Rust)
