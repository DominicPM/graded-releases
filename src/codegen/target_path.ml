[@@@warning "+4"]

type language = Rust | Ocaml
type namespace = Type | Value | Module
type path = {namespace : namespace; segments : string list}
module Names = Set.Make (struct type t = namespace * string let compare = compare end)
module Imports = Map.Make (String)
type scope = {language : language; declared : Names.t;
              imports : string list Imports.t ref (* short name to its imported path *)}

let path namespace segments =
  if segments = [] || List.exists (( = ) "") segments then invalid_arg "Target_path.path: empty segment";
  {namespace; segments}
let segments path = path.segments
let scope language ~declared = {language; declared = Names.of_list declared; imports = ref Imports.empty}
let without scope name = {scope with declared = Names.remove name scope.declared}

(* The Rust standard prelude, which every edition in use brings into scope. *)
let rust_primitives = ["bool"; "char"; "str"; "u8"; "u16"; "u32"; "u64"; "u128"; "usize";
                       "i8"; "i16"; "i32"; "i64"; "i128"; "isize"; "f32"; "f64"]
let rust_prelude namespace segments =
  let library root = root = "std" || root = "core" || root = "alloc" in
  (* Only a primitive standard type is canonical. *)
  match namespace, segments with
  | Type, [root; "primitive"; name] when (root = "std" || root = "core") && List.mem name rust_primitives -> Some name
  | Type, [root; "boxed"; "Box"] when library root -> Some "Box"
  | Type, [root; "option"; "Option"] when library root -> Some "Option"
  | Type, [root; "result"; "Result"] when library root -> Some "Result"
  | Type, [root; "vec"; "Vec"] when library root -> Some "Vec"
  | Type, [root; "string"; "String"] when library root -> Some "String"
  | Type, [root; "clone"; "Clone"] when library root -> Some "Clone"
  | Type, [root; "marker"; "Copy"] when library root -> Some "Copy"
  | Type, [root; "ops"; ("Fn" | "FnMut" | "FnOnce" as name)] when library root -> Some name
  | Value, [root; "option"; "Option"; ("Some" | "None" as name)] when library root -> Some name
  | Value, [root; "result"; "Result"; ("Ok" | "Err" as name)] when library root -> Some name
  | (Type | Value | Module), _ -> None

(* OCaml's predefined types, which [Stdlib]'s modules name as [M.t]. *)
let ocaml_predefined = function
  | ["Stdlib"; "Bool"; "t"] -> Some "bool" | ["Stdlib"; "Int"; "t"] -> Some "int"
  | ["Stdlib"; "Int32"; "t"] -> Some "int32" | ["Stdlib"; "Int64"; "t"] -> Some "int64"
  | ["Stdlib"; "String"; "t"] -> Some "string" | ["Stdlib"; "Unit"; "t"] -> Some "unit"
  | ["Stdlib"; "Char"; "t"] -> Some "char" | ["Stdlib"; "Option"; "t"] -> Some "option"
  | ["Stdlib"; "List"; "t"] -> Some "list"
  | _ -> None

let last segments = Graded.Internal_error.nth segments (List.length segments - 1)
let free scope namespace name = not (Names.mem (namespace, name) scope.declared)

(* Import [segments] under its last segment, unless a generated name or
   another import already takes that name. *)
let import scope namespace segments =
  let name = last segments in
  match Imports.find_opt name !(scope.imports) with
  | Some imported -> if imported = segments then Some name else None
  | None ->
      if free scope namespace name && (namespace <> Type || free scope Value name) then begin
        scope.imports := Imports.add name segments !(scope.imports); Some name
      end else None

let upper name = Char.uppercase_ascii name.[0] = name.[0] && Char.lowercase_ascii name.[0] <> name.[0]
let absolute_of = function
  | "crate" :: _ as segments -> String.concat "::" segments
  | segments -> "::" ^ String.concat "::" segments
let rec rust scope {namespace; segments} =
  let absolute () = absolute_of segments in
  match rust_prelude namespace segments with
  | Some name when free scope namespace name -> name
  | _ ->
      match namespace, segments with
      | _, [_] -> absolute ()
      (* A function at the root of another crate, such as a runtime
         operation, is imported and called by its own name; failing that, it
         is reached through the crate, which is always in scope. *)
      | Value, [root; name] when root <> "crate" && not (upper name) ->
          (match import scope Value segments with
           | Some name -> name
           | None -> if free scope Module root then String.concat "::" segments else absolute ())
      | Value, [root; _] when free scope Module root -> String.concat "::" segments
      (* A value is reached through its parent: a function through its
         module, an associated item through its type or trait. *)
      | Value, _ ->
          let parent = List.rev (Graded.Internal_error.tail (List.rev segments)) in
          (* Rust names types and traits in upper camel case, modules in snake case. *)
          let owner = if upper (last parent) then Type else Module in
          if owner = Module && upper (last segments) then
            (* A struct's own constructor: importing the struct brings in both. *)
            (match import scope Type segments with Some name -> name | None -> absolute ())
          else
            let spelt = rust scope {namespace = owner; segments = parent} in
            if spelt = absolute_of parent then absolute () else spelt ^ "::" ^ last segments
      | Type, _ -> (match import scope Type segments with Some name -> name | None -> absolute ())
      (* A module whose name is taken is reached through its own parent. *)
      | Module, _ ->
          match import scope Module segments with
          | Some name -> name
          | None ->
              let parent = List.rev (Graded.Internal_error.tail (List.rev segments)) in
              let spelt = rust scope {namespace = Module; segments = parent} in
              if spelt = absolute_of parent then absolute () else spelt ^ "::" ^ last segments

let ocaml scope {namespace; segments} =
  match ocaml_predefined segments with
  | Some name when namespace = Type && free scope Type name -> name
  | _ ->
      match segments with
      | "Stdlib" :: [name] when free scope namespace name -> name
      | "Stdlib" :: (owner :: _ :: _ as rest) when free scope Module owner -> String.concat "." rest
      | _ -> String.concat "." segments

let render scope path = match scope.language with Rust -> rust scope path | Ocaml -> ocaml scope path

(* rustfmt orders [use] declarations segment by segment, a path before its
   extensions, with the crate's own paths first. *)
let imports scope =
  let key segments = List.map (fun segment -> (segment <> "crate", segment)) segments in
  Imports.bindings !(scope.imports) |> List.map snd
  |> List.sort_uniq (fun left right -> compare (key left) (key right))
  |> List.map (fun segments -> "use " ^ String.concat "::" segments ^ ";")
