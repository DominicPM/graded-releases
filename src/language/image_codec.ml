[@@@warning "+4"]

(** The byte encoding of a theory image's payload; see the interface. *)

exception Unsupported of string

exception Malformed of string

let unsupported reason = raise (Unsupported reason)

let malformed what = raise (Malformed ("theory image: malformed " ^ what))

(* {1 Writing} *)

(* Theorems and terms are told apart as the kernel image records them, not
   by physical identity, so that the payload is the same however a check
   happened to share them. *)
module Theorems = Hashtbl.Make (struct
  type t = Kernel.thm
  let equal = Kernel.Image.recorded_alike
  let hash theorem = Kernel.term_hash (Kernel.conclusion theorem)
end)

module Terms = Hashtbl.Make (struct
  type t = Kernel.term
  let equal = Kernel.term_equal
  let hash = Kernel.term_hash
end)

(* Types are small; they are told apart structurally, by name. *)
let rec type_key buffer = function
  | Kernel.Type_variable name -> Buffer.add_char buffer 'v'; Buffer.add_string buffer name; Buffer.add_char buffer ';'
  | Type_application (symbol, args, _) ->
      Buffer.add_char buffer 'a'; Buffer.add_string buffer symbol.name;
      Buffer.add_char buffer '('; List.iter (type_key buffer) args; Buffer.add_char buffer ')'

type writer = {
  source : Source.t;
  imported : Source.t -> Theory_name.t option;
  embedded : (int, int) Hashtbl.t;
  payload : Buffer.t;
  theorems : int Theorems.t;
  mutable theorem_list : Kernel.thm list;
  mutable theorem_count : int;
  terms : int Terms.t;
  mutable term_list : Kernel.term list;
  mutable term_count : int;
  types : (string, int) Hashtbl.t;
  mutable type_list : Kernel.simple_type list;
  mutable type_count : int;
}

let writer ~source ?(imported = fun _ -> None) () = {
  source; imported; embedded = Hashtbl.create 8; payload = Buffer.create 65536;
  theorems = Theorems.create 1024; theorem_list = []; theorem_count = 0;
  terms = Terms.create 1024; term_list = []; term_count = 0;
  types = Hashtbl.create 256; type_list = []; type_count = 0 }

let int writer n =
  if n < 0 then invalid_arg "Image_codec.int: negative";
  let rec go n =
    if n < 0x80 then Buffer.add_char writer.payload (Char.unsafe_chr n)
    else (Buffer.add_char writer.payload (Char.unsafe_chr (n land 0x7f lor 0x80)); go (n lsr 7)) in
  go n

let signed writer n = if n >= 0 then int writer (2 * n) else int writer (-2 * n - 1)
let bool writer b = int writer (if b then 1 else 0)
let string writer text = int writer (String.length text); Buffer.add_string writer.payload text
let ident writer name = string writer (Ident.to_string name)
let list item writer items = int writer (List.length items); List.iter (item writer) items
let option item writer = function None -> int writer 0 | Some value -> int writer 1; item writer value
let pair left right writer (a, b) = left writer a; right writer b

(* A range in the theory's source, in an import identified by theory name,
   or in a generated source whose text is recorded at its first use. The
   image key binds the text and name of each import independently of its
   location. Generated sources can share one URI even when their texts
   differ, so each is recorded by its snapshot identity. *)
let range writer (range : Source.range) =
  let source = range.source in
  (if source == writer.source || Source.identity source = Source.identity writer.source then int writer 0
   else match writer.imported source with
     | Some name -> int writer 4; string writer (Theory_name.to_string name)
     | None ->
         match Hashtbl.find_opt writer.embedded (Source.identity source) with
         | Some index -> int writer 3; int writer index
         | None ->
             Hashtbl.replace writer.embedded (Source.identity source) (Hashtbl.length writer.embedded);
             int writer 2; string writer (Source.uri source); int writer (Source.version source); string writer (Source.text source));
  int writer range.start; int writer range.stop

let thm writer theorem =
  int writer (match Theorems.find_opt writer.theorems theorem with
      | Some index -> index
      | None ->
          let index = writer.theorem_count in
          Theorems.add writer.theorems theorem index;
          writer.theorem_list <- theorem :: writer.theorem_list;
          writer.theorem_count <- index + 1;
          index)

let term writer tm =
  int writer (match Terms.find_opt writer.terms tm with
      | Some index -> index
      | None ->
          let index = writer.term_count in
          Terms.add writer.terms tm index;
          writer.term_list <- tm :: writer.term_list;
          writer.term_count <- index + 1;
          index)

let type_ writer ty =
  let buffer = Buffer.create 32 in
  type_key buffer ty;
  let key = Buffer.contents buffer in
  int writer (match Hashtbl.find_opt writer.types key with
      | Some index -> index
      | None ->
          let index = writer.type_count in
          Hashtbl.add writer.types key index;
          writer.type_list <- ty :: writer.type_list;
          writer.type_count <- index + 1;
          index)

type 'a table = { hash : 'a -> int; entries : (int, ('a * int) list) Hashtbl.t; mutable count : int }

let table ~hash = {hash; entries = Hashtbl.create 256; count = 0}

let shared table item writer value =
  let key = table.hash value in
  let bucket = Option.value ~default:[] (Hashtbl.find_opt table.entries key) in
  match List.find_opt (fun (seen, _) -> seen == value) bucket with
  | Some (_, index) -> int writer 1; int writer index
  | None ->
      let index = table.count in
      table.count <- index + 1;
      Hashtbl.replace table.entries key ((value, index) :: bucket);
      int writer 0;
      item writer value

let contents writer ~origin signature =
  let kernel = Kernel.Image.encode ~origin ~types:(List.rev writer.type_list) ~terms:(List.rev writer.term_list)
      signature (List.rev writer.theorem_list) in
  let output = Buffer.create (Buffer.length writer.payload + String.length kernel + 16) in
  let length = Buffer.length writer.payload in
  let rec go n =
    if n < 0x80 then Buffer.add_char output (Char.unsafe_chr n)
    else (Buffer.add_char output (Char.unsafe_chr (n land 0x7f lor 0x80)); go (n lsr 7)) in
  go length;
  Buffer.add_buffer output writer.payload;
  Buffer.add_string output kernel;
  Buffer.contents output

(* {1 Reading} *)

type reader = {
  authority : Kernel.Image.authority;
  read_source : Source.t;
  imported_uri : string -> Source.t option;
  imported_theory : Theory_name.t -> Source.t option;
  made : Source.t Dynarray.t;
  image : Kernel.Image.t;
  read_signature : Kernel.signature;
  stages : Kernel.signature array;
  bytes : string;
  position : int ref;
  built_theorems : Kernel.thm option array;
  built_terms : Kernel.term option array;
  built_types : Kernel.simple_type option array;
}

(* The ninth byte reaches the sign bit, which no written integer sets. *)
let integer bytes position =
  let rec go shift acc =
    if shift > 56 || !position >= String.length bytes then malformed "integer";
    let byte = Char.code bytes.[!position] in
    incr position;
    let acc = acc lor ((byte land 0x7f) lsl shift) in
    if acc < 0 then malformed "integer"
    else if byte land 0x80 = 0 then acc else go (shift + 7) acc in
  go 0 0

let kernel bytes =
  let position = ref 0 in
  let length = integer bytes position in
  if length > String.length bytes - !position then malformed "payload";
  let payload = String.sub bytes !position length in
  match Kernel.Image.decode (String.sub bytes (!position + length) (String.length bytes - !position - length)) with
  | image -> image, payload
  | exception Kernel.Refused reason -> malformed ("kernel image: " ^ reason)

let reader ~authority ~source ?(imported_uri = fun _ -> None) ?(imported_theory = fun _ -> None)
    image stages payload = {
  authority; stages; read_source = source; imported_uri; imported_theory; made = Dynarray.create (); image;
  read_signature = stages.(Array.length stages - 1); bytes = payload; position = ref 0;
  built_theorems = Array.make (Kernel.Image.size image) None;
  built_terms = Array.make (Kernel.Image.terms image) None;
  built_types = Array.make (Kernel.Image.types image) None }

let read_int reader = integer reader.bytes reader.position

let read_signed reader = let n = read_int reader in if n land 1 = 0 then n / 2 else - (n + 1) / 2

let read_bool reader = match read_int reader with 0 -> false | 1 -> true | _ -> malformed "boolean"

let read_string reader =
  let length = read_int reader in
  if length > String.length reader.bytes - !(reader.position) then malformed "string";
  let text = String.sub reader.bytes !(reader.position) length in
  reader.position := !(reader.position) + length;
  text

let read_ident reader =
  match Ident.of_string_opt (read_string reader) with
  | Some name -> name
  | None -> malformed "name"

let read_list item reader =
  let count = read_int reader in
  if count > String.length reader.bytes - !(reader.position) then malformed "list";
  List.init count (fun _ -> item reader)

let read_option item reader = match read_int reader with
  | 0 -> None
  | 1 -> Some (item reader)
  | _ -> malformed "option"

let read_pair left right reader = let a = left reader in let b = right reader in a, b

let read_range reader =
  let source = match read_int reader with
    | 0 -> reader.read_source
    | 1 -> (let uri = read_string reader in
            match reader.imported_uri uri with
            | Some source -> source
            | None -> malformed ("source range in " ^ uri ^ ", which is not imported"))
    | 2 ->
        let uri = read_string reader in
        let version = read_int reader in
        let source = match Source.make ~uri ~version (read_string reader) with
          | source -> source
          | exception (Invalid_argument _ | Failure _) -> malformed "recorded source" in
        Dynarray.add_last reader.made source;
        source
    | 3 ->
        let index = read_int reader in
        if index >= Dynarray.length reader.made then malformed "recorded source reference";
        Dynarray.get reader.made index
    | 4 ->
        let name = read_string reader in
        (match Option.bind (Theory_name.of_string_opt name) reader.imported_theory with
         | Some source -> source
         | None -> malformed ("source range in theory " ^ name ^ ", which is not imported"))
    | _ -> malformed "source range" in
  let start = read_int reader in
  let stop = read_int reader in
  match Source.range source start stop with
  | range -> range
  | exception (Invalid_argument _ | Failure _) -> malformed "source range"

let built cache count make reader =
  let index = read_int reader in
  if index >= count then malformed "kernel reference";
  match cache.(index) with
  | Some value -> value
  | None -> let value = make index in cache.(index) <- Some value; value

let read_thm reader =
  built reader.built_theorems (Array.length reader.built_theorems)
    (Kernel.Image.theorem reader.authority reader.read_signature reader.image) reader

let read_term reader =
  built reader.built_terms (Array.length reader.built_terms) (Kernel.Image.term reader.read_signature reader.image) reader

let read_type reader =
  built reader.built_types (Array.length reader.built_types) (Kernel.Image.type_ reader.read_signature reader.image) reader

type 'a read_table = 'a Dynarray.t

let read_table () = Dynarray.create ()

let read_shared values item reader =
  match read_int reader with
  | 0 ->
      let value = item reader in
      Dynarray.add_last values value;
      value
  | 1 ->
      let index = read_int reader in
      if index >= Dynarray.length values then malformed "shared reference";
      Dynarray.get values index
  | _ -> malformed "shared value"

let signature reader = reader.read_signature

let skip_rest reader = reader.position := String.length reader.bytes

let stage reader index =
  if index < 0 || index >= Array.length reader.stages then malformed "declaration stage";
  reader.stages.(index)

(* The number of the image's declarations a signature has made beyond the
   image's origin: its stage. *)
let declared ~origin signature =
  let constants, types = Kernel.Signature.declared_since ~origin signature in
  List.length constants + List.length types

let finish reader = if !(reader.position) <> String.length reader.bytes then malformed "payload: bytes remain"
