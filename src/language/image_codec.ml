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

(* A writer records bytes for an image, or the canonical stream an
   interface digest is taken of: there a range of the theory's own source is
   recorded relative to its anchor, and a shared value in full each time, so
   that neither where the theory's commands stand nor how a check shared its
   values changes the stream. *)
type mode = Encoding | Digesting of { anchors : Command_anchors.t }

type writer = {
  mode : mode;
  source : Source.t;
  imported : Source.t -> (Theory_name.t * Command_anchors.t) option;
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

let make_writer mode ~source ?(imported = fun _ -> None) () = {
  mode; source; imported; embedded = Hashtbl.create 8; payload = Buffer.create 65536;
  theorems = Theorems.create 1024; theorem_list = []; theorem_count = 0;
  terms = Terms.create 1024; term_list = []; term_count = 0;
  types = Hashtbl.create 256; type_list = []; type_count = 0 }

let writer = make_writer Encoding

let encoding writer = match writer.mode with Encoding -> true | Digesting _ -> false

let digest_writer ~anchors = make_writer (Digesting {anchors})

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

(* A range by the anchor of the command its start lies in: the anchor's key,
   then each end as {!Command_anchors.position} counts it. *)
let anchored writer anchors (range : Source.range) =
  let anchor = Command_anchors.at anchors range.start in
  let position at =
    let tag, distance = Command_anchors.code (Command_anchors.position anchor at) in
    int writer tag; int writer distance in
  string writer anchor.key; position range.start; position range.stop

(* A range in the theory's source, in an import identified by theory name
   and anchored by its command, or in a generated source whose text is
   recorded at its first use. The image key binds the theory's own text,
   and each import by name, so a range of an import is found again by its
   command in whichever source the import has when the image is read.
   Generated sources can share one URI even when their texts differ, so
   each is recorded by its snapshot identity. *)
let range writer (range : Source.range) =
  let source = range.source in
  if source == writer.source || Source.identity source = Source.identity writer.source then
    match writer.mode with
    | Digesting {anchors} -> int writer 0; anchored writer anchors range
    | Encoding -> int writer 0; int writer range.start; int writer range.stop
  else
    match writer.imported source with
    | Some (name, anchors) -> int writer 4; string writer (Theory_name.to_string name); anchored writer anchors range
    | None ->
        (match Hashtbl.find_opt writer.embedded (Source.identity source) with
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
  | Some (_, index) when encoding writer -> int writer 1; int writer index
  | Some _ -> int writer 0; item writer value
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

(* The kernel's encoding records each type and term once for each
   structure, by an entry naming its parts, and each declaration by its name
   and fingerprint ({!Kernel.Image.encode}), so its bytes depend on neither
   stamps nor sharing: the digest is of the payload and those bytes. *)
let digest writer ~origin signature =
  if encoding writer then invalid_arg "Image_codec.digest: a writer of bytes";
  let kernel = Kernel.Image.encode ~origin ~types:(List.rev writer.type_list) ~terms:(List.rev writer.term_list)
      signature (List.rev writer.theorem_list) in
  let stream = Buffer.create (Buffer.length writer.payload + String.length kernel + 64) in
  let field text = Buffer.add_string stream (string_of_int (String.length text)); Buffer.add_char stream ':';
    Buffer.add_string stream text in
  field "graded-theory-interface";
  field (Buffer.contents writer.payload);
  field kernel;
  Digest.BLAKE256.string (Buffer.contents stream)

(* {1 Reading} *)

type reader = {
  authority : Kernel.Image.authority;
  read_source : Source.t;
  imported_theory : Theory_name.t -> (Source.t * Command_anchors.t) option;
  made : Source.t Dynarray.t;
  image : Kernel.Image.t;
  encoded : string;
  retained : Kernel.Image.t Weak.t;
  read_signature : Kernel.signature;
  stages : Kernel.signature array;
  bytes : string;
  position : int ref;
  built_theorems : Kernel.thm option array;
  built_terms : Kernel.term option array;
  built_types : Kernel.simple_type option array;
  lock : Mutex.t;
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

type kernel = { decoded : Kernel.Image.t; encoded : string }

let decoded kernel = kernel.decoded

let kernel bytes =
  let position = ref 0 in
  let length = integer bytes position in
  if length > String.length bytes - !position then malformed "payload";
  let payload = String.sub bytes !position length in
  let encoded = String.sub bytes (!position + length) (String.length bytes - !position - length) in
  match Kernel.Image.decode encoded with
  | decoded -> {decoded; encoded}, payload
  | exception Kernel.Refused {reason; _} -> malformed ("kernel image: " ^ reason)

let reader ~authority ~source ?(imported_theory = fun _ -> None) {decoded = image; encoded} stages payload =
  let retained = Weak.create 1 in
  Weak.set retained 0 (Some image);
  {
  authority; stages; read_source = source; imported_theory; made = Dynarray.create (); image; encoded; retained;
  read_signature = stages.(Array.length stages - 1); bytes = payload; position = ref 0;
  built_theorems = Array.make (Kernel.Image.size image) None;
  built_terms = Array.make (Kernel.Image.terms image) None;
  built_types = Array.make (Kernel.Image.types image) None; lock = Mutex.create () }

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
  let within source start stop =
    match Source.range source start stop with
    | range -> range
    | exception Invalid_argument _ -> malformed "source range" in
  let at source = let start = read_int reader in within source start (read_int reader) in
  match read_int reader with
  | 0 -> at reader.read_source
  | 2 ->
      let uri = read_string reader in
      let version = read_int reader in
      let source = match Source.make ~uri ~version (read_string reader) with
        | source -> source
        | exception (Refusal.Refused _ | Invalid_argument _) -> malformed "recorded source" in
      Dynarray.add_last reader.made source;
      at source
  | 3 ->
      let index = read_int reader in
      if index >= Dynarray.length reader.made then malformed "recorded source reference";
      at (Dynarray.get reader.made index)
  | 4 ->
      let name = read_string reader in
      let key = read_string reader in
      let position () =
        let tag = read_int reader in
        match Command_anchors.of_code (tag, read_int reader) with
        | Some position -> position
        | None -> malformed "anchored position" in
      let start = position () in
      let stop = position () in
      let source, anchors = match Option.bind (Theory_name.of_string_opt name) reader.imported_theory with
        | Some imported -> imported
        | None -> malformed ("source range in theory " ^ name ^ ", which is not imported") in
      (match Command_anchors.find anchors key with
       | Some anchor -> within source (Command_anchors.resolve anchor start) (Command_anchors.resolve anchor stop)
       | None -> malformed ("source range in a command theory " ^ name ^ " no longer has"))
  | _ -> malformed "source range"

let built cache count make reader =
  let index = read_int reader in
  if index >= count then malformed "kernel reference";
  match cache.(index) with
  | Some value -> value
  | None -> let value = make index in cache.(index) <- Some value; value

let read_thm reader =
  built reader.built_theorems (Array.length reader.built_theorems)
    (Kernel.Image.theorem reader.authority reader.read_signature reader.image) reader

let read_thm_deferred reader =
  let index = read_int reader in
  if index >= Array.length reader.built_theorems then malformed "kernel reference";
  let {authority; read_signature; encoded; retained; built_theorems; lock; _} = reader in
  fun () -> Mutex.protect lock (fun () -> match built_theorems.(index) with
      | Some theorem -> theorem
      | None ->
          (* Once the reader has gone, its decoded image may have been
             collected: the bytes it was decoded from decode alike. *)
          let image = match Weak.get retained 0 with
            | Some image -> image
            | None -> let image = Kernel.Image.decode encoded in Weak.set retained 0 (Some image); image in
          let theorem = Kernel.Image.theorem authority read_signature image index in
          built_theorems.(index) <- Some theorem;
          theorem)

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
