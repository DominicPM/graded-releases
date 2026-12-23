[@@@warning "+4"]

(** Theory-root catalogue and tag inputs; see the interface. *)
module J = Graded_wire.Json

type watched = { written : string; maximum : int; canonical : string option; digest : string option }
type t = { source : string; catalogue : Catalogue.area list; tags : Tag_registry.t; watched : watched list }

let fail path message = Publication_error.fail (path ^ ": " ^ message)
let digest text = Digest.BLAKE256.to_hex (Digest.BLAKE256.string text)

let read ~maximum ~optional written =
  let exists = try ignore (Unix.lstat written); true with Unix.Unix_error (Unix.ENOENT, _, _) -> false in
  if not exists then
    if optional then {written; maximum; canonical = None; digest = None}, None
    else fail written "configured documentation metadata is missing"
  else
    let canonical = Unix.realpath written in
    let approved = Unix.lstat canonical in
    if approved.st_kind <> Unix.S_REG then fail written "documentation inputs must be regular files";
    let descriptor = Unix.openfile canonical [Unix.O_RDONLY; Unix.O_NONBLOCK; Unix.O_CLOEXEC] 0 in
    let channel = Unix.in_channel_of_descr descriptor in
    Fun.protect ~finally:(fun () -> close_in_noerr channel) (fun () ->
        let stat = Unix.fstat descriptor in
        if stat.st_kind <> Unix.S_REG || stat.st_dev <> approved.st_dev || stat.st_ino <> approved.st_ino then
          fail written "documentation input changed while opening";
        if stat.st_size > maximum then fail written "documentation input exceeds its byte allowance";
        let text = try really_input_string channel stat.st_size with End_of_file -> fail written "documentation input changed while reading" in
        (try ignore (input_char channel); fail written "documentation input changed while reading" with End_of_file -> ());
        let current = Unix.lstat canonical in
        if current.st_kind <> Unix.S_REG || current.st_dev <> stat.st_dev || current.st_ino <> stat.st_ino
           || current.st_size <> stat.st_size || current.st_mtime <> stat.st_mtime || current.st_ctime <> stat.st_ctime
           || Unix.realpath written <> canonical then fail written "documentation input changed while reading";
        {written; maximum; canonical = Some canonical; digest = Some (digest text)}, Some text)

let protected_read ~maximum ~optional path =
  try read ~maximum ~optional path with
  | Sys_error message -> fail path message
  | Unix.Unix_error (error, operation, _) -> fail path (operation ^ ": " ^ Unix.error_message error)

let select root config text =
  try
    let value = J.parse ~max_bytes:(64 * 1024) ~max_nodes:128 text in
    List.iter (fun (field, _) -> if not (List.mem field ["version"; "catalogue"]) then
        invalid_arg ("unknown documentation field " ^ field)) (J.as_object value);
    if J.field "version" J.as_integer value <> 1 then invalid_arg "unsupported documentation configuration version";
    let selected = J.field "catalogue" J.as_string value in
    if selected = "" || not (Filename.is_relative selected) || String.contains selected '\000' then
      invalid_arg "catalogue must be a nonempty relative path";
    Filename.concat root selected
  with
  | J.Error {offset; message} -> fail config (Printf.sprintf "JSON at byte %d: %s" offset message)
  | J.Schema {path; message} -> fail config (J.schema_message path message)
  | Invalid_argument message -> fail config message

let capture root =
  let root = Unix.realpath root in
  let config = Filename.concat root "documentation.json" in
  let config_watch, configuration = protected_read ~maximum:(64 * 1024) ~optional:true config in
  let source = match configuration with None -> Filename.concat root "README.md" | Some text -> select root config text in
  let source_watch, source_text = protected_read ~maximum:(8 * 1024 * 1024) ~optional:(configuration = None) source in
  let text = Option.value ~default:"" source_text in
  let source = Option.value ~default:source source_watch.canonical in
  let tags = try Tag_registry.parse text with Tag_registry.Malformed {line; message} ->
    Publication_error.fail (Printf.sprintf "%s:%d: %s" source line message) in
  {source; catalogue = Catalogue.parse text; tags; watched = [config_watch; source_watch]}

let path inputs = inputs.source
let catalogue inputs = inputs.catalogue
let tags inputs = inputs.tags

let fingerprint inputs =
  let buffer = Buffer.create 256 in
  let field text =
    Printf.bprintf buffer "%d:" (String.length text);
    Buffer.add_string buffer text in
  let option = function
    | None -> field "absent"
    | Some value -> field "present"; field value in
  field "graded-library-documentation-inputs-v1";
  field inputs.source;
  field (string_of_int (List.length inputs.watched));
  List.iter (fun watched ->
      field watched.written;
      field (string_of_int watched.maximum);
      option watched.canonical;
      option watched.digest) inputs.watched;
  Digest.BLAKE256.to_hex (Digest.BLAKE256.string (Buffer.contents buffer))

let verify inputs =
  List.iter (fun before ->
      let after, _ = protected_read ~maximum:before.maximum ~optional:true before.written in
      if before.canonical <> after.canonical || before.digest <> after.digest then
        fail before.written "documentation input changed during checking or publication") inputs.watched
