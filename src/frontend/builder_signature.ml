[@@@warning "+4"]

(** Builder signatures; see the interface. *)

let namespace = "graded-image-index"
let pack_namespace = "graded-pack-index"
let namespaces = [namespace; pack_namespace]

type key = { principal : string; public_key : string }

(* Keys by their decoded blobs, which is how a signature names its key,
   each with the namespace patterns its line restricts it to, if any. *)
type trust = { keys : (string * (key * string list option)) list; revoked : string list }

let none = {keys = []; revoked = []}

(* {2 Encodings} *)

let base64_value = function
  | 'A' .. 'Z' as c -> Some (Char.code c - Char.code 'A')
  | 'a' .. 'z' as c -> Some (Char.code c - Char.code 'a' + 26)
  | '0' .. '9' as c -> Some (Char.code c - Char.code '0' + 52)
  | '+' -> Some 62
  | '/' -> Some 63
  | _ -> None

(* Standard base64 with padding; white space, as between armour lines, is
   passed over. [None] for anything else. *)
let base64_decode text =
  let buffer = Buffer.create (String.length text * 3 / 4) in
  let accumulator = ref 0 and bits = ref 0 and padding = ref 0 and valid = ref true in
  String.iter (fun c ->
      match c with
      | ' ' | '\t' | '\n' | '\r' -> ()
      | '=' -> incr padding
      | c -> (
          match base64_value c with
          | Some value when !padding = 0 ->
              accumulator := (!accumulator lsl 6) lor value;
              bits := !bits + 6;
              if !bits >= 8 then (
                bits := !bits - 8;
                Buffer.add_char buffer (Char.chr ((!accumulator lsr !bits) land 0xff));
                accumulator := !accumulator land ((1 lsl !bits) - 1))
          | Some _ | None -> valid := false)) text;
  if !valid && !padding <= 2 && !accumulator = 0 then Some (Buffer.contents buffer) else None

let base64_alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"

(* Standard base64 with padding, as a [.pub] file writes a key. *)
let base64_encode text =
  let buffer = Buffer.create ((String.length text + 2) / 3 * 4) in
  let byte index = if index < String.length text then Char.code text.[index] else 0 in
  let rec from index =
    if index < String.length text then begin
      let group = (byte index lsl 16) lor (byte (index + 1) lsl 8) lor byte (index + 2) in
      let remaining = String.length text - index in
      for place = 0 to 3 do
        Buffer.add_char buffer
          (if place <= remaining then base64_alphabet.[(group lsr (18 - 6 * place)) land 63] else '=')
      done;
      from (index + 3)
    end in
  from 0;
  Buffer.contents buffer

(* The SSH wire format's length-prefixed strings. *)
let wire_string blob position =
  if !position + 4 > String.length blob then None
  else
    let length = Int32.to_int (String.get_int32_be blob !position) in
    if length < 0 || !position + 4 + length > String.length blob then None
    else (
      let text = String.sub blob (!position + 4) length in
      position := !position + 4 + length;
      Some text)

(* The algorithm a public key blob names first. *)
let algorithm blob = wire_string blob (ref 0)

(* {2 The trust list} *)

(* Fields separated by white space outside double quotes. *)
let fields line =
  let found = ref [] and current = Buffer.create 64 and quoted = ref false in
  let finish () = if Buffer.length current > 0 then (found := Buffer.contents current :: !found; Buffer.clear current) in
  String.iter (fun c ->
      match c with
      | '"' -> quoted := not !quoted; Buffer.add_char current c
      | (' ' | '\t') when not !quoted -> finish ()
      | c -> Buffer.add_char current c) line;
  finish ();
  List.rev !found

(* Comma-separated items outside double quotes. *)
let items text =
  let found = ref [] and current = Buffer.create 32 and quoted = ref false in
  String.iter (fun c ->
      match c with
      | '"' -> quoted := not !quoted; Buffer.add_char current c
      | ',' when not !quoted -> found := Buffer.contents current :: !found; Buffer.clear current
      | c -> Buffer.add_char current c) text;
  List.rev (Buffer.contents current :: !found)

(* OpenSSH's patterns: [*] matches any run, [?] any one character. *)
let rec matches pattern position text index =
  if position = String.length pattern then index = String.length text
  else match pattern.[position] with
    | '*' -> matches pattern (position + 1) text index
             || (index < String.length text && matches pattern position text (index + 1))
    | '?' -> index < String.length text && matches pattern (position + 1) text (index + 1)
    | c -> index < String.length text && text.[index] = c && matches pattern (position + 1) text (index + 1)

let unquote text =
  let length = String.length text in
  if length >= 2 && text.[0] = '"' && text.[length - 1] = '"' then String.sub text 1 (length - 2) else text

(* The namespace patterns a line's options restrict its key to, if any. *)
let restriction ~where options =
  List.fold_left (fun found option ->
      match String.index_opt option '=' with
      | Some at when String.lowercase_ascii (String.sub option 0 at) = "namespaces" ->
          let patterns = List.map String.trim
              (String.split_on_char ',' (unquote (String.sub option (at + 1) (String.length option - at - 1)))) in
          Some (Option.value ~default:[] found @ patterns)
      | Some _ | None ->
          Refusal.refuse (Printf.sprintf "%s: the option %s is not supported for builder keys" where option))
    None (items options)

(* Whether a key so restricted may sign indexes of this namespace. *)
let admits restricted namespace =
  match restricted with
  | None -> true
  | Some patterns -> List.exists (fun pattern -> matches pattern 0 namespace 0) patterns

(* A key's algorithm and blob, if [encoded] is a blob naming [name]. *)
let blob_of name encoded =
  match base64_decode encoded with
  | Some blob when algorithm blob = Some name -> Some blob
  | Some _ | None -> None

(* One line: a bare key, or an [allowed_signers] line, or [None] for one
   whose namespaces exclude every kind of index. *)
let line ~name ~number text =
  let where = Printf.sprintf "%s, line %d" name number in
  let key ~principal algorithm encoded = {principal; public_key = algorithm ^ " " ^ encoded} in
  match fields text with
  | algorithm :: encoded :: comment when Option.is_some (blob_of algorithm encoded) ->
      let principal = match comment with [] -> name | words -> String.concat " " words in
      Some (Option.get (blob_of algorithm encoded), (key ~principal algorithm encoded, None))
  | principals :: algorithm :: encoded :: _ when Option.is_some (blob_of algorithm encoded) ->
      Some (Option.get (blob_of algorithm encoded), (key ~principal:principals algorithm encoded, None))
  | principals :: options :: algorithm :: encoded :: _ when Option.is_some (blob_of algorithm encoded) ->
      let restricted = restriction ~where options in
      if List.exists (admits restricted) namespaces then
        Some (Option.get (blob_of algorithm encoded), (key ~principal:principals algorithm encoded, restricted))
      else None
  | _ -> Refusal.refuse (where ^ ": neither a public key nor an allowed-signers line")

let entries ~name text =
  List.concat (List.mapi (fun index text ->
      let text = String.trim text in
      if text = "" || text.[0] = '#' then [] else Option.to_list (line ~name ~number:(index + 1) text))
      (String.split_on_char '\n' text))

let combine listed revoked =
  let revoked = List.map fst revoked in
  {keys = List.filter (fun (blob, _) -> not (List.mem blob revoked)) listed; revoked}

let parse ?(revoked = "") ~name text = combine (entries ~name text) (entries ~name:"revocations" revoked)

let configuration name =
  let absolute variable = match Sys.getenv_opt variable with
    | Some path when not (Filename.is_relative path) -> Some path
    | Some _ | None -> None in
  let directory = match absolute "XDG_CONFIG_HOME", absolute "HOME" with
    | Some directory, _ -> Some directory
    | None, Some home -> Some (Filename.concat home ".config")
    | None, None -> None in
  Option.map (fun directory -> List.fold_left Filename.concat directory ["graded"; name]) directory

let largest_list = 1024 * 1024

(* A list decides what is admitted, so only this user may be able to write
   it. A symbolic link is followed, as to a file kept with other dotfiles. *)
let read_list path =
  let stat = Unix.stat path in
  if stat.st_kind <> Unix.S_REG || stat.st_uid <> Unix.getuid () || stat.st_perm land 0o022 <> 0 then
    Refusal.refuse (path ^ " must be a regular file of yours that no one else can write");
  if stat.st_size > largest_list then Refusal.refuse (path ^ " is too large for a list of builder keys");
  In_channel.with_open_bin path In_channel.input_all

let load ?(files = []) () =
  let optional name = match configuration name with
    | Some path when Sys.file_exists path -> [path]
    | Some _ | None -> [] in
  let read path =
    match read_list path with
    | text -> entries ~name:(Filename.remove_extension (Filename.basename path)) text
    | exception Unix.Unix_error (error, _, _) -> Refusal.refuse (path ^ ": " ^ Unix.error_message error)
    | exception Sys_error reason -> Refusal.refuse reason in
  combine (List.concat_map read (optional "trusted-builders" @ files))
    (List.concat_map read (optional "revoked-builders"))

let keys trust = List.map (fun (_, (key, _)) -> key) trust.keys

let blob_of_text public_key =
  match fields public_key with
  | [algorithm; encoded] -> blob_of algorithm encoded
  | _ -> None

let listed trust ~public_key =
  Option.bind (blob_of_text public_key) (fun blob -> Option.map fst (List.assoc_opt blob trust.keys))

(* {2 The signature} *)

(* The signing key and namespace of an armoured [SSHSIG] signature. *)
let signer signature =
  let armour = String.trim signature in
  let header = "-----BEGIN SSH SIGNATURE-----" and footer = "-----END SSH SIGNATURE-----" in
  let starts = String.starts_with ~prefix:header armour and ends = String.ends_with ~suffix:footer armour in
  if not (starts && ends) || String.length armour < String.length header + String.length footer then None
  else
    let body = String.sub armour (String.length header) (String.length armour - String.length header - String.length footer) in
    Option.bind (base64_decode body) (fun blob ->
        if String.length blob < 10 || String.sub blob 0 6 <> "SSHSIG" || String.get_int32_be blob 6 <> 1l then None
        else
          let position = ref 10 in
          match wire_string blob position with
          | None -> None
          | Some key -> Option.map (fun signed_namespace -> key, signed_namespace) (wire_string blob position))

(* {2 ssh-keygen, an untrusted helper} *)

let timeout = 60.

(* Run [ssh-keygen] with these arguments in a private directory holding
   [files], its standard input the file [input] of them, and return its
   standard output ({!Helper_process}). *)
let run arguments ~files ~input =
  match Helper_process.find "ssh-keygen" with
  | None -> Error "ssh-keygen was not found in an absolute directory of PATH; builder signatures need OpenSSH 8.2 or later"
  | Some program ->
      let directory = Filename.temp_dir ~perms:0o700 "graded-signature-" "" in
      Fun.protect ~finally:(fun () -> Graded_core.File.remove_tree directory) (fun () ->
          let path name = Filename.concat directory name in
          List.iter (fun (name, text) ->
              Out_channel.with_open_gen [Open_wronly; Open_creat; Open_excl; Open_binary] 0o600 (path name)
                (fun channel -> output_string channel text)) files;
          let arguments = List.map (fun argument -> match List.assoc_opt argument files with
              | Some _ -> path argument | None -> argument) arguments in
          match Helper_process.run ~program arguments ~directory ~name:"ssh-keygen" ~input ~timeout () with
          | Timed_out -> Error (Printf.sprintf "ssh-keygen did not finish within %g seconds" timeout)
          | Exited {status = 0; output; _} -> Ok output
          | Exited {complaint; _} -> Error ("ssh-keygen refused: " ^ Helper_process.first_line complaint)
          | Signalled -> Error "ssh-keygen refused: no reason given")

type verified = { builder : key; fingerprint : string }

(* How ssh-keygen named the key it verified, after "with". *)
let fingerprint output =
  let marker = " with " in
  let rec find index =
    if index + String.length marker > String.length output then ""
    else if String.sub output index (String.length marker) = marker then
      String.trim (List.hd (String.split_on_char '\n'
                               (String.sub output (index + String.length marker) (String.length output - index - String.length marker))))
    else find (index + 1) in
  find 0

let verify ?(namespace = namespace) trust ~message ~signature =
  match signer signature with
  | None -> Error "the signature is not an OpenSSH signature"
  | Some (_, signed_namespace) when signed_namespace <> namespace ->
      Error (Printf.sprintf "the signature is for %S, not %S" signed_namespace namespace)
  | Some (blob, _) ->
      if List.mem blob trust.revoked then Error "the signing key is revoked"
      else match List.assoc_opt blob trust.keys with
        | None ->
            let named = match algorithm blob with
              | Some algorithm -> " " ^ algorithm ^ " " ^ base64_encode blob
              | None -> "" in
            Error (Printf.sprintf "the signing key%s is not a trusted builder's" named)
        | Some (_, restricted) when not (admits restricted namespace) ->
            Error (Printf.sprintf "the trust list does not let the signing key sign %S" namespace)
        | Some (builder, _) ->
            (* The allowed signers are this one listed key: the helper
               answers only whether it signed these bytes. *)
            let allowed = Printf.sprintf "builder namespaces=\"%s\" %s\n" namespace builder.public_key in
            match run ["-Y"; "verify"; "-f"; "allowed"; "-I"; "builder"; "-n"; namespace; "-s"; "signature"]
                    ~files:["allowed", allowed; "signature", signature; "message", message] ~input:"message" with
            | Ok output -> Ok {builder; fingerprint = fingerprint output}
            | Error reason -> Error reason
            | exception (Unix.Unix_error _ | Sys_error _) ->
                Error "ssh-keygen could not be run"

let sign ?(namespace = namespace) ~key_file message =
  let key_file = if Filename.is_relative key_file then Filename.concat (Sys.getcwd ()) key_file else key_file in
  match run ["-Y"; "sign"; "-f"; key_file; "-n"; namespace] ~files:["message", message] ~input:"message" with
  | Ok signature when Option.is_some (signer signature) -> signature
  | Ok _ -> Refusal.refuse "ssh-keygen wrote no signature"
  | Error reason -> Refusal.refuse ("signing with " ^ key_file ^ ": " ^ reason)
  | exception Unix.Unix_error (error, _, _) -> Refusal.refuse ("signing with " ^ key_file ^ ": " ^ Unix.error_message error)
