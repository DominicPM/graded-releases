[@@@warning "+4"]

(** Library packs; see the interface. *)

let format = 4
let magic = "GRADED-LIB-PACK\n"
let suffix = ".grp"
let segment_suffix = ".grs"
let temporary_prefix = ".grp-write-"
let block_size = 16 * 1024
let segment_bytes = 64 * 1024 * 1024
let digest_length = Digest.BLAKE256.hash_length
let secret_length = 32

(* The preamble: magic, format, block size, canonical length, block count,
   a zero word, the root, and the local part's offset and length. *)
let preamble_length = 88

(* The fixed header of the canonical part, and the entries of its tables. *)
let fixed_length = 80
let segment_entry = 40
let member_entry = 192
let local_member_entry = 12

type header = { image_format : int; kernel_format : int; trusted : string; frontend : string; library : string;
                library_digest : string }

type origin = Built | Signed of { builder : string; public_key : string; fingerprint : string }

type member = { name : string; file : string; payload : unit -> string; imports : string list; source_digest : string;
                interface : string option option; measured : string option; exportable : bool; timings : string;
                origin : origin }

type library_interface = { view : string; digest : string }

let theories_view = "theories"

exception Another_format

let opened_count = Atomic.make 0
let opened () = Atomic.get opened_count

let refuse = Refusal.refuse

(* A file name that stays within the directory it is looked up in. *)
let plain name = name <> "" && name.[0] <> '.' && not (String.contains name '/') && not (String.contains name '\000')

(* {2 Encoding} *)

let add_u32 buffer value =
  if value < 0 || value > 0xffff_ffff then invalid_arg "pack: a field is out of range";
  Buffer.add_int32_le buffer (Int32.of_int value)

let add_u64 buffer value =
  if value < 0 then invalid_arg "pack: a field is out of range";
  Buffer.add_int64_le buffer (Int64.of_int value)

let get_u32 text offset = Int32.to_int (String.get_int32_le text offset) land 0xffff_ffff

let get_u64 text offset =
  let value = String.get_int64_le text offset in
  if Int64.compare value 0L < 0 || Int64.compare value (Int64.of_int max_int) > 0 then refuse "the pack has a malformed length";
  Int64.to_int value

(* The root: one digest of the block digests, with the shape they cover. *)
let merkle ~length digests =
  let buffer = Buffer.create (String.length digests + 64) in
  Buffer.add_string buffer "graded-pack-merkle 1\n";
  add_u32 buffer block_size;
  add_u64 buffer length;
  Buffer.add_string buffer digests;
  Digest.BLAKE256.string (Buffer.contents buffer)

let block_digests canonical =
  let length = String.length canonical in
  let blocks = (length + block_size - 1) / block_size in
  let digests = Buffer.create (blocks * digest_length) in
  for block = 0 to blocks - 1 do
    let start = block * block_size in
    Buffer.add_string digests (Digest.BLAKE256.substring canonical start (min block_size (length - start)))
  done;
  blocks, Buffer.contents digests

let preamble ~canonical_length ~blocks ~root ~local_offset ~local_length =
  let buffer = Buffer.create preamble_length in
  Buffer.add_string buffer magic;
  add_u32 buffer format;
  add_u32 buffer block_size;
  add_u64 buffer canonical_length;
  add_u32 buffer blocks;
  add_u32 buffer 0;
  Buffer.add_string buffer root;
  add_u64 buffer local_offset;
  add_u64 buffer local_length;
  Buffer.contents buffer

let seal ~secret preamble local = Digest.BLAKE256.string (String.concat "" [secret; preamble; local])

(* {2 Files} *)

let private_file stat =
  stat.Unix.st_kind = Unix.S_REG && stat.st_uid = Unix.getuid () && stat.st_nlink = 1 && stat.st_perm land 0o077 = 0

let same_inode left right = left.Unix.st_dev = right.Unix.st_dev && left.st_ino = right.st_ino

let with_descriptor path flags mode action =
  let descriptor = Unix.openfile path flags mode in
  match action descriptor with
  | value -> Unix.close descriptor; value
  | exception exn -> Unix.close descriptor; raise exn

let write_all descriptor text =
  let rec drain offset =
    if offset < String.length text then drain (offset + Unix.write_substring descriptor text offset (String.length text - offset)) in
  drain 0

(* A file installed by atomic rename, so that a reader sees all of it or
   none: private in a local store, readable by everyone in a shared one. *)
let write_file ~mode directory name text =
  let temporary = Filename.concat directory
      (Printf.sprintf "%s%d-%d-%s" temporary_prefix (Unix.getpid ()) (Domain.self () :> int)
         (Digest.BLAKE256.to_hex (Digest.BLAKE256.string (name ^ string_of_float (Unix.gettimeofday ()))))) in
  match with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] mode (fun descriptor ->
      if mode <> 0o600 then Unix.fchmod descriptor mode;
      write_all descriptor text) with
  | () -> Unix.rename temporary (Filename.concat directory name)
  | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error

let write_private = write_file ~mode:0o600

(* A segment is named by its contents, so one already present with its
   length is kept: a member whose bytes it does not hold is refused when
   read. *)
let write_segment ~mode directory digest contents =
  let name = Digest.BLAKE256.to_hex digest ^ segment_suffix in
  let kept stat = if mode = 0o600 then private_file stat else stat.Unix.st_kind = Unix.S_REG in
  match Unix.lstat (Filename.concat directory name) with
  | stat when kept stat && stat.st_size = String.length contents -> name
  | _ -> write_file ~mode directory name contents; name
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> write_file ~mode directory name contents; name

(* {2 The library's interface} *)

let library_interface_digest ~library ~view theories =
  let theories = List.sort (fun (left, _, _) (right, _, _) -> String.compare left right) theories in
  let buffer = Buffer.create 4096 in
  let add_text text = add_u32 buffer (String.length text); Buffer.add_string buffer text in
  Buffer.add_string buffer "graded-library-interface 1\n";
  add_text view;
  add_text library;
  add_u32 buffer (List.length theories);
  let rec distinct = function
    | (left, _, _) :: ((right, _, _) :: _ as rest) ->
        if String.equal left right then invalid_arg ("pack: the library's interface names " ^ left ^ " twice");
        distinct rest
    | [_] | [] -> () in
  distinct theories;
  List.iter (fun (name, interface, imports) ->
      if String.length interface <> digest_length then invalid_arg "pack: a theory's interface digest is malformed";
      let imports = List.sort_uniq String.compare imports in
      add_text name;
      Buffer.add_string buffer interface;
      add_u32 buffer (List.length imports);
      List.iter add_text imports) theories;
  Digest.BLAKE256.string (Buffer.contents buffer)

(* The interface of the library whose members these are, if each theory's
   members record one measured interface digest. *)
let members_interface ~library members =
  let theories = Hashtbl.create (List.length members) in
  let agreed = List.for_all (fun (member : member) ->
      match member.measured, Hashtbl.find_opt theories member.name with
      | Some digest, None -> Hashtbl.replace theories member.name (digest, member.imports); true
      | Some digest, Some (known, imports) ->
          String.equal digest known
          && List.sort_uniq String.compare imports = List.sort_uniq String.compare member.imports
      | None, _ -> false) members in
  if not agreed || members = [] then None
  else
    let entries = Hashtbl.fold (fun name (digest, imports) entries -> (name, digest, imports) :: entries) theories [] in
    Some {view = theories_view; digest = library_interface_digest ~library ~view:theories_view entries}

(* {2 Writing} *)

type placed = { member : member; segment : int; offset : int; length : int; digest : string }

let compare_members (left : member) (right : member) =
  match String.compare left.name right.name with
  | 0 -> String.compare left.file right.file
  | order -> order

(* The text a builder signs of a published pack: its kernel and its root. *)
let message ~trusted ~identity = Printf.sprintf "graded-pack-index 1\nprover %s\npack %s\n" trusted identity

(* The local part: whether the pack was copied, its origins, where each
   segment is, and each member's origin and timings. *)
let local_part ~copied ~segment_files ~origins:member_origins ~timings:member_timings =
  let origins = ref [] in
  let origin_index origin =
    let rec find index = function
      | [] -> origins := !origins @ [origin]; index
      | known :: rest -> if known = origin then index else find (index + 1) rest in
    find 0 !origins in
  let indexes = Array.map origin_index member_origins in
  let local = Buffer.create 4096 in
  let add_text text = add_u32 local (String.length text); Buffer.add_string local text in
  add_u32 local (if copied then 1 else 0);
  add_u32 local (List.length !origins);
  List.iter (function
      | Built -> Buffer.add_char local '\000'
      | Signed {builder; public_key; fingerprint} ->
          Buffer.add_char local '\001'; add_text builder; add_text public_key; add_text fingerprint) !origins;
  add_u32 local (Array.length segment_files);
  Array.iter add_text segment_files;
  add_u32 local (Array.length member_origins);
  let timings = Buffer.create 4096 in
  Array.iteri (fun rank index ->
      add_u32 local index;
      add_u32 local (Buffer.length timings);
      add_u32 local (String.length member_timings.(rank));
      Buffer.add_string timings member_timings.(rank)) indexes;
  Buffer.add_buffer local timings;
  Buffer.contents local

type sealing = Sealed of string | Published of (string -> string)

let assemble sealing ~directory header members =
  let mode = match sealing with
    | Sealed secret -> if String.length secret <> secret_length then invalid_arg "pack: the secret must be 32 bytes"; 0o600
    | Published _ -> 0o644 in
  let members = Array.of_list (List.sort compare_members members) in
  let files = Hashtbl.create (Array.length members) in
  Array.iter (fun (member : member) ->
      if not (plain member.file) || member.name = "" then invalid_arg "pack: a member has a malformed name";
      if String.length member.source_digest <> digest_length
         || (match member.interface with Some (Some digest) -> String.length digest <> digest_length | Some None | None -> false)
         || (match member.measured with Some digest -> String.length digest <> digest_length | None -> false)
      then invalid_arg "pack: a member has a malformed digest";
      if Hashtbl.mem files member.file then invalid_arg ("pack: two members stand for " ^ member.file);
      Hashtbl.add files member.file ()) members;
  (* Payloads in rank order, a segment's worth held at once. *)
  let segments = ref [] and current = Buffer.create (1024 * 1024) and count = ref 0 in
  let flush () =
    if Buffer.length current > 0 then (
      let contents = Buffer.contents current in
      let digest = Digest.BLAKE256.string contents in
      segments := (digest, String.length contents, write_segment ~mode directory digest contents) :: !segments;
      incr count;
      Buffer.clear current) in
  let placed = Array.make (Array.length members) None in
  Array.iteri (fun rank member ->
      let payload = member.payload () in
      if Buffer.length current > 0 && Buffer.length current + String.length payload > segment_bytes then flush ();
      let offset = Buffer.length current in
      Buffer.add_string current payload;
      placed.(rank) <- Some {member; segment = !count; offset; length = String.length payload;
                             digest = Digest.BLAKE256.string payload}) members;
  flush ();
  let placed = Array.map Option.get placed and segments = Array.of_list (List.rev !segments) in
  (* The canonical part, its strings interned in the order they are met. *)
  let strings = Buffer.create 4096 and interned = Hashtbl.create 1024 in
  let add_string buffer text =
    let offset = match Hashtbl.find_opt interned text with
      | Some offset -> offset
      | None -> let offset = Buffer.length strings in Buffer.add_string strings text; Hashtbl.add interned text offset; offset in
    add_u32 buffer offset; add_u32 buffer (String.length text) in
  let fixed_strings = Buffer.create 32 in
  let interface = members_interface ~library:header.library (Array.to_list members) in
  List.iter (add_string fixed_strings)
    ([header.trusted; header.frontend; header.library; header.library_digest]
     @ match interface with Some {view; digest} -> [view; digest] | None -> [""; ""]);
  let first = Hashtbl.create (Array.length placed) in
  Array.iteri (fun rank placed -> if not (Hashtbl.mem first placed.member.name) then Hashtbl.add first placed.member.name rank) placed;
  let externals = Array.of_list (List.sort_uniq String.compare (List.concat_map (fun placed ->
      List.filter (fun name -> not (Hashtbl.mem first name)) placed.member.imports) (Array.to_list placed))) in
  let external_index = Hashtbl.create (Array.length externals) in
  Array.iteri (fun index name -> Hashtbl.add external_index name index) externals;
  let edges = Buffer.create 1024 and edge_count = ref 0 in
  let table = Buffer.create (Array.length placed * member_entry) in
  Array.iter (fun placed ->
      let imports = List.sort_uniq String.compare placed.member.imports in
      add_string table placed.member.name;
      add_string table placed.member.file;
      add_u32 table placed.segment; add_u32 table 0;
      add_u64 table placed.offset; add_u64 table placed.length;
      Buffer.add_string table placed.digest;
      add_u32 table !edge_count; add_u32 table (List.length imports);
      Buffer.add_string table placed.member.source_digest;
      let exportable = if placed.member.exportable then 1 else 0 in
      (match placed.member.interface with
       | None -> add_u32 table 0; add_u32 table exportable; Buffer.add_string table (String.make digest_length '\000')
       | Some None -> add_u32 table 1; add_u32 table exportable; Buffer.add_string table (String.make digest_length '\000')
       | Some (Some digest) -> add_u32 table 2; add_u32 table exportable; Buffer.add_string table digest);
      (match placed.member.measured with
       | None -> add_u32 table 0; add_u32 table 0; Buffer.add_string table (String.make digest_length '\000')
       | Some digest -> add_u32 table 1; add_u32 table 0; Buffer.add_string table digest);
      List.iter (fun name ->
          incr edge_count;
          add_u32 edges (match Hashtbl.find_opt first name with
              | Some rank -> rank lsl 1
              | None -> (Hashtbl.find external_index name lsl 1) lor 1)) imports) placed;
  let external_table = Buffer.create (Array.length externals * 8) in
  Array.iter (add_string external_table) externals;
  let by_file = Array.init (Array.length placed) Fun.id in
  Array.sort (fun left right -> String.compare placed.(left).member.file placed.(right).member.file) by_file;
  let canonical = Buffer.create 4096 in
  List.iter (add_u32 canonical) [header.image_format; header.kernel_format; Array.length placed; Array.length segments;
                                 Array.length externals; !edge_count; Buffer.length strings; 0];
  Buffer.add_buffer canonical fixed_strings;
  Array.iter (fun (digest, length, _) -> Buffer.add_string canonical digest; add_u64 canonical length) segments;
  Buffer.add_buffer canonical table;
  Array.iter (add_u32 canonical) by_file;
  Buffer.add_buffer canonical edges;
  Buffer.add_buffer canonical external_table;
  Buffer.add_buffer canonical strings;
  let canonical = Buffer.contents canonical in
  let blocks, digests = block_digests canonical in
  let root = merkle ~length:(String.length canonical) digests in
  let local_offset = preamble_length + String.length canonical + String.length digests in
  let name = Digest.BLAKE256.to_hex root ^ suffix in
  (match sealing with
   | Sealed secret ->
       let local = local_part ~copied:false ~segment_files:(Array.map (fun (_, _, file) -> file) segments)
           ~origins:(Array.map (fun placed -> placed.member.origin) placed)
           ~timings:(Array.map (fun placed -> placed.member.timings) placed) in
       let preamble = preamble ~canonical_length:(String.length canonical) ~blocks ~root ~local_offset
           ~local_length:(String.length local) in
       write_private directory name (String.concat "" [preamble; canonical; digests; local; seal ~secret preamble local])
   | Published sign ->
       (* A published index ends with the builder's signature in place of
          a local part and a seal. *)
       let signature = sign (message ~trusted:header.trusted ~identity:(Digest.BLAKE256.to_hex root)) in
       let preamble = preamble ~canonical_length:(String.length canonical) ~blocks ~root ~local_offset
           ~local_length:(String.length signature) in
       write_file ~mode directory name (String.concat "" [preamble; canonical; digests; signature]));
  Filename.concat directory name

let write ~secret ~directory header members = assemble (Sealed secret) ~directory header members

let publish ~sign ~directory header members = assemble (Published sign) ~directory header members

(* {2 Reading} *)

type bigstring = (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t

type t = {
  path : string;
  directory : string;
  text : string;  (* The whole index. *)
  identity : string;  (* Its root in hexadecimal. *)
  canonical_length : int;
  digests_at : int;  (* Where the block digests start in [text]. *)
  verified : Bytes.t;  (* Whether each block has been verified. *)
  member_count : int;
  segment_count : int;
  external_count : int;
  edge_count : int;
  segments_at : int;  (* Offsets in the canonical part. *)
  members_at : int;
  by_file_at : int;
  edges_at : int;
  externals_at : int;
  strings_at : int;
  strings_length : int;
  copied : bool;  (* Whether it was copied from a published pack. *)
  origins : origin array;
  segment_files : string array;
  local_members : int;  (* Offsets in [text]. *)
  timings_at : int;
  timings_length : int;
  lock : Mutex.t;
  mapped : bigstring option array;
}

let altered () = refuse "the pack's index does not match its root"

let verify_block pack block =
  if Bytes.get pack.verified block = '\000' then begin
    let start = block * block_size in
    let length = min block_size (pack.canonical_length - start) in
    let digest = Digest.BLAKE256.substring pack.text (preamble_length + start) length in
    let stored = pack.digests_at + block * digest_length in
    for index = 0 to digest_length - 1 do
      if digest.[index] <> pack.text.[stored + index] then altered ()
    done;
    Bytes.set pack.verified block '\001'
  end

(* Verify the blocks under a range of the canonical part before reading it. *)
let span pack offset length =
  if offset < 0 || length < 0 || offset > pack.canonical_length - length then refuse "the pack's index has a malformed field";
  if length > 0 then
    for block = offset / block_size to (offset + length - 1) / block_size do verify_block pack block done

let u32 pack offset = span pack offset 4; get_u32 pack.text (preamble_length + offset)
let u64 pack offset = span pack offset 8; get_u64 pack.text (preamble_length + offset)

(* A string the canonical part names at [offset] by its place and length
   in the strings. *)
let string_at pack offset =
  let start = u32 pack offset and length = u32 pack (offset + 4) in
  if start > pack.strings_length - length then refuse "the pack's index has a malformed string";
  span pack (pack.strings_at + start) length;
  String.sub pack.text (preamble_length + pack.strings_at + start) length

let compare_at pack offset query =
  let start = u32 pack offset and length = u32 pack (offset + 4) in
  if start > pack.strings_length - length then refuse "the pack's index has a malformed string";
  span pack (pack.strings_at + start) length;
  let base = preamble_length + pack.strings_at + start in
  let shorter = min length (String.length query) in
  let rec go index =
    if index = shorter then compare length (String.length query)
    else match Char.compare pack.text.[base + index] query.[index] with
      | 0 -> go (index + 1)
      | order -> order in
  go 0

let header pack =
  {image_format = u32 pack 0; kernel_format = u32 pack 4; trusted = string_at pack 32; frontend = string_at pack 40;
   library = string_at pack 48; library_digest = string_at pack 56}

let interface_of pack =
  match string_at pack 64, string_at pack 72 with
  | "", "" -> None
  | view, digest when view <> "" && String.length digest = digest_length -> Some {view; digest}
  | _ -> refuse "the pack's index has a malformed library interface"

let path pack = pack.path
let identity pack = pack.identity
let members pack = pack.member_count

let member_at pack rank =
  if rank < 0 || rank >= pack.member_count then invalid_arg "pack: no such member";
  pack.members_at + rank * member_entry

let name pack rank = string_at pack (member_at pack rank)

let find pack file =
  let rec search low high =
    if low >= high then None
    else
      let middle = (low + high) / 2 in
      let rank = u32 pack (pack.by_file_at + 4 * middle) in
      if rank >= pack.member_count then refuse "the pack's index has a malformed member";
      match compare_at pack (member_at pack rank + 8) file with
      | 0 -> Some rank
      | order when order < 0 -> search (middle + 1) high
      | _ -> search low middle in
  search 0 pack.member_count

let imports pack rank =
  let entry = member_at pack rank in
  let first = u32 pack (entry + 72) and count = u32 pack (entry + 76) in
  if first > pack.edge_count - count then refuse "the pack's index has a malformed import";
  List.init count (fun index ->
      let edge = u32 pack (pack.edges_at + 4 * (first + index)) in
      let target = edge lsr 1 in
      if edge land 1 = 0 then (if target >= pack.member_count then refuse "the pack's index has a malformed import"; name pack target)
      else (if target >= pack.external_count then refuse "the pack's index has a malformed import";
            string_at pack (pack.externals_at + 8 * target)))

(* The first rank of the members of this theory, members being sorted by
   theory and then by file. *)
let first_named pack name =
  let rec search low high =
    if low >= high then low
    else
      let middle = (low + high) / 2 in
      if compare_at pack (member_at pack middle) name < 0 then search (middle + 1) high else search low middle in
  search 0 pack.member_count

let named pack name =
  let rec collect rank =
    if rank < pack.member_count && compare_at pack (member_at pack rank) name = 0 then rank :: collect (rank + 1) else [] in
  collect (first_named pack name)

let digest_at pack offset = span pack offset digest_length; String.sub pack.text (preamble_length + offset) digest_length

let source_digest pack rank = digest_at pack (member_at pack rank + 80)

let interface pack rank =
  let entry = member_at pack rank in
  match u32 pack (entry + 112) with
  | 0 -> None
  | 1 -> Some None
  | 2 -> Some (Some (digest_at pack (entry + 120)))
  | _ -> refuse "the pack's index has a malformed interface"

let measured pack rank =
  let entry = member_at pack rank in
  match u32 pack (entry + 152) with
  | 0 -> None
  | 1 -> Some (digest_at pack (entry + 160))
  | _ -> refuse "the pack's index has a malformed measured interface"

let exportable pack rank =
  match u32 pack (member_at pack rank + 116) with
  | 0 -> false
  | 1 -> true
  | _ -> refuse "the pack's index has a malformed export flag"

let local_member pack rank =
  ignore (member_at pack rank);
  let at = pack.local_members + rank * local_member_entry in
  get_u32 pack.text at, get_u32 pack.text (at + 4), get_u32 pack.text (at + 8)

let origin pack rank =
  let index, _, _ = local_member pack rank in
  if index >= Array.length pack.origins then refuse "the pack's local part names no such origin";
  pack.origins.(index)

let timings pack rank =
  let _, offset, length = local_member pack rank in
  if offset > pack.timings_length - length then refuse "the pack's local part has malformed timings";
  String.sub pack.text (pack.timings_at + offset) length

let segment_length pack segment = u64 pack (pack.segments_at + segment * segment_entry + digest_length)

let size pack =
  String.length pack.text + List.fold_left (fun total segment -> total + segment_length pack segment) 0
    (List.init pack.segment_count Fun.id)

(* A segment, mapped once a process: a private regular file of this user
   of the length the index gives it. *)
let mapping pack segment =
  Mutex.protect pack.lock (fun () ->
      match pack.mapped.(segment) with
      | Some data -> data
      | None ->
          let length = segment_length pack segment in
          let path = Filename.concat pack.directory pack.segment_files.(segment) in
          let fail reason = refuse (Printf.sprintf "the pack's segment %s %s" pack.segment_files.(segment) reason) in
          let stat = try Unix.lstat path with Unix.Unix_error (error, _, _) -> fail ("cannot be read: " ^ Unix.error_message error) in
          if not (private_file stat) then fail "is not a private regular file of this user";
          if stat.st_size <> length || length = 0 then fail "has the wrong length";
          let data = with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun descriptor ->
              Atomic.incr opened_count;
              let opened = Unix.fstat descriptor in
              if not (same_inode opened stat) || opened.st_size <> length then fail "changed while it was opened";
              Bigarray.array1_of_genarray (Unix.map_file descriptor Bigarray.char Bigarray.c_layout false [|length|])) in
          pack.mapped.(segment) <- Some data;
          data)

external get64 : bigstring -> int -> int64 = "%caml_bigstring_get64u"
external set64 : bytes -> int -> int64 -> unit = "%caml_bytes_set64u"

(* Copy [length] bytes of a mapping, eight at a time; the caller has
   checked both ranges. *)
let blit (data : bigstring) offset bytes target length =
  let index = ref 0 in
  while !index + 8 <= length do
    set64 bytes (target + !index) (get64 data (offset + !index));
    index := !index + 8
  done;
  while !index < length do
    Bytes.unsafe_set bytes (target + !index) (Bigarray.Array1.unsafe_get data (offset + !index));
    incr index
  done

let payload pack rank ~room =
  if room < 0 then invalid_arg "pack: negative room";
  let entry = member_at pack rank in
  span pack entry member_entry;
  let segment = u32 pack (entry + 16) and offset = u64 pack (entry + 24) and length = u64 pack (entry + 32) in
  if segment >= pack.segment_count || offset > segment_length pack segment - length then
    refuse "the pack's index has a malformed member";
  let data = mapping pack segment in
  if offset > Bigarray.Array1.dim data - length then refuse "the pack's segment has the wrong length";
  let bytes = Bytes.make (room + length) '\000' in
  blit data offset bytes room length;
  let digest = Digest.BLAKE256.subbytes bytes room length in
  let stored = preamble_length + entry + 40 in
  if not (String.equal digest (String.sub pack.text stored digest_length)) then
    refuse "the pack member's bytes do not match its digest";
  bytes

(* A reader of the local part that refuses rather than overruns. *)
let local_reader text ~start ~stop =
  let position = ref start in
  let need count = if count < 0 || count > stop - !position then refuse "the pack has a malformed local part" in
  let u32 () = need 4; let value = get_u32 text !position in position := !position + 4; value in
  let byte () = need 1; let value = text.[!position] in incr position; value in
  let string () = let length = u32 () in need length; let value = String.sub text !position length in
    position := !position + length; value in
  position, need, u32, byte, string

(* The preamble's fields, checked against each other and the length of the
   index: [trailer] bytes follow the local part. *)
let parse_preamble ~trailer text =
  let length = String.length text in
  if length < preamble_length || not (String.equal (String.sub text 0 (String.length magic)) magic) then
    refuse "it is not a pack index";
  if get_u32 text 16 <> format then raise Another_format;
  if get_u32 text 20 <> block_size then refuse "the pack has a malformed preamble";
  let canonical_length = get_u64 text 24 and blocks = get_u32 text 32 in
  let local_offset = get_u64 text 72 and local_length = get_u64 text 80 in
  if canonical_length < fixed_length || blocks <> (canonical_length + block_size - 1) / block_size
     || local_offset <> preamble_length + canonical_length + blocks * digest_length
     || local_length > length - local_offset - trailer || local_offset + local_length + trailer <> length then
    refuse "the pack has a malformed preamble";
  canonical_length, blocks, local_offset, local_length

(* The canonical part's tables, once its root is checked against its block
   digests. The local part is left to the caller. *)
let parse_canonical ~directory ~path ~canonical_length ~blocks text =
  let root = String.sub text 40 digest_length in
  let digests_at = preamble_length + canonical_length in
  if not (String.equal root (merkle ~length:canonical_length (String.sub text digests_at (blocks * digest_length)))) then
    altered ();
  (* The fixed header, in the first block, gives the tables' places. *)
  let partial = {path; directory; text; identity = Digest.BLAKE256.to_hex root; canonical_length; digests_at; verified = Bytes.make blocks '\000';
                 member_count = 0; segment_count = 0; external_count = 0; edge_count = 0; segments_at = 0; members_at = 0;
                 by_file_at = 0; edges_at = 0; externals_at = 0; strings_at = 0; strings_length = 0; copied = false; origins = [||];
                 segment_files = [||]; local_members = 0; timings_at = 0; timings_length = 0; lock = Mutex.create ();
                 mapped = [||]} in
  let field index = u32 partial (4 * index) in
  let member_count = field 2 and segment_count = field 3 and external_count = field 4 and edge_count = field 5
  and strings_length = field 6 in
  let segments_at = fixed_length in
  let members_at = segments_at + segment_count * segment_entry in
  let by_file_at = members_at + member_count * member_entry in
  let edges_at = by_file_at + 4 * member_count in
  let externals_at = edges_at + 4 * edge_count in
  let strings_at = externals_at + 8 * external_count in
  if strings_at + strings_length <> canonical_length then refuse "the pack's index has malformed tables";
  {partial with member_count; segment_count; external_count; edge_count; segments_at; members_at; by_file_at; edges_at;
                externals_at; strings_at; strings_length; mapped = Array.make segment_count None}

(* A local index, its seal checked against [secret] if one is given. *)
let parse ?secret ~directory ~path text =
  let canonical_length, blocks, local_offset, local_length = parse_preamble ~trailer:digest_length text in
  let local = String.sub text local_offset local_length in
  Option.iter (fun secret ->
      if not (String.equal (seal ~secret (String.sub text 0 preamble_length) local)
                (String.sub text (local_offset + local_length) digest_length)) then
        refuse "the pack's seal does not match its index and this user's secret") secret;
  let pack = parse_canonical ~directory ~path ~canonical_length ~blocks text in
  let position, need, u32, byte, string = local_reader text ~start:local_offset ~stop:(local_offset + local_length) in
  let copied = match u32 () with 0 -> false | 1 -> true | _ -> refuse "the pack's local part has a malformed kind" in
  let origins = Array.init (u32 ()) (fun _ ->
      match byte () with
      | '\000' -> Built
      | '\001' -> let builder = string () in let public_key = string () in let fingerprint = string () in
          Signed {builder; public_key; fingerprint}
      | _ -> refuse "the pack's local part has a malformed origin") in
  if u32 () <> pack.segment_count then refuse "the pack's local part names other segments";
  let segment_files = Array.init pack.segment_count (fun _ ->
      let file = string () in
      if not (plain file) then refuse "the pack's local part names a segment outside its directory";
      file) in
  if u32 () <> pack.member_count then refuse "the pack's local part names other members";
  let local_members = !position in
  need (pack.member_count * local_member_entry);
  position := !position + pack.member_count * local_member_entry;
  {pack with copied; origins; segment_files; local_members; timings_at = !position;
             timings_length = local_offset + local_length - !position}

let read_file ~max_bytes ~private_only path =
  let stat = Unix.lstat path in
  if private_only && not (private_file stat) then refuse "the pack's index is not a private regular file of this user";
  if stat.st_kind <> Unix.S_REG then refuse "the pack's index is not a regular file";
  if stat.st_size > max_bytes then refuse "the pack's index exceeds its size bound";
  with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun descriptor ->
      Atomic.incr opened_count;
      let opened = Unix.fstat descriptor in
      if not (same_inode opened stat) || opened.st_size <> stat.st_size then refuse "the pack's index changed while it was opened";
      let bytes = Bytes.create opened.st_size in
      let rec fill offset =
        if offset < Bytes.length bytes then
          match Unix.read descriptor bytes offset (Bytes.length bytes - offset) with
          | 0 -> refuse "the pack's index ended early"
          | count -> fill (offset + count) in
      fill 0;
      Bytes.unsafe_to_string bytes)

let read ~secret ~max_bytes path =
  if String.length secret <> secret_length then invalid_arg "pack: the secret must be 32 bytes";
  let text = read_file ~max_bytes ~private_only:true path in
  try parse ~secret ~directory:(Filename.dirname path) ~path text
  with Invalid_argument _ -> refuse "the pack has a malformed index"

let read_unsealed ~max_bytes path =
  let text = read_file ~max_bytes ~private_only:true path in
  try parse ~directory:(Filename.dirname path) ~path text
  with Invalid_argument _ -> refuse "the pack has a malformed index"

let copied pack = if pack.copied && Array.length pack.origins > 0 then Some pack.origins.(0) else None

(* {2 Published packs} *)

type published = { pack : t; signature : string }

let read_published ~max_bytes path =
  let text = read_file ~max_bytes ~private_only:false path in
  try
    let canonical_length, blocks, local_offset, local_length = parse_preamble ~trailer:0 text in
    let pack = parse_canonical ~directory:(Filename.dirname path) ~path ~canonical_length ~blocks text in
    if not (String.equal (Filename.basename path) (pack.identity ^ suffix)) then
      refuse "its name is not its identity";
    (* A copy reads every block, so they are all checked now. *)
    span pack 0 canonical_length;
    let segment_files = Array.init pack.segment_count (fun segment ->
        Digest.BLAKE256.to_hex (String.sub text (preamble_length + pack.segments_at + segment * segment_entry) digest_length)
        ^ segment_suffix) in
    {pack = {pack with segment_files}; signature = String.sub text local_offset local_length}
  with Invalid_argument _ -> refuse "the pack has a malformed index"

let published_pack published = published.pack
let signature published = published.signature

let segment_digest pack segment = String.sub pack.text (preamble_length + pack.segments_at + segment * segment_entry) digest_length

let segments published =
  let pack = published.pack in
  List.init pack.segment_count (fun segment ->
      pack.segment_files.(segment), segment_digest pack segment, segment_length pack segment)

(* A segment this directory already holds, by its name, as a private
   regular file of the length the index gives it: what it holds is checked
   against each member's digest when the member is read. *)
let held ~directory ~file ~length =
  match Unix.lstat (Filename.concat directory file) with
  | stat -> private_file stat && stat.st_size = length
  | exception Unix.Unix_error _ -> false

let copy_bytes = 64 * 1024

(* Copy a segment of a shared store into [directory], a buffer at a time,
   under a temporary name, and install it once its digest is checked:
   others may own it, so what it holds is vouched for by the signed index,
   which gives its length, and a segment of one large payload may exceed
   {!segment_bytes}. *)
let copy_segment pack ~directory segment =
  let length = segment_length pack segment and digest = segment_digest pack segment in
  let file = pack.segment_files.(segment) in
  let fail reason = refuse (Printf.sprintf "the pack's segment %s %s" file reason) in
  if not (held ~directory ~file ~length) then begin
    let path = Filename.concat pack.directory file in
    let stat = try Unix.lstat path with Unix.Unix_error (error, _, _) -> fail ("cannot be read: " ^ Unix.error_message error) in
    if stat.st_kind <> Unix.S_REG || stat.st_size <> length || length = 0 then
      fail "is not a regular file of the length its index gives";
    let temporary = Filename.concat directory
        (Printf.sprintf "%s%d-%d-%s" temporary_prefix (Unix.getpid ()) (Domain.self () :> int) file) in
    match
      with_descriptor path [Unix.O_RDONLY; O_CLOEXEC] 0 (fun input ->
          with_descriptor temporary [Unix.O_WRONLY; O_CREAT; O_EXCL; O_CLOEXEC] 0o600 (fun output ->
              let buffer = Bytes.create copy_bytes in
              let rec copy total =
                match Unix.read input buffer 0 copy_bytes with
                | 0 -> total
                | count ->
                    let rec write offset =
                      if offset < count then write (offset + Unix.write output buffer offset (count - offset)) in
                    write 0;
                    if total + count > length then total + count else copy (total + count) in
              copy 0));
    with
    | exception error -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); raise error
    | copied ->
        let wrong = if copied <> length then Some "changed while it was copied"
          else if not (String.equal (Digest.BLAKE256.file temporary) digest) then Some "does not match its digest"
          else None in
        match wrong with
        | Some reason -> (try Unix.unlink temporary with Unix.Unix_error _ -> ()); fail reason
        | None -> Unix.rename temporary (Filename.concat directory file)
  end;
  file

let copy ~secret ~directory ~origin published =
  if String.length secret <> secret_length then invalid_arg "pack: the secret must be 32 bytes";
  let pack = published.pack in
  let segment_files = Array.init pack.segment_count (copy_segment pack ~directory) in
  let local = local_part ~copied:true ~segment_files ~origins:(Array.make pack.member_count origin)
      ~timings:(Array.make pack.member_count "") in
  let local_offset = pack.digests_at + (Bytes.length pack.verified) * digest_length in
  let preamble = preamble ~canonical_length:pack.canonical_length ~blocks:(Bytes.length pack.verified)
      ~root:(String.sub pack.text 40 digest_length) ~local_offset ~local_length:(String.length local) in
  let name = pack.identity ^ suffix in
  write_private directory name
    (String.concat "" [preamble; String.sub pack.text preamble_length (local_offset - preamble_length); local;
                       seal ~secret preamble local]);
  Filename.concat directory name

(* {2 Housekeeping} *)

type summary = { summary_library : string; summary_copied : bool; summary_segments : string list }

let summary ~max_bytes path =
  match
    let text = read_file ~max_bytes ~private_only:false path in
    let length = String.length text in
    if length < preamble_length || not (String.equal (String.sub text 0 (String.length magic)) magic)
       || get_u32 text 16 <> format then None
    else
      let canonical_length = get_u64 text 24 in
      let local_offset = get_u64 text 72 and local_length = get_u64 text 80 in
      if local_offset > length - local_length || canonical_length < fixed_length then None
      else
        let canonical offset = preamble_length + offset in
        let library =
          let start = get_u32 text (canonical 48) and size = get_u32 text (canonical 52) in
          let strings_length = get_u32 text (canonical 24) in
          let strings_at = canonical (canonical_length - strings_length) in
          String.sub text (strings_at + start) size in
        let _, _, u32, byte, string = local_reader text ~start:local_offset ~stop:(local_offset + local_length) in
        let copied = u32 () = 1 in
        for _ = 1 to u32 () do
          match byte () with
          | '\001' -> ignore (string ()); ignore (string ()); ignore (string ())
          | _ -> ()
        done;
        let segments = List.init (u32 ()) (fun _ -> string ()) in
        Some {summary_library = library; summary_copied = copied; summary_segments = List.filter plain segments}
  with
  | found -> found
  | exception (Refusal.Refused _ | Invalid_argument _ | Unix.Unix_error _ | Sys_error _) -> None
