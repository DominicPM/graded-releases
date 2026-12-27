(** Builder signatures: a listed key's signature over exact bytes verifies,
    and tampering, another key, an unlisted or revoked key, another
    namespace and an unsafe or malformed list are each refused. *)
open Graded
open Check
module B = Builder_signature

(* A fresh Ed25519 key pair, made by ssh-keygen: the private key's path and
   the public key's line. *)
let key_pair directory name =
  let path = Filename.concat directory name in
  let status = Sys.command (Printf.sprintf "ssh-keygen -q -t ed25519 -N '' -C %s -f %s" (Filename.quote name) (Filename.quote path)) in
  if status <> 0 then failwith "ssh-keygen could not make a key";
  path, String.trim (In_channel.with_open_bin (path ^ ".pub") In_channel.input_all)

(* The algorithm and blob of a public key line, without its comment. *)
let bare line = match String.split_on_char ' ' line with
  | algorithm :: encoded :: _ -> algorithm ^ " " ^ encoded
  | _ -> failwith "not a public key line"

let write path text =
  Out_channel.with_open_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 path
    (fun channel -> output_string channel text)

let refused_because name expected = function
  | Ok _ -> check name false
  | Error reason -> check (name ^ " (" ^ reason ^ ")") (contains reason expected)

let () =
  let directory = temporary_directory "graded-builder-signature-" in
  let farm, farm_public = key_pair directory "farm" in
  let other, other_public = key_pair directory "other" in
  let message = "graded-image-index 1\nprover 0123\nAbc.gri 4567 Theory\n" in
  let signature = B.sign ~key_file:farm message in
  let trust = B.parse ~name:"list" (Printf.sprintf "ci@farm %s\n" (bare farm_public)) in

  run "a listed key's signature over the exact bytes verifies, naming the builder" (fun () ->
      match B.verify trust ~message ~signature with
      | Ok verified ->
          check "the builder is the list's name for the key"
            (verified.builder.principal = "ci@farm" && verified.builder.public_key = bare farm_public);
          check "ssh-keygen's fingerprint is recorded" (contains verified.fingerprint "SHA256:")
      | Error reason -> check ("the signature verifies: " ^ reason) false);

  run "changed bytes are refused" (fun () ->
      refused_because "one changed byte" "refused"
        (B.verify trust ~message:(String.map (fun c -> if c = '4' then '5' else c) message) ~signature);
      refused_because "an appended line" "refused" (B.verify trust ~message:(message ^ "Extra.gri 89 More\n") ~signature));

  run "a damaged signature is refused" (fun () ->
      let damaged = String.mapi (fun index c -> if index = 120 then (if c = 'A' then 'B' else 'A') else c) signature in
      check "the damaged signature still names a key or none"
        (Result.is_error (B.verify trust ~message ~signature:damaged));
      refused_because "a signature that is not armour" "not an OpenSSH signature"
        (B.verify trust ~message ~signature:"signed, honestly"));

  run "another key, or one the list does not name, is refused" (fun () ->
      refused_because "a signature by an unlisted key" "not a trusted builder's"
        (B.verify trust ~message ~signature:(B.sign ~key_file:other message));
      refused_because "no builder is trusted by default" "not a trusted builder's"
        (B.verify B.none ~message ~signature));

  run "a revoked key is refused whichever list names it" (fun () ->
      let revoked = B.parse ~revoked:(farm_public ^ "\n") ~name:"list"
          (Printf.sprintf "ci@farm %s\n%s\n" (bare farm_public) other_public) in
      refused_because "the farm's key, revoked" "revoked" (B.verify revoked ~message ~signature);
      check "the revoked key is not listed" (B.listed revoked ~public_key:(bare farm_public) = None);
      check "the other key still is" (Option.is_some (B.listed revoked ~public_key:(bare other_public)));
      check "only the other key is trusted" (List.map (fun (key : B.key) -> key.public_key) (B.keys revoked) = [bare other_public]));

  run "a signature in another namespace is refused" (fun () ->
      let path = Filename.concat directory "message" in
      write path message;
      let status = Sys.command (Printf.sprintf "ssh-keygen -q -Y sign -f %s -n file %s 2>/dev/null"
                                  (Filename.quote farm) (Filename.quote path)) in
      check "ssh-keygen signed in the namespace file" (status = 0);
      let foreign = In_channel.with_open_bin (path ^ ".sig") In_channel.input_all in
      refused_because "a file signature" "not \"graded-image-index\"" (B.verify trust ~message ~signature:foreign));

  run "a pack's index is signed and verified in its own namespace, by keys the list lets sign it" (fun () ->
      let pack_message = "graded-pack-index 1\nprover 0123\npack 4567\n" in
      let signed = B.sign ~namespace:B.pack_namespace ~key_file:farm pack_message in
      check "a pack signature verifies in the pack namespace"
        (match B.verify ~namespace:B.pack_namespace trust ~message:pack_message ~signature:signed with
         | Ok verified -> verified.builder.principal = "ci@farm"
         | Error _ -> false);
      refused_because "a pack signature is not an image index's" "not \"graded-image-index\""
        (B.verify trust ~message:pack_message ~signature:signed);
      refused_because "nor an image index's signature a pack's" "not \"graded-pack-index\""
        (B.verify ~namespace:B.pack_namespace trust ~message ~signature);
      let restricted namespaces = B.parse ~name:"list" (Printf.sprintf "ci@farm namespaces=\"%s\" %s\n" namespaces (bare farm_public)) in
      refused_because "a key restricted to image indexes signs no pack" "does not let the signing key sign \"graded-pack-index\""
        (B.verify ~namespace:B.pack_namespace (restricted "graded-image-index") ~message:pack_message ~signature:signed);
      refused_because "a key restricted to packs signs no image index" "does not let the signing key sign \"graded-image-index\""
        (B.verify (restricted "graded-pack-index") ~message ~signature);
      check "a key whose namespaces match both signs both"
        (Result.is_ok (B.verify ~namespace:B.pack_namespace (restricted "graded-*") ~message:pack_message ~signature:signed)
         && Result.is_ok (B.verify (restricted "graded-*") ~message ~signature));
      check "a key restricted to packs is still listed, for its copied packs"
        (Option.is_some (B.listed (restricted "graded-pack-index") ~public_key:(bare farm_public))));

  run "list lines: bare keys, allowed signers, namespaces and refused options" (fun () ->
      let names text = List.map (fun (key : B.key) -> key.principal) (B.keys (B.parse ~name:"farm-keys" text)) in
      check "a bare key is named by its comment, or else by the list"
        (names (farm_public ^ "\n" ^ bare other_public ^ "\n") = ["farm"; "farm-keys"]);
      check "comments and blank lines are passed over"
        (names ("# builders\n\n  ci@farm " ^ bare farm_public ^ "\n") = ["ci@farm"]);
      check "a line whose namespaces include image indexes lists its key"
        (names (Printf.sprintf "ci@farm namespaces=\"git,graded-*\" %s\n" (bare farm_public)) = ["ci@farm"]);
      check "a line whose namespaces exclude them lists none"
        (names (Printf.sprintf "ci@farm namespaces=\"git\" %s\n" (bare farm_public)) = []);
      refused_with "an expiry is refused rather than ignored"
        "farm-keys, line 1: the option valid-before=\"20270101\" is not supported for builder keys"
        (fun () -> names (Printf.sprintf "ci@farm valid-before=\"20270101\" %s\n" (bare farm_public)));
      refused_with "a malformed line is refused" "farm-keys, line 2: neither a public key nor an allowed-signers line"
        (fun () -> names (farm_public ^ "\nci@farm ssh-ed25519 not-base64\n")));

  run "the configured lists are read from the configuration directory, and must be private" (fun () ->
      let configuration = Filename.concat directory "configuration" in
      Unix.mkdir configuration 0o700;
      Unix.mkdir (Filename.concat configuration "graded") 0o700;
      Unix.putenv "XDG_CONFIG_HOME" configuration;
      check "nothing is trusted without a list" (B.keys (B.load ()) = []);
      let listed = Filename.concat configuration "graded/trusted-builders" in
      check "the list's place" (B.configuration "trusted-builders" = Some listed);
      write listed (Printf.sprintf "ci@farm %s\n" (bare farm_public));
      let given = Filename.concat directory "other.pub" in
      check "the configured list and a given key file are both read"
        (List.map (fun (key : B.key) -> key.principal) (B.keys (B.load ~files:[given] ())) = ["ci@farm"; "other"]);
      write (Filename.concat configuration "graded/revoked-builders") (farm_public ^ "\n");
      check "a key the configuration revokes is not trusted"
        (List.map (fun (key : B.key) -> key.principal) (B.keys (B.load ~files:[given] ())) = ["other"]);
      Unix.chmod listed 0o622;
      refused_with "a list others can write is refused"
        (listed ^ " must be a regular file of yours that no one else can write") (fun () -> B.load ()));
  finish ()
