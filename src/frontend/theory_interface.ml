[@@@warning "+4"]

(** Interface digests of checked theories; see the interface. *)

let anchors (document : Theory_syntax.t) =
  let text = Source.text document.source in
  let seen = Hashtbl.create 64 in
  Command_anchors.make ~length:(String.length text) (List.map (fun (command : Theory_syntax.command) ->
      let start = command.range.start in
      let header_stop = List.fold_left (fun stop (proof : Proof_text.t) ->
          if proof.range.start >= start && proof.range.start < stop then proof.range.start else stop)
          command.range.stop (Theory_syntax.proofs command) in
      let header = Digest.BLAKE256.to_hex (Digest.BLAKE256.substring text start (header_stop - start)) in
      let ordinal = Option.value ~default:0 (Hashtbl.find_opt seen header) in
      Hashtbl.replace seen header (ordinal + 1);
      {Command_anchors.key = header ^ "#" ^ string_of_int ordinal; start = (Theory_syntax.extent command).start;
       body = header_stop; stop = command.range.stop})
      document.commands)

(* Anchors by snapshot, forgotten all at once when there are many: a load
   anchors only the import sources its images and digests range over. *)
let remembered : (int, Command_anchors.t option) Hashtbl.t = Hashtbl.create 64
let remembered_lock = Mutex.create ()

let source_anchors source =
  let identity = Source.identity source in
  match Mutex.protect remembered_lock (fun () -> Hashtbl.find_opt remembered identity) with
  | Some found -> found
  | None ->
      let found = match Theory_syntax.parse source with
        | Ok document -> Some (anchors document)
        | Error _ -> None in
      Mutex.protect remembered_lock (fun () ->
          if Hashtbl.length remembered >= 1024 then Hashtbl.reset remembered;
          Hashtbl.replace remembered identity found);
      found

let anchored_sources named source =
  Option.bind (named source) (fun name -> Option.map (fun found -> name, found) (source_anchors source))

let anchored_theories source_of name =
  Option.bind (source_of name) (fun source -> Option.map (fun found -> source, found) (source_anchors source))

let deferred ~imported (checked : Theory_document.checked) =
  (* Only what the digest reads is held until it is taken: the anchors,
     not the document, and not the commands' results. *)
  let anchors = anchors checked.document and source = checked.document.source in
  let theory = checked.theory and origin = Theory.signature checked.initial in
  Deferred.defer (fun () ->
      match
        let writer = Image_codec.digest_writer ~anchors ~source ~imported:(anchored_sources imported) () in
        Theory.write_image writer theory;
        Image_codec.digest writer ~origin (Theory.signature theory)
      with
      | digest -> Some digest
      | exception (Image_codec.Unsupported _ | Refusal.Refused _ | Invalid_argument _) -> None)

let digest ~imported checked = Deferred.force (deferred ~imported checked)
