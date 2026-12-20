(** The committed Arm specification agrees with the translation it records.

    The record ({!Sail_specification.manifest}) holds the digests of the
    translator's files and of the generated theories as they were when the
    full translation of the pinned Arm model last reproduced the theories
    exactly. This test compares it with the repository's files now, so that
    an edit of a generated theory, or a change of the translator that no
    full translation has been checked against, fails here, by file, rather
    than leaving a specification that its translator would no longer
    produce. Both are resolved the same way: regenerate the specification
    and record it with make sail-arm-record. *)
open Check

let root = ".."

let () =
  let path = Filename.concat root Sail_specification.manifest in
  if not (Sys.file_exists path) then
    check (Printf.sprintf "%s is missing: record it with make sail-arm-record" Sail_specification.manifest) false
  else begin
    let recorded = Sail_specification.rows (In_channel.with_open_bin path In_channel.input_all) in
    let current = Sail_specification.rows (Sail_specification.text ~root) in
    (* What became of a file since the record, and what resolves it. *)
    let report (kind, file) change =
      check (match kind with
          | "theory" ->
              Printf.sprintf "the generated theory %s %s the recorded translation; it is the \
                              translator's output, never edited by hand: regenerate the specification \
                              and record it (make sail-arm-record)" file change
          | _ ->
              Printf.sprintf "the translator's %s %s the record, which no full translation has been \
                              checked against since: make sail-arm-record" file change) false in
    List.iter (fun (key, digest) ->
        match List.assoc_opt key current with
        | None -> report key "is gone since"
        | Some now -> if now <> digest then report key "differs from") recorded;
    List.iter (fun (key, _) -> if not (List.mem_assoc key recorded) then report key "is new since") current;
    check "the record lists the specification's theories"
      (List.exists (fun ((kind, _), _) -> kind = "theory") recorded)
  end;
  finish ()
