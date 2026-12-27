(** What the warm state of a library costs per theory:
    [retained.exe ROOT STORE THEORIES [MODE]] loads each theory named in the
    file [THEORIES], one per line, in turn through a shared authority over
    the sources beneath [ROOT], as a research server does, with the image
    store [STORE] ([MODE] [images], the default), or with every proof
    checked from source ([source]). It keeps every canonical entry the loads
    published, releases everything else, and reports the live heap per
    theory, then what each part of the entries adds to it: each line counts
    the words reachable from that part that no line above it reaches.
    Sizes are observations, not test gates. *)
open Graded

let mib words = float_of_int words *. 8. /. 1048576.

let kib_per words count = float_of_int words *. 8. /. 1024. /. float_of_int (max 1 count)

let live () = Gc.full_major (); Gc.full_major (); (Gc.stat ()).live_words

(* The parts of a value, by the field names of its record, checked against
   the record's size so that a changed layout fails rather than misreports. *)
let fields names value =
  let value = Obj.repr value in
  if Obj.tag value <> 0 || Obj.size value <> List.length names then
    failwith (Printf.sprintf "expected a record of %d fields, found tag %d with %d" (List.length names) (Obj.tag value) (Obj.size value));
  List.mapi (fun index name -> name, Obj.field value index) names

let theory_fields = ["name"; "state"; "scope"; "parents"; "lexical"; "target"; "locales"; "definitions"; "interpretations";
                     "ancestral"; "global_registrations"; "crossed"; "facts"; "bundles"; "macros"; "classes"; "quotients";
                     "instance_reductions"; "datatype"; "codata"; "nesting"; "type_class"; "tuple"; "journal"; "documentation";
                     "keywords"; "joined"; "imported"; "exported"; "ancestors"; "workspace"; "local_demand"]

let state_fields = ["syntax"; "simplifier"; "reasoner"; "calculation"; "algebra"; "recursion"; "rule_sets"; "specs"; "wp";
                    "separation"; "container_interfaces"; "target_mappings"; "code"; "reflections"; "established";
                    "reconstructions"; "log"]

let syntax_fields = ["signature"; "notation"; "datatypes"; "codata"; "views"; "classes"; "aliases"; "type_aliases"; "patterns";
                     "type_defaults"; "derivations"]

let () =
  Gc.set {(Gc.get ()) with minor_heap_size = 8 * 1024 * 1024};
  let root, store, list = Sys.argv.(1), Sys.argv.(2), Sys.argv.(3) in
  let mode = if Array.length Sys.argv > 4 then Sys.argv.(4) else "images" in
  let names = In_channel.with_open_text list In_channel.input_lines |> List.map String.trim |> List.filter (( <> ) "") in
  let workspace = Graded_editor.Workspace.create root in
  let read name = Graded_editor.Workspace.read workspace name in
  let base = Foundation.create (Bootstrap.create ()) in
  let images = Theory_image.create ~secret:(Theory_image.user_secret ()) ~read:(mode = "images") ~directory:store () in
  let authority = Theory_loader.authority ~source_exists:(Graded_editor.Workspace.readable workspace)
      ~verifier:(Theory_image.verifier images) base in
  let before = live () in
  let started = Unix.gettimeofday () in
  (* Every entry the loads produced, by name: the canonical state. *)
  let entries = Hashtbl.create 4096 in
  List.iter (fun name ->
      match Theory_loader.shared_load ~jobs:4 authority ~read (Theory_name.of_string name) with
      | Ok (loaded, _) ->
          List.iter (fun (name, entry) -> Hashtbl.replace entries (Theory_name.to_string name) entry) (Theory_loader.entries loaded)
      | Error diagnostic -> Printf.printf "%s failed: %s\n%!" name (Diagnostic.to_string diagnostic)) names;
  Theory_image.drain images;
  let seconds = Unix.gettimeofday () -. started in
  let entries = Hashtbl.fold (fun _ entry entries -> entry :: entries) entries [] in
  ignore (Theory_loader.trim_caches authority);
  let count = List.length entries in
  let source = List.fold_left (fun total (entry : Theory_loader.entry) -> match Theory_loader.checked entry with
      | Some checked -> total + String.length (Source.text checked.document.source) | None -> total) 0 entries in
  let usage = Theory_image.usage images in
  Printf.printf "mode=%s roots=%d theories=%d source=%.1f MiB seconds=%.1f installed=%d fromImage=%d partial=%d fromSource=%d\n%!"
    mode (List.length names) count (float_of_int source /. 1048576.) seconds usage.installed usage.from_image usage.partial usage.from_source;
  let total = live () - before in
  Printf.printf "live beyond start: %.1f MiB, %.0f KiB per theory, %.1f bytes per source byte\n%!"
    (mib total) (kib_per total count) (float_of_int (total * 8) /. float_of_int (max 1 source));
  (* Each line: what its parts reach beyond every line above. *)
  let seen = ref [] in
  let line label parts =
    let before = Obj.reachable_words (Obj.repr !seen) in
    seen := parts @ !seen;
    let after = Obj.reachable_words (Obj.repr !seen) in
    Printf.printf "  %-40s %8.1f MiB %7.1f KiB/theory\n%!" label (mib (after - before)) (kib_per (after - before) count) in
  let checked = List.filter_map Theory_loader.checked entries in
  let theories = List.map (fun (entry : Theory_loader.entry) -> entry.theory) entries in
  let field_of names field record = List.assoc field (fields names record) in
  let states = List.map (field_of theory_fields "state") theories in
  let syntaxes = List.map (field_of state_fields "syntax") states in
  if Sys.getenv_opt "RETAINED_FORGET" = Some "1" then (
    Theory.forget_caches theories; List.iter Theory_document.forget_caches checked;
    let total = live () - before in
    Printf.printf "with recomputable caches forgotten: %.1f MiB, %.0f KiB per theory\n%!" (mib total) (kib_per total count));
  if Sys.getenv_opt "RETAINED_EXCLUSIVE" = Some "1" then begin
    (* What each part alone holds: what the importer form reaches with it
       less what it reaches without it. *)
    let groups =
      List.map (fun field -> "syntax." ^ field, List.map (field_of syntax_fields field) syntaxes) syntax_fields
      @ List.filter_map (fun field -> if field = "syntax" then None
                          else Some ("state." ^ field, List.map (field_of state_fields field) states)) state_fields
      @ List.filter_map (fun field -> if field = "state" then None
                          else Some ("theory." ^ field, List.map (field_of theory_fields field) theories)) theory_fields
      @ ["checked.document", List.map (fun (c : Theory_document.checked) -> Obj.repr c.document) checked] in
    let reach groups = Obj.reachable_words (Obj.repr (List.map snd groups)) in
    let whole = reach groups in
    Printf.printf "importer form parts: %.1f MiB, %.0f KiB per theory; each part alone:\n%!" (mib whole) (kib_per whole count);
    List.iter (fun (label, _) ->
        let without = reach (List.filter (fun (other, _) -> other <> label) groups) in
        if whole - without > 0 then
          Printf.printf "  %-40s %8.1f MiB %7.1f KiB/theory\n%!" label (mib (whole - without)) (kib_per (whole - without) count))
      groups
  end;
  print_endline "final theories, by field:";
  List.iter (fun field -> line ("syntax." ^ field) (List.map (field_of syntax_fields field) syntaxes)) syntax_fields;
  List.iter (fun field -> if field <> "syntax" then line ("state." ^ field) (List.map (field_of state_fields field) states)) state_fields;
  List.iter (fun field -> if field <> "state" then line ("theory." ^ field) (List.map (field_of theory_fields field) theories))
    theory_fields;
  line "theories (rest)" (List.map Obj.repr theories);
  print_endline "the rest of the entries:";
  line "checked.initial" (List.map (fun (c : Theory_document.checked) -> Obj.repr c.initial) checked);
  line "checked.document" (List.map (fun (c : Theory_document.checked) -> Obj.repr c.document) checked);
  let results = List.concat_map (fun (c : Theory_document.checked) -> c.results) checked in
  Printf.printf "  (%d commands)\n" (List.length results);
  line "results.theory" (List.map (fun (r : Theory_document.result) -> Obj.repr r.theory) results);
  line "results.theorem" (List.map (fun (r : Theory_document.result) -> Obj.repr r.theorem) results);
  line "results.proof" (List.map (fun (r : Theory_document.result) -> Obj.repr r.proof) results);
  line "results.occurrences" (List.map (fun (r : Theory_document.result) -> Obj.repr r.occurrences) results);
  line "results (rest)" (List.map Obj.repr results);
  line "checked (rest)" (List.map Obj.repr checked);
  line "dependencies" (List.map (fun (entry : Theory_loader.entry) -> Obj.repr entry.dependencies) entries);
  line "entries (rest)" (List.map Obj.repr entries);
  let importer_form () = Obj.reachable_words (Obj.repr (List.map (fun (c : Theory_document.checked) -> c.theory, c.initial, c.document) checked)) in
  let form = importer_form () in
  Printf.printf "importer form (theories, initial theories, documents): %.1f MiB, %.0f KiB per theory\n%!" (mib form) (kib_per form count);
  Theory.forget_caches theories;
  List.iter Theory_document.forget_caches checked;
  let form = importer_form () in
  Printf.printf "importer form once recomputable caches are forgotten: %.1f MiB, %.0f KiB per theory\n%!" (mib form) (kib_per form count);
  ignore (Sys.opaque_identity (entries, authority, images))
