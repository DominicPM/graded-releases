(** A theory image's payload reads back the sources its ranges were in, and
    malformed bytes are refused as such. *)
open Graded
open Check

(* Nothing else in this executable claims the kernel's image authority. *)
let authority = Kernel.Image.claim ()

let signature = Kernel.Signature.initial

let read_back ?imported_theory writer read =
  let kernel, payload = Image_codec.kernel (Image_codec.contents writer ~origin:signature signature) in
  let reader = Image_codec.reader ~authority ~source:(Source.make ~uri:"file:///Own.grd" ~version:1 "")
      ?imported_theory kernel [|signature|] payload in
  let value = read reader in
  Image_codec.finish reader;
  value

let () =
  run "synthetic sources that share a URI keep their own texts" (fun () ->
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let first = Source.make ~uri:"<input>" ~version:0 "first text"
      and second = Source.make ~uri:"<input>" ~version:0 "second" in
      let writer = Image_codec.writer ~source:own () in
      List.iter (Image_codec.range writer) [Source.whole first; Source.whole second; Source.range first 0 5];
      let ranges = read_back writer (fun reader -> List.init 3 (fun _ -> Image_codec.read_range reader)) in
      check_eq "each range reads its own source's text" ~show:(String.concat " | ")
        ["first text"; "second"; "first"] (List.map Source.slice ranges);
      check "a source recorded twice is read back as one"
        (match ranges with
         | [a; _; c] -> Source.identity a.source = Source.identity c.source
         | _ -> false));

  run "an imported range is found again at its command in the import's current source" (fun () ->
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let owner_text = "theory Owner where\nlemma first: shows ⊤ by simp\nlemma second: shows ⊤ ∧ ⊤ by simp\n" in
      let old = Source.make ~uri:"file:///old/Owner.grd" ~version:0 owner_text in
      let generated = Source.make ~uri:(Source.uri old) ~version:0 "other" in
      let owner = Theory_name.of_string "Owner" in
      (* The first offset of a text in a source's text. *)
      let offset source needle =
        let text = Source.text source and length = String.length needle in
        let rec seek at =
          if at + length > String.length text then invalid_arg ("no " ^ needle)
          else if String.sub text at length = needle then at else seek (at + 1) in
        seek 0 in
      let piece source needle = let start = offset source needle in Source.range source start (start + String.length needle) in
      let second_start = offset old "lemma second" in
      let ranges = [piece old "second"; Source.range old second_start (String.length owner_text - 1);
                    Source.range old (String.length owner_text - 5) (String.length owner_text); piece old "theory"] in
      let anchors source = Option.get (Theory_interface.source_anchors source) in
      let writer = Image_codec.writer ~source:own ~imported:(fun source -> if source == old then Some (owner, anchors old) else None) () in
      List.iter (Image_codec.range writer) ranges;
      Image_codec.range writer (Source.range generated 1 4);
      let read_from current =
        read_back ~imported_theory:(fun name -> if Theory_name.equal name owner then Some (current, anchors current) else None) writer
          (fun reader -> List.init 5 (fun _ -> Image_codec.read_range reader)) in
      (* An edit before the commands and inside the first proof moves the
         second command as a whole. *)
      let moved = Source.make ~uri:"file:///new/Owner.grd" ~version:2
          "theory Owner where\n\nlemma first: shows ⊤ by (simp; simp)\nlemma second: shows ⊤ ∧ ⊤ by simp\n" in
      let restored = read_from moved in
      check "each range is in the current snapshot"
        (List.for_all (fun (range : Source.range) -> range.source == moved) (List.filteri (fun index _ -> index < 4) restored));
      check_eq "each range covers the same text there" ~show:(String.concat " | ")
        (List.map Source.slice ranges) (List.map Source.slice (List.filteri (fun index _ -> index < 4) restored));
      check "same-URI generated text keeps its own range"
        (let kept = List.nth restored 4 in Source.uri kept.source = Source.uri old && Source.slice kept = "the");
      let rewritten = Source.make ~uri:"file:///new/Owner.grd" ~version:3
          "theory Owner where\nlemma first: shows ⊤ by simp\nlemma second: shows ⊤ by simp\n" in
      check "a range in a command the import no longer has is refused"
        (match read_from rewritten with
         | _ -> false
         | exception Image_codec.Malformed _ -> true);
      check "a logical owner outside the checked closure is refused"
        (match read_back writer Image_codec.read_range with
         | _ -> false
         | exception Image_codec.Malformed _ -> true));

  run "malformed bytes are refused as malformed" (fun () ->
      let malformed name f =
        check name (match f () with
            | _ -> false
            | exception Image_codec.Malformed _ -> true) in
      malformed "a truncated integer" (fun () -> Image_codec.integer "\x80" (ref 0));
      malformed "a payload longer than its bytes" (fun () -> Image_codec.kernel "\x05ab");
      malformed "a kernel image that is not one" (fun () -> Image_codec.kernel "\x00garbage");
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let writer = Image_codec.writer ~source:own () in
      Image_codec.string writer "not a name!";
      malformed "a recorded name that is not one" (fun () -> read_back writer Image_codec.read_ident);
      let writer = Image_codec.writer ~source:own () in
      Image_codec.int writer 7;
      malformed "bytes left unread" (fun () -> read_back writer (fun _ -> ())));

  (* A theorem read by reference is admitted when first asked for, once,
     shared with every reference to it, also after the reader has gone and
     its decoded image been collected. *)
  run "a deferred theorem is admitted when first asked for, once, even after its reader has gone" (fun () ->
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let proved = Kernel.reflexivity Syntax.truth_term in
      let writer = Image_codec.writer ~source:own () in
      Image_codec.thm writer proved; Image_codec.thm writer proved;
      let admitted = Kernel.Image.admitted () in
      let first, second = read_back writer (fun reader ->
          let first = Image_codec.read_thm_deferred reader in
          first, Image_codec.read_thm_deferred reader) in
      check "reading the references admits nothing" (Kernel.Image.admitted () = admitted);
      Gc.compact ();
      let theorem = first () in
      check "asking admits the theorem" (Kernel.Image.admitted () = admitted + 1);
      check "the recorded theorem" (Kernel.Image.recorded_alike theorem proved);
      check "every reference to it shares it" (second () == theorem && first () == theorem);
      check "and is admitted once" (Kernel.Image.admitted () = admitted + 1));
  finish ()
