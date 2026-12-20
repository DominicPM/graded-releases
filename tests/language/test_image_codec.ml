(** A theory image's payload reads back the sources its ranges were in, and
    malformed bytes are refused as such. *)
open Graded
open Check

(* Nothing else in this executable claims the kernel's image authority. *)
let authority = Kernel.Image.claim ()

let signature = Kernel.Signature.initial

let read_back ?imported_uri ?imported_theory writer read =
  let kernel, payload = Image_codec.kernel (Image_codec.contents writer ~origin:signature signature) in
  let reader = Image_codec.reader ~authority ~source:(Source.make ~uri:"file:///Own.grd" ~version:1 "")
      ?imported_uri ?imported_theory kernel [|signature|] payload in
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

  run "an imported range names a checked source" (fun () ->
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let old = Source.make ~uri:"file:///old/Owner.grd" ~version:0 "owner" in
      let current = Source.make ~uri:"file:///new/Owner.grd" ~version:2 "owner" in
      let generated = Source.make ~uri:(Source.uri old) ~version:0 "other" in
      let owner = Theory_name.of_string "Owner" in
      let writer = Image_codec.writer ~source:own ~imported:(fun source -> if source == old then Some owner else None) () in
      Image_codec.range writer (Source.range old 1 4);
      Image_codec.range writer (Source.range generated 1 4);
      let imported_theory name = if Theory_name.equal name owner then Some current else None in
      let restored, kept = read_back ~imported_theory writer (fun reader ->
          let restored = Image_codec.read_range reader in
          restored, Image_codec.read_range reader) in
      check "the named range uses the current checked snapshot"
        (restored.source == current && restored.start = 1 && restored.stop = 4);
      check "same-URI generated text keeps its own range"
        (Source.uri kept.source = Source.uri old && Source.slice kept = "the");
      check "a logical owner outside the checked closure is refused"
        (match read_back writer Image_codec.read_range with
         | _ -> false
         | exception Image_codec.Malformed _ -> true));

  run "a legacy range requires the exact imported URI" (fun () ->
      let own = Source.make ~uri:"file:///Own.grd" ~version:1 "" in
      let old = Source.make ~uri:"file:///old/Owner.grd" ~version:0 "owner" in
      let writer = Image_codec.writer ~source:own () in
      Image_codec.int writer 1;
      Image_codec.string writer (Source.uri old);
      Image_codec.int writer 1;
      Image_codec.int writer 4;
      let imported_uri uri = if String.equal uri (Source.uri old) then Some old else None in
      let restored = read_back ~imported_uri writer Image_codec.read_range in
      check "the exact old URI remains usable" (restored.source == old && Source.slice restored = "wne");
      check "a logical lookup cannot silently redirect a legacy URI"
        (match read_back ~imported_theory:(fun _ -> Some old) writer Image_codec.read_range with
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
  finish ()
