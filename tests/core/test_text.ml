(** UTF-8 text helpers count characters, not bytes, refuse ill-formed input
    where they validate, and search in linear time without missing
    overlapping occurrences. *)
open Graded
open Check

let show_int = string_of_int

let show_offset = function None -> "none" | Some offset -> string_of_int offset

let show_list values = "[" ^ String.concat "; " values ^ "]"

(* A character beyond the Basic Multilingual Plane: four bytes of UTF-8 and
   two UTF-16 code units. *)
let astral = "𝔸"

let () =
  run "validation" (fun () ->
      check_eq "valid text has no invalid offset" ~show:show_offset None (Text.invalid_offset ("aα" ^ astral));
      check_eq "a stray continuation byte is found where it is" ~show:show_offset (Some 3)
        (Text.invalid_offset "aα\x80b");
      check_eq "a truncated sequence at the end is found" ~show:show_offset (Some 1)
        (Text.invalid_offset ("a" ^ String.sub astral 0 3));
      check_eq "an overlong encoding is ill-formed" ~show:show_offset (Some 0) (Text.invalid_offset "\xC0\xAF");
      check_eq "an encoded surrogate is ill-formed" ~show:show_offset (Some 0) (Text.invalid_offset "\xED\xA0\x80");
      check_eq "repair replaces each ill-formed sequence" ~show:Fun.id "a\u{FFFD}b\u{FFFD}"
        (Text.repair ("a\xFFb" ^ String.sub astral 0 2));
      let valid = "αβ" ^ astral in
      check "repair returns valid text itself" (Text.repair valid == valid));

  run "code points and UTF-16" (fun () ->
      check_eq "an astral character is one code point" ~show:show_int 3 (Text.code_points ("a" ^ astral ^ "β"));
      check_eq "and two UTF-16 units" ~show:show_int 4 (Text.utf16_length ("a" ^ astral ^ "β"));
      check_eq "a range is counted from its start" ~show:show_int 2
        (Text.utf16_length ~start:1 ~stop:(1 + String.length astral) ("a" ^ astral ^ "β"));
      check_eq "a BMP character is one unit" ~show:show_int 1 (Text.utf16_units (Uchar.of_int 0x3B1));
      check_eq "a supplementary character is two" ~show:show_int 2 (Text.utf16_units (Uchar.of_int 0x1D538));
      invalid_with "a reversed range is refused" "Text.utf16_length: bad interval"
        (fun () -> Text.utf16_length ~start:2 ~stop:1 "abc"));

  run "truncation" (fun () ->
      let text = "ab" ^ astral ^ "c" in
      check_eq "a cut inside a character keeps none of it" ~show:Fun.id "ab" (Text.prefix ~bytes:4 text);
      check_eq "a cut after a character keeps it" ~show:Fun.id ("ab" ^ astral) (Text.prefix ~bytes:6 text);
      check_eq "short text is untouched" ~show:Fun.id text (Text.truncate ~bytes:7 text);
      check_eq "long text is marked" ~show:Fun.id "ab…" (Text.truncate ~bytes:5 text);
      invalid_with "a negative length is refused" "Text.prefix: negative length" (fun () -> Text.prefix ~bytes:(-1) text));

  run "search" (fun () ->
      check_eq "the empty pattern occurs where the search starts" ~show:show_offset (Some 2) (Text.find ~from:2 "abc" "");
      check_eq "the first occurrence is found" ~show:show_offset (Some 1) (Text.find "xabab" "ab");
      check_eq "the search starts where asked" ~show:show_offset (Some 3) (Text.find ~from:2 "xabab" "ab");
      check_eq "a pattern longer than the text is absent" ~show:show_offset None (Text.find "ab" "abc");
      check_eq "a pattern at the very end is found" ~show:show_offset (Some 3) (Text.find ~from:2 "abcab" "ab");
      (* The border table must fall back past a partial match: "aab" inside
         "aaab" is found only after the first mismatch. *)
      check_eq "a partial match falls back to its border" ~show:show_offset (Some 1) (Text.find "aaab" "aab");
      check_eq "a self-overlapping pattern after a near miss" ~show:show_offset (Some 3)
        (Text.find "abaabab" "abab");
      check_eq "overlapping occurrences are all found" ~show:(fun l -> show_list (List.map string_of_int l))
        [0; 1; 2] (Text.occurrences "aaaa" "aa");
      check_eq "occurrences are found across multibyte text" ~show:(fun l -> show_list (List.map string_of_int l))
        [0; 8] (Text.occurrences (astral ^ "αβ" ^ astral) astral);
      check "contains" (Text.contains "a proof by auto" "by auto" && not (Text.contains "a proof" "auto"));
      invalid_with "every occurrence of nothing is refused" "Text.occurrences: empty pattern"
        (fun () -> Text.occurrences "abc" "");
      invalid_with "a start outside the text is refused" "Text.find: offset outside the text"
        (fun () -> Text.find ~from:4 "abc" "a"));

  run "edit distance" (fun () ->
      check_eq "an adjacent transposition is one edit" ~show:show_int 1 (Text.distance "truht" "truth");
      check_eq "a transposition of Greek letters is one edit" ~show:show_int 1 (Text.distance "αβγ" "βαγ");
      check_eq "an astral substitution is one edit, not four" ~show:show_int 1
        (Text.distance ("x" ^ astral) "xy");
      check_eq "a deletion" ~show:show_int 1 (Text.distance "lists" "list");
      check_eq "identical text" ~show:show_int 0 (Text.distance astral astral);
      check_eq "the nearest names, but never the name itself" ~show:show_list ["trut"; "truth"]
        (Text.nearest "truht" ["truth"; "trush"; "false"; "truht"; "trut"]);
      (* Six characters allow two edits, though they take twelve bytes. *)
      check_eq "the limit counts characters" ~show:show_list ["αβγδεζ"]
        (Text.nearest "αβγxyζ" ["αβγδεζ"]);
      check_eq "three characters allow one edit" ~show:show_list []
        (Text.nearest "αβγ" ["δεγ"]));
  finish ()
