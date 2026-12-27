(** Publication validates existing snapshots, without another theory load. *)
open Graded
open Check

let () =
  let foundation = Foundation.create (Bootstrap.create ()) in
  let name = Theory_name.of_string "Example" in
  let checked = success (check_document foundation {|/// A documented theory.
theory Example where
/// A documented theorem.
lemma truth: shows ⊤ by truth
|}) in
  let validate checked = Library_validation.check ~expected:[name] [name, checked] in
  let with_sources test =
    let directory = temporary_directory "graded-publication-sources" in
    let path = Filename.concat directory "Example.grd" in
    let original = Source.text checked.document.source in
    Out_channel.with_open_bin path (fun channel -> output_string channel original);
    test directory path original in
  run "a checked publication validates its theorem statements" (fun () ->
      let report = validate checked in
      check_eq "one theorem statement is checked" ~show:string_of_int 1 report.theorems;
      check_eq "no validation warnings" ~show:(String.concat "; ") [] report.warnings;
      check_eq "no validation failures" ~show:(String.concat "; ") [] report.failures);
  run "a source omitted from the checked closure prevents validation" (fun () ->
      let report = Library_validation.check ~expected:[name; Theory_name.of_string "Omitted"] [name, checked] in
      check "missing source is identified"
        (List.exists (fun failure -> contains failure "Omitted: source was not checked") report.failures));
  run "a checked entry cannot be counted under another name" (fun () ->
      let other = Theory_name.of_string "Other" in
      let mislabelled = Library_validation.check ~expected:[other] [other, checked] in
      check "a source cannot be counted under a different name"
        (List.exists (fun failure -> contains failure "Other: checked document is Example") mislabelled.failures);
      check "the expected source is still reported as unchecked"
        (List.exists (fun failure -> contains failure "Other: source was not checked") mislabelled.failures));
  run "theories validated from several domains are reported in name order" (fun () ->
      let validation = Library_validation.start () in
      let names = List.init 8 (fun index -> Theory_name.of_string (Printf.sprintf "Other%d" (7 - index))) in
      List.map (fun other -> Domain.spawn (fun () -> Library_validation.validate validation other checked)) names
      |> List.iter Domain.join;
      let report = Library_validation.finish validation ~expected:[] in
      check_eq "every theory is counted once" ~show:string_of_int 8 report.theories;
      check_eq "each theory's findings, in name order" ~show:(String.concat "; ")
        (List.init 8 (fun index -> Printf.sprintf "Other%d: checked document is Example" index))
        (List.filter (fun failure -> contains failure "checked document") report.failures));
  run "publication reports warnings without rejecting checked theories" (fun () ->
      let warned = success (check_document foundation {|/// See [`Missing.fact`].
theory Example where
/// A documented theorem.
lemma truth: shows ⊤ by truth
|}) in
      let report = validate warned in
      check "warnings are reported"
        (List.exists (fun warning -> contains warning "Missing.fact") report.warnings);
      check "warnings do not fail validation" (report.failures = []);
      let advised = success (check_document foundation {|/// A documented theory.
theory Example where
/// A theorem with an unused premise.
lemma spare:
  fixes P : prop
  assumes unused: P
  shows ⊤
by truth
|}) in
      check "the fixture produces information"
        (List.exists (fun (result : Theory_document.result) ->
             List.exists (fun (diagnostic : Diagnostic.t) -> diagnostic.severity = Diagnostic.Information) result.warnings) advised.results);
      check "information does not fail validation" ((validate advised).failures = []));
  run "publication reports missing theory and theorem documentation" (fun () ->
      let bare = success (check_document foundation "theory Example where\nlemma truth: shows ⊤ by truth\n") in
      let report = validate bare in
      check "missing documentation is reported" (report.warnings <> []);
      check "missing documentation does not fail validation" (report.failures = []));
  run "expected publication sources are fixed before checking" (fun () ->
      with_sources (fun directory _ _ ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          Out_channel.with_open_bin (Filename.concat directory "Later.grd") (fun _ -> ());
          let expected = Library_validation.expected_sources snapshot in
          check_eq "later additions do not become unchecked-source coverage failures"
            ~show:(fun names -> String.concat ", " (List.map Theory_name.to_string names)) [name] expected;
          check "original checked source still validates"
            ((Library_validation.check ~expected [name, checked]).failures = []);
          check "the addition is reported separately as source drift"
            (List.exists (fun change -> contains change "Later.grd: source was added")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]))));
  run "source inventory fingerprints are stable content identities" (fun () ->
      with_sources (fun directory path original ->
          let first = Library_validation.snapshot_sources [directory] in
          let identity = Library_validation.fingerprint first in
          Unix.utimes path 1. 1.;
          check_eq "timestamps do not enter the source identity" ~show:Fun.id identity
            (Library_validation.fingerprint (Library_validation.snapshot_sources [directory]));
          Out_channel.with_open_bin path (fun channel -> output_string channel (original ^ "\n"));
          check "changed bytes change the source identity"
            (identity <> Library_validation.fingerprint (Library_validation.snapshot_sources [directory]));
          Out_channel.with_open_bin path (fun channel -> output_string channel original);
          Out_channel.with_open_bin (Filename.concat directory "Later.grd") (fun _ -> ());
          check "changed inventory changes the source identity"
            (identity <> Library_validation.fingerprint (Library_validation.snapshot_sources [directory]));
          let other = temporary_directory "graded-publication-sources-other" in
          Out_channel.with_open_bin (Filename.concat other "Example.grd")
            (fun channel -> output_string channel original);
          check "the canonical root is part of the source identity"
            (identity <> Library_validation.fingerprint (Library_validation.snapshot_sources [other]))));
  run "a site's sources span the roots of its libraries" (fun () ->
      with_sources (fun directory path original ->
          let other = temporary_directory "graded-publication-sources-library" in
          let beside = Filename.concat other "Beside.grd" in
          Out_channel.with_open_bin beside (fun channel -> output_string channel original);
          (* A path beneath both roots is the first root's. *)
          Out_channel.with_open_bin (Filename.concat other "Example.grd") (fun channel -> output_string channel "shadowed");
          let snapshot = Library_validation.snapshot_sources [directory; other] in
          check "each root's sources are expected"
            (List.mem (Theory_name.of_string "Beside") (Library_validation.expected_sources snapshot));
          check "the first root's source is the one consumed"
            (Library_validation.source_changes snapshot [Library_validation.consumed name checked] = []);
          Out_channel.with_open_bin beside (fun channel -> output_string channel (original ^ "\n"));
          check "a change beneath another root is drift"
            (List.exists (fun change -> contains change "Beside.grd: source changed")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]));
          ignore path));
  run "publication detects changed and removed physical sources" (fun () ->
      with_sources (fun directory path original ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          Out_channel.with_open_bin path (fun channel -> output_string channel (original ^ "\n"));
          check "changed disk content is reported"
            (List.exists (fun change -> contains change "Example.grd: source changed")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]));
          Sys.remove path;
          check "removed source is reported"
            (List.exists (fun change -> contains change "Example.grd: source was removed")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]))));
  run "a refreshed inventory finds an edit that keeps the size and modification time" (fun () ->
      with_sources (fun directory path original ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          let identity = Library_validation.fingerprint snapshot in
          check_eq "an unchanged inventory refreshes to the same identity" ~show:Fun.id identity
            (Library_validation.fingerprint (Library_validation.refresh snapshot));
          let modified = (Unix.stat path).st_mtime in
          let edited = String.map (fun character -> if character = 'a' then 'b' else character) original in
          check "the fixture edits bytes without changing the size"
            (edited <> original && String.length edited = String.length original);
          Out_channel.with_open_bin path (fun channel -> output_string channel edited);
          Unix.utimes path modified modified;
          check "the edit is read again"
            (identity <> Library_validation.fingerprint (Library_validation.refresh snapshot));
          check "and reported as a change"
            (List.exists (fun change -> contains change "Example.grd: source changed")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]))));
  run "publication detects a transient edit consumed by the checker" (fun () ->
      with_sources (fun directory _ original ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          let transient = success (check_document foundation (original ^ "\n// A transient source edit.\n")) in
          check "unchanged filesystem and original checked text agree"
            (Library_validation.source_changes snapshot [Library_validation.consumed name checked] = []);
          check "restoring disk bytes cannot hide a different checked snapshot"
            (List.exists (fun change -> contains change "checked text differs")
               (Library_validation.source_changes snapshot [Library_validation.consumed name transient]))));
  run "an unreadable publication inventory refuses comparison cleanly" (fun () ->
      with_sources (fun directory path _ ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          Sys.remove path;
          Unix.rmdir directory;
          check "a disappearing root becomes an actionable diagnostic"
            (List.exists (fun change -> contains change "could not verify the publication source inventory")
               (Library_validation.source_changes snapshot [Library_validation.consumed name checked]))));
  run "private cache files do not change the physical publication inventory" (fun () ->
      with_sources (fun directory _ _ ->
          let snapshot = Library_validation.snapshot_sources [directory] in
          let cache = Filename.concat directory ".graded" in
          Unix.mkdir cache 0o700;
          Out_channel.with_open_bin (Filename.concat cache "Private.grd") (fun _ -> ());
          check "private cache additions are ignored"
            (Library_validation.source_changes snapshot [Library_validation.consumed name checked] = [])));
  run "a notation that no theory reads is reported across the library" (fun () ->
      let lib_name = Theory_name.of_string "Lib" and user_name = Theory_name.of_string "User" in
      let lib = success (check_document ~uri:"memory:///Lib.grd" foundation {|/// Operations with notation.
theory Lib where
/// Conjunction by another name.
def both : prop → prop → prop where both p q = (p ∧ q)
/// Disjunction by another name.
def either : prop → prop → prop where either p q = (p ∨ q)
/// A spelling nothing reads.
notation meet : infixr "⊓" at 52 = both
/// A spelling with an ASCII alternative.
notation join : infixr "⊔" | "+|+" at 51 = either
/// Notation for an included scope.
bundle Fancy where
  notation fancy_both : infixr "⋏" at 52 = both
end
/// A bundled spelling nothing reads.
bundle Unread where
  notation unread_both : infixr "⩑" at 52 = both
end
|}) in
      let user = success (check_document ~uri:"memory:///User.grd" ~imports:[lib.theory] foundation {|/// Uses of the operations.
theory User where
open import Lib
/// Read by the ASCII spelling alone.
lemma ascii: shows (⊤ +|+ ⊥) = either ⊤ ⊥ by refl
context includes Fancy where
  /// Read through the bundle.
  lemma bundled: shows (⊤ ⋏ ⊤) = both ⊤ ⊤ by refl
end
|}) in
      let report = Library_validation.check ~expected:[lib_name; user_name] [lib_name, lib; user_name, user] in
      let unused notation = List.exists (fun warning ->
          contains warning ("notation Lib." ^ notation ^ " declared in theory Lib is used by no theory")
          && contains warning "[notation.unused]") report.warnings in
      check "an unused notation is reported" (unused "meet");
      check "an unused bundled notation is reported" (unused "unread_both");
      check "a notation read by its ASCII spelling is used" (not (unused "join"));
      check "a bundled notation read where another theory includes it is used" (not (unused "fancy_both"));
      check "an unused notation is a warning, not a failure" (report.failures = []);
      let partial = Library_validation.check ~expected:[lib_name; user_name] [lib_name, lib] in
      check "a validation that misses a source reports no unused notation"
        (not (List.exists (fun warning -> contains warning "notation.unused") partial.warnings)));
  run "progress and validation include every checked source" (fun () ->
      let other_name = Theory_name.of_string "Other" in
      let other = success (check_document foundation
          "/// Another documented theory.\ntheory Other where\n/// A documented theorem.\nlemma truth: shows ⊤ by truth\n") in
      let visited = ref [] in
      let on_progress index theory = visited := (index, Theory_name.to_string theory) :: !visited in
      let report = Library_validation.check ~on_progress ~expected:[] [name, checked; other_name, other] in
      check_eq "an empty expected list does not skip checked theorem statements"
        ~show:string_of_int 2 report.theorems;
      check "each checked source reports its position in traversal order"
        (List.rev !visited = [1, "Example"; 2, "Other"]));
  finish ()
