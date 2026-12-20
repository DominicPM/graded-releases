(** A site written with the pages an earlier run cached is the site a cold
    run writes: a theory's pages are reused exactly when neither it nor
    anything it imports changed, whatever else the site holds, and a damaged
    entry is written again rather than trusted. *)
open Graded
open Graded_presentation
open Check

let sources = [
  "Base", {|/// The bottom of a chain.
theory Base where

/// A constant at the bottom.
def bottom : prop where
  bottom = ⊤
|};
  "Middle", {|/// The middle of a chain.
theory Middle where

import Base

/// A constant in the middle.
def middle : prop where
  middle = Base.bottom
|};
  "Top", {|/// The top of a chain.
theory Top where

import Base
import Middle

/// The middle holds.
lemma top_holds:
  shows Middle.middle
by (simp add: Middle.middle.def Base.bottom.def)
|};
  "Side", {|/// Beside the chain.
theory Side where

import Base

/// The bottom holds.
lemma side_holds:
  shows Base.bottom
by (simp add: Base.bottom.def)
|};
  "Chain", {|/// The whole chain.
theory Chain where

import Top
import Side
|};
  "Ops", {|/// A binary operation.
theory Ops where

/// A commutative operation.
locale Op =
  fixes op : α → α → α
  assumes comm: ∀x y. op x y = op y x
where
  /// The operation, written infix.
  bundle Notation where
    notation combine : infixr "⊕" at 8 = op
  end

  include Notation

  /// Commutativity, written with the notation.
  lemma swap:
    shows x ⊕ y = y ⊕ x
  using comm by blast
end

/// A commutative operation interpreting the first inside its own body.
locale Reversed =
  fixes op : α → α → α
  assumes comm: ∀x y. op x y = op y x
where
  /// The operation is an instance of the first locale.
  interpretation Forward: Op op
    by (rule comm)

  include Forward.Notation

  /// Commutativity through the interpreted notation.
  lemma swap_forward:
    shows x ⊕ y = y ⊕ x
  by (rule Forward.swap)
end
|};
  "DuplicateA", {|/// One proof of commutativity.
theory DuplicateA where

import Ops

context Ops.Op where
  lemma shared:
    shows op x y = op y x
  using comm by blast
end
|};
  "DuplicateB", {|/// Another proof of commutativity.
theory DuplicateB where

import Ops

context Ops.Op where
  lemma shared:
    shows op x y = op y x
  using comm by blast
end
|};
  "DuplicateRoot", {|/// Uses the locale's [`Ops.Op.shared`].
theory DuplicateRoot where

import DuplicateA
import DuplicateB
|};
  "Instance", {|/// An instance of the operation.
theory Instance where

import Ops

/// The constant-first operation on propositions.
def first : prop → prop → prop where
  first x y = ⊤

/// It is commutative.
lemma first_comm:
  shows ∀x y. first x y = first y x
by (simp add: first.def)

/// The constant-first operation as an instance.
interpretation Flags: Ops.Op first
  by (rule first_comm)

context includes Flags.Notation where
  /// The transported notation.
  lemma flags_swap:
    shows x ⊕ y = y ⊕ x
  by (rule Flags.swap)
end
|};
  "Extension", {|/// A later fact of the operation, which the instance carries.
theory Extension where

import Instance

context Ops.Op where
  /// Commutativity again.
  lemma swap_again:
    shows op x y = op y x
  using comm by blast
end
|};
  "User", {|/// Uses the fact the instance carries.
theory User where

import Extension

/// The instance's later fact.
lemma user_swap:
  shows Instance.first ⊤ ⊥ = Instance.first ⊥ ⊤
by (rule Instance.Flags.swap_again)
|};
  "Everything", {|/// Everything above.
theory Everything where

import Chain
import User
|};
  "Reader", {|/// Reads the bottom of the chain.
theory Reader where

import Base

/// The bottom holds.
lemma reader_holds:
  shows Base.bottom
by (simp add: Base.bottom.def)
|};
  "Readers", {|/// The chain and a reader beside it.
theory Readers where

import Chain
import Reader
|};
]

let base = Foundation.create (Bootstrap.create ())

(* The theories of the closure of [root], checked from [sources] with
   [edits] applied. *)
let checked ?(edits = []) root =
  let read name =
    let name = Theory_name.to_string name in
    match List.assoc_opt name edits, List.assoc_opt name sources with
    | Some text, _ | None, Some text -> Ok (Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text)
    | None, None -> Error ("no theory " ^ name) in
  let loader = match Theory_loader.load (Theory_loader.create base) ~read (Theory_name.of_string root) with
    | Ok (loader, _) -> loader
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
  List.filter_map (fun (name, (entry : Theory_loader.entry)) ->
      Option.map (fun checked -> name, Theory_document.presentation_of_checked checked) entry.checked)
    (Theory_loader.entries loader)

let rec walk path =
  if Sys.is_directory path then
    Sys.readdir path |> Array.to_list |> List.sort String.compare
    |> List.concat_map (fun child -> walk (Filename.concat path child))
  else [path, In_channel.with_open_bin path In_channel.input_all]

(* Every file of the site written from the theories, by its path below the
   site, with its contents. *)
let site ?cache ?catalogue ?(roots = []) theories =
  let output = Filename.concat (temporary_directory "graded-fragment-site-") "site" in
  let report = Site_fixture.write ?cache ?catalogue ~base ~output ~roots theories in
  check "the site is clean" (Site_fixture.clean report);
  List.map (fun (path, contents) ->
      String.sub path (String.length output) (String.length path - String.length output), contents) (walk output)

let same_site name expected actual =
  check_eq (name ^ ": the same files") ~show:(String.concat ", ") (List.map fst expected) (List.map fst actual);
  List.iter (fun (path, contents) ->
      check (name ^ ": " ^ path ^ " is the same") (List.assoc_opt path actual = Some contents)) expected

let identity = "test-identity"

let cache directory = match Fragment_cache.create ~identity directory with
  | Ok cache -> cache
  | Error reason -> failwith reason

let new_cache () = cache (Filename.concat (temporary_directory "graded-fragment-cache-") "pages")

let show = String.concat ", "

let usage_is name cache ~reused ~written ~damaged =
  let usage = Fragment_cache.usage cache in
  check_eq (name ^ ": reused") ~show reused usage.reused;
  check_eq (name ^ ": written") ~show written usage.written;
  check_eq (name ^ ": damaged") ~show damaged usage.damaged;
  check_eq (name ^ ": unwritten") ~show [] usage.unwritten

let chain = ["Base"; "Chain"; "Middle"; "Side"; "Top"]

let everything = List.sort String.compare (["Everything"; "Extension"; "Instance"; "Ops"; "User"] @ chain)

(* The cache's entries, by the theory whose pages each holds: the path of
   the first page an entry holds, after its two header lines, a count and
   a length, names it. *)
let entries directory =
  Sys.readdir directory |> Array.to_list |> List.filter (fun name -> Filename.check_suffix name ".page")
  |> List.map (fun name ->
      let path = Filename.concat directory name in
      let contents = In_channel.with_open_bin path In_channel.input_all in
      let start = ref 0 in
      for _ = 1 to 2 do start := String.index_from contents !start '\n' + 1 done;
      let length = Int64.to_int (String.get_int64_le contents (!start + 8)) in
      let page = String.sub contents (!start + 16) length in
      Filename.chop_suffix page ".html", path)

let write path contents = Out_channel.with_open_bin path (fun channel -> output_string channel contents)

let () =
  run "an unchanged second run reuses every theory's pages and writes the same site" (fun () ->
      let theories = checked "Everything" in
      let cold = site theories in
      let fresh = new_cache () in
      same_site "a first run with a cache" cold (site ~cache:fresh theories);
      usage_is "a first run" fresh ~reused:[] ~written:everything ~damaged:[];
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (site ~cache:(cache directory) theories);
      let again = cache directory in
      let warm = site ~cache:again (checked "Everything") in
      same_site "a second run" cold warm;
      usage_is "a second run" again ~reused:everything ~written:[] ~damaged:[];
      (* What the reused theories' pages cite that no theory owns still has
         its card: a transported fact, and a transported notation, which
         shows the declaration it copies as Ops's cards wrote it. *)
      let through page = Option.value ~default:"" (List.assoc_opt ("/assets/cards/through/" ^ page ^ ".js") warm) in
      check "a reused page's transported fact has its card"
        (Option.is_some (Text.find (through "Instance") "[\"fact:Instance.Flags.swap\","));
      check "a reused page's transported notation shows the declaration it copies"
        (match Text.find (through "Ops") "[\"notation:Ops.Reversed.Forward.combine\"," with
         | Some at -> Option.is_some (Text.find ~from:at (through "Ops") "<span class=\\\"k\\\">notation</span> combine : infixr")
         | None -> false));
  run "a root fragment includes the rendered catalogue" (fun () ->
      let theories = checked "Chain" in
      let roots = [Theory_name.of_string "Chain"] in
      let catalogue result = Catalogue.parse ("## Results\n\n| Result | Fact | Grade |\n| --- | --- | --- |\n"
          ^ "| " ^ result ^ " | `Top.top_holds` | I |\n") in
      let first = catalogue "The middle holds" and edited = catalogue "The middle proposition holds" in
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      let fresh = cache directory in
      ignore (site ~cache:fresh theories);
      let rooted = cache directory in
      let cold = site ~roots ~catalogue:first theories in
      same_site "the first rooted run" cold (site ~cache:rooted ~roots ~catalogue:first theories);
      usage_is "rooted" rooted ~reused:["Base"; "Middle"; "Side"; "Top"] ~written:["Chain"] ~damaged:[];
      let warm = cache directory in
      same_site "the second rooted run" cold (site ~cache:warm ~roots ~catalogue:first theories);
      usage_is "warm rooted" warm ~reused:chain ~written:[] ~damaged:[];
      let changed = cache directory in
      let revised = site ~roots ~catalogue:edited theories in
      same_site "the changed overview" revised (site ~cache:changed ~roots ~catalogue:edited theories);
      usage_is "catalogue changed" changed ~reused:["Base"; "Middle"; "Side"; "Top"] ~written:["Chain"] ~damaged:[];
      check "the different catalogue is shown"
        (List.assoc "/Chain.html" cold <> List.assoc "/Chain.html" revised));
  run "root fragments follow the indexed owner of a shared declaration" (fun () ->
      let loaded = checked "DuplicateRoot" in
      let theory name =
        List.find (fun (theory, _) -> Theory_name.to_string theory = name) loaded in
      let additions left right = List.map theory ["Ops"; left; right; "DuplicateRoot"] in
      let left = additions "DuplicateA" "DuplicateB" in
      let right = additions "DuplicateB" "DuplicateA" in
      let roots = List.map Theory_name.of_string ["DuplicateRoot"; "DuplicateA"; "DuplicateB"; "Ops"] in
      let href owner = "href=\"" ^ owner ^ ".html#fact%3AOps.Op.shared\"" in
      let root_page ?cache additions =
        let dir = temporary_directory "graded-root-owner-" in
        let bodies = Filename.concat dir "bodies" in
        let extraction = Documentation_snapshot_extraction.start ?cache ~base ~bodies ~roots
            ~diagnostic_source:"fixture" ~source_fingerprint:(String.make 64 '0')
            ~documentation_fingerprint:(String.make 64 '0') () in
        List.iter (fun (theory, checked) -> Documentation_snapshot_extraction.add extraction theory checked) additions;
        let result = Documentation_snapshot_extraction.finish extraction in
        let page = List.find (fun (page : Documentation_snapshot.page) -> page.path = "DuplicateRoot.html") result.pages in
        Documentation_snapshot.page_body result.bodies page in
      let first = root_page left and second = root_page right in
      check "first owner appears on the cold root"
        (Option.is_some (Text.find first (href "DuplicateA")));
      check "changed owner appears on the cold root"
        (Option.is_some (Text.find second (href "DuplicateB")));
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (root_page ~cache:(cache directory) left);
      check "the warm root uses the current owner"
        (Option.is_some (Text.find (root_page ~cache:(cache directory) right) (href "DuplicateB"))));
  run "an edited theory is written again with exactly the theories importing it" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (site ~cache:(cache directory) (checked "Chain"));
      let edits = ["Middle", {|/// The middle of a chain, documented anew.
theory Middle where

import Base

/// A constant in the middle, which is the bottom.
def middle : prop where
  middle = Base.bottom
|}] in
      let edited = checked ~edits "Chain" in
      let warm = cache directory in
      same_site "after the edit" (site edited) (site ~cache:warm edited);
      usage_is "after the edit" warm ~reused:["Base"; "Side"] ~written:["Chain"; "Middle"; "Top"] ~damaged:[]);
  run "a page shows what theories outside its imports decide, while its fragment is reused" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      let first = site ~cache:(cache directory) (checked "Chain") in
      let theories = checked "Readers" in
      let warm = cache directory in
      let cold = site theories in
      same_site "with a new reader" cold (site ~cache:warm theories);
      usage_is "with a new reader" warm ~reused:chain ~written:["Reader"; "Readers"] ~damaged:[];
      let page files = Option.value ~default:"" (List.assoc_opt "/Base.html" files) in
      check "the bottom's page lists the new reader among its users"
        (Option.is_some (Text.find (page cold) "reader_holds") && Option.is_none (Text.find (page first) "reader_holds")));
  run "a damaged entry is written again, not trusted" (fun () ->
      let theories = checked "Chain" in
      let cold = site theories in
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (site ~cache:(cache directory) theories);
      let entries = entries directory in
      let entry name = List.assoc name entries in
      let contents name = In_channel.with_open_bin (entry name) In_channel.input_all in
      (* A byte of Base's pages changed, Middle's cut short, Top's replaced
         by Side's whole entry, and Chain's open to other users. *)
      let base = Bytes.of_string (contents "Base") in
      let last = Bytes.length base - 1 in
      Bytes.set base last (Char.chr (Char.code (Bytes.get base last) lxor 1));
      write (entry "Base") (Bytes.to_string base);
      let middle = contents "Middle" in
      write (entry "Middle") (String.sub middle 0 (String.length middle / 2));
      write (entry "Top") (contents "Side");
      Unix.chmod (entry "Chain") 0o666;
      let warm = cache directory in
      same_site "with damaged entries" cold (site ~cache:warm theories);
      usage_is "with damaged entries" warm ~reused:["Side"] ~written:["Base"; "Chain"; "Middle"; "Top"]
        ~damaged:["Base"; "Chain"; "Middle"; "Top"];
      let again = cache directory in
      same_site "once written again" cold (site ~cache:again theories);
      usage_is "once written again" again ~reused:chain ~written:[] ~damaged:[]);
  run "a cache other users could write is refused" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      Unix.mkdir directory 0o700;
      Unix.chmod directory 0o777;
      check "a shared cache is refused"
        (Fragment_cache.create ~identity directory
         = Error (directory ^ ": the cache of written pages is writable by other users"));
      let linked = directory ^ "-link" in
      Unix.symlink directory linked;
      check "a link to a cache is refused"
        (Fragment_cache.create ~identity linked = Error (linked ^ ": the cache of written pages is not a directory")));
  run "another program's entries are not read" (fun () ->
      let theories = checked "Chain" in
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (site ~cache:(cache directory) theories);
      let other = match Fragment_cache.create ~identity:"another-program" directory with
        | Ok cache -> cache
        | Error reason -> failwith reason in
      ignore (site ~cache:other theories);
      usage_is "another program" other ~reused:[] ~written:chain ~damaged:[]);
  run "unused entries are forgotten beyond the limit, but not what this run used" (fun () ->
      let directory = Filename.concat (temporary_directory "graded-fragment-cache-") "pages" in
      ignore (site ~cache:(cache directory) (checked "Chain"));
      let edits = ["Base", {|/// The bottom of a chain, anew.
theory Base where

/// A constant at the bottom.
def bottom : prop where
  bottom = ⊤
|}] in
      let warm = cache directory in
      ignore (site ~cache:warm (checked ~edits "Chain"));
      check_eq "both runs' entries are kept within the limit" ~show:string_of_int 10
        (Fragment_cache.forget_unused warm; List.length (entries directory));
      Fragment_cache.forget_unused ~limit:0 warm;
      check_eq "only this run's entries are kept beyond it" ~show chain
        (List.sort String.compare (List.map fst (entries directory))));
  finish ()
