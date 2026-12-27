(** A generated site escapes everything it shows, and every link and popup it
    makes reaches its target. *)
open Graded
open Check

let theories = [
  "Other", {|/// Material cited from elsewhere.
theory Other where

/// A fact to cite.
lemma shared: shows ⊤ by truth
|};
  "Fixture", {|/// A fixture: <script>alert(1)</script> & $x<y$, citing [`Other.shared`].
theory Fixture where

import Other

/// Two states.
///
/// ```mermaid The states, <b>exchanged</b>
/// graph LR
///   Off --> On
/// ```
///
/// ```tikz A segment from $0$ to $1$
/// \begin{tikzpicture}
///   \draw (0,0) -- (1,0) node[right] {$x<y$};
/// \end{tikzpicture}
/// ```
///
/// ```tikz Repeated segment
/// \begin{tikzpicture}
///   \draw (0,0) -- (1,0) node[right] {$x<y$};
/// \end{tikzpicture}
/// ```
data flag
  /// The first.
  = Off
  /// The second.
  | On

/// Continuations over a value type.
alias continuation α = (α → prop) → prop

/// Identity over flag continuations.
def flag_continuation : continuation flag → continuation flag where
  flag_continuation x = x

/// Identity over proposition continuations.
def proposition_continuation : continuation prop → continuation prop where
  proposition_continuation x = x

/// Exchange them.
fun flip : flag → flag where
  flip Off = On |
  flip On = Off

/// Flipping, written prefix.
notation flipped : prefix "<~" at 900 = flip

/// Flipping twice, which [`flipped`] writes prefix.
///
/// #1000theorems:Q1 #100theorems:25
theorem twice: shows flip (flip Off) = Off
proof -
  // A remark: </pre><b>bold</b>
  have flip Off = On
    using Other.shared
    by (simp add: flip.simps)
  then show ?thesis
    by (simp add: flip.simps)
qed

declare twice [simp]

/// Types with a chosen element.
class pointed α where
  point : α

/// The chosen element is itself.
///
/// #1000theorems:Q1X
lemma point_itself:
    fixes α : {pointed}
      and x : α
  assumes x = point
    shows x = point
  by assumption

/// A carrier with a chosen base point.
locale Based =
  fixes base : flag
  assumes based: base = Off
where
  /// The base point is the first state.
  lemma base_off:
    shows base = Off
    by (rule based)
end

namespace Inner where
  /// Flipping the base point.
  def flip_base : flag where
    flip_base = flip Off
end

context Based where
  /// Flipping the base point gives the second state.
  lemma base_flipped:
    shows flip base = On
    by (simp add: based flip.simps)
end
|};
  "Extra", {|/// More about the base point, in the reopened locale.
///
/// ## Where it is used
///
/// The base point names the state a flip starts from.
theory Extra where

import Fixture

context Fixture.Based where
  /// The base point is not the second state.
  ///
  /// #nolist:7 #100theorems:Q5
  lemma base_not_on:
    shows base ≠ On
    by (simp add: based)
end
|};
  "Bundled", {|/// Notation declared inside a reusable bundle.
theory Bundled where

open import Fixture

/// Prefix notation for the existing flip operation.
bundle FlipNotation where
  notation flipped_again : prefix "<~~" at 900 = flip
  notation flipped_after : postfix "~~>" at 900 = flip
end

context includes FlipNotation where
  /// The bundled notation computes as its underlying operation does.
  lemma bundled_flip:
    shows <~~ Off = On
  by (simp add: flip.simps)
end
|};
  "SearchArticle", (
    "/// A concise introduction.\n///\n/// " ^ String.concat " " (List.init 50 (fun _ -> "background"))
    ^ "\n///\n/// Later exposition introduces latearticlekeyword.\n"
    ^ "theory SearchArticle where\n\n"
    ^ "/// This section explains sectiononlykeyword.\nsection Reading\n\n"
    ^ "/// A named proposition for the end of a long statement.\ndef rare_tail_token : prop where\n  rare_tail_token = ⊤\n\n"
    ^ "/// A short declaration summary.\n///\n/// " ^ String.concat " " (List.init 50 (fun _ -> "explanation"))
    ^ "\n///\n/// Later declaration prose contains latedeclarationkeyword and $\\alpha\\leq\\beta$.\n///\n"
    ^ "/// ```mermaid A captioned search diagram\n/// flowchart LR\n/// rawdiagramimplementationtoken --> B\n/// ```\n"
    ^ "lemma long_statement:\n  assumes premise: " ^ String.concat " ∧ " (List.init 100 (fun _ -> "⊤")) ^ " ∧ rare_tail_token\n"
    ^ "  shows " ^ String.concat " ∧ " (List.init 100 (fun _ -> "⊤")) ^ " ∧ rare_tail_token\n  by assumption\n");
  "ArticleDoubleHeadings", {|/// An article whose author starts headings at level two.
///
/// ## Overview
///
/// ### More detail
///
/// #### A deeper detail
///
/// ##### The final detail
theory ArticleDoubleHeadings where

/// ### Inside the formal section
///
/// #### Its detail
section Construction
|};
  "ArticleRoot", {|/// # An author's library
///
/// ## Subjects
///
/// ### Reading a theory
///
/// ## Notable results
///
/// ## Lists
theory ArticleRoot where
|};
  "ArticleHeadings", {|/// An introduction with a navigable article.
///
/// # Construction
///
/// | Subject | Description |
/// | --- | --- |
/// | `A.Very.Long.Theory.Identifier.With.Many.Components` | A table entry. |
///
/// Read the [details](#details).
///
/// ## Details
///
/// # Construction
///
/// # !!!
///
/// # !!!
///
/// ## [Further reading][reading]
///
/// [reading]: https://example.org/reading
theory ArticleHeadings where

/// # Construction
///
/// ## A smaller detail
section Construction

/// The first result.
///
/// # Construction
///
/// ## A smaller detail
lemma first: shows ⊤ by truth

section Construction

/// The second result.
lemma second: shows ⊤ by truth
|};
  "Wide", {|/// A datatype whose case analysis has many long equations.
theory Wide where

/// Sixty values.
data wide
  = W1
  | W2
  | W3
  | W4
  | W5
  | W6
  | W7
  | W8
  | W9
  | W10
  | W11
  | W12
  | W13
  | W14
  | W15
  | W16
  | W17
  | W18
  | W19
  | W20
  | W21
  | W22
  | W23
  | W24
  | W25
  | W26
  | W27
  | W28
  | W29
  | W30
  | W31
  | W32
  | W33
  | W34
  | W35
  | W36
  | W37
  | W38
  | W39
  | W40
  | W41
  | W42
  | W43
  | W44
  | W45
  | W46
  | W47
  | W48
  | W49
  | W50
  | W51
  | W52
  | W53
  | W54
  | W55
  | W56
  | W57
  | W58
  | W59
  | W60

/// Two values.
data narrow
  = Left
  | Right
|};
  "Provenance", {|/// Declarations whose popups say where each comes from, citing
/// [`Foundation.unique_choice`], [`Prelude.Nat.suc_inj`] and
/// [`Prelude.Product.fst_pair`].
theory Provenance where

import Prelude.Product

/// Two states.
data flag
  /// The first.
  = Off
  /// The second.
  | On

/// A binary operation.
locale Op =
  fixes op : α → α → α
  assumes comm: ∀x y. op x y = op y x
where
  /// The operation, written infix.
  bundle Notation where
    notation combine : infixr "⊕" at 8 = op
  end

  include Notation

  /// The operation applied to a value and itself.
  def square : α → α where
    square x = x ⊕ x

  /// Commutativity, written with the notation.
  lemma swap:
    shows x ⊕ y = y ⊕ x
  using comm by blast
end

/// Flags with a constant-first operation.
def first : flag → flag → flag where
  first x y = Off

/// The constant operation is commutative.
lemma first_comm:
  shows ∀x y. first x y = first y x
by (simp add: first.def)

/// The constant-first operation as an instance.
interpretation Flags: Op first
  by (rule first_comm)

context includes Flags.Notation where
  /// The transported notation.
  lemma flags_swap:
    shows x ⊕ y = y ⊕ x
  by (rule Flags.swap)
end

/// A commutative operation interpreting another inside its own body.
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

/// The transported definition.
lemma flags_square:
  shows Flags.square Off = Off
by (simp add: Flags.square.def first.def)

/// The bootstrap's pairs and the logic's naturals.
lemma pair_first:
  shows Prelude.Product.fst (Prelude.Product.pair Off On) = Off ∧ Suc Zero ≠ Zero
by (simp add: Prelude.Product.fst_pair)
|};
  "Prelude.Product", {|/// The theory documenting the bootstrap's pairs.
theory Prelude.Product where

/// The first projection of a pair, restated.
lemma first_of_pair:
  shows fst (pair x y) = x
by (rule fst_pair)
|};
  "Linking", {|/// Two theories, neither importing the other, one citing the other.
theory Linking where

import Linking.Citing
import Linking.Cited
|};
  "Linking.Citing", {|/// Cites [`theory@Linking.Cited`], which it does not import, and [`theory@Elsewhere.Target`], which no page shows.
theory Linking.Citing where

/// A constant whose documentation also cites [`theory@Linking.Cited`] and [`theory@Elsewhere.Target`].
def citing : prop where
  citing = ⊤
|};
  "Linking.Cited", {|/// A theory another cites without importing it.
theory Linking.Cited where

/// A constant.
def cited : prop where
  cited = ⊤
|};
  "Elsewhere.Target", {|/// A theory outside every site here.
theory Elsewhere.Target where
|};
  "Afterwards", {|/// A theory, named before the one it imports, that uses a transported fact.
theory Afterwards where

import Later

/// The transported fact, used again.
lemma afterwards_use:
  shows Provenance.first On Off = Provenance.first Off On
by (rule Provenance.Flags.swap_again)
|};
  "Later", {|/// A locale fact declared after the interpretation that carries it.
theory Later where

import Provenance

context Provenance.Op where
  /// Commutativity again, declared later.
  lemma swap_again:
    shows op x y = op y x
  using comm by blast
end

/// Uses the fact the later declaration carried across the interpretation.
lemma later_use:
  shows Provenance.first Off On = Provenance.first On Off
by (rule Provenance.Flags.swap_again)
|};
  "Atlas", {|/// A library of shapes.
theory Atlas where

import Other public
import Shapes.Shapes public
|};
  "Shapes.Shapes", {|/// Shapes in the plane, from points to triangles.
theory Shapes.Shapes where

import Shapes.Basic public
import Shapes.Polygons.Triangles public
|};
  "Shapes.Basic", {|/// Points, and what holds of every one.
theory Shapes.Basic where

/// Every point is a point.
lemma point: shows ⊤ by truth

/// Every point is still a point.
lemma still_point: shows ⊤ by truth
|};
  "Shapes.Polygons.Triangles", {|/// Triangles, the polygons with three sides.
theory Shapes.Polygons.Triangles where

/// A triangle is a polygon.
lemma polygon: shows ⊤ by truth
|};
  "Nested.Interactive", {|/// A moving figure.
///
/// ~~~interactive The point moves along the segment
/// assets/diagrams/example.js
/// ~~~
theory Nested.Interactive where

/// A heading also holds an external figure.
///
/// ~~~interactive A second view with $\alpha\leq\beta$
/// assets/diagrams/example.js
/// ~~~
section Construction
|};
  "Shelf.Figured", {|/// A theory of another library, with figures of its own.
///
/// ~~~interactive The shelf's own figure
/// assets/diagrams/shelf/own.js
/// ~~~
///
/// ~~~interactive The figure that the other library also holds
/// assets/diagrams/example.js
/// ~~~
theory Shelf.Figured where

import Nested.Interactive
|};
  "Gathered", {|/// Everything about the fixture, gathered.
theory Gathered where

import Extra public
import Other public
|};
  "Popular", {|/// A fact many others cite.
theory Popular where

/// The fact they cite.
lemma cited: shows ⊤ by truth
|} ^ String.concat "" (List.init 45 (fun index -> Printf.sprintf {|
/// Citing it, %d.
lemma citing_%d: shows ⊤ by (rule cited)
|} index index))]

let read name = match List.assoc_opt (Theory_name.to_string name) theories with
  | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
  | None -> Error ("no theory " ^ Theory_name.to_string name)

(* Every value of an attribute in a page. *)
let values name html =
  let pattern = " " ^ name ^ "=\"" in
  let rec scan from found = match String.index_from_opt html from ' ' with
    | Some index when index + String.length pattern <= String.length html
                      && String.sub html index (String.length pattern) = pattern ->
        let start = index + String.length pattern in
        let stop = String.index_from html start '"' in
        scan stop (String.sub html start (stop - start) :: found)
    | Some index -> scan (index + 1) found
    | None -> found in
  scan 0 []

(* A style sheet's text with each light-dark(light, dark) replaced by its
   light value. *)
let light_values text =
  let opening = "light-dark(" in
  let buffer = Buffer.create (String.length text) in
  let rec copy from = match Text.find ~from text opening with
    | None -> Buffer.add_substring buffer text from (String.length text - from)
    | Some start ->
        Buffer.add_substring buffer text from (start - from);
        let rec scan index depth comma =
          match text.[index] with
          | '(' -> scan (index + 1) (depth + 1) comma
          | ')' when depth = 0 -> index, Option.get comma
          | ')' -> scan (index + 1) (depth - 1) comma
          | ',' when depth = 0 && comma = None -> scan (index + 1) depth (Some index)
          | _ -> scan (index + 1) depth comma in
        let first = start + String.length opening in
        let stop, comma = scan first 0 None in
        Buffer.add_string buffer (String.trim (String.sub text first (comma - first)));
        copy (stop + 1) in
  copy 0;
  Buffer.contents buffer

(* The key of every popup a page's references open, as site.js reads it:
   the value of data-e, or, where it is bare, the declaration the link's
   target names. *)
let popup_keys html =
  let decode text =
    let buffer = Buffer.create (String.length text) in
    let rec go index =
      if index < String.length text then
        if text.[index] = '%' then (Buffer.add_char buffer (Char.chr (int_of_string ("0x" ^ String.sub text (index + 1) 2))); go (index + 3))
        else (Buffer.add_char buffer text.[index]; go (index + 1)) in
    go 0; Buffer.contents buffer in
  let rec scan from found = match Text.find ~from html " data-e" with
    | None -> List.sort_uniq compare found
    | Some at ->
        let after = at + String.length " data-e" in
        if html.[after] = '=' then
          let stop = String.index_from html (after + 2) '"' in
          scan stop (String.sub html (after + 2) (stop - after - 2) :: found)
        else
          let opening = String.rindex_from html at '<' in
          let tag = String.sub html opening (at - opening) in
          let start = Option.get (Text.find tag "href=\"") + 6 in
          let href = String.sub tag start (String.index_from tag start '"' - start) in
          let key = match String.index_opt href '#' with
            | Some hash -> decode (String.sub href (hash + 1) (String.length href - hash - 1))
            | None -> "theory:" ^ Filename.remove_extension href in
          scan after (key :: found) in
  scan 0 []

let strip_tags html =
  let buffer = Buffer.create (String.length html) in
  let tag = ref false in
  String.iter (function
      | '<' -> tag := true
      | '>' -> tag := false
      | character when not !tag -> Buffer.add_char buffer character
      | _ -> ()) html;
  Buffer.contents buffer

let card_assets output =
  let read path = if Sys.file_exists path then In_channel.with_open_bin path In_channel.input_all else "" in
  let rec files path =
    if Sys.is_directory path then
      Sys.readdir path |> Array.to_list |> List.sort String.compare
      |> List.concat_map (fun name -> files (Filename.concat path name))
    else [read path] in
  String.concat "" (read (Filename.concat output "assets/cards.js") :: files (Filename.concat output "assets/cards"))

(* The synthetic prelude, whose natural numerals number the fixture's
   enumerations, beneath the theories the site presents. *)
let base = Numeral_prelude.fresh ()

(* The items a search shard's script, written in one part, assigns,
   between its prefix and its closing parentheses. *)
let assigned output path prefix =
  let source = In_channel.with_open_bin (Filename.concat output path) In_channel.input_all in
  let line = List.find (String.starts_with ~prefix) (String.split_on_char '\n' source) in
  let closing = String.length line - String.rindex line ']' - 1 in
  Graded_wire.Json.parse (String.sub line (String.length prefix) (String.length line - String.length prefix - closing))

(* Every entry's statement and prose, from the search's shards of text in
   order. *)
let search_texts output =
  let rec shards number =
    let path = Printf.sprintf "assets/search/text/%d.js" number in
    if not (Sys.file_exists (Filename.concat output path)) then []
    else match assigned output path (Printf.sprintf "(window.gradedSearchText||={})[%d]=(" number) with
      | Graded_wire.Json.Array entries ->
          List.map (function Graded_wire.Json.Array [String statement; String prose] -> statement, prose | _ -> assert false) entries
          @ shards (number + 1)
      | _ -> assert false in
  shards 0

(* The entries whose statement (0) or prose (1) has a term, from the
   search's shard of terms for its key. *)
let search_term output key term which =
  let hex = String.concat "" (List.map (fun character -> Printf.sprintf "%02x" (Char.code character)) (List.of_seq (String.to_seq key))) in
  let path = "assets/search/terms/" ^ hex ^ ".js" in
  if not (Sys.file_exists (Filename.concat output path)) then []
  else match assigned output path ("(window.gradedSearchTerms||={})[" ^ Graded_wire.Json.encode (String key) ^ "]=(Object.fromEntries(") with
    | Graded_wire.Json.Array terms ->
        let terms = List.map (function Graded_wire.Json.Array [String term; lists] -> term, lists | _ -> assert false) terms in
        (match List.assoc_opt term terms with
         | Some (Graded_wire.Json.Array lists) ->
             let steps = match List.nth lists which with Graded_wire.Json.Array steps -> List.map Graded_wire.Json.as_integer steps | _ -> assert false in
             let rec decode last = function
               | [] -> []
               | step :: rest when step < 0 -> List.init (- step) (fun offset -> last + 1 + offset) @ decode (last - step) rest
               | step :: rest -> (last + step) :: decode (last + step) rest in
             decode (-1) steps
         | _ -> [])
    | _ -> assert false

(* The search index's rows as the browser spells them out: kind, name, link,
   keyword and tags, from rows that name their theory, kind and keyword by
   position and their name within the theory. *)
let search_rows output =
  let open Graded_wire.Json in
  let read path = In_channel.with_open_bin (Filename.concat output path) In_channel.input_all in
  let value ~prefix ~suffix source =
    let line = List.find (String.starts_with ~prefix) (String.split_on_char '\n' source) in
    parse (String.sub line (String.length prefix) (String.length line - String.length prefix - String.length suffix)) in
  let strings = function Array items -> List.map (function String text -> text | _ -> assert false) items | _ -> assert false in
  match value ~prefix:"window.gradedSearch=" ~suffix:";" (read "assets/search-index.js") with
  | Object fields ->
      let words = Array.of_list (strings (List.assoc "words" fields))
      and theories = Array.of_list (strings (List.assoc "theories" fields)) in
      (match value ~prefix:"window.gradedSearchEntries=(" ~suffix:");" (read "assets/search/entries.js") with
       | Array entries -> List.map (function
           | Array (kind :: keyword :: theory :: local :: optional) ->
               let kind = words.(as_integer kind) and keyword = words.(as_integer keyword) in
               let home = theories.(as_integer theory) in
               let name = match local with
                 | String "" -> home
                 | String local -> home ^ "." ^ local
                 | Array [String name] -> name
                 | _ -> assert false in
               let page = home ^ ".html" in
               let tags = match optional with tags :: _ -> strings tags | [] -> [] in
               let href = match optional, local with
                 | [_; _; String anchor], _ -> page ^ "#" ^ anchor
                 | _, String "" -> page
                 | _ -> page ^ "#" ^ Graded_presentation.Html.fragment (kind ^ ":" ^ name) in
               kind, name, href, keyword, tags
           | _ -> assert false) entries
       | _ -> assert false)
  | _ -> assert false

(* Every file of a site frozen from these theories, added in this order,
   with its path below the site. *)
let files ~jobs theories =
  let output = temporary_directory "graded-parallel-freeze" in
  ignore (Site_fixture.write ~jobs ~base ~output ~roots:[] theories);
  Sys.readdir output |> Array.to_list |> List.sort String.compare
  |> List.concat_map (fun name ->
      let rec walk path =
        if Sys.is_directory path then
          Sys.readdir path |> Array.to_list |> List.sort String.compare
          |> List.concat_map (fun child -> walk (Filename.concat path child))
        else [String.sub path (String.length output) (String.length path - String.length output),
              In_channel.with_open_bin path In_channel.input_all] in
      walk (Filename.concat output name))

let checked ?(root = "Fixture") () =
  let loader = match Theory_loader.load (Theory_loader.create base) ~read (Theory_name.of_string root) with
    | Ok (loader, _) -> loader
    | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
  List.filter_map (fun (name, (entry : Theory_loader.entry)) ->
      Option.map (fun checked -> name, Theory_document.presentation_of_checked checked) (Theory_loader.checked entry))
    (Theory_loader.entries loader)

(* A store for what a site of cards keeps on disk, of its own. *)
let card_store () =
  Graded_presentation.Documentation_snapshot.Bodies.create (Filename.concat (temporary_directory "graded-card-store-") "bodies")

let () =
  run "entity indexes retain no presentation" (fun () ->
      let open Graded_presentation in
      let index, retained =
        let theories = checked () in
        let fixture = (List.assoc (Theory_name.of_string "Fixture") theories : Theory_document.Presentation.t) in
        let retained = Weak.create 3 in
        Weak.set retained 0 (Some (Obj.repr fixture));
        Weak.set retained 1 (Some (Obj.repr fixture.theory));
        Weak.set retained 2 (Some (Obj.repr fixture.results));
        Entity_index.build ~summarise:(fun _ _ _ -> Html.text "summary") theories, retained in
      Domain_cache.clear ();
      Gc.full_major ();
      Gc.full_major ();
      List.iteri (fun slot what -> check ("the index does not retain the " ^ what) (Weak.get retained slot = None))
        ["presentation"; "final executable theory"; "checked command results"];
      check "the index keeps a theory's row: its results counted and its summary written"
        (Option.exists (fun (theory : Entity_index.theory) -> theory.results > 0 && Html.to_string theory.summary = "summary")
           (Entity_index.theory index (Theory_name.of_string "Fixture"))));
  run "whole documentation snapshots release executable theories" (fun () ->
      let frozen, presentation, final_theory, output =
        let theories = checked () in
        let fixture = (List.assoc (Theory_name.of_string "Fixture") theories : Theory_document.Presentation.t) in
        let presentation = Weak.create 1 and final_theory = Weak.create 1 in
        Weak.set presentation 0 (Some fixture);
        Weak.set final_theory 0 (Some fixture.theory);
        Site_fixture.freeze ~base ~roots:[Theory_name.of_string "Fixture"] theories, presentation, final_theory,
        Filename.concat (temporary_directory "graded-snapshot-publication-") "site" in
      Gc.full_major ();
      check "the snapshot does not retain a presentation projection" (Weak.get presentation 0 = None);
      check "the snapshot does not retain a final executable theory" (Weak.get final_theory 0 = None);
      let summary = Site_fixture.summary frozen in
      check "the snapshot freezes every theory and source page"
        (summary.page_count >= 2 * summary.theory_count + 2);
      check "the snapshot freezes canonical search rows and indexed declarations"
        (summary.search_count > 0 && summary.indexed_declarations > 0);
      check "the snapshot records every TikZ placeholder with unescaped alternative text"
        (summary.picture_alternatives <> []
         && List.for_all (fun alt -> not (contains alt "&amp;")) summary.picture_alternatives);
      let rendered = Site_fixture.render ~output frozen in
      check "the renderer accepts the producer's captured assets and pages"
        (rendered.pages = summary.page_count && Sys.file_exists (Filename.concat output "index.html")));
  run "a fact's signature shows its statements within a bound and counts the rest" (fun () ->
      let theory = (List.assoc (Theory_name.of_string "Wide") (checked ~root:"Wide" ()) : Theory_document.Presentation.t).theory in
      let signature name =
        Graded_editor.Entity_signature.(text (fact theory (Option.get (Theory.find_fact theory (Ident.of_string name))))) in
      let wide = signature "Wide.wide.case.simps" and narrow = signature "Wide.narrow.case.simps" in
      check "sixty equations, each naming sixty constructors, are cut short"
        (String.length wide <= 2 * Graded_editor.Entity_signature.shown_statement_bytes
         && contains wide "more statements, not shown");
      check "the equations shown begin with the first" (contains wide "W1");
      check "a short fact shows every statement" (contains narrow "Left" && contains narrow "Right"
                                                  && not (contains narrow "not shown")));
  run "source content is pure inner HTML until the shared frame is added" (fun () ->
      let open Graded_presentation in
      let theories = checked () in
      let index = Entity_index.build ~summarise:(fun _ _ _ -> Html.empty) theories in
      let site = Entity_card.site index ~base ~tags:(Tag_index.build [] theories) ~store:(card_store ()) ~scopes:(Entity_scope.create ()) in
      let name = Theory_name.of_string "Fixture" in
      let fixture = (List.assoc name theories : Theory_document.Presentation.t) in
      let cards = Entity_card.create site name fixture ~source:(fun _ -> None) in
      let page = Source_page.content cards name fixture (Theory_page.source index fixture) in
      check "the page body carries no document frame" (not (contains (Html.to_string page.body_html) "<!DOCTYPE html>"));
      check "commands without one result each are refused, naming their theory"
        (match Entity_index.commands name {fixture with results = List.tl fixture.results} with
         | _ -> false
         | exception Invalid_argument message -> contains message "Fixture"));
  run "a site is the same whichever of two unrelated theories is frozen first" (fun () ->
      let theories = checked ~root:"Linking" () in
      let citing = Theory_name.of_string "Linking.Citing" and cited = Theory_name.of_string "Linking.Cited" in
      let root = Theory_name.of_string "Linking" in
      (* Checking may finish either of the two first; the root, which
         imports both, comes last. *)
      let ordered first second =
        let others = List.filter (fun (name, _) ->
            not (List.exists (fun named -> Theory_name.to_string named = Theory_name.to_string name) [first; second; root]))
            theories in
        others @ List.map (fun name -> name, List.assoc name theories) [first; second; root] in
      let cited_first = files ~jobs:1 (ordered cited citing) and citing_first = files ~jobs:4 (ordered citing cited) in
      check "the site has the citing theory's page" (List.mem_assoc "/Linking.Citing.html" cited_first);
      check "every file is the same in either order" (cited_first = citing_first);
      let page = List.assoc "/Linking.Citing.html" citing_first in
      check "a theory with a page is linked, though frozen after its citer"
        (contains page "<a class=\"ref\" href=\"Linking.Cited.html\" data-e>");
      check "a theory without a page is not linked"
        (contains page "<span class=\"ref\" data-e=\"theory:Elsewhere.Target\">" && not (contains page "href=\"Elsewhere.Target.html\""));
      check "no deferred reference is left in any file"
        (List.for_all (fun (_, contents) -> not (contains contents "graded-theory")) citing_first);
      (* A theory's page is frozen as it checks, whether or not the theory it
         cites has checked yet; the page must not depend on which. *)
      let open Graded_presentation in
      let body declared =
        let index = Entity_index.create () in
        List.iter (fun name -> Entity_index.declare index ~summarise:(fun _ _ _ -> Html.empty) name (List.assoc name theories)) declared;
        let site = Entity_card.site index ~base ~tags:(Tag_index.create []) ~store:(card_store ()) ~scopes:(Entity_scope.create ()) in
        let presentation = List.assoc citing theories in
        let cards = Entity_card.create site citing presentation ~source:(fun _ -> None) in
        (Theory_page.content cards ~headers:(fun _ -> None) citing presentation (Theory_page.source index presentation)).body_html |> Html.to_string in
      let others = List.filter_map (fun (name, _) ->
          if List.mem (Theory_name.to_string name) ["Linking"; "Linking.Citing"; "Linking.Cited"] then None else Some name) theories in
      check "a page frozen before the theory it cites is declared is the page frozen after"
        (body (others @ [citing]) = body (others @ [cited; citing]));
      let cards = List.assoc "/assets/cards/Linking.Citing.js" citing_first in
      check "a card links a theory with a page, its quotes escaped as JSON"
        (contains cards "<a class=\\\"ref\\\" href=\\\"Linking.Cited.html\\\">"));
  run "a theory another site publishes is linked there and has no page here" (fun () ->
      let open Graded_presentation in
      let theories = checked ~root:"Linking" () in
      let cited = Theory_name.of_string "Linking.Cited" in
      let published theory = if Theory_name.to_string theory = "Linking.Cited" then Some "https://example.org/cited" else None in
      let index = Entity_index.build ~published ~summarise:(fun _ _ _ -> Html.empty) theories in
      check_eq "a declaration links beneath the site's address" ~show:(Option.value ~default:"none")
        (Some "https://example.org/cited/Linking.Cited.html#constant%3ALinking.Cited.cited")
        (Option.bind (Entity_index.entity Documentation.Constant "Linking.Cited.cited") (Entity_index.href index));
      check_eq "the theory links to its page there" ~show:(Option.value ~default:"none")
        (Some "https://example.org/cited/Linking.Cited.html") (Entity_index.href index (Documentation.theory_entity cited));
      check "it is not among the theories with pages here"
        (not (List.exists (fun (theory : Entity_index.theory) -> Theory_name.to_string theory.name = "Linking.Cited")
                (Entity_index.theories index)));
      check "a link to another site leads elsewhere, and one here does not"
        (Entity_index.elsewhere "https://example.org/cited/Linking.Cited.html#x" && not (Entity_index.elsewhere "Linking.Cited.html#x"));
      let output = temporary_directory "graded-published-site" in
      ignore (Site_fixture.write ~jobs:1 ~published ~base ~output ~roots:[] theories);
      let files = Site_fixture.files output in
      check "no page is written for it" (not (List.mem_assoc "/Linking.Cited.html" files));
      check "its importer's page is written" (List.mem_assoc "/Linking.html" files);
      let citing = List.assoc "/Linking.Citing.html" files in
      check "a citation links to its page there, opening no popup"
        (contains citing "<a class=\"ref\" href=\"https://example.org/cited/Linking.Cited.html\">");
      check "no page links to a page of it here"
        (List.for_all (fun (_, contents) -> not (contains contents "href=\"Linking.Cited.html")) files);
      check "no search row names it"
        (List.for_all (fun (path, contents) -> not (contains path "search") || not (contains contents "Linking.Cited.cited")) files));
  run "a site frozen on several domains is the site frozen on one" (fun () ->
      let theories = checked ~root:"Later" () in
      let files jobs = files ~jobs theories in
      let serial = files 1 in
      check "the site has search and card assets"
        (List.exists (fun (path, _) -> contains path "search-index.js") serial
         && List.exists (fun (path, _) -> contains path "assets/cards/") serial);
      for _ = 1 to 4 do
        check "every file of a parallel freeze equals the serial one" (files 4 = serial)
      done);
  run "subset catalogues omit unavailable theories but retain genuine missing names" (fun () ->
      let catalogue = Graded_presentation.Catalogue.parse {|## Results

| Result | Fact | Grade |
| --- | --- | --- |
| Available | `Fixture.twice` | I |
| Outside this site | `Outside.theorem` | I |
| Typo in scope | `Fixture.typo` | I |
| Unknown | `Unknown.typo` | I |
| Mixed | `Fixture.twice`, `Outside.theorem` | I |
|}
      in
      (* A name belongs to the longest prefix of it that is a theory file. *)
      let root = temporary_directory "graded-catalogue-owners" in
      List.iter (fun file -> Out_channel.with_open_bin (Filename.concat root file) ignore) ["Fixture.grd"; "Outside.grd"];
      let catalogue = Graded_presentation.Catalogue.within ~roots:[root] ~theories:["Fixture"] catalogue in
      check_eq "the available and broken entries remain" ~show:string_of_int 3 (List.length (List.hd catalogue).entries);
      let areas subject = [{Graded_presentation.Catalogue.title = "Area"; subject; entries = []}] in
      Unix.mkdir (Filename.concat root "Subject") 0o700;
      let unknown subject = List.length (Graded_presentation.Catalogue.unknown_subjects ~roots:[root] (areas subject)) = 1 in
      check "a directory under the root is a subject" (not (unknown (Some "Subject")));
      check "an area without a subject is not unknown" (not (unknown None));
      check "a theory file is no subject" (unknown (Some "Fixture.grd"));
      check "a path is no subject" (unknown (Some "Subject/..") && unknown (Some "..") && unknown (Some ""));
      let output = temporary_directory "graded-catalogue-scope" in
      let report = Site_fixture.write ~base ~catalogue ~output ~roots:[] (checked ()) in
      check_eq "unknown targets are still reported" ~show:(String.concat ", ") ["Fixture.typo"; "Unknown.typo"] report.unresolved);

  run "article headings join the outline without changing formal anchors" (fun () ->
      let output = temporary_directory "graded-article-headings" in
      let report = Site_fixture.write ~base ~output ~roots:[] (checked ~root:"ArticleHeadings" ()) in
      check "every heading link resolves" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "ArticleHeadings.html") In_channel.input_all in
      check "long inline names can wrap at their component boundaries"
        (contains page "<code>A.<wbr>Very.<wbr>Long.<wbr>Theory.<wbr>Identifier.<wbr>With.<wbr>Many.<wbr>Components</code>");
      check "documentation tables have keyboard-accessible scroll containers"
        (contains page "<div class=\"doc-table\" role=\"region\" aria-label=\"Documentation table\" tabindex=\"0\">" && contains page "<table>");
      let page = In_channel.with_open_bin (Filename.concat output "ArticleHeadings.html") In_channel.input_all in
      let ids = values "id" page in
      check "all page identifiers are unique" (List.length ids = List.length (List.sort_uniq String.compare ids));
      check_eq "one document title" ~show:string_of_int 1 (List.length (String.split_on_char '\n' page |> List.filter (fun line -> contains line "<h1>")));
      check "first formal section retains its anchor" (contains page "<h2 id=\"construction\"><a href=\"#construction\">Construction</a></h2>");
      check "repeated formal section retains its anchor" (contains page "<h2 id=\"construction-2\"><a href=\"#construction-2\">Construction</a></h2>");
      check "introduction headings avoid later formal anchors" (contains page "<h2 id=\"construction-3\"");
      check "introduction subheadings have their own level" (contains page "<h3 id=\"details\"");
      check "section prose nests beneath the formal section" (contains page "<h3 id=\"construction-5\"");
      check "a result is headed one level below its section, and its prose headings below that"
        (contains page "<span class=\"title\" role=\"heading\" aria-level=\"3\"><span class=\"kind\">lemma</span><a class=\"name\" href=\"#fact%3AArticleHeadings.first\">first</a></span>"
         && contains page "<h4 id=\"construction-6\"");
      check "punctuation-only headings get nonempty unique anchors" (List.mem "section" ids && List.mem "section-2" ids);
      check "introduction appears in the outline" (contains page "<li class=\"level-2\"><a href=\"#construction-3\">Construction</a></li>");
      check "subheading appears in the outline" (contains page "<li class=\"level-3\"><a href=\"#details\">Details</a></li>");
      check "linked titles retain reference definitions without nested anchors"
        (contains page "<h3 id=\"further-reading\"><a href=\"https://example.org/reading\">Further reading</a></h3>");
      check "article links to headings are preserved" (contains page "href=\"#details\">details</a>"));

  run "article heading depth is relative and library headings avoid reserved anchors" (fun () ->
      let output = temporary_directory "graded-relative-headings" in
      let report = Site_fixture.write ~base ~output ~roots:[] (checked ~root:"ArticleDoubleHeadings" ()) in
      check "relative article links resolve" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "ArticleDoubleHeadings.html") In_channel.input_all in
      check "a level-two introduction starts at h2" (contains page "<h2 id=\"overview\"");
      check "relative subheading nesting is retained" (contains page "<h3 id=\"more-detail\"");
      check "deep headings use the shared h5 style" (contains page "<h5 id=\"the-final-detail\"");
      check "section prose starts immediately below its section" (contains page "<h3 id=\"inside-the-formal-section\"");
      check "section prose retains relative nesting" (contains page "<h4 id=\"its-detail\"");
      let output = temporary_directory "graded-library-headings" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "ArticleRoot"] (checked ~root:"ArticleRoot" ()) in
      check "library heading links resolve" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "index.html") In_channel.input_all in
      let ids = values "id" page in
      check "library identifiers are unique" (List.length ids = List.length (List.sort_uniq String.compare ids));
      check "the author's initial title remains the page title" (contains page "<h1 id=\"an-authors-library\"");
      check "the body heading does not take the subject-list anchor" (contains page "<h3 id=\"subjects-2\"");
      check "the article's sections follow under its own heading"
        (let at text = Option.get (Text.find page text) in at "<h2 id=\"about\"" < at "<h3 id=\"subjects-2\"");
      check "reserved catalogue heading is not reused" (List.mem "notable-results-2" ids);
      check "reserved lists heading is not reused" (List.mem "lists-2" ids);
      check "library article headings join its outline, under the article" (contains page "<li class=\"level-2\"><a href=\"#about\">About the library</a></li>\n<li class=\"level-3\"><a href=\"#subjects-2\">Subjects</a></li>");
      check "library article nesting is retained" (contains page "<h4 id=\"reading-a-theory\""));

  run "plain mathematical descriptions preserve meaning without TeX syntax" (fun () ->
      let plain = Graded_presentation.Maths_text.of_tex in
      check_eq "fractions and number systems" ~show:Fun.id "(h^2)/(2) ∈ ℝ" (plain {|\frac{h^2}{2}\in\mathbb{R}|});
      check_eq "nested fractions" ~show:Fun.id "(1)/((a)/(b))" (plain {|\frac{1}{\frac{a}{b}}|});
      check_eq "roots, Greek letters and relations" ~show:Fun.id "√(α) ≤ β" (plain {|\sqrt{\alpha}\leq\beta|});
      check_eq "complex conjugation remains explicit" ~show:Fun.id "overline(z)" (plain {|\overline{z}|});
      check_eq "other semantic accents remain explicit" ~show:Fun.id "vec(hat(v))" (plain {|\vec{\hat{v}}|});
      check_eq "indexed roots retain their index" ~show:Fun.id "root(n + 1, x)" (plain {|\sqrt[n + 1]{x}|});
      check_eq "unbraced Unicode arguments stay valid" ~show:Fun.id "√(α)" (plain {|\sqrt α|});
      check_eq "unsupported commands remain visibly literal" ~show:Fun.id {|\unknownsymbol{x}|} (plain {|\unknownsymbol{x}|});
      check_eq "only the unsupported command does" ~show:Fun.id {|\unknownsymbol{x} + α|} (plain {|\unknownsymbol{x} + \alpha|});
      check_eq "operators are written by name" ~show:Fun.id "max(a, b) ≤ log x" (plain {|\max(a, b) \le \log x|});
      check_eq "binomial coefficients" ~show:Fun.id "binom(n, k) · χ" (plain {|\binom{n}{k}\cdot\chi|});
      check_eq "congruences" ~show:Fun.id "a ≡ b (mod n)" (plain {|a \equiv b \pmod{n}|});
      check_eq "letters of TeX alphabets" ~show:Fun.id "ℱ ⊆ 𝔽 × 𝔤" (plain {|\mathcal{F}\subseteq\mathbb{F}\times\mathfrak{g}|});
      check_eq "an environment remains whole within its formula" ~show:Fun.id
        {|A = \begin{pmatrix}a\end{pmatrix} + α|} (plain {|A = \begin{pmatrix}a\end{pmatrix} + \alpha|});
      List.iter (fun tex -> check_eq "structured environments stay literal" ~show:Fun.id tex (plain tex))
        [{|\begin{pmatrix}a & b \\ c & d\end{pmatrix}|};
         {|\begin{cases}x & x>0 \\ 0 & x\leq0\end{cases}|}];
      let nested = String.make 100 '{' ^ "z" ^ String.make 100 '}' in
      check_eq "excessive nesting falls back without recursion failure" ~show:Fun.id nested (plain nested);
      check_eq "text remains text" ~show:Fun.id "rank(A)" (plain {|\operatorname{rank}(A)|});
      check_eq "a sentence is not interpreted as mathematics" ~show:Fun.id "A & B: x<y"
        (Graded_presentation.Documentation_html.plain (Graded_presentation.Html.markup "<p>A &amp; B: <span class=\"tex\">x&lt;y</span></p>")));

  run "search indexes complete articles, section prose and long statements" (fun () ->
      let output = temporary_directory "graded-full-search" in
      let report = Site_fixture.write ~base ~output ~roots:[] (checked ~root:"SearchArticle" ()) in
      check "search fixture has no broken links" (report.dangling = []);
      let script name prefix =
        let source = In_channel.with_open_bin (Filename.concat output ("assets/" ^ name)) In_channel.input_all in
        let line = List.find (String.starts_with ~prefix) (String.split_on_char '\n' source) in
        Graded_wire.Json.parse (String.sub line (String.length prefix) (String.length line - String.length prefix - 1)) in
      let names = search_rows output in
      let texts = search_texts output in
      let entry name = List.find_map (fun ((_, candidate, _, _, _), text) ->
          if candidate = name then Some text else None) (List.combine names texts) |> Option.get in
      let position name = Option.get (List.find_index (fun (_, candidate, _, _, _) -> candidate = name) names) in
      check "a word's entries are listed under its term, by statement and by prose"
        (List.for_all (fun name -> List.mem (position name) (search_term output "ra" "rare_tail_token" 0))
           ["SearchArticle.rare_tail_token"; "SearchArticle.long_statement"]
         && not (List.mem (position "SearchArticle") (search_term output "ra" "rare_tail_token" 0)));
      check "a word's first character lists every entry with a word beginning with it"
        (List.mem (position "SearchArticle.long_statement") (search_term output "l" "" 1));
      check "a symbol is a term of its own" (List.mem (position "SearchArticle.long_statement") (search_term output "∧" "∧" 0));
      check_eq "terms are lowercased and cut as a browser does" ~show:(String.concat " ")
        ["istanbul"; "i"; "\u{307}"; "stanbul"; "σας"; "x₁"; "ﬁ"; "½"; "∘"; "x"; "_"; "y'"]
        (Graded_presentation.Search_data.tokens "istanbul İstanbul ΣΑΣ x₁ ﬁ ½∘x _ y'");
      check_eq "a theory's row links its page, and a declaration's its anchor there" ~show:(String.concat ", ")
        ["theory SearchArticle SearchArticle.html"; "lemma SearchArticle.long_statement SearchArticle.html#fact%3ASearchArticle.long_statement"]
        (List.filter_map (fun (_, name, href, keyword, _) ->
             if name = "SearchArticle" || name = "SearchArticle.long_statement" then Some (String.concat " " [keyword; name; href]) else None)
            names);
      let _, theory_text = entry "SearchArticle" in
      check "later theory paragraphs are searchable" (contains theory_text "latearticlekeyword");
      check "section documentation is searchable" (contains theory_text "sectiononlykeyword");
      let statement, documentation = entry "SearchArticle.long_statement" in
      check "later declaration paragraphs are searchable" (contains documentation "latedeclarationkeyword");
      check "mathematical article text is readable" (contains documentation "α ≤ β");
      check "a statement's grade is not part of its text" (not (contains statement "[I]"));
      (match script "search-index.js" "window.gradedGrades=" with
       | Graded_wire.Json.Object grades ->
           check "search draws every grade's badge" (List.length grades = List.length Graded.World.all
             && List.assoc_opt "C+Dc" grades = Some (Array [String "grade grade-classical grade-choice"; String "classical logic and dependent choice"]))
       | _ -> check "search has a table of grades" false);
      check "long statements retain terms beyond the former byte limit"
        (String.length statement > 300 && contains (String.sub statement 300 (String.length statement - 300)) "rare_tail_token");
      check "diagram captions are indexed" (contains documentation "A captioned search diagram");
      check "diagram implementation source is excluded" (not (contains documentation "rawdiagramimplementationtoken"));
      check "paragraph boundaries separate words" (not (contains documentation "summary.explanation")));

  run "external figures preflight before replacing output, then publish once" (fun () ->
      let checked = checked ~root:"Nested.Interactive" () in
      let output = temporary_directory "graded-figure-site" in
      let root = temporary_directory "graded-figure-root" in
      let asset_root _ = Some root in
      let path = Filename.concat root "assets/diagrams" in
      Graded_core.File.make_directory path;
      let write path text = Out_channel.with_open_bin path (fun out -> output_string out text) in
      write (Filename.concat output ".graded-html") "old site";
      write (Filename.concat output "keep.txt") "previous output";
      let rejected run = match run () with
        | _ -> check "missing or escaping asset rejected" false
        | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
            check "an asset error is at the figure's fence" ((Diagnostic.code_name diagnostic.code) = "documentation.asset" && diagnostic.primary.stop > diagnostic.primary.start) in
      rejected (fun () -> Site_fixture.write ~base ~output ~roots:[] checked);
      rejected (fun () -> Site_fixture.write ~base ~asset_root ~output ~roots:[] checked);
      write (Filename.concat path "example.js") "GradedDiagrams.define(document.currentScript, {});";
      rejected (fun () -> Site_fixture.write ~base ~asset_root ~output ~roots:[] checked);
      check "previous site survived" (Sys.file_exists (Filename.concat output "keep.txt"));
      let outside = temporary_directory "graded-figure-outside" in
      write (Filename.concat outside "outside.svg") "<svg/>";
      Unix.symlink (Filename.concat outside "outside.svg") (Filename.concat path "example.svg");
      rejected (fun () -> Site_fixture.write ~base ~asset_root ~output ~roots:[] checked);
      Sys.remove (Filename.concat path "example.svg");
      List.iter (fun active ->
          write (Filename.concat path "example.svg") ("<svg xmlns=\"http://www.w3.org/2000/svg\">" ^ active ^ "</svg>");
          rejected (fun () -> Site_fixture.write ~base ~asset_root ~output ~roots:[] checked))
        ["<script>alert(1)</script>"; "<circle r=\"1\" ONLOAD = \"alert(1)\"/>"; "<a href=\"javascript:alert(1)\">x</a>";
         "<foreignObject><div/></foreignObject>"];
      write (Filename.concat path "example.svg") "<svg xmlns=\"http://www.w3.org/2000/svg\"><desc>The point follows a segment; sliders also select its position.</desc></svg>";
      let report = Site_fixture.write ~base ~asset_root ~output ~roots:[] checked in
      check "no dangling links" (report.dangling = []);
      check "old site replaced" (not (Sys.file_exists (Filename.concat output "keep.txt")));
      check "one script and one preview" (Array.length (Sys.readdir (Filename.concat output "assets/diagrams")) = 2);
      let page = In_channel.with_open_bin (Filename.concat output "Nested.Interactive.html") In_channel.input_all in
      check "root-relative assets on nested pages" (contains page "data-script=\"assets/diagrams/example.js\"");
      check "fallback image and visible caption" (contains page "<svg class=\"figure-preview\" role=\"img\" aria-label=\"The point moves along the segment\"" && contains page "<figcaption>The point moves along the segment</figcaption>");
      check "mathematical figure names contain readable symbols, not TeX commands"
        (contains page "aria-label=\"A second view with α ≤ β\"" && not (contains page "aria-label=\"A second view with \\alpha"));
      let descriptions = values "aria-describedby" page in
      check "both occurrences retain their authored descriptions" (List.length descriptions = 2);
      check "description references are unique and resolve"
        (List.length descriptions = List.length (List.sort_uniq String.compare descriptions)
         && List.for_all (fun id -> List.mem id (values "id" page)) descriptions);
      check "the explanatory prose survives publication" (contains page "The point follows a segment; sliders also select its position.");
      let listing = In_channel.with_open_bin (Filename.concat output "source/Nested.Interactive.html") In_channel.input_all in
      check "source remains a comment" (contains listing "/// ~~~interactive" && not (contains listing "class=\"interactive-figure\"")));

  run "a theory's figures are read from the root of the library owning it" (fun () ->
      let checked = checked ~root:"Shelf.Figured" () in
      let output = temporary_directory "graded-library-figure-site" in
      let write path text =
        Graded_core.File.make_directory (Filename.dirname path);
        Out_channel.with_open_bin path (fun out -> output_string out text) in
      let script = "GradedDiagrams.define(document.currentScript, {});"
      and preview = "<svg xmlns=\"http://www.w3.org/2000/svg\"><desc>A still view.</desc></svg>" in
      (* The mathematics root holds the figure Nested.Interactive uses; the
         shelf's own figure lies beneath the shelf's root alone. *)
      let mathematics = temporary_directory "graded-figure-mathematics" and shelf = temporary_directory "graded-figure-shelf" in
      List.iter (fun (root, path) ->
          write (Filename.concat root (path ^ ".js")) script; write (Filename.concat root (path ^ ".svg")) preview)
        [mathematics, "assets/diagrams/example"; shelf, "assets/diagrams/example"; shelf, "assets/diagrams/shelf/own"];
      let asset_root name = Some (if Theory_name.to_string name = "Shelf.Figured" then shelf else mathematics) in
      let report = Site_fixture.write ~base ~asset_root ~output ~roots:[] checked in
      check "a library's figures publish with no dangling link" (report.dangling = []);
      let published path = In_channel.with_open_bin (Filename.concat output path) In_channel.input_all in
      check "the shelf's own figure is read from the shelf's root"
        (published "assets/diagrams/shelf/own.js" = script && published "assets/diagrams/shelf/own.svg" = preview);
      check "an identical figure of two libraries is published once"
        (List.sort String.compare (Array.to_list (Sys.readdir (Filename.concat output "assets/diagrams")))
         = ["example.js"; "example.svg"; "shelf"]);
      check "the figure keeps the path its documentation names"
        (contains (published "Shelf.Figured.html") "data-script=\"assets/diagrams/shelf/own.js\"");
      (* Resolved against the mathematics root alone, the shelf's figure is missing. *)
      (match Site_fixture.write ~base ~asset_root:(fun _ -> Some mathematics) ~output ~roots:[] checked with
       | _ -> check "a figure absent from the root read is refused" false
       | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
           check "a figure is not found beneath another library's root"
             (contains diagnostic.message "assets/diagrams/shelf/own.js"));
      (* Two libraries' differing files at one path would share one address. *)
      write (Filename.concat shelf "assets/diagrams/example.svg") "<svg xmlns=\"http://www.w3.org/2000/svg\"><desc>Another view.</desc></svg>";
      (match Site_fixture.write ~base ~asset_root ~output ~roots:[] checked with
       | _ -> check "differing figures at one path are refused" false
       | exception Graded_presentation.Figure_assets.Rejected diagnostic ->
           check "the refusal names the path and both roots"
             (contains diagnostic.message "assets/diagrams/example.svg beneath "
              && contains diagnostic.message shelf && contains diagnostic.message mathematics
              && Diagnostic.code_name diagnostic.code = "documentation.asset")));

  run "a site escapes its sources and resolves every link and popup" (fun () ->
      let checked = checked () in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      check_eq "no link reaches a missing anchor" ~show:(fun dangling ->
          String.concat ", " (List.map (fun (page, href) -> page ^ " → " ^ href) dangling)) [] report.dangling;
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      check "documentation's raw HTML is dropped" (not (contains page "<script>alert"));
      let description html = match values "content" html with
        | content :: _ -> content | [] -> "" in
      check_eq "a theory page is described by its summary, as plain text" ~show:Fun.id
        "A fixture: alert(1) &amp; x&lt;y, citing Other.shared." (description page);
      check_eq "its source page by the same summary" ~show:Fun.id
        "The source of Fixture: A fixture: alert(1) &amp; x&lt;y, citing Other.shared."
        (description (In_channel.with_open_bin (Filename.concat output "source/Fixture.html") In_channel.input_all));
      check "definitions are not counted among results" (contains page "<p class=\"meta\">7 definitions · 4 results · ");
      check "alias has a type anchor" (contains page "id=\"type:Fixture.continuation\"");
      check "flag occurrence expansion" (contains page "data-expansion=\"(flag → prop) → prop\"");
      check "proposition occurrence expansion" (contains page "data-expansion=\"(prop → prop) → prop\"");
      let main = page in
      check "declaration cards are not repeated in the page" (not (contains page "graded-cards"));
      let cards = card_assets output in
      check "a comment in a proof is text" (not (contains page "</pre><b>") && contains page "&lt;/pre&gt;&lt;b&gt;");
      check "a string is text" (contains cards "&quot;&lt;~&quot;" || contains cards "\\\"&lt;~\\\"");
      check "imports, notation and attribute declarations are not shown"
        (not (contains main "<span class=\"k\">import</span>") && not (contains main "<span class=\"k\">notation</span>")
         && not (contains main "<span class=\"k\">declare</span>"));
      check "what they declare keeps its anchor" (contains main "id=\"notation:Fixture.flipped\"");
      check "scopes are flat" (not (contains main "class=\"block\"") && not (contains main "<span class=\"k\">end</span>")
                               && not (contains main "<span class=\"k\">namespace</span>"));
      check "a locale's body is shown at the margin, naming its locale"
        (contains main "<span class=\"chip context\">in <a class=\"ref\" href=\"Fixture.html#locale%3AFixture.Based\" data-e>Based</a></span>"
         && contains main "<pre class=\"code\"><span class=\"k\">lemma</span> base_off:\n  <span class=\"k\">shows</span>");
      check "a definition in a namespace is at the margin without a locale"
        (contains main "<pre class=\"code\"><span class=\"k\">def</span> flip_base");
      check "a reopened locale is stated where its block begins"
        (contains main "<aside class=\"context\"><div class=\"label\">In the locale <a class=\"ref\" href=\"Fixture.html#locale%3AFixture.Based\"");
      check "a locale's popup shows what it fixes and assumes"
        (contains cards "locale:Fixture.Based" && contains cards "<span class=\\\"k\\\">locale</span>");
      check "TeX waits, escaped, for typesetting" (contains page "<span class=\"tex\">x&lt;y</span>");
      check "a member's documentation is where the member is written"
        (contains page "<div class=\"doc member\"><p>The first.</p>");
      check "a fact cited in a proof links to its declaration" (contains page "href=\"Other.html#fact%3AOther.shared\"");
      check "a notation links what it expands to"
        (contains cards "900 = <a class=\\\"ref\\\" href=\\\"Fixture.html#constant%3AFixture.flip\\\"");
      check "a class constraint links to its class" (contains page "{<a class=\"ref\" href=\"Fixture.html#class%3AFixture.pointed\"");
      check "a proof of several lines is collapsed" (contains page "<details class=\"proof\">");
      List.iter (fun key -> check ("the site's card assets carry the popup of " ^ key) (contains cards key))
        (popup_keys page);
      check "a reference whose target names its declaration does not repeat its key"
        (not (contains page "href=\"Other.html#fact%3AOther.shared\" data-e=\""));
      let asset name = In_channel.with_open_bin (Filename.concat output ("assets/" ^ name)) In_channel.input_all in
      check "a card is in the asset of the page its links lead to"
        (contains (asset "cards/Other.js") "[\"fact:Other.shared\","
         && not (contains (asset "cards/Fixture.js") "[\"fact:Other.shared\","));
      check "a declaration no page holds has its card in the common asset"
        (contains (asset "cards.js") "[\"notation:Foundation.equality\","));
  run "every declaration using another is listed" (fun () ->
      let output = temporary_directory "graded-users" in
      ignore (Site_fixture.write ~base ~output ~roots:[] (checked ~root:"Popular" ()));
      let page = In_channel.with_open_bin (Filename.concat output "Popular.html") In_channel.input_all in
      let start = Option.get (Text.find page "<div class=\"expander uses\" id=\"uses:fact:Popular.cited\"") in
      let stop = Option.get (Text.find ~from:start page "</ul>") in
      let uses = String.sub page start (stop - start) in
      check "the list names all 45 users"
        (contains uses "Used by 45 declarations" && contains uses ">citing_0<" && contains uses ">citing_44<");
      check "and cuts none of them off" (not (contains uses "more")));
  run "an umbrella's page lists the theories it gathers" (fun () ->
      let output = temporary_directory "graded-umbrella" in
      let report = Site_fixture.write ~base ~output ~roots:[] (checked ~root:"Gathered" ()) in
      check "every link lands" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "Gathered.html") In_channel.input_all in
      check "the theories have a heading in the outline"
        (contains page "<h2 id=\"theories\">" && contains page "<li class=\"level-2\"><a href=\"#theories\">Theories</a></li>");
      check "each gathered theory is linked with its summary, in order"
        (match Text.find page "<a href=\"Extra.html\">Extra</a><div class=\"summary\"><p>More about the base point, in the reopened locale.</p>",
               Text.find page "<a href=\"Other.html\">Other</a><div class=\"summary\"><p>Material cited from elsewhere.</p>" with
         | Some extra, Some other -> extra < other
         | _ -> false);
      let extra = In_channel.with_open_bin (Filename.concat output "Extra.html") In_channel.input_all in
      check "a theory gathering nothing lists no theories" (not (contains extra "id=\"theories\""));
      let catalogue = Graded_presentation.Catalogue.parse {|## Results

| Result | Fact | Grade |
| --- | --- | --- |
| Twice | `Fixture.twice` | I |
|} in
      let output = temporary_directory "graded-umbrella-overview" in
      ignore (Site_fixture.write ~base ~catalogue ~output ~roots:[Theory_name.of_string "Gathered"] (checked ~root:"Gathered" ()));
      let page = In_channel.with_open_bin (Filename.concat output "Gathered.html") In_channel.input_all in
      check "a root's page with an overview leaves the theories to it"
        (contains page "id=\"notable-results\"" && not (contains page "id=\"theories\""));
      (* graded_cli html writes the roots' pages, and releases their
         theories, as soon as checking ends: the site is the same. *)
      let early = temporary_directory "graded-umbrella-early-roots" in
      ignore (Site_fixture.write ~base ~catalogue ~early_roots:true ~output:early ~roots:[Theory_name.of_string "Gathered"]
                (checked ~root:"Gathered" ()));
      let files = Site_fixture.files output and files' = Site_fixture.files early in
      check_eq "writing the roots' pages first writes the same files" ~show:(String.concat ", ")
        (List.map fst files) (List.map fst files');
      let differing = List.filter_map (fun (path, contents) ->
          if List.assoc_opt path files' = Some contents then None else Some path) files in
      check_eq "writing the roots' pages first changes no file" ~show:(String.concat ", ") [] differing);
  run "every popup names where its declaration comes from" (fun () ->
      let output = temporary_directory "graded-provenance" in
      let report = Site_fixture.write ~base ~output ~roots:[] (checked ~root:"Later" ()) in
      check "every link lands" (report.dangling = []);
      check_eq "every cited declaration has an origin" ~show:(String.concat ", ") [] report.unattributed;
      let cards = card_assets output in
      let where key =
        let at = match Text.find cards ("[\"" ^ key ^ "\",") with Some at -> at | None -> failwith ("no card for " ^ key) in
        let start = Option.get (Text.find ~from:at cards "<div class=\\\"where\\\">") in
        let stop = Option.get (Text.find ~from:start cards "</div>") in
        strip_tags (String.sub cards start (stop - start)) in
      List.iter (fun (key, expected) -> check_eq ("the popup of " ^ key) ~show:Fun.id expected (where key))
        ["notation:Provenance.Op.combine", "notation in Provenance, in the bundle Notation";
         "fact:Provenance.Flags.swap", "fact in Provenance, through the interpretation Provenance.Flags";
         "constant:Provenance.Flags.square", "constant in Provenance, through the interpretation Provenance.Flags";
         "fact:Provenance.Flags.swap_again", "fact in Provenance, through the interpretation Provenance.Flags";
         "constant:Suc", "constant built into the logic";
         "constant:Zero", "constant built into the logic";
         "fact:Foundation.unique_choice", "fact built into the logic";
         "constant:Prelude.Product.fst", "constant in Prelude.Product, supplied by the prover's bootstrap";
         "fact:Prelude.Nat.suc_inj", "fact supplied by the prover's bootstrap";
         "notation:Provenance.Reversed.Forward.combine", "notation in Provenance, through the interpretation Provenance.Reversed.Forward"];
      check "a fact declared after the interpretation that carries it shows its transported statement"
        (match Text.find cards "[\"fact:Provenance.Flags.swap_again\"," with
         | Some at -> contains (String.sub cards at (Option.get (Text.find ~from:at cards "</pre>") - at))
                        "<span class=\\\"f\\\">Provenance.first</span></a> <span class=\\\"v\\\">y</span> <span class=\\\"v\\\">x</span>"
         | None -> false);
      check "an interpreted notation's popup shows the declaration it copies"
        (match Text.find cards "[\"notation:Provenance.Reversed.Forward.combine\"," with
         | Some at -> contains (String.sub cards at (Option.get (Text.find ~from:at cards "</pre>") - at))
                        "<span class=\\\"k\\\">notation</span> combine : infixr"
         | None -> false);
      let unindexed = List.filter (fun (name, _) -> Theory_name.to_string name = "Later") (checked ~root:"Later" ()) in
      let open Graded_presentation in
      let index = Entity_index.build ~summarise:(fun _ _ _ -> Html.empty) unindexed in
      let scopes = Entity_scope.create () in
      let site = Entity_card.site index ~base ~tags:(Tag_index.build [] unindexed) ~store:(card_store ()) ~scopes in
      let later = Theory.Presentation.of_theory (List.assoc (Theory_name.of_string "Later") unindexed : Theory_document.Presentation.t).theory in
      let cite kind name =
        Entity_card.cite site ~fallback:later {Documentation.kind; name = Ident.of_string name} in
      cite Fact "Provenance.Flags.swap_again"; cite Fact "Provenance.Flags.swap"; cite Constant "Suc"; cite Theory "Provenance";
      List.iter (fun (name, (checked : Theory_document.Presentation.t)) ->
          Entity_scope.add scopes index name checked.theory ~imports:[]) unindexed;
      let assets, unattributed = Entity_card.cited site in
      check_eq "only a declaration of a theory the index lacks has no origin to name" ~show:(String.concat ", ")
        ["fact:Provenance.Flags.swap"; "fact:Provenance.Flags.swap_again"] (List.map Entity_index.key unattributed);
      check_eq "what no page holds has its card in the common asset" ~show:(String.concat ", ")
        ["assets/cards.js"] (List.map fst assets);
      (* Each cited fact is kept of the citing theory's scope, and both are
         printed in it. *)
      let common = List.assoc "assets/cards.js" assets in
      let statement key =
        match Text.find common ("[\"" ^ key ^ "\",") with
        | Some at -> contains (String.sub common at (Option.get (Text.find ~from:at common "</pre>") - at))
                       "<span class=\\\"f\\\">Provenance.first</span></span> <span class=\\\"v\\\">y</span> <span class=\\\"v\\\">x</span>"
        | None -> false in
      check "a card displayed where it is cited shows its statement"
        (statement "fact:Provenance.Flags.swap_again" && statement "fact:Provenance.Flags.swap"));
  run "a transported declaration is shown where its copy was made, whatever imports it" (fun () ->
      let open Graded_presentation in
      let theories = checked ~root:"Afterwards" () in
      let index = Entity_index.build ~summarise:(fun _ _ _ -> Html.empty) theories in
      let home names =
        let scopes = Entity_scope.create () in
        List.iter (fun (name, (checked : Theory_document.Presentation.t)) ->
            if List.mem (Theory_name.to_string name) names then
              Entity_scope.add scopes index name checked.theory
                ~imports:(List.map (fun (import : Theory_syntax.import) -> import.path) checked.document.imports))
          theories;
        Option.map (fun view -> Theory_name.to_string (Theory.Presentation.name view))
          (Entity_scope.home scopes index {Documentation.kind = Fact; name = Ident.of_string "Provenance.Flags.swap_again"}) in
      let show = Option.fold ~none:"none" ~some:Fun.id in
      check_eq "the theory that declared the locale fact" ~show (Some "Later") (home ["Provenance"; "Later"]);
      check_eq "not an importer that sorts before it" ~show (Some "Later") (home ["Provenance"; "Later"; "Afterwards"]));
  run "printing scopes are kept only for the theories a card can be displayed in" (fun () ->
      let open Graded_presentation in
      let theories = checked ~root:"Afterwards" () in
      let index = Entity_index.build ~summarise:(fun _ _ _ -> Html.empty) theories in
      let scopes = Entity_scope.create () in
      (* Imports first, as the extraction adds them. *)
      let rec add_all added = function
        | [] -> ()
        | waiting ->
            let imports (checked : Theory_document.Presentation.t) =
              List.map (fun (import : Theory_syntax.import) -> import.path) checked.document.imports in
            let ready, later = List.partition (fun (_, checked) ->
                List.for_all (fun import -> List.mem import added || not (List.mem_assoc import theories)) (imports checked)) waiting in
            check "an import order exists" (ready <> []);
            List.iter (fun (name, (checked : Theory_document.Presentation.t)) ->
                Entity_scope.add scopes index name checked.theory ~imports:(imports checked)) ready;
            if ready <> [] then add_all (added @ List.map fst ready) later in
      add_all [] theories;
      let kept = List.filter_map (fun (name, _) ->
          Option.map (fun _ -> Theory_name.to_string name) (Entity_scope.theory scopes name)) theories in
      let all = List.map (fun (name, _) -> Theory_name.to_string name) theories in
      check "some theory of the fixture needs no scope" (List.length kept < List.length all);
      check "the theory where a transported fact was copied is kept" (List.mem "Later" kept);
      check "a theory that only imports and uses the copy is not" (not (List.mem "Afterwards" kept));
      let holds theory fact = match Entity_scope.theory scopes (Theory_name.of_string theory) with
        | Some view -> Option.is_some (Theory.Presentation.find_fact view (Ident.of_string fact))
        | None -> false in
      check "the theory of an interpretation keeps the copies it made" (holds "Provenance" "Provenance.Flags.swap");
      check "a theory keeps a copy it made though its interpretation is beneath" (holds "Later" "Provenance.Flags.swap_again");
      check "but not a copy it holds through an import, which is displayed beneath"
        (not (holds "Later" "Provenance.Flags.swap"));
      let first = Option.map (fun view -> Theory_name.to_string (Theory.Presentation.name view)) (Entity_scope.first scopes) in
      check_eq "the first theory by name is kept for what no theory owns" ~show:(Option.fold ~none:"none" ~some:Fun.id)
        (Some (List.hd (List.sort String.compare all))) first;
      Entity_scope.release scopes;
      check "released scopes keep nothing" (List.for_all (fun (name, _) -> Entity_scope.theory scopes name = None) theories
                                            && Entity_scope.first scopes = None));
  run "the catalogue shows a transported fact's grades from where it is displayed" (fun () ->
      let catalogue = Graded_presentation.Catalogue.parse {|## Copies

| Result | Fact | Grade |
| --- | --- | --- |
| Copied where interpreted | `Provenance.Flags.swap` | C |
| Copied where declared later | `Provenance.Flags.swap_again` | C |
|} in
      let output = temporary_directory "graded-transported-grades" in
      let report = Site_fixture.write ~base ~catalogue ~output ~roots:[Theory_name.of_string "Afterwards"]
          (checked ~root:"Afterwards" ()) in
      check_eq "each copy resolves" ~show:(String.concat ", ") [] report.unresolved;
      check_eq "each copy has the grades the kernel records for it" ~show:(String.concat "; ")
        ["Provenance.Flags.swap: C against I"; "Provenance.Flags.swap_again: C against I"]
        (List.map (fun (entry : Site_fixture.misgraded) ->
             String.concat ", " entry.names ^ ": " ^ String.concat ", " entry.stated ^ " against " ^ String.concat ", " entry.proved)
            report.misgraded));
  run "notation nested in a bundle links to its library declaration" (fun () ->
      let checked = checked ~root:"Bundled" () in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Bundled"] checked in
      check "every link lands" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "Bundled.html") In_channel.input_all in
      check "the notation occurrence links to the bundle command"
        (contains page "href=\"Bundled.html#notation%3ABundled.flipped_again\"");
      let cards = card_assets output in
      check "the notation card names its declaring theory"
        (contains cards "notation:Bundled.flipped_again"
         && contains cards "<span class=\\\"kind\\\">notation</span> in <a href=\\\"Bundled.html\\\">Bundled</a>"
         && not (contains cards "notation:Bundled.flipped_again</pre><div class=\\\"where\\\"><span class=\\\"kind\\\">notation</span> built into the logic"));
      let card = match Text.find cards "[\"notation:Bundled.flipped_again\"," with
        | Some at -> String.sub cards at (Option.get (Text.find ~from:at cards "\"]") - at)
        | None -> "" in
      check "the notation card shows its own declaration, not the bundle's others"
        (contains card "flipped_again" && not (contains card "flipped_after"));
      check "the notation card names its bundle and carries the bundle's documentation"
        (contains card "in the bundle" && contains card "Prefix notation for the existing flip operation."));
  run "every definition and result links the line it begins on its theory's source page" (fun () ->
      let checked = checked () in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      check "every link, source links among them, lands" (report.dangling = []);
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      let listing = In_channel.with_open_bin (Filename.concat output "source/Fixture.html") In_channel.input_all in
      let text = List.assoc "Fixture" theories in
      let lines = Array.of_list (String.split_on_char '\n' text) in
      (* The source link of the article holding each anchor, and the line it
         names. *)
      let source_line anchor =
        let at = Option.get (Text.find page ("id=\"" ^ anchor ^ "\"")) in
        let rest = String.sub page at (String.length page - at) in
        let link = "<a class=\"source-link\" href=\"source/Fixture.html#L" in
        let start = Option.get (Text.find rest link) + String.length link in
        int_of_string (String.sub rest start (String.index_from rest start '"' - start)) in
      List.iter (fun (anchor, expected) ->
          let line = source_line anchor in
          check (Printf.sprintf "%s links line %d, which begins %S" anchor line expected)
            (String.starts_with ~prefix:expected (String.trim lines.(line - 1)));
          check (anchor ^ "'s line is an anchor of the source page")
            (contains listing (Printf.sprintf "<span class=\"line\" id=\"L%d\"" line)))
        ["fact:Fixture.twice", "/// Flipping twice";
         "type:Fixture.flag", "/// Two states.";
         "constant:Fixture.flip", "/// Exchange them.";
         "fact:Fixture.Based.base_off", "/// The base point is the first state.";
         "fact:Fixture.Based.base_flipped", "/// Flipping the base point gives the second state.";
         "constant:Fixture.Inner.flip_base", "/// Flipping the base point."];
      check "every line of the source is numbered" (contains listing (Printf.sprintf "id=\"L%d\"" (Array.length lines - 1)));
      check "a declaration's first line spans it and links back to its documentation"
        (contains listing (Printf.sprintf "<span class=\"line\" id=\"L%d\" data-lines=\"12\"><a class=\"to-doc\" href=\"Fixture.html#fact%%3AFixture.twice\""
                            (source_line "fact:Fixture.twice")));
      check "the stylesheet numbers the lines, which carry no number or link of their own"
        (not (contains listing "data-n=") && not (contains listing "class=\"ln\""));
      check "a source page's links are read from the site's root" (contains listing "<base href=\"../\">");
      check "the source is highlighted and linked as the theory page is"
        (contains listing "<span class=\"k\">theorem</span> twice: <span class=\"k\">shows</span> <a class=\"ref\" href=\"Fixture.html#constant%3AFixture.flip\"");
      check "documentation is shown as written, as a comment" (contains listing "<span class=\"c\">/// Flipping twice");
      check "imports link their theory" (contains listing "href=\"Other.html\"");
      let cards = card_assets output in
      List.iter (fun key -> check ("the site's card assets carry the source popup of " ^ key) (contains cards key))
        (popup_keys listing);
      check "a declaration is headed by its kind and name"
        (contains page "<div class=\"decl-head\"><span class=\"title\" role=\"heading\" aria-level=\"2\"><span class=\"kind\">data</span><a class=\"name\" href=\"#type%3AFixture.flag\">flag</a></span>"
         && contains page "<span class=\"kind\">fun</span><a class=\"name\" href=\"#constant%3AFixture.flip\">flip</a>"
         && contains page "<span class=\"kind\">theorem</span><a class=\"name\" href=\"#fact%3AFixture.twice\">twice</a>");
      check "a declaration's head toggles the list of what uses it, inside its source panel"
        (contains page ">Used by 3</button>"
         && contains page "<div class=\"expander uses\" id=\"uses:" && contains page "<div class=\"label\">Used by 3 declarations</div>");
      check "the outline lists the declarations" (contains page "<li class=\"entry decl statement role-theorem\"><a href=\"#fact%3AFixture.twice\">twice</a></li>");
      let search = In_channel.with_open_bin (Filename.concat output "assets/search/entries.js") In_channel.input_all in
      check "search reads names first and statements behind them"
        (List.exists (fun (_, name, href, _, _) -> name = "Fixture.twice" && href = "Fixture.html#fact%3AFixture.twice") (search_rows output)
         && not (contains search "Off = Off")
         && List.exists (fun (statement, _) -> contains statement "Off = Off") (search_texts output));
      check "the index spells each theory once, and each name within its theory"
        (contains search "\"twice\"" && not (contains search "\"Fixture.twice\"")
         && not (contains search "Fixture.html"));
      check "the library tree lists every theory"
        (contains (In_channel.with_open_bin (Filename.concat output "assets/library-tree.js") In_channel.input_all) "[\"Fixture\",");
      check "the site carries the Graded mark, and its fonts and Mermaid with their licences"
        (List.for_all (fun asset -> Sys.file_exists (Filename.concat output ("assets/" ^ asset)))
           ["graded-mark-light.svg"; "graded-mark-dark.svg"; "favicon.svg";
            "fonts/SourceSerif4Variable-Roman.ttf.woff2"; "fonts/SourceSerif4Variable-Italic.ttf.woff2";
            "fonts/SourceCodeVF-Upright.ttf.woff2"; "fonts/SourceCodeVF-Italic.ttf.woff2";
            "fonts/SourceSerif4-OFL.txt"; "fonts/SourceCodePro-OFL.txt";
            "mermaid/mermaid.min.js"; "mermaid/Mermaid-MIT.txt"]);
      let script = In_channel.with_open_bin (Filename.concat output "assets/site.js") In_channel.input_all in
      check "Mermaid is loaded from the site, never from elsewhere"
        (contains script "'assets/mermaid/mermaid.min.js'" && not (contains script "https://"));
      let css = In_channel.with_open_bin (Filename.concat output "assets/site.css") In_channel.input_all in
      check "Source Code Pro is the fixed-width face, served by the site itself"
        (contains css "--mono: \"Source Code Pro\"" && contains css "url(\"fonts/SourceCodeVF-Upright.ttf.woff2\")"
         && not (contains page "fonts.googleapis.com") && not (contains page "fonts.gstatic.com"));
      check "declaration names use ordinary weight"
        (contains css ".decl-head .name {" && contains css "font-weight: 400;");
      let tokens = String.sub css 0 (Option.get (Text.find css "color-scheme: light dark;")) in
      let fallback = Option.get (Text.find css "@supports not (color: light-dark(#000, #fff)) {") in
      let fallback = String.sub css fallback (Option.get (Text.find ~from:fallback css "\n}\n") - fallback) in
      let themed = List.filter (fun line -> contains line "light-dark(") (String.split_on_char '\n' tokens) in
      check "a browser without light-dark() is given every colour token at its light value"
        (themed <> [] && List.for_all (fun line -> contains fallback (light_values line)) themed);
      check "the declaration popup describes a reference and is not a dialog that never takes the focus"
        (contains page "<div id=\"graded-popup\" role=\"group\" aria-label=\"Declaration details\" hidden></div>"
         && not (contains page "role=\"dialog\""));
      );
  run "diagrams are figures: TikZ drawn when the site is written, Mermaid on the page" (fun () ->
      let first = "\\begin{tikzpicture}a&lt;b\\end{tikzpicture}" in
      let second = "\\begin{tikzpicture}a&lt;b\\end{tikzpicture}" in
      let placeholders =
        "<pre class=\"tikz\" data-alt=\"First &amp; foremost\">" ^ first ^ "</pre>" ^
        "<pre class=\"tikz\" data-alt=\"Second\">" ^ second ^ "</pre>" in
      let occurrences = Graded_presentation.Site_content.picture_occurrences placeholders in
      check "picture manifest extraction preserves page order, per-occurrence alternatives and shared source identity"
        (match occurrences with
         | [first; second] ->
             first.ordinal = 0 && second.ordinal = 1
             && first.alt = "First &amp; foremost" && second.alt = "Second"
             && first.tex = second.tex && first.key = second.key
             && first.key = Digest.to_hex (Digest.string first.tex)
         | _ -> false);
      let malformed = "<pre class=\"tikz\" data-alt=\"Unclosed\">source" in
      check "manifest extraction and drawing stop at the same incomplete placeholder"
        (Graded_presentation.Site_content.picture_occurrences malformed = []);
      let checked = checked () in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      check "a Mermaid diagram waits, escaped, for the page's script, its caption's markup left out of its alternative text"
        (contains page "<figure class=\"diagram\"><pre class=\"mermaid\" data-alt=\"The states, exchanged\">graph LR\n  Off --&gt; On</pre>");
      check "a caption is Markdown, with its raw HTML dropped and its TeX left for typesetting"
        (contains page "<figcaption>A segment from <span class=\"tex\">0</span> to <span class=\"tex\">1</span></figcaption>");
      check "without a drawing, a picture is its escaped source"
        (contains page "<pre class=\"tikz\" data-alt=\"A segment from 0 to 1\">\\begin{tikzpicture}\n  \\draw (0,0) -- (1,0) node[right] {$x&lt;y$};");
      check "nothing is drawn" (report.pictures = 0 && report.undrawn = []);
      let seen = ref [] in
      let draw source = seen := source :: !seen; Ok "<svg width=\"30pt\" height=\"15pt\"></svg>" in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~draw ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      check_eq "the picture is drawn from its unescaped source" ~show:(String.concat "|")
        ["\\begin{tikzpicture}\n  \\draw (0,0) -- (1,0) node[right] {$x<y$};\n\\end{tikzpicture}"] !seen;
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      let key = Digest.to_hex (Digest.string (List.hd !seen)) in
      check "the drawing uses physical pixels and the shared readability scale, shrinking to two thirds of it, and its caption stays readable"
        (contains page "<svg class=\"tikz\" role=\"img\" aria-label=\"A segment from 0 to 1\" width=\"60\" height=\"30\" style=\"min-width: 40px\"></svg></div><figcaption>");
      check "a drawing sits in a viewport that the page makes focusable while it overflows"
        (contains page "<figure class=\"diagram\"><div class=\"diagram-viewport\"><svg ");
      check "the drawing is drawn once and kept in the page alone"
        (report.pictures = 1 && not (Sys.file_exists (Filename.concat output ("diagrams/" ^ key ^ ".svg"))));
      let output = temporary_directory "graded-site" in
      (* TeX stopped on the picture's second line, its \draw. *)
      let rejected = {Graded_presentation.Tikz.message = "! Undefined control sequence."; line = Some 2} in
      let report = Site_fixture.write ~base ~draw:(fun _ -> Error rejected)
          ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      let source = (List.assoc "Fixture" (List.map (fun (name, (checked : Theory_document.Presentation.t)) ->
          Theory_name.to_string name, checked.document.source) checked)) in
      check "a picture TeX rejects is reported at the line of its theory where TeX stopped"
        (report.undrawn <> [] && List.for_all (fun ({page; location; reason} : Site_fixture.undrawn) ->
             page = "Fixture.html" && reason = rejected.message
             && (match location with
                 | Some (uri, line) -> uri = Source.uri source && contains (Source.line source (line - 1)) "\\draw (0,0) -- (1,0)"
                 | None -> false)) report.undrawn);
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      check "and shown as its source" (contains page "<pre class=\"tikz undrawn\" data-alt=\"A segment from 0 to 1\">\\begin{tikzpicture}");
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base
          ~draw:(fun _ -> Ok "<svg width=\"700pt\" height=\"50pt\"></svg>")
          ~output ~roots:[Theory_name.of_string "Fixture"] checked in
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      check "an extreme horizontal diagram keeps its readable natural width"
        (report.pictures = 1 && contains page "class=\"tikz wide\"" && contains page "width=\"1400\" height=\"100\"")
      );
  run "repeated diagrams have independent SVG identifiers" (fun () ->
      let output = temporary_directory "graded-repeated-svg" in
      let svg = {|<svg><desc>Segment</desc><defs><path id="edge"/></defs><use href="#edge" style="clip-path:url(#edge)"/></svg>|} in
      let calls = ref 0 in
      let report = Site_fixture.write ~base ~draw:(fun _ -> incr calls; Ok svg)
          ~output ~roots:[Theory_name.of_string "Fixture"] (checked ()) in
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      let source = "\\begin{tikzpicture}\n  \\draw (0,0) -- (1,0) node[right] {$x<y$};\n\\end{tikzpicture}" in
      let key = Digest.to_hex (Digest.string source) |> fun key -> String.sub key 0 8 in
      let prefix n = "dt" ^ key ^ "-" ^ string_of_int n ^ "-" in
      List.iter (fun n -> let id = prefix n in
          check "each image owns its description" (contains page ("aria-describedby=\"" ^ id ^ "description\""));
          check "each image owns its definition" (contains page ("id=\"" ^ id ^ "edge\""));
          check "href points to the same image" (contains page ("href=\"#" ^ id ^ "edge\""));
          check "url points to the same image" (contains page ("url(#" ^ id ^ "edge)"))) [0; 1];
      check "the identical source is rendered only once" (!calls = 1 && report.pictures = 1));
  run "cached TikZ palette colours, tints and shades follow the site theme" (fun () ->
      let output = temporary_directory "graded-palette" in
      let svg = {|<svg><path stroke="rgb(27,85,160)" fill="rgb(86.587524%, 89.99939%, 94.410706%)"/>
<path stroke="rgb(7.409668%, 23.33374%, 43.920898%)" fill="rgb(50%,50%,50%)"/>
<path stroke="rgb(137,56,39)" fill="rgb(11,114,102)"/>
<path stroke="rgb(156,99,12)" fill="rgb(127,0,255)"/>
<path stroke="rgb(132,55,143)"/>
<path stroke="rgb(0%,0%,0%)" fill="rgb(100%,100%,100%)"/></svg>|} in
      ignore (Site_fixture.write ~base ~draw:(fun _ -> Ok svg)
          ~output ~roots:[] (checked ()));
      let page = In_channel.with_open_bin (Filename.concat output "Fixture.html") In_channel.input_all in
      check "the shared blue and its pale fill are themed"
        (contains page {|stroke="var(--figure-blue)" fill="color-mix(in srgb, var(--figure-blue) 15.0%, var(--card))"|});
      check "shades and neutral fills use the theme's ink and surface"
        (contains page {|stroke="color-mix(in srgb, var(--figure-blue) 70.0%, currentColor)" fill="color-mix(in srgb, currentColor 50.0%, var(--card))"|});
      check "red, green, amber and violet share the interactive palette"
        (contains page {|stroke="var(--figure-red)" fill="var(--figure-green)"|}
         && contains page {|stroke="var(--figure-amber)"|} && contains page {|stroke="var(--figure-violet)"|});
      check "unrelated custom colours are preserved" (contains page {|fill="rgb(127,0,255)"|});
      check "black and white follow ink and surface"
        (contains page {|stroke="currentColor" fill="var(--card)"|}));
  run "the catalogue of notable results leads the front page and the root's page" (fun () ->
      let catalogue = Graded_presentation.Catalogue.parse {|# Library

## Flags

Subject: Fixture

Prose about flags.

| Result | Fact | Grade |
| --- | --- | --- |
| Flipping twice is the identity, $f \circ f = 1$ | `Fixture.twice`, with `point_itself` | I |
| The base point is off; reopened, it flips on | `Fixture.Based.base_off`, `base_flipped` (in `Other`) | I, C |
| A stale entry | `Fixture.missing` | I |
| Named through the theory that reopens the locale | `Extra.Based.base_not_on` | I |
| Named relative to their theory | `Fixture`: `twice`, `Based.base_off` | I |

## Style guide

Subject: Nowhere

| Result | Fact | Grade |
| --- | --- | --- |
| Not a result | `Fixture.twice` | I |

| Domain | Material |
| --- | --- |
| Flags | `Fixture.flip` |
|} in
      check_eq "areas" ~show:(String.concat ", ") ["Flags"; "Style guide"]
        (List.map (fun (area : Graded_presentation.Catalogue.area) -> area.title) catalogue);
      check_eq "entries" ~show:string_of_int 5 (List.length (List.hd catalogue).entries);
      check_eq "subjects" ~show:(String.concat ", ") ["Fixture"; "Nowhere"]
        (List.filter_map (fun (area : Graded_presentation.Catalogue.area) -> area.subject) catalogue);
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~catalogue ~output ~roots:[Theory_name.of_string "Extra"]
          (checked ~root:"Extra" ()) in
      check_eq "a stale name is reported" ~show:(String.concat ", ") ["Fixture.missing"] report.unresolved;
      check "every link lands" (report.dangling = []);
      let front = In_channel.with_open_bin (Filename.concat output "index.html") In_channel.input_all in
      let root = In_channel.with_open_bin (Filename.concat output "Extra.html") In_channel.input_all in
      check "the root's page and the front page lead with the results, after the lede"
        (List.for_all (fun page ->
             let at text = Option.get (Text.find page text) in
             contains page "</header>\n<h2 id=\"notable-results\"" && at "More about the base point" < at "id=\"notable-results\""
             && at "id=\"notable-results\"" < at "<h2 id=\"about\"><a href=\"#about\">About the library</a></h2>"
             && at "About the library</a></h2>" < at "The base point names the state")
            [front; root]);
      check "a result links its fact by its name, with its popup"
        (contains front "<a class=\"ref\" href=\"Fixture.html#fact%3AFixture.twice\" data-e><code>twice</code></a>");
      check "a later name is relative to the one before it"
        (contains front "href=\"Fixture.html#fact%3AFixture.point_itself\"" && contains front "href=\"Fixture.html#fact%3AFixture.Based.base_flipped\"");
      check "a fact may be named through the theory that declares it"
        (contains front "href=\"Extra.html#fact%3AFixture.Based.base_not_on\"");
      check "a theory links its page" (contains front "<a class=\"ref\" href=\"Other.html\" data-e><code>Other</code></a>");
      check "the result's words keep their TeX" (contains front "<span class=\"tex\">f \\circ f = 1</span>");
      check "a stale name stays code" (contains front "<code>Fixture.missing</code>");
      check "the root's page and the front page end with the subjects, not every theory"
        (List.for_all (fun page ->
             let at text = Option.get (Text.find page text) in
             at "About the library</a></h2>" < at "<h2 id=\"subjects\""
             && contains page "<a href=\"subjects/Fixture.html\">Fixture</a><span class=\"count\">1 theory · "
             && not (contains page "<ul class=\"theories\">"))
            [front; root]);
      check "the root is in no subject" (not (Sys.file_exists (Filename.concat output "subjects/Extra.html")));
      check "an area links its subject's page"
        (contains front "<h3><a href=\"#results-flags\">Flags</a></h3>\n<p class=\"subject\">Theories: <a href=\"subjects/Fixture.html\">Fixture</a></p>");
      check "a subject the site has no page for is not linked" (not (contains front "subjects/Nowhere.html"));
      check "the grade shown is the kernel's, linked to its world"
        (contains front "<a class=\"grade grade-I\" href=\"grades.html#grade-I\" title=\"Grade I: intuitionistic logic\""
         && not (contains front ">I, C</a>"));
      let grades = In_channel.with_open_bin (Filename.concat output "grades.html") In_channel.input_all in
      check "the page of grades places every world"
        (List.for_all (fun world -> contains grades (Printf.sprintf "id=\"grade-%s\"" (String.map (function '+' -> '-' | c -> c) (Graded.World_name.name world))))
           Graded.World.all);
      check_eq "a grade the facts do not have is reported" ~show:(String.concat "; ")
        ["Fixture.Based.base_off, base_flipped, Other: I, C against I"]
        (List.map (fun (entry : Site_fixture.misgraded) ->
             String.concat ", " entry.names ^ ": " ^ String.concat ", " entry.stated ^ " against " ^ String.concat ", " entry.proved)
            report.misgraded);
      check "a misgraded catalogue is not clean"
        (not (Site_fixture.clean {report with unresolved = []}));
      check "the areas are in the outline" (contains front "<a href=\"#results-flags\">Flags</a>");
      let cards = card_assets output in
      List.iter (fun key -> check ("the site's card assets carry the front-page popup of " ^ key) (contains cards key))
        (popup_keys front);
      let card = match Text.find cards "[\"fact:Fixture.point_itself\"," with
        | Some at -> String.sub cards at (Option.get (Text.find ~from:at cards "\"]") - at)
        | None -> "" in
      check "a fact's popup shows its statement as written, with its grade"
        (contains card "lemma Fixture.point_itself:" && contains card "fixes" && contains card "grade-I");
      let root = In_channel.with_open_bin (Filename.concat output "Extra.html") In_channel.input_all in
      check "the root's page presents the results too"
        (contains root "<h2 id=\"notable-results\">" && contains root "<code>base_off</code></a>"));
  run "each subject has a page listing its theories" (fun () ->
      let output = temporary_directory "graded-subjects" in
      let report = Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Atlas"]
          (checked ~root:"Atlas" ()) in
      check "every link lands" (report.dangling = []);
      let front = In_channel.with_open_bin (Filename.concat output "index.html") In_channel.input_all in
      check "a subject's row counts its theories and results, with its umbrella's summary"
        (contains front "<li><a href=\"subjects/Shapes.html\">Shapes</a><span class=\"count\">3 theories · 3 checked results</span><div class=\"summary\"><p>Shapes in the plane, from points to triangles.</p>\n</div></li>");
      check "a single theory introduces its own subject"
        (contains front "<a href=\"subjects/Other.html\">Other</a><span class=\"count\">1 theory · 1 checked result</span><div class=\"summary\"><p>Material cited from elsewhere.</p>");
      check "the front page lists no theory" (not (contains front "Shapes.Basic"));
      let page = In_channel.with_open_bin (Filename.concat output "subjects/Shapes.html") In_channel.input_all in
      check "a subject's page is read from the site's root" (contains page "<base href=\"../\">");
      check "a subject's page names it and counts it"
        (contains page "<h1>Shapes</h1>\n<p class=\"meta\">3 theories · 3 checked results</p>");
      check "its top-level theories come first, then each directory under a heading"
        (let at text = Option.get (Text.find page text) in
         at "href=\"Shapes.Basic.html\"" < at "<h2><a href=\"subjects/Shapes.html#Polygons\">Polygons</a>"
         && at "<h2><a href=\"subjects/Shapes.html#Polygons\">Polygons</a>" < at "href=\"Shapes.Polygons.Triangles.html\"");
      check "a theory shows its results and summary"
        (contains page "<li class=\"depth-0\"><a href=\"Shapes.Basic.html\">Shapes.Basic</a><span class=\"count\">2 results</span><div class=\"summary\"><p>Points, and what holds of every one.</p>\n</div></li>");
      check "the outline lists the directories"
        (contains page "<li class=\"level-2\"><a href=\"subjects/Shapes.html#Polygons\">Polygons</a></li>");
      check "the breadcrumb leads back to the subjects" (contains page "<a href=\"index.html#subjects\">Subjects</a>"));
  run "replacing a site unlinks directory and dangling links without traversing them" (fun () ->
      let output = temporary_directory "graded-site" in
      let outside = temporary_directory "graded-site-outside" in
      let sentinel = Filename.concat outside "keep" in
      Out_channel.with_open_bin sentinel (fun channel -> output_string channel "untouched");
      ignore (Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] (checked ()));
      Unix.symlink outside (Filename.concat output "linked");
      Unix.symlink (Filename.concat outside "absent") (Filename.concat output "dangling");
      ignore (Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] (checked ()));
      check_eq "an external target survives" ~show:Fun.id "untouched"
        (In_channel.with_open_bin sentinel In_channel.input_all);
      check "old symlinks are removed" (not (Array.mem "linked" (Sys.readdir output))
        && not (Array.mem "dangling" (Sys.readdir output))));
  run "a site refuses an output directory that is itself a symlink" (fun () ->
      let outside = temporary_directory "graded-site-target" in
      ignore (Site_fixture.write ~base ~output:outside ~roots:[Theory_name.of_string "Fixture"] (checked ()));
      let parent = temporary_directory "graded-site-link" in
      let output = Filename.concat parent "site" in
      Unix.symlink outside output;
      (match Site_fixture.write ~base ~output ~roots:[Theory_name.of_string "Fixture"] (checked ()) with
       | _ -> check "the output link is refused (accepted)" false
       | exception Graded_presentation.Publication_error.Failed message ->
           check ("the output link is refused: " ^ message)
             (contains message "/site: publication requires a real directory, not a symlink"));
      check "the previous site remains" (Sys.file_exists (Filename.concat outside ".graded-html")));
  run "the tag registry is read from the README and rejects unknown sets and misshapen keys" (fun () ->
      let readme = {|# Library

## Flags

| Result | Fact | Grade |
| --- | --- | --- |
| Flipping twice | `Fixture.twice` | I |

## Tags

| Tag | List | Title | Key | Link |
| --- | --- | --- | --- | --- |
| `1000theorems` | 1000+ | 1000+ theorems | wikidata | https://example.org/all |
| `100theorems` | 100 | Formalizing 100 Theorems | ordinal | https://example.org/100/ |

## Style guide

| Tag | List | Title | Key | Link |
| --- | --- | --- | --- | --- |
| `late` | Late | Late theorems | ordinal | https://example.org/late |
|} in
      let registry = Graded_presentation.Tag_registry.parse readme in
      check_eq "sets" ~show:(String.concat ", ") ["1000theorems"; "100theorems"]
        (List.map (fun (set : Graded_presentation.Tag_registry.set) -> set.name) registry);
      check_eq "the catalogue ignores the table" ~show:(String.concat ", ") ["Flags"]
        (List.map (fun (area : Graded_presentation.Catalogue.area) -> area.title) (Graded_presentation.Catalogue.parse readme));
      let tag set key = {Documentation.set; key; range = Source.range (Source.make ~uri:"memory:///T" ~version:0 "") 0 0} in
      let problem set key = Graded_presentation.Tag_registry.check registry (tag set key) in
      check "an unknown set" (problem "missing" (Some "Q1") = Some Graded_presentation.Tag_registry.Unknown_set);
      check "a wikidata key needs Q and digits"
        (List.for_all (fun key -> match problem "1000theorems" (Some key) with Some (Bad_key _) -> true | _ -> false)
           ["25"; "Q"; "Q1x"; "q1"]);
      check "an ordinal key is digits" (match problem "100theorems" (Some "Q1") with Some (Bad_key _) -> true | _ -> false);
      check "well-formed and absent keys pass"
        (problem "1000theorems" (Some "Q1188392") = None && problem "100theorems" (Some "25") = None
         && problem "100theorems" None = None));

  run "catalogue keys preserve disambiguating suffixes without weakening Wikidata identifiers" (fun () ->
      let module Registry = Graded_presentation.Tag_registry in
      let registry = Registry.parse {|## Tags

| Tag | List | Title | Key | Link |
| --- | --- | --- | --- | --- |
| catalogue | Catalogue | A catalogue | catalogue | https://example.org/all |
| wikidata | Wikidata | Some items | wikidata | https://example.org/items |
|} in
      let catalogue = Option.get (Registry.find registry "catalogue")
      and wikidata = Option.get (Registry.find registry "wikidata") in
      check "the catalogue kind is explicit"
        (catalogue.key_kind = Registry.Catalogue && wikidata.key_kind = Registry.Wikidata);
      check "catalogue identifiers accept the base and uppercase disambiguators"
        (List.for_all (fun key -> Registry.key_error catalogue.key_kind key = None)
           ["Q1067156"; "Q1067156X"; "Q4724004A"; "Q4724004B"; "Q1AB"]);
      check "a suffix is not part of a Wikidata identifier"
        (Registry.key_error wikidata.key_kind "Q1067156" = None
         && Registry.key_error wikidata.key_kind "Q1067156X" <> None);
      check "catalogue keys reject missing stems and unsafe or malformed suffixes"
        (List.for_all (fun key -> Registry.key_error catalogue.key_kind key <> None)
           [""; "Q"; "QX"; "25"; "q1X"; "Q1x"; "Q1A1"; "Q1-X"; "Q1/X"; "Q1#X"; "Q1 X"]);
      check_eq "base entry anchor" ~show:(fun x -> x)
        "https://example.org/all?length=-1#Q1067156"
        (Registry.entry_href catalogue ~key:"Q1067156");
      check_eq "a distinct row keeps its suffix" ~show:(fun x -> x)
        "https://example.org/all?length=-1#Q4724004B"
        (Registry.entry_href catalogue ~key:"Q4724004B");
      check_eq "a duplicate row id needs the bounded convergence title" ~show:(fun x -> x)
        "https://example.org/all?length=-1#Q1067156:~:text=Bounded%20convergence%20theorem"
        (Registry.entry_href catalogue ~key:"Q1067156X"));
  run "a keyless set marks membership, takes no key and needs no external list" (fun () ->
      let module Registry = Graded_presentation.Tag_registry in
      let registry = Registry.parse {|## Tags

| Tag | List | Title | Key | Link |
| --- | --- | --- | --- | --- |
| `notable-result` | Notable | Notable results | none | - |
|} in
      let notable = Option.get (Registry.find registry "notable-result") in
      check "the kind is keyless and the link empty" (notable.key_kind = Registry.Keyless && notable.link = "");
      let tag key = {Documentation.set = "notable-result"; key; range = Source.range (Source.make ~uri:"memory:///T" ~version:0 "") 0 0} in
      check "a bare tag passes" (Registry.check registry (tag None) = None);
      check "a keyed tag is refused" (match Registry.check registry (tag (Some "25")) with Some (Bad_key _) -> true | _ -> false);
      check "a keyless row still refuses a non-web link"
        (match Registry.parse "## Tags\n\n| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n| `odd` | Odd | Odd | none | javascript:alert(1) |\n" with
         | _ -> false
         | exception Registry.Malformed _ -> true));
  run "a registry that would silently lose a set is refused" (fun () ->
      (* Refused at the README's line of the row or table at fault. *)
      let refused line rows =
        match Graded_presentation.Tag_registry.parse ("## Tags\n\n" ^ rows) with
        | _ -> false
        | exception Graded_presentation.Tag_registry.Malformed malformed -> malformed.line = line in
      let header = "| Tag | List | Title | Key | Link |\n| --- | --- | --- | --- | --- |\n" in
      let fine = "| `fine` | Fine | Fine theorems | wikidata | https://example.org/fine |\n" in
      check "an unknown key kind" (refused 6 (header ^ fine ^ "| `odd` | Odd | Odd theorems | mystery | https://example.org/odd |\n"));
      check "a row of the wrong width" (refused 5 (header ^ "| `odd` | Odd | Odd theorems | wikidata |\n"));
      check "a table of another shape under the heading"
        (refused 3 "| Tag | Key |\n| --- | --- |\n| `odd` | wikidata |\n");
      check "a link to no web address, which every badge would carry"
        (refused 6 (header ^ fine ^ "| `odd` | Odd | Odd theorems | wikidata | javascript:alert(1) |\n"));
      check "no table is the empty registry" (Graded_presentation.Tag_registry.parse "## Tags\n\nNone yet.\n" = []));
  run "tags are badges, list pages, a front page section and search data, and bad tags are reported" (fun () ->
      let readme = {|## Tags

| Tag | List | Title | Key | Link |
| --- | --- | --- | --- | --- |
| `1000theorems` | 1000+ | 1000+ theorems | catalogue | https://example.org/all |
| `100theorems` | 100 | Formalizing 100 Theorems | ordinal | https://example.org/100/ |
| `notable-result` | Notable | Notable results | none | - |
|} in
      let tags = Graded_presentation.Tag_registry.parse readme in
      let output = temporary_directory "graded-site" in
      let report = Site_fixture.write ~base ~tags ~output ~roots:[Theory_name.of_string "Extra"]
          (checked ~root:"Extra" ()) in
      let read path = In_channel.with_open_bin (Filename.concat output path) In_channel.input_all in
      check_eq "every link lands" ~show:(fun dangling -> String.concat ", " (List.map snd dangling)) [] report.dangling;
      check_eq "counts" ~show:(fun counts -> String.concat ", " (List.map (fun (set, count) -> set ^ "=" ^ string_of_int count) counts))
        ["1000theorems", 2; "100theorems", 2; "notable-result", 0] report.tag_counts;
      check_eq "an unknown set" ~show:(fun found -> String.concat ", " (List.map (fun (where, tag) -> where ^ " " ^ tag) found))
        ["fact Fixture.Based.base_not_on", "#nolist:7"] report.unknown_tags;
      check "a misshapen key" (List.exists (fun (_, tag, _) -> tag = "#100theorems:Q5") report.invalid_tags);
      let page = read "Fixture.html" in
      check "the tag paragraph is not shown" (not (contains page "#1000theorems"));
      check "the badge links the entry and the list's page"
        (contains page "<a class=\"set\" href=\"tags/1000theorems.html\""
         && contains page "<a class=\"key\" href=\"https://example.org/all?length=-1#Q1\""
         && contains page "<a class=\"key\" href=\"https://example.org/all?length=-1#Q1X\"");
      let list = read "tags/1000theorems.html" in
      check "the list page is titled, headed and placed by the list's own name"
        (contains list "<title>1000+ theorems · Graded</title>\n"
         && contains list "<h1>1000+ theorems</h1>\n"
         && contains list "<span aria-current=\"page\">1000+ theorems</span>"
         && contains (read "tags/100theorems.html") "<title>Formalizing 100 Theorems · Graded</title>\n"
         && contains (read "tags/100theorems.html") "<h1>Formalizing 100 Theorems</h1>\n");
      check "a badge keeps the short name, and names the list in full when pointed at"
        (contains page "title=\"Everything tagged from 1000+ theorems\">1000+</a>"
         && contains page "title=\"Q1 in 1000+ theorems\"");
      check "the list page counts and groups" (contains list "2 declarations" && contains list "id=\"area-Fixture\""
                                              && contains list "href=\"Fixture.html#fact%3AFixture.twice\"");
      check "the suffixed entry stays distinct in list rows"
        (contains list "https://example.org/all?length=-1#Q1X" && contains list "https://example.org/all?length=-1#Q1\"");
      check "and links the source line" (contains list "href=\"source/Fixture.html#L");
      check "an item states its fact without repeating its head"
        (contains list "<pre class=\"sig\">" && not (contains list "Fixture.twice:") && not (contains list "  ["));
      let plain = strip_tags list in
      check "a statement keeps the style-guide alignment of its clauses"
        (contains plain "    fixes "
         && contains plain "\n      and "
         && contains plain "\n  assumes "
         && contains plain "\n    shows ");
      check "source notation is primary and elaboration remains available for audit"
        (contains list "{<a class=\"ref\" href=\"Fixture.html#class%3AFixture.pointed\""
         && contains list ">Elaborated</button>"
         && contains list "<div class=\"expander elaboration\" id=\"elaborated:fact:"
         && contains list "pointed_a");
      check "individual results also expose their elaboration"
        (contains page ">Elaborated</button>"
         && contains page "<div class=\"expander elaboration\" id=\"elaborated:fact:Fixture.twice\" hidden><div class=\"label\">Elaborated statement</div>");
      check "the front page lists the sets"
        (contains (read "index.html") "<a href=\"tags/1000theorems.html\">1000+ theorems</a><span class=\"count\">2 declarations</span>"
         && contains (read "index.html") "<a href=\"tags/100theorems.html\">Formalizing 100 Theorems</a><span class=\"count\">2 declarations</span>");
      check "a keyless set has a page and a front page row, and neither links an external list"
        (contains (read "index.html") "<a href=\"tags/notable-result.html\">Notable results</a><span class=\"count\">0 declarations</span></li>"
         && contains (read "tags/notable-result.html") "<p class=\"meta\">0 declarations</p>");
      check "the front page's title is its heading, and names the site"
        (contains (read "index.html") "<title>The Graded library</title>\n"
         && contains (read "index.html") "<h1>The Graded library</h1>");
      check "every other page names the site after itself"
        (contains page "<title>Fixture · Graded</title>\n");
      let search = read "assets/search/entries.js" in
      check "search preserves the complete suffixed key" (contains search "\"1000theorems:Q1X\"");
      check "search rows end with their tags" (contains search ",[\"1000theorems:Q1\",\"100theorems:25\"]]"));
  run "parallel failures join every child before returning" (fun () ->
      (* Splitting assigns roles in spawn order, independently of scheduling. *)
      let role = Domain.DLS.new_key ~split_from_parent:(fun next ->
          let own = !next in incr next; ref own) (fun () -> ref 0) in
      ignore (Domain.DLS.get role);
      let entered = Atomic.make 0 and finished = Atomic.make false in
      let failed = match Graded_presentation.Parallel.map ~jobs:3 (List.to_seq [(); (); ()]) (fun () ->
          let own = !(Domain.DLS.get role) in
          ignore (Atomic.fetch_and_add entered 1);
          while Atomic.get entered < 3 do Domain.cpu_relax () done;
          if own = 0 then failwith "first presentation child failed"
          else if own = 1 then (Unix.sleepf 0.1; Atomic.set finished true)) with
        | _ -> false
        | exception Failure message -> message = "first presentation child failed" in
      check "the child failure propagates" failed;
      check "a later child has finished before the failure returns" (Atomic.get finished));
  run "TikZ owns bounded child processes and cleans failed drawings" (fun () ->
      let directory = temporary_directory "graded-tikz-test-" in
      let previous_path = Option.value ~default:"" (Sys.getenv_opt "PATH") in
      Fun.protect ~finally:(fun () -> Unix.putenv "PATH" previous_path) (fun () ->
          let cache = Filename.concat directory "cache" in
          (* Each program answers for its version, which keys the cache. *)
          let program name body =
            let path = Filename.concat directory name in
            Out_channel.with_open_bin path (fun channel -> output_string channel
                ("#!/bin/sh\ncase \"$1\" in --version|-v) echo '" ^ name ^ " 1'; exit 0;; esac\n" ^ body));
            Unix.chmod path 0o700 in
          (* Every child is reaped once a drawing returns: this process then
             has none, however far a killed child had got. *)
          let childless () =
            match Unix.waitpid [Unix.WNOHANG] (-1) with _ -> false
            | exception Unix.Unix_error (Unix.ECHILD, _, _) -> true in
          (* Only a compiler that never ends is given a short limit: a child
             that ends or overflows does so within any limit no machine load
             exhausts. *)
          let failure ?(timeout = patience) picture = match Graded_presentation.Tikz.draw ~timeout ~cache picture with
            | Ok _ -> "drawn" | Error {Graded_presentation.Tikz.message; _} -> message in
          Unix.putenv "PATH" directory;
          (* TeX finds each package the preamble loads as one file. *)
          let package = Filename.concat directory "package.sty" in
          Out_channel.with_open_bin package (fun channel -> output_string channel "% a package\n");
          program "kpsewhich" ("for name in \"$@\"; do echo " ^ Filename.quote package ^ "; done\n");
          program "pdftocairo" "exit 1\n";
          program "pdflatex" "exec /bin/sleep 86400\n";
          check_eq "a stuck compiler times out" ~show:Fun.id "pdflatex timed out" (failure ~timeout:0.5 "stuck");
          check "the timed-out child has been reaped" (childless ());
          check "timeout leaves no temporary drawing" (Sys.readdir cache = [||]);
          let noisy = "while :; do printf '0123456789012345678901234567890123456789012345678901234567890123456789'; done\n" in
          program "pdflatex" noisy;
          check "a noisy compiler is stopped at the output limit"
            (contains (failure "noisy") "exceeded its output limit of 131072 bytes");
          check "the overflowing child has been reaped" (childless ());
          check "output overflow leaves no temporary drawing" (Sys.readdir cache = [||]);
          (* TeX names the line it stopped at in the whole document, the
             preamble included; the error names it in the picture. *)
          program "pdflatex" "line=$(/usr/bin/grep -n broken \"$6\" | /usr/bin/cut -d: -f1)\n\
                              printf '! Undefined control sequence.\\nl.%s \\\\draw \\\\broken\\n' \"$line\" > \"$5/picture.log\"\n\
                              exit 1\n";
          let rejected = Graded_presentation.Tikz.draw ~timeout:patience ~cache "\\begin{tikzpicture}\n\\draw \\broken;\n\\end{tikzpicture}" in
          check "a TeX error names the picture's own line, and the text TeX stopped after"
            (rejected = Error {message = "! Undefined control sequence. (\\draw \\broken)"; line = Some 2});
          check "a rejected picture leaves no temporary drawing" (Sys.readdir cache = [||]);
          program "pdflatex" "exit 0\n";
          program "pdftocairo" noisy;
          check "the converter is bounded too" (contains (failure "converter") "pdftocairo exceeded its output limit");
          check "the converter has been reaped" (childless ());
          check "converter failure leaves no temporary drawing" (Sys.readdir cache = [||]);
          program "pdftocairo" "printf '<svg width=\"30pt\" height=\"15pt\"></svg>' > \"$3\"\n";
          let drawn = Graded_presentation.Tikz.draw ~timeout:patience ~cache "success" in
          check_eq "successful output is retained" ~show:(function Ok text -> text | Error {Graded_presentation.Tikz.message; _} -> message)
            (Ok "<svg width=\"30pt\" height=\"15pt\"></svg>") drawn;
          check "only the cached SVG remains" (Array.length (Sys.readdir cache) = 1);
          program "pdflatex" "exit 42\n";
          check "a cached drawing needs no child" (Graded_presentation.Tikz.draw ~cache "success" = drawn);
          check "the cache is created private" ((Unix.stat cache).Unix.st_perm land 0o777 = 0o700);
          (* The compiler is confined: it reads its picture, but nothing
             outside its installation and its own working directory, and
             writes nowhere else. *)
          let outside = temporary_directory "graded-tikz-outside-" in
          let secret = Filename.concat outside "secret" and written = Filename.concat outside "written" in
          Out_channel.with_open_bin secret (fun channel -> output_string channel "private");
          program "pdflatex" (Printf.sprintf
              "if content=$(/bin/cat %s 2>/dev/null); then printf '! read %%s\\n' \"$content\"\n\
               elif ! /bin/cat \"$6\" > /dev/null; then printf '! the picture is unreadable\\n'\n\
               elif echo written 2>/dev/null > %s; then printf '! wrote outside\\n'\n\
               else printf '! confined\\n'; fi > \"$5/picture.log\"\nexit 1\n"
              (Filename.quote secret) (Filename.quote written));
          check_eq "the compiler reads its picture and nothing outside" ~show:Fun.id "! confined" (failure "confined");
          check "nothing is written outside the working directory" (not (Sys.file_exists written))));
  run "a TikZ cache another user could write is refused before any drawing is read" (fun () ->
      let directory = temporary_directory "graded-tikz-cache-" in
      let refusal cache = match Graded_presentation.Tikz.draw ~timeout:patience ~cache "planted" with
        | Ok svg -> "drawn: " ^ svg | Error {Graded_presentation.Tikz.message; _} -> message in
      let shared = Filename.concat directory "shared" in
      Unix.mkdir shared 0o700;
      Unix.chmod shared 0o777;
      (* A refusal is the drawing's error, naming the directory, never an exception. *)
      check "a cache others may write is refused" (refusal shared = shared ^ ": the TikZ cache is writable by other users");
      Unix.chmod shared 0o770;
      check "a cache its group may write is refused" (refusal shared = shared ^ ": the TikZ cache is writable by other users");
      let linked = Filename.concat directory "linked" in
      Unix.symlink shared linked;
      Unix.chmod shared 0o700;
      check "a link to a cache is refused" (refusal linked = linked ^ ": the TikZ cache is not a directory"));
  run "the TikZ cache is the user's own, under XDG_CACHE_HOME or the home directory" (fun () ->
      let previous name = Option.value ~default:"" (Sys.getenv_opt name) in
      let xdg = previous "XDG_CACHE_HOME" and home = previous "HOME" in
      let home_directory = temporary_directory "graded-home-" in
      Fun.protect ~finally:(fun () -> Unix.putenv "XDG_CACHE_HOME" xdg; Unix.putenv "HOME" home) (fun () ->
          let show = Option.value ~default:"none" in
          Unix.putenv "XDG_CACHE_HOME" "/caches";
          check_eq "XDG_CACHE_HOME" ~show (Some "/caches/graded/tikz") (Graded_presentation.Tikz.default_cache ());
          Unix.putenv "XDG_CACHE_HOME" "relative";
          Unix.putenv "HOME" home_directory;
          check_eq "a relative XDG_CACHE_HOME is ignored" ~show
            (Some (Filename.concat home_directory ".cache/graded/tikz")) (Graded_presentation.Tikz.default_cache ());
          Graded_core.File.make_directory (Filename.concat home_directory "Library/Caches");
          check_eq "macOS keeps caches in the Library" ~show
            (Some (Filename.concat home_directory "Library/Caches/graded/tikz")) (Graded_presentation.Tikz.default_cache ());
          Unix.putenv "HOME" "";
          check_eq "no home, no cache" ~show None (Graded_presentation.Tikz.default_cache ())));
  finish ()
