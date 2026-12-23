(** Theory modules whose namespaces need one another are placed in parts. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems ->
  failwith (String.concat "\n" (List.map Problem.text problems))

(* [Upper.Top] imports [Lower.Middle], which imports [Upper.Base]: the
   theories are ordered, but the namespace modules [Upper] and [Lower] each
   need the other. *)
let sources = [
  "Upper.Base", {|theory Upper.Base where

/// Two values.
data bit = Low | High

/// Exchange the two values.
fun flip : bit → bit where flip Low = High | flip High = Low
|};
  "Lower.Middle", {|theory Lower.Middle where

open import Upper.Base

/// Exchange twice.
def twice : bit → bit where twice value = flip (flip value)
|};
  "Upper.Top", {|theory Upper.Top where

open import Lower.Middle
open import Upper.Base

/// Exchange three times.
def thrice : bit → bit where thrice value = flip (twice value)
|};
  (* [Pair] needs [Link] twice, so it is placed in two early parts before
     itself, and [Pair.Middle] states a type of the first part. The clashing
     constructor [Low] keeps both datatypes in their namespace modules. *)
  "Pair.Base", {|theory Pair.Base where

/// Two values.
data bit = Low | High

/// Exchange the two values.
fun flip : bit → bit where flip Low = High | flip High = Low
|};
  "Link.First", {|theory Link.First where

open import Pair.Base

/// Two levels, sharing a constructor name with bits.
data level = Low | Mid

/// Exchange the two levels.
fun settle : level → level where settle Low = Mid | settle Mid = Low

/// Exchange once.
def first : bit → bit where first value = flip value
|};
  "Pair.Middle", {|theory Pair.Middle where

open import Link.First
open import Pair.Base

/// Exchange twice.
def middle : bit → bit where middle value = first (flip value)
|};
  "Link.Second", {|theory Link.Second where

open import Pair.Base
open import Pair.Middle

/// Exchange three times.
def second : bit → bit where second value = flip (middle value)
|};
  "Pair.Top", {|theory Pair.Top where

open import Link.Second
open import Pair.Base

/// Exchange four times.
def top : bit → bit where top value = flip (second value)
|};
  (* [Pile] and [Heap] need each other, and so do [Pile.Bag] and [Heap.Sum]
     a level below: [Pile.Bag] is itself placed in two pieces. *)
  "Pile.Bag.Basic", {|theory Pile.Bag.Basic where

/// Two tokens.
data token = Red | Blue

/// Exchange the two tokens.
fun swap : token → token where swap Red = Blue | swap Blue = Red
|};
  "Heap.Sum", {|theory Heap.Sum where

open import Pile.Bag.Basic

/// Two levels, sharing a constructor name with tokens.
data level = Red | Low

/// Exchange the two levels.
fun settle : level → level where settle Red = Low | settle Low = Red

/// Exchange twice.
def sum_twice : token → token where sum_twice value = swap (swap value)
|};
  "Pile.Bag.Bind", {|theory Pile.Bag.Bind where

open import Heap.Sum
open import Pile.Bag.Basic

/// Exchange three times.
def bind : token → token where bind value = sum_twice (swap value)
|};
  (* [Shelf.Rank] refers to the top-level [Ward] module, which its sibling
     [Shelf.Ward] would shadow if it were placed first. *)
  "Ward.Base", {|theory Ward.Base where

/// Two marks.
data mark = Plain | Marked

/// Exchange the two marks.
fun toggle : mark → mark where toggle Plain = Marked | toggle Marked = Plain
|};
  "Shelf.Ward", {|theory Shelf.Ward where

/// A single value.
data token = Only

/// The single value.
def only : token where only = Only
|};
  "Shelf.Rank", {|theory Shelf.Rank where

open import Shelf.Ward
open import Ward.Base

/// Exchange a mark.
def rank : mark → mark where rank value = toggle value
|};
  (* A call names its callee by its path from the caller's module: the
     selector [Store.Parcel.size], called from its own module, and the
     definition [Store.Label.size], called from the root, are both called
     [size], and only a call of the selector reads a field. *)
  "Store.Parcel", {|theory Store.Parcel where

/// Two shades.
data shade = Light | Dark

/// A parcel of three shades.
structure parcel = top : shade, middle : shade, size : shade

/// The first shade unless it is light.
fun prefer : shade → shade → shade where prefer Light other = other | prefer Dark other = Dark

/// The top shade of a parcel.
def corner : parcel → shade where corner box = top box

/// The size shade unless it is light, else the top shade: the parcel is
/// passed on whole, so its size is read by a call of its selector.
def outer : parcel → shade where outer box = prefer (size box) (corner box)
|};
  "Store.Label", {|theory Store.Label where

open import Store.Parcel

/// A label of one shade.
structure label = tint : shade

/// The shade of a label, read as a size.
def size : label → shade where size tag = prefer (tint tag) Light

/// The size of a label, else its shade, else the outer shade of a parcel.
def sized : label → parcel → shade where sized tag box = prefer (size tag) (prefer (tint tag) (outer box))
|};
  (* The records [Rack.Base.cell] and [Bin.First.sheet] share the label
     [content], so each is declared in its namespace module. Placed beside
     [cell] under that name, the value [Rack.Middle.middle] needs
     [Bin.First], which needs the record, so [Rack.Base] is placed in two
     pieces: the record and its selector in the first, the value of the same
     path in the second. *)
  "Rack.Base", {|theory Rack.Base where

/// Two tones.
data tone = Pale | Deep

/// A cell of one tone.
structure cell = content : tone

/// The tone of a cell.
def opened : cell → tone where opened box = content box
|};
  "Bin.First", {|theory Bin.First where

import Rack.Base

/// A sheet of one tone, whose label is a cell's.
structure sheet = content : Rack.Base.tone

/// The tone of a sheet.
def blank : sheet → Rack.Base.tone where blank page = content page

/// The tone of a cell, opened.
def first : Rack.Base.cell → Rack.Base.tone where first box = Rack.Base.opened box
|};
  "Rack.Middle", {|theory Rack.Middle where

open import Bin.First
open import Rack.Base

/// The tone of a cell, through the first bin.
def middle : cell → tone where middle box = first box
|};
  "Bin.Second", {|theory Bin.Second where

open import Rack.Base
open import Rack.Middle

/// The tone of a cell, through the middle rack.
def second : cell → tone where second box = middle box
|};
  "Rack.Top", {|theory Rack.Top where

open import Bin.Second
open import Rack.Base

/// The tone of a cell, through the second bin.
def top : cell → tone where top box = second box
|};
  "PartsOverlay", {|theory PartsOverlay where
import Bin.First
import Bin.Second
import Heap.Sum
import Link.First
import Link.Second
import Lower.Middle
import Pair.Base
import Pair.Middle
import Pair.Top
import Pile.Bag.Basic
import Pile.Bag.Bind
import Rack.Base
import Rack.Middle
import Rack.Top
import Shelf.Rank
import Shelf.Ward
import Store.Label
import Store.Parcel
import Upper.Base
import Upper.Top
import Ward.Base
|}]

let theory, contexts =
  let foundation = Foundation.create (Bootstrap.create ()) in
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match List.assoc_opt (Theory_name.to_string name) sources with
    | Some text -> Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text)
    | None -> Graded_editor.Workspace.read workspace name in
  match Theory_loader.load (Theory_loader.create foundation) ~read (Theory_name.of_string "PartsOverlay") with
  | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
  | Ok (_, entry) -> entry.theory, List.map snd entry.dependencies

(* The first position of [part] in [text], if any. *)
let position text part =
  let rec loop index = if index + String.length part > String.length text then None
    else if String.sub text index (String.length part) = part then Some index else loop (index + 1) in
  loop 0

let contains text part = Option.is_some (position text part)

let parts ?(layout = "") name roots ~ocaml ~rust ~check:checked =
  run name (fun () ->
      List.iter (fun profile ->
          let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
          if not (Plan.successful plan) then failwith (Plan.text plan);
          let target = List.hd (chosen (Profile.parse (Source.make ~uri:"memory:///parts.toml" ~version:0
              (Printf.sprintf "version = 1\ntheories = [\"PartsOverlay\"]\nroots = [%S]\n[targets.native]\nprofile = %S\n%s"
                 (List.hd roots) profile layout)))).targets in
          let generated = Generation.build ~registry:Backend.defaults ~target theory plan in
          if not (Generation.successful generated) then
            failwith (String.concat "\n" (List.map Problem.text generated.problems));
          let candidate = Option.get generated.candidate in
          if profile = Compatibility.ocaml.id then begin
            let text role = (List.find (fun (artifact : Native.artifact) -> artifact.role = role) candidate.artifacts).contents in
            checked (text Source) (text Interface);
            Native_client.ocaml candidate ~client:ocaml
          end else Native_client.rust candidate ~client:rust)
        [Compatibility.ocaml.id; Compatibility.rust.id])

let () =
  parts "namespace modules that need one another are placed in parts"
    ["Upper.Top.thrice"; "Lower.Middle.twice"; "Upper.Base.flip"]
    ~check:(fun text _ ->
        check "the base of Upper is an earlier part, included by Upper"
          (contains text "module Upper_part_1 = struct" && contains text "include Upper_part_1");
        check "a part says which module it is a part of"
          (contains text "(* Upper_part_1 holds the members of Upper that the code before the rest of Upper needs; Upper includes it. *)"))
    ~ocaml:"let () = assert (Upper.Top.thrice Low = High);\n\
            assert (Lower.Middle.twice High = High);\n\
            assert (Upper.Base.flip High = Low)"
    ~rust:"fn main() { assert!(matches!(upper::top::thrice(Bit::Low), Bit::High));\n\
           assert!(matches!(lower::middle::twice(Bit::High), Bit::High)); }";
  parts "a part states a type of an earlier part of its module through that part"
    ["Pair.Top.top"; "Pair.Middle.middle"; "Link.Second.second"; "Link.First.settle"]
    ~check:(fun _ interface ->
        check "the middle part names the first part's datatype through the first part"
          (contains interface "val middle : Pair_part_2.Base.bit -> Pair_part_2.Base.bit"))
    ~ocaml:"let () = assert (Pair.Top.top Pair.Base.Low = Pair.Base.Low);\n\
            assert (Pair.Middle.middle Pair.Base.High = Pair.Base.High)"
    ~rust:"fn main() { assert!(matches!(pair::top::top(Bit::Low), Bit::Low)); }";
  parts "a type and a value of one path in different parts are each named through their own part"
    ~layout:"[targets.native.symbols.\"Rack.Middle.middle\"]\nname = \"cell\"\nmodules = [\"Rack\", \"Base\"]\n"
    ["Rack.Top.top"; "Rack.Middle.middle"; "Bin.Second.second"; "Bin.First.blank"; "Rack.Base.opened"]
    ~check:(fun text _ ->
        check "the selector in the record's own part names the record unqualified"
          (contains text ": cell).content"))
    ~ocaml:"let () = assert (Rack.Top.top { Rack.Base.content = Pale } = Pale);\n\
            assert (Rack.Base.cell { Rack.Base.content = Deep } = Deep)"
    ~rust:"fn main() {}";
  parts "a module within a module placed in parts is itself placed in pieces"
    ["Pile.Bag.Bind.bind"; "Heap.Sum.sum_twice"; "Heap.Sum.settle"; "Pile.Bag.Basic.swap"]
    ~check:(fun text interface ->
        check "the later piece of Pile.Bag includes the earlier one"
          (contains text "include Pile_part_1.Bag" && contains interface "include Pile_part_1.Bag"))
    ~ocaml:"let () = assert (Pile.Bag.Bind.bind Pile.Bag.Basic.Red = Pile.Bag.Basic.Blue);\n\
            assert (Heap.Sum.sum_twice Pile.Bag.Basic.Blue = Pile.Bag.Basic.Blue);\n\
            assert (Pile.Bag.Basic.swap Pile.Bag.Basic.Blue = Pile.Bag.Basic.Red)"
    ~rust:"fn main() { assert!(matches!(pile::bag::bind::bind(Token::Red), Token::Blue)); }";
  parts "a module that would shadow an outer path its sibling uses follows that sibling"
    ["Shelf.Rank.rank"; "Shelf.Ward.only"; "Ward.Base.toggle"]
    ~check:(fun text _ ->
        check "Shelf.Rank precedes Shelf.Ward"
          (match position text "module Rank = struct", position text "let only = Only" with
           | Some rank, Some ward -> rank < ward
           | _ -> false))
    ~ocaml:"let () = assert (Shelf.Rank.rank Plain = Marked)"
    ~rust:"fn main() { assert!(matches!(shelf::rank::rank(Mark::Plain), Mark::Marked)); }";
  parts "a definition called by the same path as another module's selector is called, not read as a field"
    ["Store.Label.sized"]
    ~check:(fun _ _ -> ())
    ~ocaml:"let () = assert (sized { tint = Light } { top = Light; middle = Light; size = Dark } = Dark)"
    ~rust:"fn main() { let parcel = Parcel { top: Shade::Light, middle: Shade::Light, size: Shade::Dark };\n\
           assert!(matches!(sized(Label { tint: Shade::Light }, parcel), Shade::Dark)); }";
  (* Placing a hundred thousand independent members of one module scales
     with their number: a ready list appended to member by member took
     minutes here, the scheduler a fraction of a second. *)
  (let count = 100_000 in
   let items = List.init count (fun index ->
       {Ocaml_scope.modules = ["Wide"]; name = "member" ^ string_of_int index; dependencies = []; value = index}) in
   let started = Sys.time () in
   let placed = Ocaml_scope.order items in
   check "a hundred thousand independent members are placed in one module, in order"
     (match placed with
      | Ok [Ocaml_scope.Module ("Wide", children)] ->
          children = List.init count (fun index -> Ocaml_scope.Declaration index)
      | _ -> false);
   check "placing them takes seconds at most" (Sys.time () -. started < 30.));
  finish ()
