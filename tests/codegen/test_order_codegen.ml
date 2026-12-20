(** Native orders standing for derived representation orders. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "OrderClient" {|theory OrderClient where
open import Arithmetic.Natural.Decision
open import Data.Boolean.Basic
open import Order.Linear
open import Language.Extraction.Recursion

/// The ranks of a card, ordered as declared.
data rank = Low | Middle | High
  deriving decidable_order

/// The suits of a card, ordered as declared.
data suit = Clubs | Diamonds | Hearts | Spades
  deriving decidable_order

/// A card, ordered by rank and then suit, with the joker above every card.
data card = Card rank suit | Joker
  deriving decidable_order

/// A score, ordered by the naturals' own instance.
data score = Score ℕ
  deriving decidable_order

/// A rated card, which stores a score.
data rated = Rated card score
  deriving decidable_order

/// An optional value, ordered by its contents and below the empty pocket.
data pocket α = Held α | Empty
  deriving decidable_order

/// Whether one pocketed card is at most another.
def at_most_pocket : pocket card → pocket card → bool where at_most_pocket x y = x ≤? y

/// Whether one pocketed score is at most another.
def at_most_scored : pocket score → pocket score → bool where at_most_scored x y = x ≤? y

/// Whether one card is at most another.
def at_most_card : card → card → bool where at_most_card x y = x ≤? y

/// Whether one rated card is at most another.
def at_most_rated : rated → rated → bool where at_most_rated x y = x ≤? y
|}

let roots = ["OrderClient.at_most_card"; "OrderClient.at_most_rated"; "OrderClient.at_most_pocket"]

let target backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///order.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["OrderClient"]
roots = [%s]
[targets.test]
profile = %S
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  profile, List.hd parsed.targets

let plan backend =
  let profile, _ = target backend in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  plan

let generate backend =
  let generated = Generation.build ~registry:Backend.defaults ~target:(snd (target backend)) theory (plan backend) in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  Option.get generated.candidate

let source (candidate : Native.candidate) =
  String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
      if artifact.role = Native.Source then Some artifact.contents else None) candidate.artifacts)

let contains text fragment =
  let length = String.length fragment in
  let rec scan index = index + length <= String.length text &&
    (String.sub text index length = fragment || scan (index + 1)) in
  scan 0

let name (group : Datatype_layout.group) = match group.ty with
  | Kernel.Type_application (symbol, _, _) -> symbol.name
  | Kernel.Type_variable name -> name

let () =
  run "a derived order is admitted where every field's order agrees" (fun () ->
      let source = Functional_program.build theory (Plan.functional_selection (plan "rust")) in
      check "the source program is checked" (Functional_program.successful source);
      let input = chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
          ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
          ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
          theory (snd (target "rust")) source) in
      let layout = chosen (Datatype_layout.build input) in
      let admitted = List.sort compare (List.map name (Order_admission.agreeing ~natural:false input layout)) in
      check_eq "enumerations and their records agree; unary naturals and their holders do not"
        ~show:(String.concat ", ") [ "OrderClient.card"; "OrderClient.pocket"; "OrderClient.rank"; "OrderClient.suit" ] admitted);
  run "a generic datatype is admitted only at instances whose arguments agree" (fun () ->
      let plan = Plan.build ~registry:Backend.defaults ~profile:(fst (target "rust")) ~contexts theory
          ("OrderClient.at_most_scored" :: roots) in
      if not (Plan.successful plan) then failwith (Plan.text plan);
      let source = Functional_program.build theory (Plan.functional_selection plan) in
      let input = chosen (Functional_configuration.resolve ~contexts ~polymorphic_datatypes:true
          ~policy:Rust_functional.policy ~default_file:Rust_functional.default_file
          ~datatype_name:Rust_functional.datatype_name ~constructor_name:Rust_functional.constructor_name
          theory (snd (target "rust")) source) in
      let layout = chosen (Datatype_layout.build input) in
      let admitted = List.sort compare (List.map name (Order_admission.agreeing ~natural:false input layout)) in
      check_eq "a pocket of scores refuses the shared pocket" ~show:(String.concat ", ")
        [ "OrderClient.card"; "OrderClient.rank"; "OrderClient.suit" ] admitted);
  run "agreeing datatypes derive the Rust order that clients compare by" (fun () ->
      let candidate = generate "rust" in
      let rust = source candidate in
      check "the card derives its order"
        (contains rust "#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]\npub enum Card");
      check "the generic pocket derives its order, bounded by its parameter's"
        (contains rust "PartialEq, Eq, PartialOrd, Ord)]\npub enum Pocket<T>" || (print_string rust; false));
      check "a holder of unary naturals derives none" (not (contains rust "PartialOrd, Ord)]\npub enum Rated"));
      check "the agreement is an assumption"
        (List.exists (fun assumption -> contains assumption "derived representation order") candidate.assumptions);
      Native_client.rust ~external_client:true ~client:{|fn main() {
    let ranks = [Rank::Low, Rank::Middle, Rank::High];
    let suits = [Suit::Clubs, Suit::Diamonds, Suit::Hearts, Suit::Spades];
    let mut cards = vec![Card::Joker];
    for rank in ranks {
        for suit in suits {
            cards.push(Card::Card(rank, suit));
        }
    }
    for x in &cards {
        for y in &cards {
            assert_eq!(matches!(at_most_card(*x, *y), Bool::True), x <= y);
        }
    }
    assert!(Card::Card(Rank::High, Suit::Clubs) < Card::Joker);
    for x in &cards {
        for y in &cards {
            let (x, y) = (Pocket::Held(*x), Pocket::Held(*y));
            assert_eq!(matches!(at_most_pocket(x, y), Bool::True), x <= y);
            assert!(x < Pocket::Empty);
        }
    }
    assert!(Card::Card(Rank::Low, Suit::Spades) < Card::Card(Rank::Middle, Suit::Clubs));
}|} candidate);
  finish ()
