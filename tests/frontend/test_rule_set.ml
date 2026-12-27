(** A rule set is declared once, by a name no fact or citation word takes,
    and a fact registered in it is a member only where the theory that
    registered it is imported. A citation of a set reads the members
    registered before it, leaves out those above its goal's grade and names
    them if the call fails. *)
open Graded
open Check

let base = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Arithmetic.Natural.Addition"
let id = Ident.of_string
let theory_name = Theory_name.of_string

(* The checked theory, or the diagnostic that stopped it. *)
let checked name imports body =
  match Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0 ("theory " ^ name ^ " where\n" ^ body ^ "\n")
        |> parse_theory with
  | Error diagnostic -> Error (Diagnostic.to_string diagnostic)
  | Ok parsed ->
      Theory_document.check (Theory.import ~name:(theory_name name) base imports) parsed
      |> Result.map (fun (checked : Theory_document.checked) -> checked.theory)
      |> Result.map_error Diagnostic.to_string

let build name imports body =
  match checked name imports body with
  | Ok theory -> theory
  | Error message -> failwith message

let refused name expected body =
  match checked "Refused" [] body with
  | Ok _ -> check (name ^ ": accepted") false
  | Error message -> check (name ^ ": " ^ message) (contains message expected)

(* The members of a set, each by the fact of the theory that states it. *)
let members theory set =
  match Environment.rule_set (Theory.environment theory) (id set) with
  | None -> None
  | Some members ->
      Some (List.map (fun member ->
          List.find (fun name ->
              List.exists (fun theorem -> Syntax.compare_thm theorem member = 0) (Theory.fact theory (id name)).theorems)
            ["Sets.reflexive"; "Sets.successor"; "Extra.twice"; "Sets.reflexive_again"]) members)

let show = function
  | None -> "no set"
  | Some names -> "[" ^ String.concat "; " names ^ "]"

let sets = {|
/// Reflexivity laws.
ruleset laws

/// Reflexivity.
lemma reflexive [laws]: fixes n : nat shows n = n by refl

/// Reflexivity at a successor.
lemma successor: fixes n : nat shows Suc n = Suc n by refl

declare successor [laws]

/// Reflexivity, again.
lemma reflexive_again [laws]: fixes n : nat shows n = n by refl
|}

let () =
  let owner = build "Sets" [] sets in
  let extra = build "Extra" [owner] {|
/// Reflexivity at a second successor.
lemma twice [Sets.laws]: fixes n : nat shows Suc (Suc n) = Suc (Suc n) by refl
|} in
  run "a contribution is seen only where its theory is imported" (fun () ->
      check_eq "contributor" ~show (Some ["Sets.reflexive"; "Sets.successor"; "Extra.twice"])
        (members extra "Sets.laws");
      let owner_only = build "OwnerOnly" [owner] "" in
      check_eq "owner only" ~show (Some ["Sets.reflexive"; "Sets.successor"]) (members owner_only "Sets.laws");
      let both = build "Both" [owner; extra] "" in
      (* Imports are joined in canonical order, here Extra's before Sets'. *)
      check_eq "both" ~show (Some ["Extra.twice"; "Sets.reflexive"; "Sets.successor"])
        (members both "Sets.laws");
      check_eq "neither" ~show None (members (build "Neither" [] "") "Sets.laws"));
  run "a set is named once, by a name no fact or citation word takes" (fun () ->
      refused "unknown set" "unknown theorem attribute or rule set missing"
        "/// A law.\nlemma law [missing]: fixes n : nat shows n = n by refl";
      refused "declared twice" "rule set Refused.twice is already declared"
        "/// A set.\nruleset twice\n\n/// Again.\nruleset twice";
      refused "a fact's name" "fact Refused.law is already declared, and a rule set cannot take its name"
        "/// A law.\nlemma law: fixes n : nat shows n = n by refl\n\n/// A set.\nruleset law";
      refused "a set's name" "rule set Refused.laws is already declared, and a fact cannot take its name"
        "/// A set.\nruleset laws\n\n/// A law.\nlemma laws: fixes n : nat shows n = n by refl";
      List.iter (fun word ->
          refused ("the word " ^ word) (word ^ " is a word a citation reads beside a fact's name")
            ("/// A set.\nruleset " ^ word)) ["simp"; "intro"; "add"; "flip"; "OF"; "where"; "simplified"; "code"];
      refused "a set's members are not registered by its name" "Refused.laws is a rule set, whose members are registered one by one"
        "/// A set.\nruleset laws\n\n/// Another.\nruleset others\n\ndeclare laws [others]");
  let good = {|
/// Laws.
ruleset laws

/// A predicate.
def good : nat → prop where good n = ⊤

/// At zero.
lemma good_zero [laws]: shows good 0 by (simp add: good.def)
|} in
  run "a citation reads the members registered before it" (fun () ->
      refused "early" "backchain: no rule or assumption applies to the goal"
        (good ^ "\n/// Cited early.\nlemma early: shows good (Suc 0) by (backchain intro: laws)\n\n\
                 /// At one.\nlemma good_one [laws]: shows good (Suc 0) by (simp add: good.def)"));
  run "a citation leaves out members above its goal's grade and names them when it fails" (fun () ->
      let excluded = "/// Laws.\nruleset laws\n\n/// Excluded middle.\n\
                      lemma (at grade C) excluded [laws]: fixes p : prop shows p ∨ ¬p by blast\n\n" in
      refused "at grade I" "the rule set Refused.laws leaves out its members above the goal's grade I: ∀p. p ∨ ¬p (grade C)"
        (excluded ^ "/// Constructive.\nlemma constructive: fixes q : prop shows q ∨ ¬q by (backchain intro: laws)");
      ignore (build "Classical" [] (excluded ^ "/// Classical.\n\
                                                lemma (at grade C) classical: fixes q : prop shows q ∨ ¬q by (backchain intro: laws)")));
  finish ()
