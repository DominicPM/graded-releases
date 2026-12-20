(** A local claim's free parameters scope its proof, including fact arguments. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic";
     "Arithmetic.Natural.Comparison"; "Data.List.Basic"] end)

let header = {|theory LocalClaimParameters where
open Arithmetic.Natural.Basic
open Arithmetic.Natural.Comparison
open Data.List.Basic
|}

let checked body =
  let control = Search_control.start {Search_control.default with max_steps = 5000} in
  check_document ~control Fixture.theory (header ^ body) |> success

let fact (checked : Theory_document.checked) name =
  Option.get (Theory.find_fact checked.Theory_document.theory
      (Ident.of_string ("LocalClaimParameters." ^ name)))

let refuses name body =
  let control = Search_control.start {Search_control.default with max_steps = 5000} in
  match check_document ~control Fixture.theory (header ^ body) with
  | Ok _ -> check (name ^ " was accepted") false
  | Error diagnostic -> check (name ^ ": " ^ Diagnostic.to_string diagnostic)
      (String.starts_with ~prefix:"proof." (Diagnostic.code_name diagnostic.code) && not diagnostic.exhausted)

let () =
  run "specialised facts refer to the actual implicit local-claim parameters" (fun () ->
      let checked = checked {|
lemma bounded_prefix:
  shows length (take (length xs) (replicate k filler ++ xs)) = length xs
proof -
  have fits: length xs ≤ length (replicate k filler ++ xs)
    by simp
  have taken: length (take (length xs) (replicate k filler ++ xs)) = length xs
    using length_take[of (replicate k filler ++ xs)] fits
    by blast
  show ?thesis
    by (simp only: taken)
qed
|} in
      check "the original universally quantified statement is closed at I"
        (List.for_all closed_constructive (fact checked "bounded_prefix").theorems));
  run "explicit universal conclusions retain their own introduction scopes" (fun () ->
      let checked = checked {|
lemma inner_universal:
  shows ∀y:α. x = x ∧ y = y
proof -
  have local: ∀y:α. x = x ∧ y = y
  proof -
    fix y : α
    show x = x ∧ y = y
      by simp
  qed
  show ?thesis
    by (exact local)
qed

lemma explicit_parameters:
  fixes x : α
  shows x = x
proof -
  have local: y = y for y : β
    by refl
  show ?thesis
    by refl
qed

lemma case_parameters:
  shows ∀u rest. literal # older = u # rest ⇒ literal = u
proof -
  have local: ∀u rest. literal # older = u # rest ⇒ literal = u
  proof (cases (length older))
    case Zero
    fix u rest
    show literal # older = u # rest ⇒ literal = u
      by simp
  next
    case (Suc n)
    fix u rest
    show literal # older = u # rest ⇒ literal = u
      by simp
  qed
  show ?thesis
    by (exact local)
qed

lemma implicit_forward_proof:
  shows (P : α → prop) x ⇒ P x
proof -
  have local: (P : α → prop) y ⇒ P y
  proof -
    assume premise: P y
    show P y
      by (exact premise)
  qed
  show ?thesis
    by (exact local)
qed
|} in
      List.iter (fun name -> check (name ^ " remains closed and constructive")
          (List.for_all closed_constructive (fact checked name).theorems))
        ["inner_universal"; "explicit_parameters"; "case_parameters"; "implicit_forward_proof"]);
  run "local premises discharge their actual hypotheses and retain outer parameters" (fun () ->
      let checked = checked {|
lemma contextual:
    fixes P : α → prop
      and x : α
  assumes given: P x
    shows P x
proof -
  have local: P y if supplied: P y
    using supplied
    by assumption
  show ?thesis
    using given
    by (rule local)
qed

lemma distinct_types:
  fixes x : nat
  shows x = x
proof -
  have local: (y : α) = y ∧ x = x
    by simp
  show ?thesis
    by refl
qed
|} in
      List.iter (fun name -> check (name ^ " exports no local variable or assumption")
          (List.for_all closed_constructive (fact checked name).theorems))
        ["contextual"; "distinct_types"]);
  run "implicit parameters supply neither inhabitants nor extra hypotheses" (fun () ->
      refuses "a false local equality" {|
lemma false_equality:
  shows x = (y : α)
proof -
  have local: x = (y : α)
    by refl
  show ?thesis
    by (exact local)
qed
|};
      refuses "an arbitrary local premise cannot escape" {|
lemma escaping:
  shows (P : α → prop) x
proof -
  have local: P y if supplied: P y
    using supplied
    by assumption
  show ?thesis
    by (rule local)
qed
|};
      refuses "a local universal parameter is not a chosen inhabitant" {|
lemma no_inhabitant:
  shows ∃x : α. ⊤
proof -
  have local: (x : α) = x
    by refl
  show ?thesis
    by (witness x; truth)
qed
|});
  run "an untyped fixes line fixes its variables at the types inference gives them" (fun () ->
      let calculation statement = statement ^ {|
proof -
  have length (replicate k filler ++ xs) = length (replicate k filler) + length xs
    by (simp only: length_append)
  also have ... = k + length xs
    by (simp only: length_replicate)
  finally show ?thesis
    by (exact this)
qed
|} in
      let checked = checked (calculation {|
lemma inferred:
  fixes k filler xs
  shows length (replicate k filler ++ xs) = k + length xs|} ^ calculation {|
lemma mixed:
  fixes k filler
    and xs : list ℕ
  shows length (replicate k filler ++ xs) = k + length xs|}) in
      let parameters name =
        let theorem = List.hd (fact checked name).theorems in
        check (name ^ " is closed and constructive") (closed_constructive theorem);
        List.map (fun v -> let name, ty = Syntax.destruct_variable v in name, ty)
          (fst (Syntax.strip_forall (Kernel.conclusion theorem))) in
      let show = Printer.string_of_type (Printer.options (Theory.syntax checked.Theory_document.theory)) in
      let types name = List.map (fun (variable, ty) -> variable ^ " : " ^ show ty) (parameters name) in
      check_eq "the untyped variables take the types their uses give, generalised where open" ~show:(String.concat ", ")
        ["k : nat"; "filler : α"; "xs : Data.List.Basic.list α"] (types "inferred");
      check_eq "a typed group settles the type an untyped group shares with it" ~show:(String.concat ", ")
        ["k : nat"; "filler : nat"; "xs : Data.List.Basic.list nat"] (types "mixed"));
  run "an ellipsis after a claim generalised over the goal's parameters says they are quantified" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 5000} in
      match check_document ~control Fixture.theory (header ^ {|
lemma quantified:
  shows length (replicate k filler ++ xs) = k + length xs
proof -
  have length (replicate k filler ++ xs) = length (replicate k filler) + length xs
    by (simp only: length_append)
  also have ... = k + length xs
    by (simp only: length_replicate)
  finally show ?thesis
    by (exact this)
qed
|}) with
      | Ok _ -> check "the ellipsis was read" false
      | Error diagnostic ->
          check_eq "the refusal is the parser's" ~show:Fun.id "no term abbreviation ... in this context" diagnostic.message;
          check_eq "at the ellipsis" ~show:Fun.id "..." (Source.slice diagnostic.primary);
          check_eq "the explanation names the generalised variables and what fixes them" ~show:(String.concat "\n")
            ["... is the right-hand side of the previous claim, which was generalised over k filler xs when it was proved; \
              k filler xs are quantified in the goal, not fixed: a statement with neither fixes nor assumes quantifies \
              its free variables in its goal; the line fixes k filler xs in the statement fixes them for the whole \
              proof, and fix k filler xs here fixes them"]
            (List.filter_map (function Diagnostic.Explanation text -> Some text | _ -> None) diagnostic.details));
  run "an ellipsis after a relation whose notation prints another operand last says what it abbreviates" (fun () ->
      (* [f′(x) = c] is [slope f c x], whose last argument is the point [x]:
         a calculation relates a relation's last two arguments, so [...]
         is [x], not the [c] printed last. *)
      let control = Search_control.start {Search_control.default with max_steps = 5000} in
      match check_document ~control Fixture.theory (header ^ {|
def slope : (nat → nat) → nat → nat → prop where
  slope f c x = (f x = c)

notation slope_at : f:1001 "′" "(" x:0 ")" "=" c:7 at 6 = slope f c x

lemma chained:
    fixes f : nat → nat
      and x c d : nat
  assumes given: f′(x) = c
      and same: c = d
    shows f′(x) = d
proof -
  have f′(x) = c
    by (rule given)
  also have ... = d
    by (rule same)
  finally show ?thesis
    by (exact this)
qed
|}) with
      | Ok _ -> check "the ellipsis was read as the printed operand" false
      | Error diagnostic ->
          check_eq "the explanation names the term and the relation" ~show:(String.concat "\n")
            ["... is x, the last argument of LocalClaimParameters.slope in the previous claim f′(x) = c: a calculation \
              relates the last two arguments of a relation, whatever its notation prints last"]
            (List.filter_map (function Diagnostic.Explanation text -> Some text | _ -> None) diagnostic.details));
  run "a term abbreviation over a parameter of the goal says it is quantified" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = 5000} in
      match check_document ~control Fixture.theory (header ^ {|
lemma abbreviated:
  shows length (replicate k filler) = k
proof -
  let ?n = length (replicate k filler)
  show ?thesis
    by (simp only: length_replicate)
qed
|}) with
      | Ok _ -> check "the abbreviation was accepted" false
      | Error diagnostic ->
          check_eq "the refusal says what fixes the variables" ~show:Fun.id
            "a term abbreviation may only use parameters already fixed in this proof; filler k are quantified in the goal, \
             not fixed: a statement with neither fixes nor assumes quantifies its free variables in its goal; the line \
             fixes filler k in the statement fixes them for the whole proof, and fix filler k here fixes them"
            diagnostic.message);
  finish ()
