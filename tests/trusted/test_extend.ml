(* The five kinds of declaration and the conditions the kernel imposes. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check

(* A builder over the initial signature: the primitive rules need nothing
   from the library. *)
let environment = Environment.create Environment.initial

let p = make_variable ("p", prop_type)

let () =
  run "term definitions" (fun () ->
      let body = make_abstraction (p, make_conjunction (p, p)) in
      let d = Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("dup", type_of body), body))) in
      check "recorded verbatim" (term_equal (right_side (conclusion d)) body && List.assoc "dup" (definitions (Environment.signature environment)) == d);
      check "support of the body" (is_constructive d && World.equal (constant_support (Environment.signature environment) "dup") World.intuitionistic);
      refused_by_kernel "not closed" "new_basic_definition: the defining term has free variables" (fun () -> Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("bad", prop_type), p))));
      refused_by_kernel "hidden type variable" "new_basic_definition: a type variable of the defining term is not in the constant's type" (fun () ->
          let xa = make_variable ("x", alpha_type) in
          Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("hidden", prop_type), make_forall (xa, make_equation (xa, xa))))));
      refused_by_kernel "duplicate name" "new_basic_definition: constant dup is already declared" (fun () -> Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("dup", type_of body), body)))));
  run "unique specification" (fun () ->
      refused_by_kernel "needs a closed theorem" "new_specification: the theorem is not closed" (fun () -> Environment.declare environment (fun signature -> new_specification signature "s1" (assumption (make_unique_exists (p, p)))));
      refused_by_kernel "needs a unique existence" "new_specification: the theorem is not a unique existence" (fun () -> Environment.declare environment (fun signature -> new_specification signature "s2" truth));
      (* Hidden type variables: ?!x:prop. x = (!a b:β. a = b) must not specify a constant. *)
      let b1 = make_variable ("a", beta_type) and b2 = make_variable ("b", beta_type) in
      let sub_b = make_iterated_forall ([ b1; b2 ], make_equation (b1, b2)) in
      let xv = make_variable ("x", prop_type) and yv = make_variable ("y", prop_type) in
      let e = exists (make_exists (xv, make_equation (xv, sub_b))) sub_b (reflexive sub_b) in
      let hyp_tm = make_conjunction (make_equation (xv, sub_b), make_equation (yv, sub_b)) in
      let l, r = conjunct_pair (assumption hyp_tm) in
      let ue = uexists_intro e (generalise_list [ xv; yv ] (discharge hyp_tm (transitivity l (sym r)))) in
      check "the theorem holds at I" (is_constructive ue);
      refused_by_kernel "the kernel refuses the hidden type variable" "new_specification: a type variable of the predicate is not in the constant's type" (fun () -> Environment.declare environment (fun signature -> new_specification signature "sub" ue)));
  run "unique specification preserves dependencies of a vacuous predicate" (fun () ->
      let base = Signature.initial in
      let signature, singleton = Subtype.define base
          { Subtype_spec.name = Ident.of_string "Singleton";
            representation = Ident.of_string "singleton_rep"; parameters = [];
            predicate = make_abstraction (p, make_equation (p, truth_term)) } in
      let signature, _ = new_specification signature "sole"
          (Subtype.unique_element singleton truth_term (reflexive truth_term)) in
      let x = make_variable ("x", singleton.ty) and y = make_variable ("y", singleton.ty) in
      let existence = exists (make_exists (x, truth_term)) (make_constant signature ("sole", [])) truth in
      let same_rep = transitivity (Subtype.member_rep singleton x) (sym (Subtype.member_rep singleton y)) in
      let equal = modus_ponens (specialise_list [x; y] singleton.injective) same_rep in
      let both = make_conjunction (truth_term, truth_term) in
      let unique = uexists_intro existence (generalise_list [x; y] (discharge both equal)) in
      let eta = Option.get (axiom signature "eta_ax") in
      let witness = equality_modus_ponens (deduction_antisymmetry eta unique) eta in
      let _, law = new_specification signature "unused" witness in
      check "the conclusion erases the witness" (term_equal (conclusion law) truth_term);
      check "the law retains its nominal dependency" (not (Signature.admits base law));
      check "the law retains its axiom dependency" (List.mem "eta_ax" (axiom_dependencies law)));
  run "type definitions are rep-only" (fun () ->
      let inj, range = Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"Refl" ~rep_name:"Refl_rep" ~parameters:[] (make_abstraction (p, p))) in
      check "no witness needed, constructive" (is_constructive inj && is_constructive range);
      check "recorded" (List.mem_assoc "Refl" (type_definitions (Environment.signature environment)));
      check "no abstraction map" (List.length (List.filter (fun (n, _) -> String.length n >= 4 && String.sub n 0 4 = "Refl") (constants (Environment.signature environment))) = 1);
      refused_by_kernel "not closed" "new_basic_type_definition: the predicate has free variables" (fun () -> Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"Bad" ~rep_name:"Bad_rep" ~parameters:[] (make_abstraction (p, make_variable ("q", prop_type))))));
  run "phantom comprehensions derive guard-free laws without changing the kernel rule" (fun () ->
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "Phantom_empty";
            representation = Ident.of_string "phantom_empty_rep"; parameters = [];
            predicate = make_abstraction (p, falsity_term) }) in
      let phantom = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "Phantom";
            representation = Ident.of_string "phantom_rep"; parameters = ["β"; "α"];
            predicate = make_abstraction (p, truth_term) }) in
      check "the complete phantom parameter order is retained"
        (type_equal phantom.ty (make_type (Environment.signature environment)
           ("Phantom", [beta_type; alpha_type])));
      let theta = [empty.ty, to_type_variable alpha_type; prop_type, to_type_variable beta_type] in
      let instance = Subtype.instantiate theta phantom in
      let member = Subtype.unique_element instance truth_term truth in
      check "an empty phantom parameter needs no inhabitance premise"
        (closed_constructive member && is_unique_exists (conclusion member));
      check "the public range begins with the original unguarded predicate"
        (alpha_equal (left_side (conclusion (Subtype.range_at instance truth_term))) truth_term);
      let _, _, primitive_range = Option.get (type_definition (Environment.signature environment) "Phantom") in
      check "the package derives its range from a stricter primitive comprehension"
        (not (alpha_equal (conclusion primitive_range) (conclusion phantom.range)));
      let absent = make_variable ("absent", empty.ty) in
      let remains_empty = generalise absent (Subtype.member_rep empty absent) in
      check "the empty parameter type remains constructively empty"
        (closed_constructive remains_empty && alpha_equal (conclusion remains_empty)
           (make_forall (absent, falsity_term))));
  (* Section 2.5: a classically specified witness cannot make excluded middle
     World.intuitionistic, because its support records the classical existence proof. *)
  run "why declarations carry support" (fun () ->
      let em = conclusion Schemas.lem_ax in
      let q = make_variable ("q", prop_type) in
      let pred = make_abstraction (q, make_conjunction (make_equation (q, truth_term), em)) in
      let inj, range = Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"e_em" ~rep_name:"e_em_rep" ~parameters:[] pred) in
      check "the type is constructively available" (is_constructive inj && is_constructive range);
      let ety = make_type (Environment.signature environment) ("e_em", []) in
      let rep = make_constant (Environment.signature environment) ("e_em_rep", []) in
      let xv = make_variable ("x", ety) in
      (* Constructively: every element represents T and gives EM. *)
      let member = conversion_rule (operator_conversion (operand_conversion beta_conversion)) (specialise (make_application (rep, xv)) range) in
      let s = make_variable ("s", ety) in
      let wit = exists (make_exists (s, make_equation (make_application (rep, s), make_application (rep, xv)))) xv (reflexive (make_application (rep, xv))) in
      let em_from_element = generalise xv (right_conjunct (equality_modus_ponens (sym member) wit)) in
      check "if an element is given, EM follows, at I" (is_constructive em_from_element);
      (* Classically: an element exists and is unique, so it can be named. *)
      let pred_t = conversion_rule (operator_conversion (operand_conversion beta_conversion)) (specialise truth_term range) in
      let em_holds = Schemas.lem_ax in
      let exists_rep = equality_modus_ponens pred_t (conj (reflexive truth_term) em_holds) in
      let unique =
        let yv = make_variable ("y", ety) in
        let hyp_tm = make_conjunction (make_equation (make_application (rep, xv), truth_term), make_equation (make_application (rep, yv), truth_term)) in
        let a, b = conjunct_pair (assumption hyp_tm) in
        generalise_list [ xv; yv ] (discharge hyp_tm (modus_ponens (specialise_list [ xv; yv ] inj) (transitivity a (sym b))))
      in
      let e_spec = Environment.declare environment (fun signature -> new_specification signature "e" (uexists_intro exists_rep unique)) in
      check "the specified constant has classical support" (World.equal (constant_support (Environment.signature environment) "e") (World.classical));
      let e = make_constant (Environment.signature environment) ("e", []) in
      (* Discard the specification theorem and specialise at e. *)
      ignore e_spec;
      let em' = specialise e em_from_element in
      check "excluded middle is derived" (alpha_equal (conclusion em') em);
      check "but it keeps the classical grade" (World.equal (grade em') (World.classical));
      check "even reflexivity records it" (World.equal (grade (reflexive e)) (World.classical)));
  finish ()
