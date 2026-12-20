(* Quotients: the laws of the paper's proposition at exactly its grades,
   operations lifted by specification and the (quotient) method, and what
   the package refuses. *)

open Graded
open Kernel
open Check

let bootstrap = Bootstrap.create ()

let initial = Library_fixture.load (Foundation.create bootstrap) "Arithmetic.Natural.Basic"
  |> fun base -> Theory.import ~name:(Theory_name.of_string "Example") base []

let check_example body = check_theory initial "Example" body

(* A proposition specified classically gives the relation a support
   independently of the stronger proof grade supplied to the package below.
   Its specification must genuinely use excluded middle: a cut whose
   hypothesis the proof never needs charges nothing. *)
let checked = check_example {|lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast
specification c : prop where c = (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; (witness (⊤) | intro); simp)
quotient (at grade C) loose = nat / (λx y. x = y ∨ c) via loosely
  by auto|}

let fact theory name = match (Theory.fact theory (Ident.of_string name)).theorems with
  | [ theorem ] -> theorem
  | _ -> failwith ("expected one theorem named " ^ name)

let read theory text = Theory.parse_term theory text

let () =
  run "the laws carry exactly the grades of the proposition" (fun () ->
      let checked = success checked in
      let theory = checked.theory in
      let bound = Kernel.constant_support (Theory.signature theory) "Example.c" in
      check "the proposition is specified at a classical support" (World.equal bound (World.classical));
      List.iter (fun name -> check ("the relation's support: " ^ name) (World.equal (grade (fact theory name)) bound))
        [ "Example.loose.eq_iff"; "Example.loose.represented"; "Example.loose.lift" ];
      (* The package, handed a proof of the equivalence at a stronger grade,
         charges it to the laws that use it and to no others. *)
      let relation = read theory "λ(x : nat) (y : nat). x = y ∨ Example.c" in
      let obligation =
        Quotient_spec.obligation
          { Quotient_spec.name = Ident.of_string "Example.strict"; projection = Ident.of_string "Example.strictly";
            parameters = []; relation } in
      let proof = Proof_check.prove theory (Tactics.mk_goal ~bound obligation)
          (Proof_text.parse (Source.whole (Source.make ~uri:"file:///Proof.grd" ~version:0 "by auto")) |> success)
        |> success in
      let stronger = World.join (World.choice) (grade proof.theorem) in
      let proof = Kernel.lift stronger proof.theorem in
      let environment = Environment.create (Theory.environment theory) in
      let quotient = Quotient.define environment
          { Quotient_spec.name = Ident.of_string "Example.strict"; projection = Ident.of_string "Example.strictly";
            parameters = []; relation } proof in
      let support = term_support relation in
      let joined = World.join (grade proof) support in
      check "the proof's grade is above the relation's support" (not (World.equal joined support));
      check "effectiveness costs the proof and the relation"
        (World.equal (grade quotient.Quotient.eq_iff) joined);
      check "factorisation costs the proof and the relation"
        (World.equal (grade quotient.Quotient.lift) joined);
      List.iter (fun (name, theorem) ->
          check ("representation costs the relation alone: " ^ name) (World.equal (grade theorem) support))
        [ "represented", quotient.Quotient.represented; "cases", quotient.Quotient.cases;
          "induct", quotient.Quotient.induct ];
      let signature = Environment.signature environment in
      check "the projection's support is the relation's"
        (World.equal (constant_support signature "Example.strictly") support);
      check "the type's support is the relation's"
        (World.equal (type_constructor_support signature "Example.strict") support));

  run "the package refuses what it cannot justify" (fun () ->
      let opening = "open Arithmetic.Natural.Basic\n" in
      rejected "a relation with a free variable" ~code:"declaration.failed"
        ~message:"quotient: the relation must be closed, but it has the free variable k"
        (check_example (opening ^ "quotient bad = nat / (λx y. x = k) via b by auto"));
      (match check_example (opening ^ "quotient bad = nat / (λx y. x = Zero) via b by auto") with
       | Error (diagnostic : Diagnostic.t) -> check "a relation that is no equivalence" ((Diagnostic.code_name diagnostic.code) = "proof.incomplete")
       | Ok _ -> check "a relation that is no equivalence (accepted)" false);
      rejected "a projection that is not a projection" ~code:"proof.failed"
        ~message:"quotient: no argument is a quotient projection"
        (check_example (opening ^ "specification g : nat → nat where g n = n by (quotient)"));
      rejected "a type already declared" ~code:"declaration.failed"
        ~message:"quotient: the type Example.flag is already declared"
        (check_example (opening ^ "data flag = On\nquotient flag = nat / (λx y. x = y) via b by auto"));
      rejected "a parameter the relation does not mention" ~code:"declaration.failed"
        ~message:"quotient: the parameter α does not occur in the relation's type"
        (check_example (opening ^ "quotient bad α = nat / (λx y. x = y) via b by auto")));

  finish ()
