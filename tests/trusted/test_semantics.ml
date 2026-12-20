(* Independent finite Kripke semantics: the separations of Table 3, the
   pinned prelude, and validity of World.intuitionistic derivations. *)

open Graded
open Kernel
open Syntax
open Oracle
open Check


let ax name = conclusion (Schemas.the_axiom name)

let () =
  run "separations" (fun () ->
      check "three-leaf fork refutes Kp" (not (validates three_fork (ax "kreisel_putnam")));
      check "two-leaf fork validates Kp" (validates fork (ax "kreisel_putnam"));
      check "two-leaf fork refutes W" (not (validates fork (ax "weak_excluded_middle")));
      check "diamond validates W" (validates diamond (ax "weak_excluded_middle"));
      check "diamond refutes D" (not (validates diamond (ax "prelinearity")));
      check "three-stage chain validates D" (validates three_chain (ax "prelinearity"));
      check "three-stage chain refutes Sm" (not (validates three_chain (ax "smetanich")));
      check "two-stage chain validates Sm" (validates chain (ax "smetanich"));
      check "two-stage chain refutes C" (not (validates chain (ax "excluded_middle")));
      check "a point validates C" (validates point (ax "excluded_middle")));
  run "entailments hold in every frame" (fun () ->
      let frames = [ chain; three_chain; fork; three_fork; diamond; point ] in
      let implies a b f = (not (validates f (ax a))) || validates f (ax b) in
      List.iter
        (fun (a, b) -> check (a ^ " entails " ^ b) (List.for_all (implies a b) frames))
        [ ("weak_excluded_middle", "kreisel_putnam"); ("prelinearity", "weak_excluded_middle");
          ("smetanich", "prelinearity"); ("excluded_middle", "smetanich") ]);
  run "prelude" (fun () ->
      let expected =
        [ ("eta_ax", World.intuitionistic); ("unique_choice", World.intuitionistic);
          ("nat_induction", World.intuitionistic); ("nat_recursion", World.intuitionistic);
          ("kreisel_putnam", World.kreisel_putnam); ("weak_excluded_middle", World.weak_excluded_middle);
          ("prelinearity", World.prelinearity); ("smetanich", World.smetanich);
          ("excluded_middle", World.classical); ("countable_choice", World.countable_choice);
          ("dependent_choice", World.dependent_choice); ("boolean_prime_ideal", World.boolean_prime_ideal);
          ("choice", World.choice) ]
      in
      check "thirteen foundational axioms" (List.length (axioms Signature.initial) = 13);
      List.iter (fun (n, w) -> check (n ^ " grade") (at w (Schemas.the_axiom n))) expected;
      let defs = List.map fst (definitions Signature.initial) in
      check "nine connective definitions in canonical order" (defs = List.sort String.compare [ "T"; "/\\"; "==>"; "!"; "?"; "\\/"; "F"; "~"; "?!" ]);
      List.iter (fun (n, th) -> check (n ^ " is constructive") (is_constructive th)) (definitions Signature.initial);
      check "the definition of ⊤" (alpha_equal (conclusion Logic.t_def) ((Parser.parse_term Logical_syntax.initial) "⊤ ⇔ (λp:prop. p) = (λp. p)"));
      check "the definition of /\\"
        (alpha_equal (conclusion Logic.and_def) ((Parser.parse_term Logical_syntax.initial) "(∧) = λp q. (λf:prop→prop→prop. f p q) = (λf. f ⊤ ⊤)")));
  run "random derivations are sound at their grade" (fun () ->
      let open Logic in
      let state = random_state [| 2026; 9; 24 |] in
      let pick l = List.nth l (Random.State.int state (List.length l)) in
      let atoms = [ pv; qv; rv ] in
      let rec formula depth =
        if depth = 0 || Random.State.int state 4 = 0 then pick (truth_term :: falsity_term :: atoms)
        else
          let sub () = formula (depth - 1) in
          match Random.State.int state 7 with
          | 0 -> make_negation (sub ())
          | 1 -> make_conjunction (sub (), sub ())
          | 2 -> make_disjunction (sub (), sub ())
          | 3 -> make_implication (sub (), sub ())
          | 4 -> make_iff (sub (), sub ())
          | 5 -> make_forall (pick atoms, sub ())
          | _ -> make_exists (pick atoms, sub ()) in
      let axiom (_, name) = match name with
        | None -> truth
        | Some name ->
            let th = Schemas.the_axiom name in
            specialise_list (List.map (fun _ -> formula 1) (fst (strip_forall (conclusion th)))) th in
      let rec size tm = match tm with
        | Application (f, x, _) -> size f + size x
        | Abstraction (_, body, _) -> 1 + size body
        | Variable _ | Constant _ -> 1 in
      let pool = Hashtbl.create 1024 in
      let add th =
        if List.for_all (fun tm -> size tm <= 24) (conclusion th :: hypotheses th) && List.length (hypotheses th) <= 3 then
          Hashtbl.replace pool (Hashtbl.length pool) th in
      let theorem () = Hashtbl.find pool (Random.State.int state (Hashtbl.length pool)) in
      add truth;
      List.iter (fun _ -> add (assume ~context:(Context.of_terms atoms) (formula 2))) atoms;
      List.iter (fun w -> add (axiom w)) Oracle.propositional_worlds;
      let rules = [|
        (fun () -> assume ~context:(Context.of_terms atoms) (formula 2));
        (fun () -> reflexivity ~context:(Context.of_terms atoms) (formula 2));
        (fun () -> axiom (pick Oracle.propositional_worlds));
        (fun () -> conj (theorem ()) (theorem ()));
        (fun () -> left_conjunct (theorem ()));
        (fun () -> right_conjunct (theorem ()));
        (fun () -> modus_ponens (theorem ()) (theorem ()));
        (fun () -> let th = theorem () in discharge (match hypotheses th with [] -> formula 1 | hs -> pick hs) th);
        (fun () -> undischarge (theorem ()));
        (fun () -> left_disjunction (theorem ()) (formula 1));
        (fun () -> right_disjunction (formula 1) (theorem ()));
        (fun () -> disj_cases (theorem ()) (theorem ()) (theorem ()));
        (fun () -> not_elim (theorem ()));
        (fun () -> not_intro (theorem ()));
        (fun () -> contradiction (formula 1) (theorem ()));
        (fun () -> transitivity (theorem ()) (theorem ()));
        (fun () -> Conversion.sym (theorem ()));
        (fun () -> equality_modus_ponens (theorem ()) (theorem ()));
        (fun () -> deduction_antisymmetry (theorem ()) (theorem ()));
        (fun () -> implication_antisymmetry_rule (theorem ()) (theorem ()));
        (fun () -> fst (equality_implication_rule (theorem ())));
        (fun () -> generalise (pick atoms) (theorem ()));
        (fun () -> specialise (formula 1) (theorem ()));
        (fun () -> simple_exists (pick atoms) (theorem ()));
        (fun () -> instantiate_variables ~context:(Context.of_terms atoms) [ (formula 1, to_variable (pick atoms)) ] (theorem ()));
        (fun () -> lift ((fst (pick Oracle.propositional_worlds))) (theorem ()));
      |] in
      for _ = 1 to 1200 do
        match rules.(Random.State.int state (Array.length rules)) () with
        | th -> add th
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> ()
      done;
      let frames = [ chain; three_chain; fork; three_fork; diamond; point ] in
      let show = Printer.string_of_thm (Printer.options Logical_syntax.initial) in
      let unsound = ref [] and refuted = ref 0 and classical = ref 0 in
      Hashtbl.iter (fun _ th ->
          let world = (grade th) in
          if not (World.leq world World.intuitionistic) then incr classical;
          List.iter (fun f ->
              let valid = sequent_valid f th in
              if World.leq world (Oracle.frame_world f) then (if not valid then unsound := show th :: !unsound)
              else if not valid then incr refuted) frames) pool;
      check "the sample derives many theorems" (Hashtbl.length pool > 400);
      check "the sample derives theorems above I" (!classical > 50);
      check "the oracle refutes some theorem in a frame its grade does not admit" (!refuted > 20);
      check_eq "every derived sequent holds in every frame its grade admits" ~show:(String.concat "\n    ") [] !unsound);
  finish ()
