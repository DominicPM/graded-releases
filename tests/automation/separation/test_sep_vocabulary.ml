(** The [separation_entailment] vocabulary: laws placed by shape, refusals
    naming the missing or misshapen law, and the instance of a goal. *)
open Graded
open Check
open Separation_fixture

let registered theory =
  Sep_vocabulary.registrations (Theory.syntax theory)

let () =
  run "a locale's registration holds at each of its instances" (fun () ->
      let result = checked "" in
      match registered result.theory with
      | [vocabulary] ->
          check "the locale's parameters are the instance" (List.length vocabulary.parameters = 2);
          List.iter (fun role -> check ("the law " ^ role ^ " is placed") (List.mem_assoc role vocabulary.facts))
            ["reflexive"; "transitive"; "monotone"; "commute"; "associate"; "associate_back"; "unit_intro"; "unit_elim";
             "pure_intro"; "pure_elim"; "exists_intro"; "exists_elim"; "exists_frame"; "true_intro"; "wand_intro"; "wand_elim";
             "forall_intro"; "and_intro"];
          (* The unconditional unit introduction is the one stated, not the
             direction the conditional equation supplies. *)
          let unit_intro = List.assoc "unit_intro" vocabulary.facts in
          check "the stated law takes precedence over an equation's converse"
            (not (Syntax.is_equation (snd (Syntax.strip_implications (snd (Syntax.strip_forall
               (snd (Syntax.strip_implications (snd (Syntax.strip_forall (Kernel.conclusion unit_intro)))))))))))
      | registrations -> check (Printf.sprintf "one registration, not %d" (List.length registrations)) false);
  run "a law of no expected shape is refused" (fun () ->
      fails_reporting "the fact is shown" "has none of the shapes of the handler's laws"
        (fun () -> checked ~registration:(registration ~laws:(laws @ ["closed_emp"]) ()) ""));
  run "a missing law is named with its shape" (fun () ->
      fails_reporting "commutativity is asked for" "no fact given is the law commute"
        (fun () -> checked ~registration:(registration ~laws:(List.filter (( <> ) "separating_commutative") laws) ()) ""));
  run "two laws for one role are refused" (fun () ->
      fails_reporting "the role is named" "two facts are given for the law commute"
        (fun () -> checked ~registration:(registration ~laws:(laws @ ["separating_commutative"]) ()) ""));
  run "a term of the wrong type is refused" (fun () ->
      fails_reporting "the role and type are named" "must have type set α → set α → set α, not set α"
        (fun () -> checked ~registration:(registration ~terms:{|    entails = subset,
    star = units,
    emp = units|} ~laws:[] ()) ""));
  run "a namespace registers the handler once" (fun () ->
      fails_reporting "the second is refused" "is registered here already"
        (fun () -> checked ~registration:(registration () ^ registration ()) ""));
  finish ()
