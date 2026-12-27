(** What a term records of its free variables when it is built: a filter
    holding the bit of every free variable, whatever built the term, and
    the bits of the free variables alone where the walks that cleared its
    binders' bits finished. *)
open Graded
open Kernel
open Check

let exact = ref 0 and over = ref 0

let agrees = Random_terms.summary_agrees ~exact ~over

(* Twelve propositional variables, so that drawn terms share some. *)
let wide = Array.init 12 (fun index -> make_variable ("w" ^ string_of_int index, prop_type))

(* [count] variables drawn from [wide], at least one. *)
let wide_drawn state count = List.init (max 1 count) (fun _ -> wide.(Random.State.int state (Array.length wide)))

(* A conjunction of [count] variables drawn from [wide], abstracted over a
   random selection of them, some twice, in random order. *)
let wide_term state count =
  let drawn = wide_drawn state count in
  let body = Syntax.make_conjunctions drawn in
  List.fold_left (fun body variable ->
      if Random.State.int state 3 = 0 then make_abstraction (variable, body) else body) body drawn

let () =
  run "the filters of random terms hold every free variable, and usually nothing else" (fun () ->
      let open Random_terms in
      let state = random_state [| 2026; 12; 26 |] in
      let sample () = term state (1 + Random.State.int state 5) (pick state [ prop_type; fun_ty alpha prop_type ]) in
      let terms = List.init 600 (fun _ -> sample ()) @ List.init 600 (fun _ -> wide_term state (Random.State.int state 14)) in
      check "every term built by application and abstraction" (List.for_all agrees terms);
      (* A replacement of one free propositional variable of each term,
         where it has one, by a wide conjunction or a random proposition. *)
      let replacements = List.map (fun tm ->
          match List.filter (fun v -> type_equal (type_of v) prop_type) (reference_free_variables tm) with
          | [] -> []
          | candidates ->
              let replacement =
                if Random.State.bool state then Syntax.make_conjunctions (wide_drawn state (Random.State.int state 14))
                else term state 3 prop_type in
              [ (replacement, to_variable (pick state candidates)) ]) terms in
      check "every term built by substitution, renaming binders that would capture"
        (List.for_all2 (fun theta tm -> agrees (substitute theta tm)) replacements terms);
      let instantiated = List.map (instantiate [ (fun_ty prop_type prop_type, to_type_variable alpha) ]) terms in
      check "every term built by type instantiation" (List.for_all agrees instantiated);
      check "every conclusion an instantiation of variables builds"
        (List.for_all2 (fun theta tm -> agrees (conclusion (instantiate_variables theta (reflexivity tm)))) replacements terms);
      Check.measure "subterms whose filter is exact: %d; holding more: %d" !exact !over;
      (* The terms are small, so every walk finishes. *)
      check "every filter holds the free variables' bits alone" (!exact > 0 && !over = 0));

  run "a closed term with binders has the empty filter" (fun () ->
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      let data = List.fold_left (fun data _ ->
          let pair = make_abstraction (x, make_abstraction (y, Syntax.make_conjunction (x, y))) in
          make_application (make_application (pair, data), Syntax.truth_term))
          Syntax.truth_term (List.init 64 Fun.id) in
      check "nested binders over their own variables leave the data closed" (Summary.closed data && agrees data));

  run "a binder whose bit another free variable sets keeps it" (fun () ->
      (* Variables of distinct names until two set one bit. *)
      let rec colliding index seen =
        let v = make_variable ("c" ^ string_of_int index, prop_type) in
        match List.find_opt (fun w -> Summary.filter w = Summary.filter v) seen with
        | Some w -> v, w
        | None -> colliding (index + 1) (v :: seen) in
      let v, w = colliding 0 [] in
      let shared = make_abstraction (v, Syntax.make_conjunction (v, w)) in
      check "the abstraction keeps the bit that its other free variable sets"
        (Summary.admits shared w && not (Summary.closed shared) && agrees shared);
      check "and clears it once that variable is bound too" (Summary.closed (make_abstraction (w, shared))));

  run "a walk that gives up keeps the binder's bit" (fun () ->
      let x = make_variable ("x", prop_type) in
      let deep count = make_abstraction (x, Syntax.make_conjunctions (List.init count (fun _ -> Syntax.truth_term) @ [ x ])) in
      check "a binder reached within the walk's bound is cleared" (Summary.closed (deep 8));
      check "one beyond it keeps its bit, which admits nothing free" (not (Summary.closed (deep 100)) && agrees (deep 100)));
  finish ()
