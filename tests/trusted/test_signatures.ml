(** Nominal signatures and proof dependencies, including erased syntax. *)
open Graded
open Kernel
open Syntax
open Check

(* A declared proposition name, defined as truth. *)
let declare_proposition signature name =
  fst (new_basic_definition signature (make_equation (make_variable (name, prop_type), truth_term)))

(* A constant of type [ty -> prop], defined as the constantly true predicate. *)
let declare_proposition_over signature name ty =
  fst (new_basic_definition signature
         (make_equation (make_variable (name, make_function_type (ty, prop_type)),
                         make_abstraction (make_variable ("v", ty), truth_term))))

let () =
  let base = Signature.initial in
  run "constant instances reject conflicting declarations before returning a term" (fun () ->
      let left = empty_type base ("Branch", 0) and right = empty_type base ("Branch", 0) in
      let x = make_variable ("x", alpha_type) in
      let v = make_variable ("v", make_type left ("Branch", [])) in
      let body = make_abstraction (x, make_conjunction (make_forall (v, truth_term), make_equation (x, x))) in
      let left, _ = new_basic_definition left (make_equation (make_variable ("c", type_of body), body)) in
      let symbol = constant_symbol left "c" in
      refused_by_kernel "the constant's definition still depends on the left branch"
        "constant_at: conflicting declarations of type Branch"
        (fun () -> constant_at symbol (make_type right ("Branch", []))));
  run "cold and warm constant instances charge the same work" (fun () ->
      forget_caches ();
      let p = make_variable ("p", prop_type) in
      let infer () = reflexivity p in
      let _, cold = Work_budget.measured infer in
      let _, warm = Work_budget.measured infer in
      check "reflexivity charges no work for constant instantiation" (cold = 0 && warm = 0));
  run "nested uncharged work retains observers and their cadence" (fun () ->
      let observations = ref 0 in
      let module Budget = Graded_trusted.Work_budget in
      Budget.with_limit ~steps:1 ~poll_every:2 ~poll:ignore ~observe:(fun () -> incr observations)
        (fun () ->
          Budget.uncharged (fun () ->
              Budget.step ();
              Budget.uncharged Budget.step));
      check "the inner step completed the observer's cadence" (!observations = 1));
  run "a signature's declarations are searched and folded without listing them" (fun () ->
      let signature = declare_proposition (declare_proposition (declare_proposition_over base "pred" nat_type) "alpha_prop") "beta_prop" in
      let signature = empty_type signature ("Zed", 0) in
      let visited = ref [] in
      check "the constants are found by a predicate that sees each name and type"
        (exists_constant (fun name ty -> visited := name :: !visited; name = "beta_prop" && type_equal ty prop_type) signature);
      check "the search stops at the first match, having visited each constant at most once"
        (List.hd !visited = "beta_prop" && List.length !visited < List.length (constants signature)
         && List.length (List.sort_uniq compare !visited) = List.length !visited);
      check "a predicate nothing satisfies visits every constant"
        (not (exists_constant (fun _ _ -> false) signature) && not (exists_constant (fun name _ -> name = "missing") signature));
      check "folding the constants and the types gives the listings"
        (List.rev (fold_constants (fun name ty found -> (name, ty) :: found) signature []) = constants signature
         && List.rev (fold_types (fun name arity found -> (name, arity) :: found) signature []) = types signature);
      check "a type is found by name and arity"
        (exists_type (fun name arity -> name = "Zed" && arity = 0) signature && not (exists_type (fun name _ -> name = "Absent") signature)));
  run "a sharer belongs to the domain that made it" (fun () ->
      let share = make_sharer () in
      let theorem = reflexivity (make_variable ("shared_here", prop_type)) in
      check "it shares on its own domain" (term_equal (conclusion (share theorem)) (conclusion theorem));
      let elsewhere = Domain.join (Domain.spawn (fun () ->
          match share theorem with _ -> `Shared | exception Invalid_argument message -> `Refused message)) in
      check "another domain is refused, since its memo is not synchronised"
        (match elsewhere with `Refused message -> String.starts_with ~prefix:"Kernel.make_sharer" message | `Shared -> false));
  run "a work scope's entry is its first charge" (fun () ->
      let charges steps =
        let made = ref 0 in
        (try Work_budget.with_limit ~steps ~poll:ignore (fun () -> while true do Work_budget.step (); incr made done)
         with Work_budget.Exhausted -> ());
        !made in
      check "the action may charge one fewer than the steps given" (charges 1 = 0 && charges 2 = 1 && charges 10 = 9);
      let outer = ref 0 in
      (try Work_budget.with_limit ~steps:3 ~poll:ignore (fun () ->
           Work_budget.with_limit ~steps:100 ~poll:ignore (fun () -> while true do Work_budget.step (); incr outer done))
       with Work_budget.Exhausted -> ());
      check "entering a nested scope charges the scopes around it as well" (!outer = 1));
  run "independent same-name declarations" (fun () ->
      let left = empty_type base ("Branch", 0) in
      let right = empty_type base ("Branch", 0) in
      let lt = make_type left ("Branch", []) and rt = make_type right ("Branch", []) in
      check "types are nominal" (not (type_equal lt rt));
      check "parent unchanged" (not (List.mem_assoc "Branch" (types base)));
      check "foreign type rejected" (not (Signature.admits_type right lt));
      refused_by_kernel "conflicting imports" "merge: conflicting declarations of type Branch" (fun () ->
          Signature.merge left right);
      let left_constant = declare_proposition base "branch" and right_constant = declare_proposition base "branch" in
      refused_by_kernel "conflicting constant imports" "merge: conflicting declarations of constant branch" (fun () ->
          Signature.merge left_constant right_constant);
      refused_by_kernel "foreign type in declaration" "new_basic_definition: the definition uses declarations outside this signature" (fun () ->
          declare_proposition_over right "bad" lt);
      let lv = make_variable ("v", lt) and rv = make_variable ("v", rt) and p = make_variable ("p", prop_type) in
      let over_left = make_equation (lv, lv) and over_right = make_equation (rv, rv) in
      refused_by_kernel "an application mixing independent declarations" "make_application: conflicting declarations of type Branch"
        (fun () -> make_application (make_abstraction (p, over_left), over_right));
      refused_by_kernel "an abstraction mixing independent declarations" "make_abstraction: conflicting declarations of type Branch"
        (fun () -> make_abstraction (lv, over_right));
      refused_by_kernel "a substitution mixing independent declarations" "substitute: conflicting declarations of type Branch"
        (fun () -> substitute [ (over_right, to_variable p) ] (make_conjunction (over_left, p)));
      refused_by_kernel "an instantiation mixing independent declarations" "instantiate: conflicting declarations of type Branch"
        (fun () -> instantiate [ (rt, to_type_variable alpha_type) ] (make_abstraction (lv, make_variable ("y", alpha_type))));
      refused_by_kernel "a constant instance at a foreign type" "make_constant: the constant's type uses declarations outside this signature"
        (fun () -> make_constant left ("=", [ (rt, to_type_variable alpha_type) ]));
      refused_by_kernel "a type applied to a foreign type" "make_type: the type uses declarations outside this signature"
        (fun () -> make_type left ("fun", [ rt; rt ]));
      let fun_symbol = type_symbol base "fun" in
      refused_by_kernel "a type applied to independent declarations" "apply_type: conflicting declarations of type Branch"
        (fun () -> apply_type fun_symbol [ lt; rt ]);
      let closed_right = make_forall (rv, over_right) in
      refused_by_kernel "a definition over a foreign type" "new_basic_definition: the definition uses declarations outside this signature"
        (fun () -> new_basic_definition left (make_equation (make_variable ("foreign", prop_type), closed_right)));
      refused_by_kernel "a type definition over a foreign type"
        "new_basic_type_definition: the predicate uses declarations outside this signature"
        (fun () -> new_basic_type_definition left ~type_name:"Foreign" ~rep_name:"foreign_rep" ~parameters:[] (make_abstraction (rv, over_right)));
      refused_by_kernel "a specification from a foreign theorem" "new_specification: the theorem uses declarations outside this signature"
        (fun () -> new_specification left "foreign" (reflexivity ~context:(Context.of_terms [ rv ]) rv));
      (* A compound term's dependencies are those of its parts together,
         whichever part contains the other's, or both. *)
      let u = make_variable ("u", prop_type) in
      List.iter (fun (description, term) ->
          check (description ^ " depends on the declaration") (not (Signature.admits_term base term));
          check (description ^ " is admitted where it is declared") (Signature.admits_term left term))
        [ ("an application whose argument extends its function", make_application (make_abstraction (u, u), over_left));
          ("a conjunction whose second part extends its first", make_conjunction (truth_term, over_left));
          ("a conjunction whose first part extends its second", make_conjunction (over_left, truth_term));
          ("a conjunction of a part with itself", make_conjunction (over_left, over_left)) ];
      check "a signature does not admit a foreign term" (not (Signature.admits_term right over_left));
      check "a signature admits its own term" (Signature.admits_term left over_left);
      let theorem = reflexivity ~context:(Context.of_terms [make_variable ("x", lt)]) (make_variable ("x", lt)) in
      check "theorem belongs to its branch" (Signature.admits left theorem);
      check "sibling rejects theorem" (not (Signature.admits right theorem));
      let weakened = instantiate_variables ~context:(Context.of_terms [ make_variable ("x", lt) ]) [] (reflexivity ~context:(Context.of_terms []) truth_term) in
      check "a context introduced by weakening is certified" (not (Signature.admits base weakened));
      let instantiated = instantiate_type_variables [ (lt, to_type_variable alpha_type) ] (reflexivity ~context:(Context.of_terms [ make_variable ("y", alpha_type) ]) truth_term) in
      check "a context instantiated at a declared type is certified" (not (Signature.admits base instantiated)));

  run "shared imports and diamonds" (fun () ->
      let shared = declare_proposition base "shared" in
      let left = empty_type shared ("Left", 0) and right = empty_type shared ("Right", 0) in
      let merged = Signature.merge left right in
      check "both branches retained" (List.mem_assoc "Left" (types merged) && List.mem_assoc "Right" (types merged));
      check "identity is preserved" (term_equal (make_constant left ("shared", [])) (make_constant right ("shared", [])));
      check "idempotent merge" (Signature.same_declarations merged (Signature.merge merged shared)));

  run "a merge holds every record of both overlapping sides" (fun () ->
      let shared = empty_type (declare_proposition base "common") ("Common", 0) in
      let side name = declare_proposition (empty_type shared (name, 0)) (String.lowercase_ascii name) in
      let left = side "Leftward" and right = side "Rightward" in
      let merged = Signature.merge left right in
      let holds signature =
        List.for_all (fun (name, arity) -> List.assoc_opt name (types merged) = Some arity) (types signature)
        && List.for_all (fun (name, _) -> List.mem_assoc name (constants merged)) (constants signature)
        && List.for_all (fun (name, theorem) -> Option.equal ( == ) (definition merged name) (Some theorem))
             (definitions signature)
        && List.for_all (fun (name, record) -> Option.equal ( == ) (type_definition merged name) (Some record))
             (type_definitions signature) in
      check "the merge holds the left side's records" (holds left);
      check "the merge holds the right side's records" (holds right);
      check "the merge declares nothing else"
        (List.length (types merged) = List.length (types shared) + 2
         && List.length (definitions merged) = List.length (definitions shared) + 2);
      check "merging in either order declares the same"
        (Signature.same_declarations merged (Signature.merge right left)));

  run "a merge copies the side declaring less beyond the other into it, in either order" (fun () ->
      let shared = declare_proposition base "core" in
      let large = List.fold_left (fun signature index -> declare_proposition signature ("many_" ^ string_of_int index))
          shared (List.init 256 Fun.id) in
      let small = declare_proposition shared "few" in
      let merge left right =
        let before = Gc.minor_words () in
        let merged = Signature.merge left right in
        merged, Gc.minor_words () -. before in
      let forward, forward_words = merge small large and backward, backward_words = merge large small in
      let holds signature = List.for_all (fun (name, theorem) -> Option.equal ( == ) (definition signature name) (Some theorem)) in
      check "either order holds every definition of both sides"
        (List.for_all (fun merged -> holds merged (definitions large) && holds merged (definitions small)) [forward; backward]);
      check "either order declares the same" (Signature.same_declarations forward backward);
      (* Copying the 256 definitions of [large] into [small] would build
         some 30,000 words of index nodes; the two differences cost under
         3,000. *)
      check (Printf.sprintf "neither order copies the larger side (%.0f and %.0f words)" forward_words backward_words)
        (forward_words < 8000. && backward_words < 8000.));

  run "a signature counts its declarations, and a merge keeps the larger side when it holds the smaller" (fun () ->
      let counted signature = List.length (types signature) + List.length (constants signature) + List.length (axioms signature) in
      let shared = declare_proposition base "core" in
      let large = List.fold_left (fun signature index -> declare_proposition signature ("many_" ^ string_of_int index))
          shared (List.init 64 Fun.id) in
      let typed = empty_type shared ("Counted", 1) and small = declare_proposition shared "few" in
      let merged = Signature.merge (Signature.merge small typed) large in
      List.iter (fun (what, signature) ->
          check_eq ("the declarations of " ^ what) ~show:string_of_int (counted signature) (Signature.declarations signature))
        ["the initial signature", base; "an extension", large; "a type declaration", typed; "a merge", merged];
      check "a merge with a signature it holds is itself, in either order"
        (Signature.merge large shared == large && Signature.merge shared large == large));

  run "keyed lookups and declarations since an origin" (fun () ->
      let typed = empty_type base ("Keyed", 0) in
      let keyed = make_type typed ("Keyed", []) in
      let constant = declare_proposition_over typed "keyed" keyed in
      let defined, definition_theorem = new_basic_definition constant (make_equation (make_variable ("keyed_def", prop_type), truth_term)) in
      let axiomatised = defined in
      check "a foundational schema is found by name" (Option.is_some (axiom base "excluded_middle"));
      check "a missing schema is absent" (Option.is_none (axiom base "keyed_axiom"));
      check "a definition is found by name" (Option.equal ( == ) (definition axiomatised "keyed_def") (Some definition_theorem));
      check "an undeclared name has no definition" (Option.is_none (definition axiomatised "unkeyed"));
      check "a type without a comprehension has no type definition" (Option.is_none (type_definition axiomatised "nat"));
      let new_types, new_constants = Signature.declared_since ~origin:base axiomatised in
      check "the new types are found" (List.equal String.equal new_types [ "Keyed" ]);
      check "the new constants are found in name order" (List.equal String.equal new_constants [ "Keyed_rep"; "keyed"; "keyed_def" ]);
      let no_types, no_constants = Signature.declared_since ~origin:axiomatised base in
      check "an origin declares nothing beyond itself" (List.is_empty no_types && List.is_empty no_constants);
      check "merging a contained signature returns the container" (Signature.merge axiomatised typed == axiomatised);
      check "merging into a contained signature returns the container" (Signature.merge typed axiomatised == axiomatised);
      let other = empty_type base ("Other", 0) in
      let merged = Signature.merge axiomatised other in
      check "a merge keeps both sides' records"
        (Option.is_some (definition merged "keyed_def")
         && List.mem_assoc "Other" (types merged)));

  run "definition identities and conflicting derivations" (fun () ->
      let define signature = new_basic_definition signature (make_equation (make_variable ("c", prop_type), truth_term)) in
      let left, ld = define base in
      let right, rd = define base in
      check "same definition distinct constants" (not (term_equal (conclusion ld) (conclusion rd)));
      check "a definition is admitted by its own signature only"
        (Signature.admits left ld && not (Signature.admits right ld) && not (Signature.admits base ld));
      refused_by_kernel "combining incompatible derivations" "deduction_antisymmetry: conflicting declarations of constant c"
        (fun () -> deduction_antisymmetry ld rd));

  run "syntax erased by substitution retains proof dependencies" (fun () ->
      let branch = empty_type base ("Hidden", 0) in
      let ty = make_type branch ("Hidden", []) in
      let v = make_variable ("x", ty) in
      let theorem = reflexivity ~context:(Context.of_terms [v]) v |> abstraction_congruence v in
      check "branch admits proof" (Signature.admits branch theorem);
      check "base rejects proof" (not (Signature.admits base theorem)));

  run "concurrent independent declarations" (fun () ->
      let declare () = declare_proposition base "Concurrent" in
      let left = Domain.spawn declare and right = Domain.spawn declare in
      let left = Domain.join left and right = Domain.join right in
      check "atomic identity allocation" (not (term_equal (make_constant left ("Concurrent", [])) (make_constant right ("Concurrent", []))));
      check "shared root stays unchanged" (not (List.mem_assoc "Concurrent" (constants base))));

  run "kernel traversals preserve sharing and binder context" (fun () ->
      let conjunction = make_constant base ("/\\", []) in
      let shared = List.fold_left (fun term _ -> make_application (make_application (conjunction, term), term))
          truth_term (List.init 35 Fun.id) in
      let theorem = Work_budget.with_limit ~steps:5000 ~poll:(fun () -> ()) (fun () -> reflexivity ~context:(Context.of_terms []) shared) in
      check "reflexivity on a shared DAG takes bounded work" (World.equal (grade theorem) World.intuitionistic);
      let x = make_variable ("x", prop_type) in
      let body = make_application (make_application (conjunction, x), x) in
      let ignored = make_variable ("ignored", prop_type) in
      let pair = make_application (make_abstraction (ignored, body), make_application (make_abstraction (x, body), truth_term)) in
      check "a shared subterm under a binder remains free elsewhere" (List.equal term_equal (free_variables pair) [x]);
      let within_budget f = Work_budget.with_limit ~steps:5000 ~poll:(fun () -> ()) f in
      let alpha = make_variable ("a", alpha_type) in
      let polymorphic = List.fold_left (fun term _ -> make_application (make_application (conjunction, term), term))
          (make_equation (alpha, alpha)) (List.init 35 Fun.id) in
      let instance = within_budget (fun () -> instantiate [prop_type, to_type_variable alpha_type] polymorphic) in
      check "type instantiation of a shared DAG takes bounded work"
        (within_budget (fun () -> List.is_empty (term_type_variables instance)));
      check "an instantiation that changes nothing returns its argument"
        (within_budget (fun () -> instantiate [prop_type, to_type_variable (make_type_variable "unused")] shared) == shared);
      let substituted = within_budget (fun () -> substitute [ (truth_term, to_variable (make_variable ("a", prop_type))) ] (instantiate [prop_type, to_type_variable alpha_type] polymorphic)) in
      check "substitution in a shared DAG takes bounded work" (within_budget (fun () -> List.is_empty (free_variables substituted)));
      check "type variables of a shared DAG take bounded work"
        (within_budget (fun () -> List.equal type_equal (term_type_variables polymorphic) [ alpha_type ]));
      check "free occurrence in a shared DAG takes bounded work"
        (within_budget (fun () -> is_free_in alpha polymorphic && not (is_free_in x polymorphic)));
      check "closure of a shared DAG takes bounded work" (within_budget (fun () -> free_variables_within [ alpha ] polymorphic));
      let defined = within_budget (fun () -> fst (new_basic_definition base (make_equation (make_variable ("shared_dag", prop_type), shared)))) in
      check "a definition by a shared DAG takes bounded work" (List.mem_assoc "shared_dag" (constants defined));
      let carved = within_budget (fun () ->
          fst (new_basic_type_definition base ~type_name:"Shared_dag" ~rep_name:"shared_dag_rep" ~parameters:[ alpha_type ]
                 (make_abstraction (alpha, polymorphic)))) in
      check "a type definition by a shared DAG takes bounded work" (List.mem_assoc "Shared_dag" (types carved));
      let hypothesis = make_equation (shared, shared) in
      let abstracted = within_budget (fun () -> abstraction_congruence x (assume ~context:(Context.of_terms []) hypothesis)) in
      check "abstraction over a shared hypothesis takes bounded work" (List.length (hypotheses abstracted) = 1);
      let stopped = match Work_budget.with_limit ~steps:20 ~poll:(fun () -> ())
          (fun () -> ignore (instantiate [prop_type, to_type_variable alpha_type] polymorphic)) with
        | () -> false | exception Work_budget.Exhausted -> true in
      check "type instantiation respects its enclosing work limit" stopped;
      check "exception restores the previous scope" (not (Work_budget.active ())));

  run "work scopes are nested and domain-local" (fun () ->
      let exhausted = match Work_budget.with_limit ~steps:3 ~poll:(fun () -> ()) (fun () ->
          Work_budget.with_limit ~steps:100 ~poll:(fun () -> ()) (fun () ->
              Work_budget.step (); Work_budget.step ())) with
        | () -> false | exception Work_budget.Exhausted -> true in
      check "a nested scope cannot reset its parent's allowance" exhausted;
      let isolated = Work_budget.with_limit ~steps:10 ~poll:(fun () -> ()) (fun () ->
          Domain.join (Domain.spawn (fun () -> not (Work_budget.active ())))) in
      check "another domain does not inherit the request's counter" isolated);
  finish ()
