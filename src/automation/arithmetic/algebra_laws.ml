[@@@warning "+4"]

(** Registered laws of the arithmetic operations, specialised to a carrier
    and tried in turn.  See the interface. *)

open Kernel
open Syntax
open Conversion
open Logic

(* Who has a law missing here ({!missing_law}): the hidden theories whose
   laws give it, with the visible ones, under the ancestry's instances
   ([Owned], nearest first and at most three, or none of them); or [Unknown],
   when there is no hidden theory, the search ran out, or the visible laws
   give it there already, so that what is missing is an instance or a rule
   rather than a law. *)
type owners = Owned of string list | Unknown

(* What an attempt to establish a law proves it from, beside the
   statement: an attempt refused once is refused again from the same. *)
type attempt = {
  simplifier : Simp.simpset;
  fixed : thm list;
  candidates : thm list;
}

(* An attempt refused, within a grade, in a signature, under the
   environment's dictionaries. *)
type refusal = {
  refused_bound : World.t;
  refused_signature : signature;
  refused_dictionaries : Dictionary_matching.dictionaries;
  refused_attempt : attempt;
}

type cache = {
  lock : Mutex.t;
  proved : thm list Algebra_terms.Terms.t;
  refused : refusal list Algebra_terms.Terms.t;
      (* The attempts that established nothing, by the law's statement. *)
  owners : (World.t * owners) list Algebra_terms.Terms.t;
      (* The theories found to own a law missing here ({!missing_law}),
         by the law's statement and the grade it was sought within. *)
  mutable variants : int;
  mutable ancestral : cache option;
      (* The cache of the same laws joined with those of the ancestry
         ({!with_ancestry}), made when first wanted. *)
}

(* Snapshots can outlive the private declarations used by a newer branch.
   Bound theorem variants, not just statements: one statement can accumulate
   proofs from arbitrarily many incompatible nominal signatures. *)
let maximum_cached_variants = 256

let cache () = { lock = Mutex.create (); proved = Algebra_terms.Terms.create 64; refused = Algebra_terms.Terms.create 16;
                  owners = Algebra_terms.Terms.create 8;
                  variants = 0; ancestral = None }

let rec forget cache =
  let ancestral = Mutex.protect cache.lock (fun () ->
      if cache.variants > 0 then (Algebra_terms.Terms.reset cache.proved; Algebra_terms.Terms.reset cache.refused;
                                  cache.variants <- 0);
      Algebra_terms.Terms.reset cache.owners;
      cache.ancestral) in
  Option.iter forget ancestral

let ancestral parent = Mutex.protect parent.lock (fun () ->
    match parent.ancestral with
    | Some joined -> joined
    | None -> let joined = cache () in parent.ancestral <- Some joined; joined)

type environment = {
  signature : signature;
  resolve : scope:(string * simple_type) list -> simple_type -> term option;
  is_class : simple_type -> bool;
  is_constructor : string -> bool;
  facts : string -> thm list;
  laws : thm list;
  simplifier : Simp.simpset;
  dictionaries : Dictionary_matching.dictionaries;
  show : term -> string;
  show_type : simple_type -> string;
  control : Search_control.t;
  established : cache;
  ancestry : environment Lazy.t option;
  hidden : unit -> (string * thm list) list;
  explain : scope:(string * simple_type) list -> simple_type -> string option;
}

let rec guard_callbacks (scope : Callback_guard.scope) environment =
  let request = environment.control in
  let poll = scope.wrap (fun () -> Search_control.poll request)
  and report = scope.wrap (Search_control.forward_trace request) in
  let control = Search_control.worker request ~cancelled:(fun () -> poll (); false)
      ~trace:(if Search_control.has_trace request then Some report else None) in
  let resolve = scope.wrap (fun (scope, ty) -> environment.resolve ~scope ty)
  and explain = scope.wrap (fun (scope, ty) -> environment.explain ~scope ty) in
  {environment with control;
      resolve = (fun ~scope ty -> resolve (scope, ty));
      explain = (fun ~scope ty -> explain (scope, ty));
      hidden = scope.wrap environment.hidden;
      is_class = scope.wrap environment.is_class;
      is_constructor = scope.wrap environment.is_constructor;
      facts = scope.wrap environment.facts;
      show = scope.wrap environment.show;
      show_type = scope.wrap environment.show_type;
      ancestry = Option.map (fun ancestry -> lazy (guard_callbacks scope (scope.wrap Lazy.force ancestry)))
          environment.ancestry}

let with_ancestry environment =
  match environment.ancestry with
  | None -> environment
  | Some ancestry -> {(Lazy.force ancestry) with control = environment.control}

let protect_callbacks environment action =
  Callback_guard.scoped (fun scope -> action (guard_callbacks scope environment))

(* The steps a law's proof may spend, on a count of its own. *)
let law_steps = 1_000_000

(* Room for one more entry, the cache emptied when it is full: called under
   the lock. Reserve before the allocating insertion: an allocation failure
   can waste a slot, but never undercount entries. *)
let reserve cache =
  if cache.variants >= maximum_cached_variants then (
    Algebra_terms.Terms.reset cache.proved;
    Algebra_terms.Terms.reset cache.refused;
    cache.variants <- 0);
  cache.variants <- cache.variants + 1

let same_attempt (a : attempt) (b : attempt) =
  Simp.same_without_rewrites a.simplifier b.simplifier
  && List.equal ( == ) a.fixed b.fixed && List.equal ( == ) a.candidates b.candidates

(* Theorems in an order of their grades that extends entailment, the
   least first, keeping the given order among equal grades. *)
let least_graded ths =
  let rank th =
    let world = Tactics.support th in
    let rec index position = function
      | [] -> position
      | candidate :: rest -> if World.equal candidate world then position else index (position + 1) rest in
    index 0 World.all in
  List.stable_sort (fun a b -> Int.compare (rank a) (rank b)) ths

(* A theory's snapshots share one cache, so it can hold theorems resting on
   declarations a resumed check has since made afresh: only those the
   environment's signature admits hold in it. A refusal is recalled only
   for the same attempt in the same signature, under the same dictionaries
   and within the same grade, from which the proof, on a count of its own,
   would be refused again. *)
let recall env ~bound ?attempt statement prove =
  let cache = env.established in
  let known () = Option.value ~default:[] (Algebra_terms.Terms.find_opt cache.proved statement) in
  let holds th = alpha_equal (conclusion th) statement
                 && World.leq (Tactics.support th) bound
                 && Signature.admits env.signature th in
  match least_graded (List.filter holds (Mutex.protect cache.lock known)) with
  | th :: _ -> Some th
  | [] ->
      let refused () = Option.value ~default:[] (Algebra_terms.Terms.find_opt cache.refused statement) in
      let matches refusal r =
        World.equal r.refused_bound bound && r.refused_signature == env.signature
        && r.refused_dictionaries == env.dictionaries && same_attempt r.refused_attempt refusal.refused_attempt in
      (* The attempt is read on the proof's own count, as the proof reads
         what it is made from, and is recalled refused even when that count
         runs out. *)
      let refusal = ref None in
      let proved = Work_budget.uncharged (fun () -> Search_control.detached ~steps:law_steps (fun () ->
          match attempt with
          | None -> prove ()
          | Some attempt ->
              let made = {refused_bound = bound; refused_signature = env.signature;
                          refused_dictionaries = env.dictionaries; refused_attempt = attempt ()} in
              refusal := Some made;
              if Mutex.protect cache.lock (fun () -> List.exists (matches made) (refused ())) then None
              else prove ())) in
      match Option.join proved with
      | Some th as proved ->
          if not (holds th) then
            Internal_error.violated "an established algebra law does not prove the requested statement within its signature and grade";
          (* An extra context variable can be an inhabitance dependency of an
             otherwise closed theorem. A later goal need not supply it. *)
          let variables = free_variables statement in
          if List.is_empty (hypotheses th)
             && List.for_all (fun v -> term_member v variables) (context th) then
            Mutex.protect cache.lock (fun () ->
                (* Another domain, or the callback itself on a route that
                   proves the same statement, may have established it
                   meanwhile.  This call's theorem is kept beside such an
                   entry where the entry is not at most as graded, so that a
                   later recall finds the least graded proof; this call's
                   own theorem is returned either way. *)
                let dominated known = holds known && World.leq (Tactics.support known) (Tactics.support th) in
                if not (List.exists dominated (known ())) then (
                  reserve cache;
                  Algebra_terms.Terms.replace cache.proved statement (th :: known ())));
          proved
      | None ->
          Option.iter (fun refusal -> Mutex.protect cache.lock (fun () ->
              if not (List.exists (matches refusal) (refused ())) then (
                reserve cache;
                Algebra_terms.Terms.replace cache.refused statement (refusal :: refused ())))) !refusal;
          None

let operations = "Prelude.Operations."
let order = "Prelude.Order."

let operation_names =
  List.map (fun name -> operations ^ name)
    [ "add"; "multiply"; "subtract"; "negate"; "zero_value"; "one_value"; "pow"; "numeral"; "scale";
      "invert"; "quotient"; "remainder"; "bitwise_and"; "bitwise_or"; "bitwise_xor"; "bitwise_not";
      "shift_left"; "shift_right" ]
  @ List.map (fun name -> order ^ name) [ "le"; "less" ]

let constant_exists signature name = match constant_type_opt signature name with
  | Some _ -> true | None -> false

let operation signature ~resolve ~scope name arity ty =
  if not (constant_exists signature name) then None
  else
    let generic = constant_type signature name in
    match type_variables generic with
    | [ v ] ->
        let c = make_constant_at_type signature (name, substitute_types [ (ty, to_type_variable v) ] generic) in
        let rec take n ty args =
          if n = 0 then Some (make_applications (c, List.rev args))
          else
            let domain, range = destruct_function_type ty in
            match resolve ~scope domain with
            | Some d -> take (n - 1) range (d :: args)
            | None -> None in
        (try take arity (type_of c) [] with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)
    | _ -> None

let operations_in tm =
  let seen = Term_nodes.create 32 in
  let rec walk found = function
    | [] -> found
    | tm :: rest ->
        Work_budget.step ();
        if Term_nodes.mem seen tm then walk found rest
        else begin
          Term_nodes.add seen tm ();
          match tm with
          | Application (f, x, _) -> walk found (f :: x :: rest)
          | Abstraction (_, body, _) -> walk found (body :: rest)
          | Constant _ ->
              let name, _ = destruct_constant tm in
              walk (if List.mem name operation_names && not (List.mem name found) then name :: found else found) rest
          | Variable _ -> walk found rest
        end in
  walk [] [tm]

let at_dictionaries ~resolve ~is_class ~dictionaries ~scope th =
  let rec peel th = match as_forall (conclusion th) with
    | Some (v, _) when is_class (type_of v) -> Option.bind (resolve ~scope (type_of v)) (fun d -> peel (Logic.specialise d th))
    | _ -> Some th in
  Option.map (conversion_rule (Rewrite.ground_dictionaries_conversion dictionaries)) (peel th)

let specialise ~resolve ~is_class ~dictionaries ~scope ty th =
  match as_forall (conclusion th) with
  | Some (v, _) when is_class (type_of v) ->
      (match as_type (type_of v) with
       | Some (_, [ carrier ]) when is_type_variable carrier ->
           at_dictionaries ~resolve ~is_class ~dictionaries ~scope
             (instantiate_type_variables [ (ty, to_type_variable carrier) ] th)
       | Some _ -> None
       | None -> None)
  | _ -> Some th

let at_instance ~resolve ~is_class ~dictionaries ~scope ty th =
  (* Specialising each dictionary to its own bound variable only exposes
     this body for inspection. Do not build and discard those proofs before
     learning whether the equation can have the requested carrier. *)
  let rec opened statement =
    Work_budget.step ();
    match as_forall statement with
    | Some (variable, body) when is_class (type_of variable) -> opened body
    | _ -> statement in
  match as_equation (snd (strip_forall (opened (conclusion th)))) with
  | Some (l, _) ->
      (match type_match_opt (type_of l) ty [] with
       | Some theta -> at_dictionaries ~resolve ~is_class ~dictionaries ~scope (instantiate_type_variables theta th)
       | None -> None)
  | None -> None

let registered ~resolve ~is_class ~dictionaries ~scope ty laws =
  List.filter_map (fun th ->
      match specialise ~resolve ~is_class ~dictionaries ~scope ty th with
      | Some th -> Some (operations_in (conclusion th), th)
      | None -> None
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) laws

(** A law with its dictionary variables first among its quantifiers, as
    {!specialise} reads it: the order in which a statement fixes its
    variables and its classes is not part of what it says. *)
let dictionaries_first is_class th =
  let vars, _ = strip_forall (conclusion th) in
  match List.partition (fun v -> is_class (type_of v)) vars with
  | [], _ -> th
  | dictionaries, rest ->
      if List.for_all2 (fun a b -> alpha_equal a b) vars (dictionaries @ rest) then th
      else generalise_list (dictionaries @ rest) (specialise_list vars th)

let available ~resolve ~is_class ~dictionaries ~scope ty laws =
  List.filter_map (fun th ->
      let th = dictionaries_first is_class th in
      match
        (match specialise ~resolve ~is_class ~dictionaries ~scope ty th with
         | Some _ as specialised -> specialised
         | None -> at_instance ~resolve ~is_class ~dictionaries ~scope ty th)
      with
      | Some th -> Some (operations_in (conclusion th), th)
      | None -> None
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) laws

let about ~resolve ~is_class ~dictionaries ~scope ty th =
  let th = dictionaries_first is_class th in
  (* The types the statement mentions, other than a bare type variable, and
     the parts of each: the first that matches the carrier fixes the law's
     type variables. *)
  let rec parts ty found = match ty with
    | Type_variable _ -> found
    | Type_application (_, arguments, _) -> List.fold_left (fun found argument -> parts argument found) (ty :: found) arguments in
  let rec mentioned tm found = match tm with
    | Variable { var_ty = t; _ } | Constant (_, t) -> parts t found
    | Application (f, x, _) -> mentioned x (mentioned f found)
    | Abstraction (v, body, _) -> mentioned body (mentioned (var_term v) found) in
  let carrier t = if is_class t then None else match type_match t ty [] with theta -> Some theta | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
  match List.find_map carrier (List.rev (mentioned (snd (strip_forall (conclusion th))) [])) with
  | None -> None
  | Some theta ->
      (try at_dictionaries ~resolve ~is_class ~dictionaries ~scope (instantiate_type_variables theta th)
       with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)

let at_term ~resolve ~is_class ~dictionaries ~scope tm th =
  let th = dictionaries_first is_class th in
  match as_equation (snd (strip_implications (conclusion (Logic.specialise_all th)))) with
  | Some (l, _) ->
      (match Dictionary_matching.term_match_opt ~dictionaries [] l tm with
       | Some (_, theta) ->
           (try at_dictionaries ~resolve ~is_class ~dictionaries ~scope (instantiate_type_variables theta th)
            with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None)
       | None -> None)
  | None -> None

let vanishing_shape tm =
  let _, body = strip_forall tm in
  let rec head t = match t with Application (f, _, _) -> head f | Variable _ | Constant _ | Abstraction _ -> t in
  let named name t = match head t with Constant _ as c -> fst (destruct_constant c) = name | Variable _ | Application _ | Abstraction _ -> false in
  match as_equation body with
  | Some (Application (Application (f, _, _), o, _), r) ->
      named (operations ^ "scale") f && named (operations ^ "one_value") o && named (operations ^ "zero_value") r
  | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) -> false
  | None -> false

let relevant laws terms =
  let mentioned = List.concat_map operations_in terms in
  List.filter_map (fun (used, th) ->
      if List.for_all (fun name -> List.mem name mentioned) used then Some th else None) laws

let instance dictionaries statement th =
  let th = Logic.specialise_all th in
  match Dictionary_matching.term_match_opt ~dictionaries [] (conclusion th) statement with
  | None -> None
  | Some theta ->
      let th = Conversion.instantiate_substitution theta th in
      if alpha_equal (conclusion th) statement then Some th
      else Option.map (fun eq -> equality_modus_ponens eq th) (Rewrite.dictionaries_equal dictionaries (conclusion th) statement)

let establish env simp ~bound laws statement =
  let laws = lazy (laws ()) in
  let attempt () : attempt = let fixed, candidates = Lazy.force laws in {simplifier = simp; fixed; candidates} in
  recall env ~bound ~attempt statement @@ fun () ->
  let dictionaries = env.dictionaries in
  let within th = World.leq (grade th) bound in
  let fixed, candidates = Lazy.force laws in
  (* Of the laws that would prove the statement, the least graded is
     tried first, so that a classical law the bound admits does not stand
     in for an intuitionistic one. *)
  let fixed = least_graded (List.filter within fixed) and candidates = least_graded (List.filter within candidates) in
  let cleared = Simp.clear_simps (Simp.clear_splits simp) in
  let simplify rules =
    match Simp.simp_conversion (Simp.addsimps cleared rules) statement with
    | th when alpha_equal (right_side (conclusion th)) truth_term -> Some (from_equals_truth th)
    | _ -> None
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
  let direct statement laws =
    List.find_map (fun th -> try instance dictionaries statement th with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None) laws in
  let reduced extra =
    try
      let conversion = Simp.simp_conversion (Simp.addsimps cleared (fixed @ extra)) statement in
      let target = right_side (conclusion conversion) in
      if alpha_equal target truth_term then Some (from_equals_truth conversion)
      else if alpha_equal target statement then None
      else Option.map (equality_modus_ponens (sym conversion)) (direct target candidates)
    with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  let proved = match direct statement (least_graded (candidates @ fixed)) with
    | Some _ as proved -> proved
    | None -> match reduced [] with
      | Some _ as proved -> proved
      | None ->
        match List.find_map (fun candidate -> reduced [candidate]) candidates with
        | Some _ as proved -> proved
        | None -> if List.compare_length_with candidates 1 <= 0 then None
            else simplify (fixed @ candidates) in
  match proved with Some th when within th -> proved | _ -> None

(* The search for a missing law's owners spends at most this many steps, on
   a control of its own: a refusal made and caught inside another method
   spends none of that method's steps, so it changes no search. *)
let owner_steps = 200_000

let owners env ~mentions ~prove =
  match env.hidden () with
  | [] -> Unknown
  | hidden ->
      let parent = env.control in
      let control = Search_control.start
          { Search_control.max_steps = owner_steps; cancelled = (fun () -> Search_control.poll parent; false); trace = None } in
      (* The ancestry's instances, so that a law at a class whose instance is
         also hidden still counts; a later refusal names that instance. *)
      let ancestry = with_ancestry env in
      let proves laws =
        try prove { ancestry with control; laws; established = cache () } with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> false in
      let mentioned = List.concat_map operations_in mentions in
      (* A theory can serve only if one of its laws mentions no operation
         that the law sought and its facts do not, as {!relevant} asks. *)
      let about th = List.for_all (fun name -> List.mem name mentioned) (operations_in (conclusion th)) in
      try
        Work_budget.uncharged @@ fun () ->
        if proves env.laws then Unknown
        else
          let rec search found = function
            | [] -> found
            | _ when List.compare_length_with found 3 >= 0 -> found
            | (owner, laws) :: rest ->
                search (if List.exists about laws && proves (env.laws @ laws) then owner :: found else found) rest in
          Owned (List.rev (search [] hidden))
      with Search_control.Resource_limit _ -> Unknown

let missing_law env ~bound ~mentions ~prove statement =
  let cache = env.established in
  let known () = Option.value ~default:[] (Algebra_terms.Terms.find_opt cache.owners statement) in
  let found = match List.find_opt (fun (sought, _) -> World.equal sought bound) (Mutex.protect cache.lock known) with
    | Some (_, found) -> found
    | None ->
        let found = owners env ~mentions ~prove in
        Mutex.protect cache.lock (fun () ->
            Algebra_terms.Terms.replace cache.owners statement ((bound, found) :: known ()));
        found in
  match found with
  | Unknown -> ""
  | Owned [] -> "; no theory of the loaded ancestry registers a law that gives it"
  | Owned [owner] -> "; " ^ owner ^ " registers a law that gives it, but no import makes it visible: import it"
  | Owned owners -> "; " ^ String.concat ", " owners ^ " register laws that give it, but no import makes them visible: import one"

let missing_operation env ~scope name arity ty =
  if not (constant_exists env.signature name) then ""
  else
    let generic = constant_type env.signature name in
    match type_variables generic with
    | [ v ] ->
        let rec first n ty =
          if n = 0 then ""
          else
            let domain, range = destruct_function_type ty in
            match env.resolve ~scope domain with
            | Some _ -> first (n - 1) range
            | None -> (match env.explain ~scope domain with Some reason -> "; " ^ reason | None -> "") in
        (try first arity (substitute_types [ (ty, to_type_variable v) ] generic) with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> "")
    | _ -> ""
