(* The primitive rules: side conditions, substitution, and how each rule
   combines grades and the support of the syntax it is handed. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check

(* A builder over the initial signature: the primitive rules need nothing
   from the library. *)
let environment = Environment.create Environment.initial

let x = make_variable ("x", prop_type)

let y = make_variable ("y", prop_type)

let classical = World.classical

let terms_equal = List.equal term_equal

(* The free variables of a list of terms, each once, ordered by their last
   occurrences from left to right, found by walking the terms as trees. *)
let reference_frees terms =
  (* Free occurrences, the rightmost first. *)
  let rec occurrences bound acc tm =
    match tm with
    | Variable _ -> if List.exists (term_equal tm) bound then acc else tm :: acc
    | Constant _ -> acc
    | Application (f, a, _) -> occurrences bound (occurrences bound acc f) a
    | Abstraction (v, body, _) -> occurrences (var_term v :: bound) acc body in
  List.fold_left (fun kept v -> if List.exists (term_equal v) kept then kept else v :: kept) []
    (List.fold_left (occurrences []) [] terms)

(* A constant cc : prop whose support is C, specified from |- ?!x. x = T lifted to C. *)
let cc =
  let e = exists (make_exists (x, make_equation (x, truth_term))) truth_term (reflexive truth_term) in
  let hyp_tm = make_conjunction (make_equation (x, truth_term), make_equation (y, truth_term)) in
  let a, b = conjunct_pair (assumption hyp_tm) in
  let u = generalise_list [ x; y ] (discharge hyp_tm (transitivity a (sym b))) in
  let spec = Environment.declare environment (fun signature -> new_specification signature "cc" (lift classical (uexists_intro e u))) in
  assert (World.equal (grade spec) classical);
  make_constant (Environment.signature environment) ("cc", [])

(* A type whose support is C, carved out by a predicate mentioning cc. *)
let ct =
  let inj, range = Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"ct" ~rep_name:"ct_rep" ~parameters:[] (make_abstraction (x, make_equation (x, cc)))) in
  assert (World.equal (grade inj) classical && World.equal (grade range) classical);
  make_type (Environment.signature environment) ("ct", [])

(* The rule the work budget's countdown implements: every charge walks every
   active scope, innermost first, polling one whose cadence or allowance
   falls due and raising Exhausted at one that has run out. *)
module Walking = struct
  type scope = { mutable remaining : int; mutable until_poll : int; every : int; poll : unit -> unit;
                 observe : (unit -> unit) option; observing : bool }

  let scopes = ref []

  let rec charge = function
    | [] -> ()
    | scope :: parents ->
        scope.until_poll <- scope.until_poll - 1;
        if scope.until_poll <= 0 || scope.remaining = 0 then (scope.until_poll <- scope.every; scope.poll ());
        if scope.remaining = 0 then raise Work_budget.Exhausted;
        scope.remaining <- scope.remaining - 1;
        charge parents

  let step () = charge !scopes

  let within active action =
    let saved = !scopes in
    scopes := active;
    match action () with
    | value -> scopes := saved; value
    | exception error -> scopes := saved; raise error

  let with_limit ~steps ~poll_every ~observe ~poll action =
    let scope = {remaining = steps; until_poll = poll_every; every = poll_every; poll; observe; observing = false} in
    within (scope :: !scopes) (fun () -> step (); action ())

  let uncharged action = match !scopes with
    | [] -> action ()
    | active ->
        within (List.filter_map (fun scope ->
            if scope.observing then Some scope
            else Option.map (fun observe -> {remaining = max_int; until_poll = scope.every; every = scope.every;
                                             poll = observe; observe = None; observing = true}) scope.observe) active)
          action

  let measured action =
    let counter = {remaining = max_int; until_poll = max_int; every = max_int; poll = ignore; observe = None; observing = false} in
    within (counter :: !scopes) action;
    max_int - counter.remaining
end

type budget_program =
  | Steps of int
  | Charge of int
  | Limit of {allowance : int; cadence : int; observes : bool; cancel_at : int; in_poll : int; body : budget_program list}
  | Uncharged of budget_program list
  | Measured of budget_program list

type budget = {
  step : unit -> unit; charge : int -> unit; uncharged : (unit -> unit) -> unit; measured : (unit -> unit) -> int;
  with_limit : steps:int -> poll_every:int -> observe:(unit -> unit) option -> poll:(unit -> unit) -> (unit -> unit) -> unit;
}

(* What a program does under a budget: the polls, observations and counts
   in order, the single steps that completed, and how it ended. A poll may
   charge, but not while it is already running, which would never end. *)
let budget_trace budget program =
  let events = ref [] and steps = ref 0 and scopes = ref 0 in
  let note event = events := event :: !events in
  let rec run = function
    | Steps count -> for _ = 1 to count do budget.step (); incr steps done
    | Charge count -> budget.charge count; note "charged"
    | Limit {allowance; cadence; observes; cancel_at; in_poll; body} ->
        incr scopes;
        let scope = !scopes and polls = ref 0 and polling = ref false in
        let poll () =
          incr polls;
          note (Printf.sprintf "poll %d" scope);
          if !polls = cancel_at then raise Exit;
          if not !polling then begin
            polling := true;
            match for _ = 1 to in_poll do budget.step () done with
            | () -> polling := false
            | exception error -> polling := false; raise error
          end in
        let observe = if observes then Some (fun () -> note (Printf.sprintf "observe %d" scope)) else None in
        budget.with_limit ~steps:allowance ~poll_every:cadence ~observe ~poll (fun () -> List.iter run body)
    | Uncharged body -> budget.uncharged (fun () -> List.iter run body)
    | Measured body -> note (Printf.sprintf "measured %d" (budget.measured (fun () -> List.iter run body))) in
  let outcome = match List.iter run program with
    | () -> "finished"
    | exception Work_budget.Exhausted -> "exhausted"
    | exception Exit -> "cancelled" in
  outcome, !steps, List.rev !events

let rec budget_program state depth =
  List.init (1 + Random.State.int state 4) (fun _ ->
      match Random.State.int state (if depth = 0 then 2 else 6) with
      | 0 -> Steps (Random.State.int state 40)
      | 1 -> Charge (Random.State.int state 80)
      | 2 | 3 ->
          let wide = Random.State.int state 4 = 0 in
          Limit {allowance = if wide then max_int else 1 + Random.State.int state 150;
                 cadence = if wide then 64 else 1 + Random.State.int state 9;
                 observes = Random.State.bool state;
                 cancel_at = if Random.State.int state 5 = 0 then 1 + Random.State.int state 8 else 0;
                 in_poll = Random.State.int state 3; body = budget_program state (depth - 1)}
      | 4 -> Uncharged (budget_program state (depth - 1))
      | _ -> Measured (budget_program state (depth - 1)))

let () =
  run "the work budget charges, polls and runs out as walking every scope at every charge does" (fun () ->
      let walking = {step = Walking.step; charge = (fun count -> for _ = 1 to count do Walking.step () done);
                     uncharged = Walking.uncharged; measured = Walking.measured;
                     with_limit = Walking.with_limit} in
      let budget = {step = Work_budget.step; charge = Work_budget.charge;
                    uncharged = Work_budget.uncharged; measured = (fun action -> snd (Work_budget.measured action));
                    with_limit = (fun ~steps ~poll_every ~observe ~poll action ->
                        Work_budget.with_limit ~steps ~poll_every ?observe ~poll action)} in
      let state = random_state [| 2026; 12; 24 |] in
      let outcomes = Hashtbl.create 3 in
      for _ = 1 to 3000 do
        let program = budget_program state 3 in
        let expected = budget_trace walking program and actual = budget_trace budget program in
        let outcome, _, _ = expected in
        Hashtbl.replace outcomes outcome ();
        check "a program's polls, observations, counts and end are those of walking every scope" (actual = expected);
        check "every scope is closed afterwards" (not (Work_budget.active ()))
      done;
      check "the programs finish, run out and are cancelled" (Hashtbl.length outcomes = 3))

let () =
  run "reflexivity, assume and beta refuse malformed arguments" (fun () ->
      refused_by_kernel "reflexivity needs the context" "reflexivity: the term has a free variable outside the context" (fun () -> reflexivity ~context:(Context.of_terms []) x);
      refused_by_kernel "assume needs a proposition" "assume: the term is not a proposition" (fun () -> assume ~context:(Context.of_terms [ x ]) (make_abstraction (x, x)));
      refused_by_kernel "beta needs a trivial redex" "beta: the term is not an abstraction applied to its own bound variable" (fun () -> beta ~context:(Context.of_terms [ x ]) (make_application (make_abstraction (x, x), truth_term))));
  run "support is inherited" (fun () ->
      check "reflexivity of cc" (World.equal (grade (reflexivity ~context:(Context.of_terms []) cc)) classical);
      check "beta mentioning cc" (World.equal (grade (beta ~context:(Context.of_terms [ x ]) (make_application (make_abstraction (x, cc), x)))) classical);
      check "assume mentioning cc" (World.equal (grade (assume ~context:(Context.of_terms []) (make_equation (cc, cc)))) classical);
      let v = make_variable ("v", ct) in
      check "a variable of a classical type" (World.equal (grade (reflexivity ~context:(Context.of_terms [ v ]) v)) classical);
      let ignored = make_application (make_abstraction (x, truth_term), cc) in
      let reduced = beta_conversion ignored in
      check "support survives beta-reduction" (World.equal (grade reduced) classical && alpha_equal (right_side (conclusion reduced)) truth_term));
  run "binary rules join grades" (fun () ->
      let base = reflexive truth_term in
      let lifted = lift classical base in
      check "transitivity" (World.equal (grade (transitivity lifted base)) classical && World.equal (grade (transitivity base lifted)) classical);
      let f = reflexive (make_abstraction (x, x)) in
      check "application_congruence" (World.equal (grade (application_congruence f lifted)) classical);
      let a = assume ~context:(Context.of_terms [ x ]) x and e = reflexivity ~context:(Context.of_terms [ x ]) x in
      check "equality_modus_ponens" (World.equal (grade (equality_modus_ponens (lift classical e) a)) classical && World.equal (grade (equality_modus_ponens e (lift classical a))) classical);
      check "deduction_antisymmetry" (World.equal (grade (deduction_antisymmetry (lift classical a) a)) classical);
      check "no spurious grade" (is_constructive (transitivity base base)));
  run "abs, instantiate and instantiate_type_variables join new support" (fun () ->
      let base = reflexive truth_term in
      check "abs over a classical type" (World.equal (grade (abstraction_congruence (make_variable ("v", ct)) base)) classical);
      check "abs over prop" (is_constructive (abstraction_congruence x base));
      let xa = make_variable ("x", alpha_type) in
      let generic = reflexivity ~context:(Context.of_terms [ xa ]) xa in
      check "instantiate_type_variables at a classical type" (World.equal (grade (instantiate_type_variables [ (ct, to_type_variable alpha_type) ] generic)) classical);
      check "instantiate_type_variables at prop" (is_constructive (instantiate_type_variables [ (prop_type, to_type_variable alpha_type) ] generic));
      let over_x = reflexivity ~context:(Context.of_terms [ x ]) x in
      let i = instantiate_variables ~context:(Context.of_terms []) [ (cc, to_variable x) ] over_x in
      check "instantiate with cc" (World.equal (grade i) classical && alpha_equal (conclusion i) (make_equation (cc, cc))));
  run "lift" (fun () ->
      let base = reflexive truth_term in
      let lifted = lift classical base in
      refused_by_kernel "lift only goes up" "lift: the target grade is not above the theorem's grade" (fun () -> lift World.intuitionistic lifted);
      (* A context entry's type carries its support into every rule handed
         the context, with a context given or not. *)
      let z = make_variable ("z", ct) in
      let over_z = reflexivity ~context:(Context.of_terms [ z ]) truth_term in
      check "a context entry's type carries its support" (World.leq classical (grade over_z));
      let omitted = instantiate_variables [] over_z and given = instantiate_variables ~context:(Context.of_terms [ z ]) [] over_z in
      check "an instantiation without a context joins the context's supports" (World.leq classical (grade omitted));
      check "as one given the context does" (World.equal (grade omitted) (grade given)));
  run "alpha-equivalence" (fun () ->
      let idx = reflexive (make_abstraction (x, x)) and idy = reflexive (make_abstraction (y, y)) in
      check "transitivity up to alpha" (is_equation (conclusion (transitivity idx idy)));
      refused_by_kernel "transitivity needs matching middles" "transitivity: the middle terms are not alpha-equivalent" (fun () -> transitivity idx (reflexive (make_abstraction (x, truth_term))));
      refused_by_kernel "equality_modus_ponens needs matching sides" "equality_modus_ponens: the equation's left side is not alpha-equivalent to the second theorem's conclusion" (fun () -> equality_modus_ponens idx (assume ~context:(Context.of_terms [ x ]) x)));
  run "hypotheses are a set modulo alpha" (fun () ->
      let both = conj (assume ~context:(Context.of_terms [ x; y ]) x) (assume ~context:(Context.of_terms [ x; y ]) y) in
      check "two hypotheses stay two" (terms_equal (hypotheses both) [ x; y ]);
      check "and become one where a substitution identifies them"
        (terms_equal (hypotheses (instantiate_theorem [ (x, to_variable y) ] both)) [ x ]);
      let idx = make_equation (make_abstraction (x, x), make_abstraction (x, x)) in
      let idy = make_equation (make_abstraction (y, y), make_abstraction (y, y)) in
      check "alpha-variants are the same hypothesis"
        (List.length (hypotheses (conj (assume ~context:(Context.of_terms []) idx) (assume ~context:(Context.of_terms []) idy))) = 1);
      (* [cut_hypothesis] neither fails nor weakens when the hypothesis it names
         is not there: it returns the second theorem unchanged, so a caller
         keeping its own account of hypotheses must check rather than trust the
         call to have discharged anything. *)
      check "cut_hypothesis leaves a theorem it found nothing to discharge unchanged"
        (cut_hypothesis (assume ~context:(Context.of_terms [ x ]) x) truth == truth));
  run "eigenvariable condition" (fun () ->
      let a = assume ~context:(Context.of_terms [ x ]) (make_equation (x, x)) in
      refused_by_kernel "abs of a variable free in a hypothesis" "abstraction_congruence: the variable is free in a hypothesis" (fun () -> abstraction_congruence x a);
      check "abs of another variable" (List.exists (term_equal x) (context (abstraction_congruence y a)));
      refused_by_kernel "abs of a non-variable" "abstraction_congruence: the binder is not a variable" (fun () -> abstraction_congruence truth_term a));
  run "substitution avoids capture" (fun () ->
      let body = make_abstraction (y, x) in
      let th = instantiate_variables ~context:(Context.of_terms [ y ]) [ (y, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) body) in
      let bv, inner = destruct_abstraction (left_side (conclusion th)) in
      check "renamed binder" (not (term_equal bv y) && term_equal inner y);
      let xa = make_variable ("x", alpha_type) in
      let clash = reflexivity ~context:(Context.of_terms [ xa ]) (make_abstraction (x, xa)) in
      let inst' = instantiate_type_variables [ (prop_type, to_type_variable alpha_type) ] clash in
      let bv, inner = destruct_abstraction (left_side (conclusion inst')) in
      check "instantiate_type_variables renames a clashing binder" (not (term_equal bv x) && term_equal inner x && List.exists (term_equal x) (context inst')));
  run "substitution keeps unchanged syntax" (fun () ->
      let untouched = make_application (make_abstraction (y, y), truth_term) in
      let tm = make_abstraction (y, make_conjunction (untouched, x)) in
      check "nothing replaced returns the term itself" (substitute [ (truth_term, to_variable (make_variable ("z", prop_type))) ] tm == tm);
      check "a bound target returns the term itself" (substitute [ (truth_term, to_variable y) ] tm == tm);
      let _, body = destruct_abstraction (substitute [ (truth_term, to_variable x) ] tm) in
      check "an unchanged sibling stays shared" (operand (operator body) == untouched));
  run "a congruence at a node keeps that node only where it is built from the left sides" (fun () ->
      let identity = make_abstraction (y, y) in
      let held = make_application (identity, x) in
      let premise = assume ~context:(Context.of_terms [ x ]) (make_equation (x, truth_term)) in
      let fresh = application_congruence (reflexive identity) premise in
      let at = application_congruence_at held (reflexive identity) premise in
      check "the node built from the left sides is the left side itself" (left_side (conclusion at) == held);
      check "the conclusion is the one application_congruence derives"
        (alpha_equal (conclusion at) (conclusion fresh) && same_theorem at fresh);
      let copy = make_application (make_abstraction (y, y), x) in
      let elsewhere = application_congruence_at copy (reflexive identity) premise in
      check "an equal node built from other parts is not taken for the left side"
        (left_side (conclusion elsewhere) != copy && same_theorem elsewhere fresh);
      let unrelated = application_congruence_at (make_application (identity, truth_term)) (reflexive identity) premise in
      check "an unrelated node changes nothing" (same_theorem unrelated fresh);
      check "a node that is no application changes nothing"
        (same_theorem (application_congruence_at truth_term (reflexive identity) premise) fresh));
  run "deduction_antisymmetry" (fun () ->
      let px = assume ~context:(Context.of_terms [ x; y ]) x and py = assume ~context:(Context.of_terms [ x; y ]) y in
      let both = deduction_antisymmetry px py in
      check "hypotheses" (terms_equal (hypotheses both) [ x; y ] && alpha_equal (conclusion both) (make_equation (x, y)));
      check "self" (List.is_empty (hypotheses (deduction_antisymmetry px px))));
  run "contexts and empty types" (fun () ->
      Environment.declare environment (fun signature -> empty_type signature ("E", 0), ());
      let v = make_variable ("v", make_type (Environment.signature environment) ("E", [])) in
      let e = exists (make_exists (v, truth_term)) v truth in
      check "the witness stays in the context" (List.exists (term_equal v) (context e));
      refused_by_kernel "instantiate cannot drop a context variable" "instantiate_variables: the context variable v is neither replaced nor kept in the new context" (fun () -> instantiate_variables ~context:(Context.of_terms []) [] e);
      check "weakening" (List.exists (term_equal x) (context (instantiate_variables ~context:(Context.of_terms [ v; x ]) [] e))));
  run "declaration identities survive spelling reuse" (fun () ->
      let old_type = ref None and old_constant = ref None and old_definition = ref None in
      fails_with "abort declaration transaction" "abort" (fun () -> Environment.transaction environment (fun () ->
          Environment.declare environment (fun signature -> empty_type signature ("Reused", 0), ());
          old_type := Some (make_type (Environment.signature environment) ("Reused", []));
          old_definition := Some (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("reused", prop_type), truth_term))));
          old_constant := Some (make_constant (Environment.signature environment) ("reused", []));
          failwith "abort"));
      Environment.declare environment (fun signature -> empty_type signature ("Reused", 0), ());
      ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("reused", prop_type), truth_term))));
      let old_type = Option.get !old_type and old_constant = Option.get !old_constant in
      let old_definition = Option.get !old_definition in
      check "different type identity" (not @@ type_equal old_type @@ make_type (Environment.signature environment) ("Reused", []));
      check "different constant identity" (not @@ term_equal old_constant @@ make_constant (Environment.signature environment) ("reused", []));
      let signature = Environment.signature environment in
      check "escaped type rejected" (not (Signature.admits_type signature old_type));
      check "escaped constant rejected" (not (Signature.admits signature (reflexivity ~context:(Context.of_terms []) old_constant)));
      check "stale dependency rejected" (not (Signature.admits signature (lift classical old_definition)));
      refused_by_kernel "an escaped argument type rejected" "make_type: the type uses declarations outside this signature"
        (fun () -> make_type signature ("fun", [ old_type; prop_type ]));
      let alpha_variable = to_type_variable alpha_type and fun_ty a b = make_function_type (a, b) in
      refused_by_kernel "a constant at an escaped instance rejected" "make_constant: the constant's type uses declarations outside this signature"
        (fun () -> make_constant signature ("=", [ (old_type, alpha_variable) ]));
      refused_by_kernel "a constant at an escaped type rejected"
        "make_constant_at_type: the constant's type uses declarations outside this signature"
        (fun () -> make_constant_at_type signature ("=", fun_ty old_type (fun_ty old_type prop_type)));
      let named = make_named_type signature (Named_application ("fun", [ Named_application ("Reused", []); Named_variable "α" ])) in
      check "a named type is the signature's" (Signature.admits_type signature named);
      check "a named type is the type built from its leaves"
        (type_equal named (make_type signature ("fun", [ make_type signature ("Reused", []); alpha_type ])));
      check "a named type takes the current identity" (not (type_equal named (make_function_type (old_type, alpha_type)))));
  run "constructors and declarations reject ill-formed input" (fun () ->
      let signature = Environment.signature environment in
      let xa = make_variable ("x", alpha_type) in
      refused_by_kernel "substitute with a replacement of the wrong type" "substitute: the replacement for the variable x does not have the variable's type" (fun () ->
          substitute [ (xa, to_variable x) ] x);
      refused_by_kernel "a substitution key made of a non-variable" "to_variable: the term is not a variable" (fun () ->
          to_variable truth_term);
      refused_by_kernel "make_application of mismatched types" "make_application: the argument's type is not the function's domain" (fun () ->
          make_application (make_abstraction (x, x), xa));
      refused_by_kernel "make_application of a non-function" "make_application: the function does not have a function type" (fun () -> make_application (x, x));
      refused_by_kernel "make_abstraction over a constant" "make_abstraction: the binder is not a variable" (fun () -> make_abstraction (truth_term, x));
      let fun_symbol = match make_function_type (prop_type, prop_type) with Type_application (symbol, _, _) -> symbol | Type_variable _ -> assert false in
      refused_by_kernel "apply_type at the wrong arity" "apply_type: type fun takes a different number of arguments" (fun () ->
          apply_type fun_symbol [ prop_type ]);
      refused_by_kernel "make_constant of an undeclared name" "make_constant: constant nosuch is not declared" (fun () ->
          make_constant signature ("nosuch", []));
      let fun_ty a b = make_function_type (a, b) in
      refused_by_kernel "a constant at a type, of an undeclared name" "make_constant_at_type: constant nosuch is not declared" (fun () ->
          make_constant_at_type signature ("nosuch", prop_type));
      refused_by_kernel "a constant at a type that is no instance" "make_constant_at_type: constant = has no instance of the requested type" (fun () ->
          make_constant_at_type signature ("=", prop_type));
      refused_by_kernel "a constant at a type binding a variable twice" "make_constant_at_type: constant = has no instance of the requested type" (fun () ->
          make_constant_at_type signature ("=", fun_ty prop_type (fun_ty (fun_ty prop_type prop_type) prop_type)));
      let at_prop = fun_ty prop_type (fun_ty prop_type prop_type) in
      check "a constant at a type is the constant at the matching substitution"
        (term_equal (make_constant_at_type signature ("=", at_prop))
           (make_constant signature ("=", [ (prop_type, to_type_variable alpha_type) ])));
      ());
  run "every primitive failure names its rule and condition" (fun () ->
      let base = Signature.initial in
      let xa = make_variable ("x", alpha_type) in
      let identity = make_abstraction (x, x) in
      let hypothesis = assume ~context:(Context.of_terms [ x ]) x in
      (* Types. *)
      refused_by_kernel "an undeclared type" "make_type: type nosuch is not declared" (fun () -> make_type base ("nosuch", []));
      refused_by_kernel "a type at the wrong arity" "make_type: type fun takes 2 arguments" (fun () -> make_type base ("fun", [ prop_type ]));
      refused_by_kernel "an undeclared type named within a type" "make_named_type: type nosuch is not declared" (fun () ->
          make_named_type base (Named_application ("fun", [ Named_application ("nosuch", []); Named_variable "α" ])));
      refused_by_kernel "a named type at the wrong arity" "make_named_type: type fun takes 2 arguments" (fun () ->
          make_named_type base (Named_application ("fun", [ Named_application ("prop", []) ])));
      refused_by_kernel "the arity of an undeclared type" "type_arity: type nosuch is not declared" (fun () ->
          type_arity base "nosuch");
      refused_by_kernel "the support of an undeclared type" "type_constructor_support: type nosuch is not declared" (fun () ->
          type_constructor_support base "nosuch");
      refused_by_kernel "the symbol of an undeclared type" "type_symbol: type nosuch is not declared" (fun () -> type_symbol base "nosuch");
      refused_with "a type variable is not an applied type" "destruct_type: the type is a type variable" (fun () -> destruct_type alpha_type);
      refused_with "an applied type is not a type variable" "destruct_type_variable: the type is not a type variable" (fun () ->
          destruct_type_variable prop_type);
      (* Constants and terms. *)
      refused_by_kernel "an empty constant name" "new_basic_definition: the constant name is empty" (fun () ->
          new_basic_definition base (make_equation (make_variable ("", prop_type), truth_term)));
      refused_by_kernel "a constant name already taken" "new_basic_definition: constant T is already declared" (fun () ->
          new_basic_definition base (make_equation (make_variable ("T", prop_type), truth_term)));
      refused_by_kernel "the type of an undeclared constant" "constant_type: constant nosuch is not declared" (fun () ->
          constant_type base "nosuch");
      refused_by_kernel "the support of an undeclared constant" "constant_support: constant nosuch is not declared" (fun () ->
          constant_support base "nosuch");
      refused_by_kernel "the symbol of an undeclared constant" "constant_symbol: constant nosuch is not declared" (fun () ->
          constant_symbol base "nosuch");
      refused_with "a constant is not a variable" "destruct_variable: the term is not a variable" (fun () -> destruct_variable truth_term);
      refused_with "a variable is not a constant" "destruct_constant: the term is not a constant" (fun () -> destruct_constant x);
      refused_with "a variable is not an application" "destruct_application: the term is not an application" (fun () -> destruct_application x);
      refused_with "a variable is not an abstraction" "destruct_abstraction: the term is not an abstraction" (fun () -> destruct_abstraction x);
      refused_with "the operator of a variable" "operator: the term is not an application" (fun () -> operator x);
      refused_with "the operand of a variable" "operand: the term is not an application" (fun () -> operand x);
      refused_with "a variable is not an equation" "destruct_equation: the term is not an equation" (fun () -> destruct_equation x);
      refused_by_kernel "a variant of a clashing constant" "variant: the term is not a variable" (fun () -> variant [ truth_term ] truth_term);
      (* Contexts. *)
      refused_by_kernel "a context entry that is a constant" "Context.of_terms: a context entry is not a variable" (fun () -> reflexivity ~context:(Context.of_terms [ truth_term ]) truth_term);
      refused_by_kernel "beta outside its context" "beta: the term has a free variable outside the context" (fun () ->
          beta ~context:(Context.of_terms []) (make_application (identity, x)));
      refused_by_kernel "assume outside its context" "assume: the term has a free variable outside the context" (fun () ->
          assume ~context:(Context.of_terms []) x);
      refused_by_kernel "an instantiation outside the new context" "instantiate_variables: a replacement has a free variable outside the new context"
        (fun () -> instantiate_variables ~context:(Context.of_terms []) [ (y, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) x));
      refused_by_kernel "a type substitution key made of a type application" "to_type_variable: the type is not a type variable" (fun () ->
          to_type_variable prop_type);
      (* Equational rules given a theorem that is not an equation. *)
      let equation = reflexive truth_term in
      refused_by_kernel "transitivity of a non-equation first" "transitivity: the first theorem is not an equation" (fun () -> transitivity hypothesis equation);
      refused_by_kernel "transitivity of a non-equation second" "transitivity: the second theorem is not an equation" (fun () -> transitivity equation hypothesis);
      refused_by_kernel "application_congruence of a non-equation first" "application_congruence: the first theorem is not an equation" (fun () ->
          application_congruence hypothesis equation);
      refused_by_kernel "application_congruence of a non-equation second" "application_congruence: the second theorem is not an equation" (fun () ->
          application_congruence (reflexive identity) hypothesis);
      refused_by_kernel "application_congruence of equal non-functions" "application_congruence: the first theorem does not equate functions" (fun () ->
          application_congruence equation equation);
      refused_by_kernel "application_congruence at a mismatched argument type" "application_congruence: the argument's type is not the function's domain"
        (fun () -> application_congruence (reflexive identity) (reflexivity ~context:(Context.of_terms [ xa ]) xa));
      refused_by_kernel "abstraction_congruence of a non-equation" "abstraction_congruence: the given theorem is not an equation" (fun () -> abstraction_congruence y hypothesis);
      refused_by_kernel "equality_modus_ponens of a non-equation" "equality_modus_ponens: the first theorem is not an equation" (fun () -> equality_modus_ponens hypothesis hypothesis);
      (* Identities. *)
      (* Definitions. *)
      refused_by_kernel "a definition without a variable on the left"
        "new_basic_definition: the term is not an equation with a variable on the left" (fun () ->
          new_basic_definition base (make_equation (truth_term, truth_term)));
      refused_by_kernel "a definition that is no equation" "new_basic_definition: the term is not an equation with a variable on the left"
        (fun () -> new_basic_definition base truth_term);
      let p = make_variable ("p", prop_type) in
      let predicate = make_abstraction (p, p) in
      let define type_name rep_name predicate () =
        new_basic_type_definition base ~type_name ~rep_name ~parameters:[] predicate in
      refused_by_kernel "an empty type definition name" "new_basic_type_definition: the type name is empty"
        (define "" "some_rep" predicate);
      refused_by_kernel "an empty representation name" "new_basic_type_definition: the representation name is empty"
        (define "some" "" predicate);
      refused_by_kernel "a defined type name already taken" "new_basic_type_definition: type prop is already declared"
        (define "prop" "some_rep" predicate);
      refused_by_kernel "a representation name already taken" "new_basic_type_definition: constant T is already declared"
        (define "some" "T" predicate);
      refused_by_kernel "a type carved out by a proposition" "new_basic_type_definition: the term is not a predicate"
        (define "some" "some_rep" truth_term);
      refused_by_kernel "a type carved out by a function into another type"
        "new_basic_type_definition: the term is not a predicate" (define "some" "some_rep" (make_abstraction (xa, xa)));
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let a = make_variable ("a", alpha) and b = make_variable ("b", beta) in
      let pair_predicate = make_abstraction (a, make_exists (b, make_equation (b, b))) in
      let with_parameters parameters () =
        new_basic_type_definition base ~type_name:"some" ~rep_name:"some_rep" ~parameters pair_predicate in
      refused_by_kernel "a parameter that is not a type variable"
        "new_basic_type_definition: a parameter is not a type variable" (with_parameters [ alpha; prop_type ]);
      refused_by_kernel "a repeated parameter" "new_basic_type_definition: a parameter is listed more than once"
        (with_parameters [ alpha; beta; alpha ]);
      refused_by_kernel "a missing parameter"
        "new_basic_type_definition: the parameters are not exactly the predicate's type variables"
        (with_parameters [ alpha ]);
      refused_by_kernel "an extra parameter"
        "new_basic_type_definition: the parameters are not exactly the predicate's type variables"
        (with_parameters [ alpha; beta; make_type_variable "γ" ]);
      let declared, _ = with_parameters [ beta; alpha ] () in
      let instance = make_type declared ("some", [ prop_type; alpha_type ]) in
      check "the declared parameter order is the constructor's argument order"
        (type_equal (type_of (make_constant declared ("some_rep", [ (prop_type, to_type_variable beta); (alpha_type, to_type_variable alpha) ])))
           (make_function_type (instance, alpha_type))));
  run "list utilities of the trusted base" (fun () ->
      let module Util = Graded_trusted.Util in
      let show_ints l = "[" ^ String.concat "; " (List.map string_of_int l) ^ "]" in
      let compare = Int.compare in
      check "subset of sorted sets" (Util.subset ~compare [ 1; 2 ] [ 1; 2; 3 ]);
      check "the empty set is a subset" (Util.subset ~compare [] []);
      check "a missing element is not a subset" (not (Util.subset ~compare [ 1; 4 ] [ 1; 2 ]));
      check "a missing last element is not a subset" (not (Util.subset ~compare [ 1; 3 ] [ 1; 2 ]));
      (* Off its precondition the answer may be false but is never wrongly
         true: no unsorted pair of lists over a small range makes it so. *)
      let lists = List.concat_map (fun a -> List.concat_map (fun b -> [ [ a; b ]; [ a ]; [ a; b; a ] ]) [ 0; 1; 2 ]) [ 0; 1; 2 ] in
      List.iter (fun l1 -> List.iter (fun l2 ->
          if Util.subset ~compare l1 l2 then
            let shown list = "[" ^ String.concat "; " (List.map string_of_int list) ^ "]" in
            check ("a true answer holds on " ^ shown l1 ^ " and " ^ shown l2) (List.for_all (fun x -> List.mem x l2) l1)) ([] :: lists)) lists;
      check "strictly sorted" (Util.strictly_sorted ~compare [ 1; 2; 5 ] && Util.strictly_sorted ~compare []);
      check "a duplicate is not strictly sorted" (not (Util.strictly_sorted ~compare [ 1; 1 ]));
      let substitution = [ (10, "a"); (20, "b"); (30, "b") ] in
      check_eq "replacement_for finds the first binding" ~show:string_of_int 20
        (Util.replacement_for ~equal:String.equal (String.make 1 'b') substitution 0);
      check_eq "replacement_for defaults" ~show:string_of_int 0 (Util.replacement_for ~equal:String.equal "c" substitution 0);
      check_eq "merge_uniq" ~show:show_ints [ 1; 2; 3; 5; 6 ] (Util.merge_uniq ~compare:Int.compare [ 1; 3; 5 ] [ 2; 3; 6 ]);
      (* Over its precondition, every pair of sorted duplicate-free subsets of
         a five-element range, merging is set union. *)
      let subsets = List.init 32 (fun bits -> List.filter (fun i -> bits land (1 lsl i) <> 0) [ 0; 1; 2; 3; 4 ]) in
      List.iter (fun a -> List.iter (fun b ->
          check_eq ("merge_uniq " ^ show_ints a ^ " " ^ show_ints b) ~show:show_ints
            (List.sort_uniq compare (a @ b)) (Util.merge_uniq ~compare:Int.compare a b)) subsets) subsets;
      check_eq "merge_uniq does not repair an input with duplicates" ~show:show_ints [ 1; 1; 2 ]
        (Util.merge_uniq ~compare:Int.compare [ 1; 1 ] [ 2 ]);
      let left = [ 1; 3; 5 ] in
      check "merge_uniq returns an input containing the other" (Util.merge_uniq ~compare left [ 3 ] == left));
  run "alpha_compare, substitute and instantiate against a nameless reference" (fun () ->
      let open Random_terms in
      let state = random_state [| 2026; 9; 22 |] in
      let sample () = term state (1 + Random.State.int state 4) (pick state [ prop_type; fun_ty alpha prop_type ]) in
      let terms = List.init 400 (fun _ -> sample ()) in
      let variants = List.map (rebind state) terms in
      let pool = Array.of_list (terms @ variants) in
      let from_pool () = pool.(Random.State.int state (Array.length pool)) in
      let counterexamples = ref [] in
      let law name instance holds =
        if not holds then counterexamples := (name ^ ": " ^ String.concat " , " (List.map show instance)) :: !counterexamples in
      let sign n = compare n 0 in
      let equivalent = ref 0 and distinct = ref 0 in
      let pairs = List.combine terms variants @ List.map (fun t -> t, from_pool ()) terms in
      List.iter (fun (a, b) ->
          if alpha_equivalent a b then incr equivalent else incr distinct;
          law "alpha_compare identifies exactly the alpha-equivalent terms" [ a; b ]
            ((alpha_compare a b = 0) = alpha_equivalent a b);
          law "alpha_equal identifies exactly the alpha-equivalent terms" [ a; b ]
            (alpha_equal a b = alpha_equivalent a b);
          law "alpha_compare is antisymmetric" [ a; b ] (sign (alpha_compare a b) = - sign (alpha_compare b a)))
        pairs;
      check "the sample has alpha-equivalent pairs" (!equivalent > 200);
      check "the sample has inequivalent pairs" (!distinct > 200);
      List.iter (fun (a, a') ->
          for _ = 1 to 10 do
            let b = from_pool () and c = from_pool () in
            law "alpha_compare is total" [ a; b ] (alpha_compare a b <= 0 || alpha_compare b a <= 0);
            law "alpha_compare is transitive" [ a; b; c ]
              (not (alpha_compare a b <= 0 && alpha_compare b c <= 0) || alpha_compare a c <= 0);
            law "alpha_compare respects alpha-equivalence" [ a; a'; b ]
              (not (alpha_equivalent a a') || sign (alpha_compare a b) = sign (alpha_compare a' b))
          done)
        (List.combine terms variants);
      let captures = ref 0 in
      List.iter (fun tm ->
          let targets = match free_variables tm with [] -> [ make_variable (pick state names, prop_type) ] | vs -> vs in
          let chosen = List.sort_uniq term_compare (List.init (1 + Random.State.int state 2) (fun _ -> pick state targets)) in
          let theta = List.map (fun v -> term state 2 (type_of v), to_variable v) chosen in
          let expected = nameless_subst theta tm in
          if not (nameless_equal (nameless (naive_subst theta tm)) expected) then incr captures;
          law "substitute agrees with nameless substitution" (tm :: List.concat_map (fun (t, v) -> [ t; (var_term v) ]) theta)
            (nameless_equal (nameless (substitute theta tm)) expected))
        (Array.to_list pool);
      check "the sample exercises capture" (!captures > 20);
      let alpha_variable = to_type_variable alpha in
      let instantiations = [ [ (prop_type, alpha_variable) ]; [ (fun_ty alpha prop_type, alpha_variable) ]; [ (make_type_variable "β", alpha_variable) ] ] in
      let type_captures = ref 0 in
      List.iter (fun tm ->
          List.iter (fun theta ->
              let expected = nameless_inst theta tm in
              if not (nameless_equal (nameless (naive_inst theta tm)) expected) then incr type_captures;
              let result = instantiate theta tm in
              law "instantiate agrees with nameless type instantiation" [ tm; result ] (nameless_equal (nameless result) expected);
              law "instantiate instantiates the free variables" [ tm; result ]
                (List.equal term_equal (List.sort_uniq term_compare (free_variables result))
                   (List.sort_uniq term_compare (List.map (fun v -> naive_inst theta v) (free_variables tm)))))
            instantiations)
        (Array.to_list pool);
      check "the sample exercises capture by instantiation" (!type_captures > 20);
      List.iter (fun tm ->
          law "free_variables agrees with a tree-walking reference" [ tm ] (terms_equal (free_variables tm) (reference_frees [ tm ])))
        (Array.to_list pool);
      List.iter (fun (a, b) ->
          law "free_variables_of_list agrees with a tree-walking reference" [ a; b ] (terms_equal (free_variables_of_list [ a; b ]) (reference_frees [ a; b ])))
        (List.combine terms variants);
      (* Contexts and free-variable sets are kept as sets: listed, they are
         the sorted lists without duplicates they were, and the set
         operations the rules perform agree with the list operations. *)
      let sorted vs = List.sort_uniq term_compare vs in
      List.iter (fun tm ->
          law "free_set is the sorted reference" [ tm ] (terms_equal (free_set tm) (sorted (reference_frees [ tm ]))))
        (Array.to_list pool);
      (* Without a context, reflexivity, beta and assume take the term's own
         free variables, and derive what they derive when handed them. *)
      let same omitted given =
        terms_equal (context omitted) (context given) && alpha_equal (conclusion omitted) (conclusion given)
        && List.equal alpha_equal (hypotheses omitted) (hypotheses given) && World.equal (grade omitted) (grade given) in
      List.iter (fun tm ->
          law "reflexivity without a context is over the term's free variables" [ tm ]
            (same (reflexivity tm) (reflexivity ~context:(Context.of_terms (free_set tm)) tm)
             && terms_equal (context (reflexivity tm)) (sorted (reference_frees [ tm ])));
          let v = make_variable ("v", type_of tm) in
          let redex = make_application (make_abstraction (v, tm), v) in
          law "beta without a context is over the redex's free variables" [ redex ]
            (same (beta redex) (beta ~context:(Context.of_terms (free_set redex)) redex));
          if type_equal (type_of tm) prop_type then
            law "assume without a context is over the proposition's free variables" [ tm ]
              (same (assume tm) (assume ~context:(Context.of_terms (free_set tm)) tm)))
        (Array.to_list pool);
      List.iter (fun (a, b) ->
          let vs = reference_frees [ a ] @ reference_frees [ b ] in
          List.iter (fun v -> List.iter (fun w ->
              law "term_compare on variables is zero exactly when term_equal holds" [ v; w ] ((term_compare v w = 0) = term_equal v w);
              law "term_hash agrees on equal variables" [ v; w ] (not (term_equal v w) || term_hash v = term_hash w)) vs) vs;
          let th = reflexivity ~context:(Context.of_terms (free_set a)) a in
          law "a context lists as given" [ a ] (terms_equal (context th) (free_set a));
          let weakened = instantiate_variables ~context:(Context.of_terms (sorted (free_set a @ free_set b))) [] th in
          law "a weakened context is the union" [ a; b ] (terms_equal (context weakened) (sorted (free_set a @ free_set b)));
          match free_set a with
          | [] -> ()
          | v :: _ ->
              let replacement = term state 2 (type_of v) in
              let theta = [ (replacement, to_variable v) ] in
              let least = sorted (List.filter (fun w -> not (term_equal v w)) (free_set a) @ free_set replacement) in
              let given = instantiate_variables ~context:(Context.of_terms least) theta th and omitted = instantiate_variables theta th in
              law "an instantiation without a context takes the least one" [ a; replacement ]
                (terms_equal (context omitted) least && terms_equal (context given) least);
              law "an instantiation without a context derives the same theorem" [ a; replacement ]
                (alpha_equal (conclusion omitted) (conclusion given) && World.equal (grade omitted) (grade given)
                 && List.equal alpha_equal (hypotheses omitted) (hypotheses given));
              law "the least context is refused where it is too small" [ a; replacement ]
                (match least with
                 | [] -> true
                 | _ :: rest -> (
                     match instantiate_variables ~context:(Context.of_terms rest) theta th with
                     | _ -> false
                     | exception Kernel.Refused {reason = message; _} ->
                         message = "instantiate_variables: a replacement has a free variable outside the new context"
                         || (String.starts_with ~prefix:"instantiate_variables: the context variable " message
                             && String.ends_with ~suffix:" is neither replaced nor kept in the new context" message))))
        (List.combine terms (List.rev variants));
      check_eq "no counterexamples" ~show:(String.concat "\n    ") [] (List.rev !counterexamples));
  run "binder-heavy and shared terms cost work linear in their distinct nodes" (fun () ->
      let open Random_terms in
      (* [linear name ~per_node size f] requires [f] to finish within
         [per_node] work units for each of the [size] levels of its term.
         The budget stops an exponential traversal, so a regression fails
         here rather than hanging.  The terms are fresh, so no cached
         free-variable set lowers the cost measured. *)
      let linear name ~per_node size f =
        check name (match Work_budget.with_limit ~steps:(per_node * size) ~poll:ignore f with
            | _ -> true
            | exception Work_budget.Exhausted -> false) in
      let yv = make_variable ("y", prop_type) and xa = make_variable ("x", alpha) in
      let rec nested binder body depth = if depth = 0 then body else make_abstraction (binder, nested binder body (depth - 1)) in
      (* λy. λy. … λy. x, each binder capturing the replacement y for x. *)
      let theta = [ (yv, to_variable x) ] in
      check "nested capture renames correctly"
        (nameless_equal (nameless (substitute theta (nested yv x 12))) (nameless_subst theta (nested yv x 12)));
      let deep = nested yv x 1000 in
      linear "nested capture costs linear work" ~per_node:10 1000 (fun () -> substitute theta deep);
      (* λx:α. … λx:α. x:prop: instantiating α by prop makes every binder
         capture the free x. *)
      let tyin = [ (prop_type, to_type_variable alpha) ] in
      check "nested instantiation renames correctly"
        (nameless_equal (nameless (instantiate tyin (nested xa x 12))) (nameless_inst tyin (nested xa x 12)));
      let deep = nested xa x 1000 in
      linear "nested instantiation costs linear work" ~per_node:10 1000 (fun () -> instantiate tyin deep);
      (* f (λa_k:α. F) (λb_k:α. F) over a shared F: no two variables have
         equal instances, but F is reached under 2^k sets of binders. *)
      let f = make_variable ("f", fun_ty (fun_ty alpha prop_type) (fun_ty (fun_ty alpha prop_type) prop_type)) in
      let named prefix k = make_variable (prefix ^ string_of_int k, alpha) in
      let rec binders k =
        if k = 0 then make_application (make_variable ("p", fun_ty alpha prop_type), make_variable ("c", alpha))
        else let e = binders (k - 1) in make_application (make_application (f, make_abstraction (named "a" k, e)), make_abstraction (named "b" k, e)) in
      check "shared instantiation is correct" (nameless_equal (nameless (instantiate tyin (binders 6))) (nameless_inst tyin (binders 6)));
      let large = binders 60 in
      linear "shared instantiation costs linear work" ~per_node:20 60 (fun () -> instantiate tyin large);
      (* g (λz. E) (λw. E) x_k over a shared E: each binder drops the
         replacement for x_k, so the substitutions reaching the shared E by
         its two paths are equal but built separately. *)
      let g = make_variable ("g", fun_ty (fun_ty prop_type prop_type) (fun_ty (fun_ty prop_type prop_type) (fun_ty prop_type prop_type))) in
      let z = make_variable ("z", prop_type) and w = make_variable ("w", prop_type) in
      let variable i = make_variable ("x" ^ string_of_int i, prop_type) in
      let rec shared k =
        if k = 0 then variable 0
        else let e = shared (k - 1) in make_application (make_application (make_application (g, make_abstraction (z, e)), make_abstraction (w, e)), variable k) in
      let theta k = List.init (k + 1) (fun i -> make_variable ("u" ^ string_of_int i, prop_type), to_variable (variable i)) in
      check "shared substitution is correct" (nameless_equal (nameless (substitute (theta 6) (shared 6))) (nameless_subst (theta 6) (shared 6)));
      let large = shared 60 and replacements = theta 60 in
      linear "shared substitution costs linear work" ~per_node:40 60 (fun () -> substitute replacements large);
      (* h (λa_k. G) (λb_k. G) over a shared G, which is reached under 2^k
         sets of bound variables. *)
      let h = make_variable ("h", fun_ty (fun_ty prop_type prop_type) (fun_ty (fun_ty prop_type prop_type) prop_type)) in
      let named prefix k = make_variable (prefix ^ string_of_int k, prop_type) in
      let rec bound k =
        if k = 0 then make_application (make_application (h, make_abstraction (x, named "a" 1)), make_abstraction (y, named "b" 1))
        else let e = bound (k - 1) in make_application (make_application (h, make_abstraction (named "a" k, e)), make_abstraction (named "b" k, e)) in
      check "shared free variables are ordered" (terms_equal (free_variables (bound 5)) (reference_frees [ bound 5 ]));
      let large = bound 60 in
      linear "shared free variables cost linear work" ~per_node:30 60 (fun () -> free_variables large);
      (* k (k (… c c) (… c c)) …, each level a shared E applied twice, built
         twice apart: the copies share no node with each other, and E is
         reached by 2^k paths through each. *)
      let k = make_variable ("k", fun_ty prop_type (fun_ty prop_type prop_type)) in
      let rec doubled base n = if n = 0 then base else let e = doubled base (n - 1) in make_applications (k, [ e; e ]) in
      let first = doubled x 60 and second = doubled x 60 and other = doubled y 60 in
      linear "copies built apart are equal at linear work" ~per_node:20 60 (fun () ->
          if not (alpha_equal first second) then failwith "copies of one term are unequal");
      linear "copies built apart from different leaves differ at linear work" ~per_node:20 60 (fun () ->
          if alpha_equal first other then failwith "copies of different terms are equal");
      linear "copies built apart are ordered equal at linear work" ~per_node:20 60 (fun () ->
          if alpha_compare first second <> 0 then failwith "copies of one term are ordered apart");
      linear "copies built apart from different leaves are ordered at linear work" ~per_node:20 60 (fun () ->
          if alpha_compare first other = 0 || alpha_compare first other <> - alpha_compare other first then
            failwith "copies of different terms are not ordered");
      (* The hypotheses of two theorems are joined by alpha_compare: copies of
         one hypothesis built apart are one hypothesis, found at linear work. *)
      let joined = ref None and discharged = ref None in
      linear "hypotheses built apart are joined at linear work" ~per_node:60 60 (fun () ->
          joined := Some (transitivity (assume (make_equation (first, first))) (assume (make_equation (second, second)))));
      check "copies of one hypothesis are joined as one"
        (match !joined with Some theorem -> List.length (hypotheses theorem) = 1 | None -> false);
      linear "hypotheses built apart are discharged at linear work" ~per_node:60 60 (fun () ->
          discharged := Some (deduction_antisymmetry (assume first) (assume second)));
      check "a copy of a conclusion discharges its hypothesis"
        (match !discharged with Some theorem -> hypotheses theorem = [] | None -> false));
  run "sharing a theorem re-presents the same judgement over one node per structure" (fun () ->
      let open Random_terms in
      let state = random_state [| 2026; 11; 15 |] in
      (* A copy of a term built apart: every node made afresh. *)
      let rec copy_type ty = match ty with
        | Type_variable name -> make_type_variable name
        | Type_application (symbol, args, _) -> apply_type symbol (List.map copy_type args) in
      let rec copy tm = match tm with
        | Variable v -> make_variable (v.var_name, copy_type v.var_ty)
        | Constant (_, _) -> tm
        | Application (f, x, _) -> make_application (copy f, copy x)
        | Abstraction (v, body, _) -> make_abstraction (copy (var_term v), copy body) in
      let same_judgement left right =
        let context, hypotheses, conclusion, grade = destruct_theorem left
        and context', hypotheses', conclusion', grade' = destruct_theorem right in
        terms_equal context context' && terms_equal hypotheses hypotheses' && term_equal conclusion conclusion'
        && World.equal grade grade' && axiom_dependencies left = axiom_dependencies right in
      for _ = 1 to 200 do
        let propositions = List.init 3 (fun _ -> term state (1 + Random.State.int state 4) prop_type) in
        let theorem propositions =
          List.fold_left (fun theorem proposition ->
              let assumed = assume proposition in
              deduction_antisymmetry (deduction_antisymmetry theorem assumed) assumed)
            (assume (List.hd propositions)) (List.tl propositions) in
        let original = theorem propositions and apart = theorem (List.map copy propositions) in
        let shared = share original and shared_apart = share apart in
        check "sharing keeps the judgement, its hypotheses in order" (same_judgement original shared);
        check "theorems built apart share their conclusion and hypotheses"
          (conclusion shared == conclusion shared_apart
           && List.for_all2 ( == ) (hypotheses shared) (hypotheses shared_apart));
        check "a shared theorem is shared already" (share shared == shared);
        check "a shared term is the shared theorem's"
          (share_term (copy (conclusion original)) == conclusion shared)
      done;
      check "an instantiated shared theorem is an instance of the original"
        (let th = assume (term state 3 prop_type) in
         let instantiate theorem = instantiate_type_variables [ (prop_type, to_type_variable alpha) ] theorem in
         same_judgement (instantiate th) (instantiate (share th))));
  run "a compound type carries its summary, whatever way it is built" (fun () ->
      let before = Environment.signature environment in
      Environment.declare environment (fun signature -> empty_type signature ("Duo", 2), ());
      let signature = Environment.signature environment in
      let duo a b = make_type signature ("Duo", [ a; b ]) in
      let alpha = make_type_variable "α" in
      (* Duo prop (Duo prop … (Duo prop prop)) with 400 components: every
         suffix has the same first few hundred nodes. *)
      let rec tuple n = if n = 1 then prop_type else duo prop_type (tuple (n - 1)) in
      let rest = tuple 399 in
      let built = duo prop_type rest in
      let substituted = substitute_types [ (rest, to_type_variable alpha) ] (duo prop_type alpha) in
      check "the two constructions are different values" (built != substituted);
      check "the two constructions are equal" (type_equal built substituted && type_compare built substituted = 0);
      check "they hash alike" (term_hash (make_variable ("v", built)) = term_hash (make_variable ("v", substituted)));
      check "they have one support"
        (World.equal (type_support built) (type_support substituted) && World.equal (type_support built) World.intuitionistic);
      check "they have one certificate"
        (Signature.admits_type signature built && Signature.admits_type signature substituted
         && not (Signature.admits_type before built) && not (Signature.admits_type before substituted));
      check "a suffix differs from the whole" (not (type_equal rest built)
                                               && term_hash (make_variable ("v", rest)) <> term_hash (make_variable ("v", built)));
      (* Building syntax over fresh instances of the long type reads the
         summaries its parts carry and walks none of them: a walk would
         charge a step for each of its 800 nodes. *)
      check "fresh instances of a long type cost no walk"
        (match Work_budget.with_limit ~steps:20 ~poll:ignore (fun () ->
             let longer = substitute_types [ (built, to_type_variable alpha) ] (duo prop_type alpha) in
             let v = make_variable ("v", longer) and w = make_variable ("w", substitute_types [ (built, to_type_variable alpha) ] (duo prop_type alpha)) in
             let f = make_variable ("f", make_function_type (longer, prop_type)) in
             ignore (make_application (f, w));
             ignore (make_equation (v, w)))
         with
         | () -> true
         | exception Work_budget.Exhausted -> false));
  (* A string is a list nested in its last argument, and a character a
     numeral nested likewise: a hash adding an argument's hash into its
     application's would hash them by the multiset of their elements, so
     that every permutation of a string, and every character with as many
     of each bit, collided. *)
  run "term hashes tell apart permutations of a list and numerals of one bit count" (fun () ->
      let unary name = make_variable (name, make_function_type (prop_type, prop_type)) in
      let cons = make_variable ("cons", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let nil = make_variable ("nil", prop_type) in
      let list elements = List.fold_right (fun element rest -> make_application (make_application (cons, element), rest)) elements nil in
      let rec permutations = function
        | [] -> [ [] ]
        | elements -> List.concat_map (fun element ->
            List.map (List.cons element) (permutations (List.filter (( != ) element) elements))) elements in
      let distinct hashes = List.length (List.sort_uniq Int.compare hashes) in
      let strings = List.map list (permutations (List.init 6 (fun index -> make_variable (Printf.sprintf "c%d" index, prop_type)))) in
      check_eq "the 720 permutations of six elements hash apart" ~show:string_of_int 720
        (distinct (List.map term_hash strings));
      let bit0 = unary "bit0" and bit1 = unary "bit1" and zero = make_variable ("zero", prop_type) in
      let numeral code = List.fold_left (fun rest bit ->
          make_application ((if code land (1 lsl bit) = 0 then bit0 else bit1), rest)) zero (List.init 8 Fun.id) in
      check_eq "the 256 eight-bit numerals hash apart" ~show:string_of_int 256
        (distinct (List.map (fun code -> term_hash (numeral code)) (List.init 256 Fun.id)));
      check "hashes are non-negative" (List.for_all (fun term -> term_hash term >= 0) strings);
      (* Equal terms built apart, directly or by substituting a tail into
         a pattern, hash alike. *)
      let elements = List.init 40 (fun index -> numeral (index * 37 mod 256)) in
      let tail = make_variable ("tail", prop_type) in
      let pattern = make_application (make_application (cons, List.hd elements), tail) in
      let substituted = substitute [ (list (List.tl elements), to_variable tail) ] pattern in
      let built = list elements in
      check "the constructions are different values" (built != substituted && built != list elements);
      check "equal terms built apart hash alike"
        (term_equal built substituted && term_hash built = term_hash substituted && term_hash built = term_hash (list elements)));
  run "a rule handed a context reflects its entries' dependencies" (fun () ->
      ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("u0", prop_type), truth_term))));
      let u0 = make_constant (Environment.signature environment) ("u0", []) in
      ignore (Environment.declare environment (fun signature ->
          new_basic_type_definition signature ~type_name:"ut" ~rep_name:"ut_rep" ~parameters:[] (make_abstraction (x, make_equation (x, u0)))));
      let ut = make_type (Environment.signature environment) ("ut", []) in
      (* Entries whose types carry a classical support and one defined from
         a World.intuitionistic constant, beside terms that carry neither: the
         theorem's grade must reach the entry's support and its certificate
         must name the entry's type, which the initial signature lacks. *)
      List.iter (fun (what, ty, support) ->
          let z = make_variable ("z", ty) in
          let reflects rule th =
            check (rule ^ " over an entry of " ^ what ^ " joins its support") (World.leq support (grade th));
            check (rule ^ " over an entry of " ^ what ^ " certifies its type") (not (Signature.admits Signature.initial th)) in
          let xx = make_application (make_abstraction (x, x), x) in
          reflects "reflexivity" (reflexivity ~context:(Context.of_terms [ z ]) truth_term);
          reflects "beta" (beta ~context:(Context.of_terms [ x; z ]) xx);
          reflects "assume" (assume ~context:(Context.of_terms [ z ]) truth_term);
          reflects "instantiate_variables without replacements" (instantiate_variables ~context:(Context.of_terms [ z ]) [] (reflexivity ~context:(Context.of_terms []) truth_term));
          reflects "instantiate_variables" (instantiate_variables ~context:(Context.of_terms [ y; z ]) [ (y, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) x));
          (* A context that is physically the free-variable set of a term,
             but of none of the terms the rule is given, is still folded. *)
          let g = make_variable ("g", make_function_type (prop_type, make_function_type (ty, prop_type))) in
          let other = free_set (make_application (make_application (g, y), z)) in
          reflects "instantiate_variables over another term's free variables"
            (instantiate_variables ~context:(Context.of_terms other) [ (y, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) x));
          reflects "reflexivity over another term's free variables" (reflexivity ~context:(Context.of_terms other) y);
          (* A context that is the free-variable set of the term itself is
             covered by the term's own certificate and support. *)
          let own = make_application (make_application (g, y), z) in
          reflects "reflexivity over the term's own free variables" (reflexivity ~context:(Context.of_terms (free_set own)) own);
          reflects "assume over the term's own free variables" (assume ~context:(Context.of_terms (free_set own)) own);
          reflects "instantiate_variables over a replacement's free variables"
            (instantiate_variables ~context:(Context.of_terms (free_set own)) [ (own, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) x));
          (* Without a context, the least one: the entries kept from the
             premise, and the free variables of the replacements. *)
          reflects "instantiate_variables keeping an entry without a context"
            (instantiate_variables [ (y, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x; z ]) x));
          reflects "instantiate_variables over a replacement's free variables without a context"
            (instantiate_variables [ (own, to_variable x) ] (reflexivity ~context:(Context.of_terms [ x ]) x));
          reflects "reflexivity without a context" (reflexivity own);
          reflects "assume without a context" (assume own);
          reflects "beta without a context" (beta (make_application (make_abstraction (x, own), x))))
        [ ("a classical type", ct, classical); ("a type defined from a constant", ut, World.intuitionistic) ]);
  finish ()
