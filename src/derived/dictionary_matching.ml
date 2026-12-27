(** Matching modulo class dictionaries; see the interface.  Nothing here
    is trusted. *)

[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic
open Matching

(** {1 Dictionaries}

    A class-generic law reaches its operations through a dictionary, as in
    [add (plus_of d) x y], while a concrete term names the instance's own
    operation, [add plus_nat x y].  The two agree only through the equations
    the instances supply, such as [plus_of monoid_nat = plus_nat].
    Matching may use such an equation backwards, taking [plus_nat] for
    [plus_of d] with [d] the dictionary [monoid_nat]: that is what lets a
    generic law be used at an instance.

    An instance with a context supplies its equations for every dictionary
    of the context, [∀c. plus_of (monoid_word c) = plus_word c], and reading
    one backwards instantiates it: the right side is matched against the
    term, which fixes [c] to the dictionary the term carries, a closed one
    or a variable of the goal, and the left side is then the dictionary a
    law's variable stands for. *)

module Stamps = Set.Make (Int)
module Stamp_table = Map.Make (Int)

(* The stamp sets and the equation index are read on every matching miss
   and every node of the coherence walk, where the lists they mirror grew
   with the library. *)
type dictionaries = {
  operations : constant symbol list;
  operation_stamps : Stamps.t;
  equations : thm list;
  equations_by_operation : thm list Stamp_table.t;  (** each operation's equations, in {!field-equations}' order *)
  premises : thm list Deferred.t;
  (** the equations with free variables: a context's coherence premises.
      A theory's record is shared by the domains that check proofs against
      it, so the scan is deferred domain-safely rather than by [lazy], which
      raises [Lazy.Undefined] in a domain forcing it while another is. *)
  coercions : term list;
  coercion_stamps : Stamps.t;
  classes : type_constructor symbol list;  (** the class constructors the coercions lead into or out of *)
  class_stamps : Stamps.t;
  coherence : thm list;
  resolver : (scope:(string * simple_type) list -> simple_type -> term option) option;
  unfoldings : (string -> thm list) option;
  target_variables : term list Lazy.t;  (** free parameters of the active complete matching target *)
}

let no_dictionaries =
  { operations = []; operation_stamps = Stamps.empty; equations = []; equations_by_operation = Stamp_table.empty;
    premises = Deferred.settled [];
    coercions = []; coercion_stamps = Stamps.empty; classes = []; class_stamps = Stamps.empty; coherence = [];
    resolver = None; unfoldings = None; target_variables = Lazy.from_val [] }

let is_operation dictionaries tm =
  match tm with Constant (s, _) -> Stamps.mem s.stamp dictionaries.operation_stamps | Variable _ | Application _ | Abstraction _ -> false

let is_coercion dictionaries tm =
  match tm with
  | Constant (s, _) -> Stamps.mem s.stamp dictionaries.coercion_stamps
  | Variable _ | Application _ | Abstraction _ -> false

(** The stamp a recorded equation is filed under: the operation or coercion
    its left side applies. *)
let equation_head th =
  match strip_forall (conclusion th) with
  | _, body when is_equation body -> (
      match left_side body with
      | Application (Constant (s, _), _, _) -> Some s.stamp
      | Variable _ | Constant _ | Application _ | Abstraction _ -> None)
  | _ -> None

let index_equations equations =
  List.fold_left (fun index th ->
      match equation_head th with
      | Some stamp -> Stamp_table.update stamp (fun filed -> Some (th :: Option.value ~default:[] filed)) index
      | None -> index)
    Stamp_table.empty (List.rev equations)

(* A theory's equations are closed and its records are shared by every
   proof, on whichever domain checks it, so the scan for premises is made at
   most once per record, by the first domain to ask, and only where
   canonicalisation asks for it. *)
let with_equation_index dictionaries equations equations_by_operation =
  { dictionaries with equations; equations_by_operation;
                      premises = Deferred.defer (fun () ->
                          List.filter (fun th -> free_variables (conclusion th) <> []) equations) }

let with_equations dictionaries equations =
  with_equation_index dictionaries equations (index_equations equations)

(* Appending equations changes only the buckets of the operations they
   concern. The existing equations precede the new ones in each bucket. *)
let append_equations dictionaries added =
  let equations_by_operation =
    Stamp_table.union (fun _ before after -> Some (before @ after))
      dictionaries.equations_by_operation (index_equations added) in
  with_equation_index dictionaries (dictionaries.equations @ added) equations_by_operation

let symbol_stamps symbols = Stamps.of_list (List.map (fun s -> s.stamp) symbols)

let with_coercions dictionaries coercions =
  { dictionaries with coercions;
                      coercion_stamps = symbol_stamps (List.filter_map (function Constant (s, _) -> Some s | Variable _ | Application _ | Abstraction _ -> None) coercions) }

(** The classes the coercions lead into or out of, added to [classes]. *)
let add_classes classes coercions =
  List.fold_left (fun classes c ->
      match destruct_function_type (type_of c) with
      | Type_application (d, _, _), Type_application (e, _, _) ->
          List.fold_left (fun classes s -> if List.exists (symbol_equal s) classes then classes else s :: classes)
            classes [ d; e ]
      | (Type_variable _ | Type_application _), _ -> classes) classes coercions

(** A dictionary term as the superclass coercions applied to a root, the
    coercions listed from the root outwards. *)
let chain dictionaries tm =
  let rec down tm route =
    match tm with
    | Application (f, x, _) when is_coercion dictionaries f -> down x (f :: route)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> (tm, route) in
  down tm []

(** The class constructor of a dictionary type, when a coercion leads into
    or out of it: a class no coercion touches has no diamond to resolve. *)
let class_of dictionaries ty =
  match ty with
  | Type_application (s, [ _ ], _) when Stamps.mem s.stamp dictionaries.class_stamps -> Some s
  | Type_variable _ | Type_application _ -> None

let is_dictionary dictionaries tm = Option.is_some (class_of dictionaries (type_of tm))

let has_classes dictionaries = not (List.is_empty dictionaries.classes)

(** Whether a theorem holds outright: no hypotheses, context or free
    variables. *)
let closed th = List.is_empty (hypotheses th) && List.is_empty (context th) && List.is_empty (free_variables (conclusion th))

(** An equation [∀d. p d = q d] between two coercion routes from one
    dictionary: a class's coherence law. *)
let coherence_equation dictionaries th =
  closed th
  && match strip_forall (conclusion th) with
     | [ d ], body when is_equation body ->
         let l, r = destruct_equation body in
         let lroot, lroute = chain dictionaries l and rroot, rroute = chain dictionaries r in
         not (List.is_empty lroute) && not (List.is_empty rroute) && term_equal lroot d && term_equal rroot d
     | _ -> false

(** An equation [p a = q b] between coercion routes from two dictionary
    variables: a coherence premise of a statement constrained by a sort,
    under which the sort's dictionaries agree on a shared ancestor, as the
    parents of a class do by its coherence laws. It holds where it is
    assumed, and is read like an instance's equation there. Where one of
    the sort's classes is an ancestor of another, as a theorem that asks
    for a complete ordered field in a context fixing a linearly ordered one
    has them, the canonical route [q] is empty: the premise [p a = b] says
    the stronger dictionary's projection is the weaker one. *)
let local_coherence dictionaries th =
  is_equation (conclusion th)
  && let l, r = destruct_equation (conclusion th) in
  let lroot, lroute = chain dictionaries l and rroot, _ = chain dictionaries r in
  lroute <> [] && is_variable lroot && is_variable rroot && not (term_equal lroot rroot)

(** An equation [op a = t] that reduces an operation: unconditional and
    closed, of an operation applied to one argument, and possibly
    universally quantified over the dictionaries of an instance's context,
    as [∀d. plus_of (additive_monoid_word d) = plus_word d] is.  Each
    variable occurs in the argument, so that reading [op a] against a term
    fixes every variable of [t].  A superclass of an instance may need less
    of the context than the instance does, as series in finitely many
    variables are a semiring over a semiring of coefficients, and an
    additive monoid over its additive monoid whatever their variables: the
    equation for that superclass then leaves some variables out of [t].  A
    coherence law is quantified over a dictionary too, and is kept apart.
    So is a coherence premise, which holds only where it is assumed. *)
let dictionary_equation dictionaries th =
  local_coherence dictionaries th ||
  closed th
  && (match strip_forall (conclusion th) with
      | vars, body when is_equation body -> (
          match destruct_equation body with
          | Application (f, argument, _), _ ->
              is_operation dictionaries f
              && List.for_all (fun v -> is_free_in v argument) vars
              && not (coherence_equation dictionaries th)
          | (Variable _ | Constant _ | Abstraction _), _ -> false)
      | _ -> false)

(** Whether a recorded equation can be read backwards, [t] against a term
    fixing every variable of [a]: each variable occurs in [t] too. *)
let invertible th =
  let vars, body = strip_forall (conclusion th) in
  let r = right_side body in
  List.for_all (fun v -> is_free_in v r) vars

let add_operations dictionaries symbols =
  let fresh s = not (Stamps.mem s.stamp dictionaries.operation_stamps) in
  match List.filter fresh symbols with
  | [] -> dictionaries
  | added ->
      { dictionaries with operations = dictionaries.operations @ added;
                          operation_stamps = Stamps.union dictionaries.operation_stamps (symbol_stamps added) }

let operations dictionaries = dictionaries.operations

let add_coercions dictionaries constants =
  let fresh c = not (List.exists (term_equal c) dictionaries.coercions) in
  let constants = List.filter fresh constants in
  let classes = add_classes dictionaries.classes constants in
  add_operations
    (with_coercions { dictionaries with classes; class_stamps = symbol_stamps classes } (dictionaries.coercions @ constants))
    (List.filter_map (function Constant (s, _) -> Some s | Variable _ | Application _ | Abstraction _ -> None) constants)

let add_equations dictionaries ths =
  let known recorded th = List.exists (fun e -> compare_thm e th = 0) recorded in
  let equations = List.filter (fun th -> dictionary_equation dictionaries th && not (known dictionaries.equations th)) ths
  and coherence = List.filter (fun th -> coherence_equation dictionaries th && not (known dictionaries.coherence th)) ths in
  (* Most theorems add neither, and the record stays physically the one
     its caches are keyed on. *)
  match equations, coherence with
  | [], [] -> dictionaries
  | equations, coherence ->
      let dictionaries = if List.is_empty equations then dictionaries else append_equations dictionaries equations in
      if List.is_empty coherence then dictionaries else { dictionaries with coherence = dictionaries.coherence @ coherence }

let records dictionaries th =
  let known recorded = List.exists (fun e -> compare_thm e th = 0) recorded in
  (dictionary_equation dictionaries th && not (known dictionaries.equations))
  || (coherence_equation dictionaries th && not (known dictionaries.coherence))

let remove_equations dictionaries ths =
  let kept recorded = List.filter (fun e -> not (List.exists (fun th -> alpha_equal (conclusion th) (conclusion e)) ths)) recorded in
  { (with_equations dictionaries (kept dictionaries.equations)) with coherence = kept dictionaries.coherence }

module Theorems = Set.Make (struct type t = thm let compare = compare_thm end)

(* Theorems by physical identity, hashed by the identity of their
   conclusions' nodes. *)
module Met = Hashtbl.Make (struct type t = thm let equal = ( == ) let hash th = node_hash (conclusion th) end)
module Terms = Set.Make (struct type t = term let compare = term_compare end)

(* Every operation and coercion is gathered first, so that the equations of
   each import are read against all of them; each is kept at its first
   registration, and each set is searched in logarithmic time rather than
   along the list joined so far. A list met before, physically, adds
   nothing, as the records of theories that declare no class share their
   imports' lists, and is passed over; and a list the join adds nothing to
   is kept physically, with what was computed from it. *)
let join_dictionaries = function
  | [] -> no_dictionaries
  | first :: rest ->
      let unseen seen list = not (List.is_empty list) && not (List.memq list !seen) && (seen := list :: !seen; true) in
      let lists part from = let seen = ref from in List.filter (unseen seen) (List.map part rest) in
      let extended known added = match added with [] -> known | added -> known @ added in
      let fresh_by key known items =
        List.filter (fun item -> let k = key item in
                      not (Hashtbl.mem known k) && (Hashtbl.replace known k (); true)) items in
      let stamps = Hashtbl.create 64 in
      List.iter (fun s -> Hashtbl.replace stamps s.stamp ()) first.operations;
      let coercions = ref (Terms.of_list first.coercions) in
      let new_coercions = List.concat_map (List.filter (fun c ->
          not (Terms.mem c !coercions) && (coercions := Terms.add c !coercions; true)))
          (lists (fun d -> d.coercions) [first.coercions]) in
      let classes = add_classes first.classes new_coercions in
      let operations = extended first.operations
          (fresh_by (fun s -> s.stamp) stamps
             (List.concat (lists (fun d -> d.operations) [first.operations])
              @ List.filter_map (function Constant (s, _) -> Some s | Variable _ | Application _ | Abstraction _ -> None)
                  new_coercions)) in
      let stamps_of list known recorded = if list == known then recorded else symbol_stamps list in
      let merged = { first with operations; operation_stamps = stamps_of operations first.operations first.operation_stamps;
                                classes; class_stamps = stamps_of classes first.classes first.class_stamps } in
      let merged = if List.is_empty new_coercions then merged else with_coercions merged (first.coercions @ new_coercions) in
      let equations = ref (Theorems.of_list first.equations) and coherence = ref (Theorems.of_list first.coherence) in
      (* A theorem met before was settled then, as [classify] reads only
         [merged]: one met before physically, as the hidden theories'
         records repeat their imports' equations, is passed over at the
         cost of a hash, before an equal one is searched for. *)
      let candidates = let seen = ref [] in
        List.concat_map (fun d -> List.concat (List.filter (unseen seen) [d.equations; d.coherence])) rest in
      let added known recorded classify =
        let met = Met.create 256 in
        List.iter (fun th -> Met.replace met th ()) recorded;
        List.filter (fun th ->
            not (Met.mem met th) && (Met.replace met th (); true)
            && not (Theorems.mem th !known) && classify merged th
            && (known := Theorems.add th !known; true)) candidates
        |> extended recorded in
      let equations = added equations first.equations dictionary_equation in
      { (if equations == first.equations then merged else with_equations merged equations) with
        coherence = added coherence first.coherence coherence_equation;
        resolver = List.find_map (fun d -> d.resolver) (first :: rest);
        unfoldings = List.find_map (fun d -> d.unfoldings) (first :: rest) }

(* The last few joins of two records on this domain: a theory's successive
   states join their own simplifier's and reasoner's records with the same
   hidden theories' again and again, and a join reads every equation of
   both. The records key ephemerons, so the cache keeps neither alive. *)
let recent_joins = Domain.DLS.new_key (fun () -> [])

let recent_join_capacity = 4

(* The last join of other than two records on this domain, with them. *)
let last_join = Domain.DLS.new_key (fun () -> None)

let merge_dictionaries = function
  | [first; second] as both -> (
      let recent = Domain.DLS.get recent_joins in
      match List.find_map (fun entry -> Ephemeron.K2.query entry first second) recent with
      | Some joined -> joined
      | None ->
          let joined = join_dictionaries both in
          Domain.DLS.set recent_joins
            (List.filteri (fun index _ -> index < recent_join_capacity) (Ephemeron.K2.make first second joined :: recent));
          joined)
  | dictionaries -> (
      (* A theory's simpset and rule set hold records of one join, which
         the hidden theories' are joined for each of in turn. *)
      match Domain.DLS.get last_join with
      | Some (records, joined) when List.equal ( == ) records dictionaries -> joined
      | Some _ | None ->
          let joined = join_dictionaries dictionaries in
          Domain.DLS.set last_join (Some (dictionaries, joined));
          joined)

let same_dictionaries left right =
  left == right
  || (List.equal symbol_equal left.operations right.operations && List.equal ( == ) left.equations right.equations
      && List.equal ( == ) left.coercions right.coercions && List.equal symbol_equal left.classes right.classes
      && List.equal ( == ) left.coherence right.coherence && Option.equal ( == ) left.resolver right.resolver
      && Option.equal ( == ) left.unfoldings right.unfoldings)

let difference_dictionaries left right =
  with_equations left (if left == right then [] else Context_merge.difference ~compare:compare_thm left.equations right.equations)

let with_resolver dictionaries resolve = { dictionaries with resolver = Some resolve }

let with_unfoldings dictionaries unfold = { dictionaries with unfoldings = Some unfold }

(** The two sides of a recorded equation [∀ds. op a = t]. *)
let equation_sides th = destruct_equation (snd (strip_forall (conclusion th)))

(* The superclass equations of the instance heading [x] whose left side
   applies [f], by the front end's lookup. *)
let superclass_equations dictionaries f x =
  match dictionaries.unfoldings with
  | None -> []
  | Some unfold ->
  match f, fst (strip_applications x) with
  | Constant (f, _), Constant (instance, _) ->
      List.filter (fun th ->
          match strip_applications (fst (equation_sides th)) with
          | Constant (head, _), [ _ ] -> symbol_equal head f
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false
          | exception Refusal.Refused _ -> false) (unfold instance.name)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> []

let instance_equations dictionaries tm =
  match dictionaries.unfoldings with
  | None -> []
  | Some _ ->
      (* Each node once, charged, so that a shared subterm is searched once. *)
      let found = ref [] in
      Term_nodes.visit (function
          | Application (f, x, _) ->
              List.iter (fun th -> if not (List.memq th !found) then found := th :: !found)
                (superclass_equations dictionaries f x)
          | Abstraction _ | Variable _ | Constant _ -> ()) [tm];
      List.rev !found

let resolve_dictionary dictionaries ~scope ty =
  match dictionaries.resolver with
  | None -> None
  | Some resolve -> (
      match resolve ~scope ty with
      | Some _ as result -> result
      | None ->
          let missing = List.filter_map (fun v ->
              let name, ty = destruct_variable v in
              if List.exists (fun (other, other_ty) -> name = other && type_equal ty other_ty) scope then None
              else Some (name, ty)) (Lazy.force dictionaries.target_variables) in
          if List.is_empty missing then None else resolve ~scope:(scope @ missing) ty)

let dictionary_equations dictionaries = dictionaries.equations

(** Some route of superclass coercions from one class to another, shortest
    first; which one does not matter, as coherence makes them all equal. *)
let coercion_route ?(step = ignore) dictionaries ~from ~into =
  let edge c = match destruct_function_type (type_of c) with
    | Type_application (d, _, _), Type_application (e, _, _) -> Some (d, e, c)
    | (Type_variable _ | Type_application _), _ -> None in
  let edges = List.filter_map edge dictionaries.coercions in
  let rec search visited = function
    | [] -> None
    | (at, route) :: _ when symbol_equal at into -> Some (List.rev route)
    | (at, route) :: rest ->
        step ();
        let next = List.filter_map (fun (d, e, c) ->
            if symbol_equal d at && not (List.exists (symbol_equal e) visited) then Some (e, c :: route) else None) edges in
        search (List.map fst next @ visited) (rest @ next) in
  search [ from ] [ (from, []) ]

(** A superclass coercion applied to a dictionary, at its type. *)
let coerce c argument =
  let domain, _ = destruct_function_type (type_of c) in
  make_application (instantiate (type_match domain (type_of argument) []) c, argument)

(** The roots of the dictionaries of a term that are free in it, each once,
    in the order they occur: a root applying an instance to dictionaries of
    its context contributes those too. *)
let dictionary_roots ~step dictionaries tm =
  let free = free_variables tm in
  let roots = ref [] in
  let visited = Term_nodes.create 32 in
  let rec visit tm =
    step ();
    if Term_nodes.mem visited tm then ()
    else begin
    Term_nodes.add visited tm ();
    if is_dictionary dictionaries tm then begin
      let root, _ = chain dictionaries tm in
      if List.for_all (fun v -> term_member v free) (free_variables root) && not (List.exists (alpha_equal root) !roots) then
        roots := root :: !roots;
      match root with Application (f, x, _) -> visit f; visit x | Variable _ | Constant _ | Abstraction _ -> ()
    end
    else match tm with
      | Application (f, x, _) -> visit f; visit x
      | Abstraction (_, body, _) -> visit body
      | Variable _ | Constant _ -> ()
    end in
  visit tm;
  List.rev !roots

type roots = term list

let roots ?control ?(scope = []) dictionaries pattern =
  let control = Search_control.resolve control in
  let own = dictionary_roots ~step:(fun () -> Search_control.step control) dictionaries pattern in
  own @ List.filter (fun v -> is_dictionary dictionaries v && not (List.exists (alpha_equal v) own)) scope

let no_roots roots = List.is_empty roots

(** The roots of [pattern]'s dictionaries that stand where [target] has a
    dictionary over [variable], read by walking the two terms together as
    far as they have the same shape. *)
let aligned_roots ~step dictionaries ~pattern ~target variable =
  let found = ref [] in
  let rec walk pattern target =
    step ();
    if is_dictionary dictionaries target && is_dictionary dictionaries pattern then begin
      if term_member variable (free_variables target) then
        let root, _ = chain dictionaries pattern in
        if not (List.exists (alpha_equal root) !found) then found := root :: !found
    end
    else match pattern, target with
      | Application (f, x, _), Application (g, y, _) -> walk f g; walk x y
      | Abstraction (_, body, _), Abstraction (_, body', _) -> walk body body'
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> () in
  walk pattern target;
  !found

let settlements ?control ?aligned dictionaries ~fixed ~flexible roots =
  let control = Search_control.resolve control in
  let step () = Search_control.step control in
  let class_of_type ty = match ty with Type_application (s, [ _ ], _) -> Some s | Type_variable _ | Type_application _ -> None in
  (* An instance resolves a class at any carrier it is declared at, so a
     root of the pattern at another carrier than the one the variable
     stands for would settle it at that carrier: [h (x ⋅ y) = h x ⋅ h y],
     for [h] from ℕ, has a root at ℕ, and a semiring law met there would
     take the semiring at ℕ although its own dictionaries stand where the
     pattern has those of [h]'s range.  Where the pattern and the target
     are aligned, an instance is consulted only at the roots the pattern
     has where the target has a dictionary over the variable; a variable
     the alignment does not reach may be settled at any root. *)
  let instance_roots variable =
    match aligned with
    | None -> None
    | Some (pattern, target) ->
        match aligned_roots ~step dictionaries ~pattern ~target variable with
        | [] -> None
        | found -> Some found in
  (* A root whose class has no route of coercions to the variable's may
     still give its dictionary through an instance with a context, as a
     complete ordered field [c] is Archimedean by the instance [i c]: the
     variable's class is resolved at the root's carrier, with the root's
     free dictionaries in scope, as {!Rules} settles a rule's dictionary
     from a goal's. *)
  let through_instance variable root =
    match type_of variable, type_of root with
    | (Type_application (_, [ carrier ], _) as ty), Type_application (_, [ carrier' ], _) ->
        let ty = match carrier with
          | Type_variable _ when not (List.exists (type_equal carrier) fixed) ->
              substitute_types [ (carrier', to_type_variable carrier) ] ty
          | Type_variable _ | Type_application _ -> ty in
        resolve_dictionary dictionaries ~scope:(List.map destruct_variable (free_variables root)) ty
    | (Type_variable _ | Type_application _), _ -> None in
  let options variable =
    let instance_roots = lazy (instance_roots variable) in
    let admits root = match Lazy.force instance_roots with
      | None -> true
      | Some found -> List.exists (alpha_equal root) found in
    (* Several roots may give one value: an instance at a concrete carrier
       resolves the variable's class to the same dictionary from each of
       the carrier's roots, [zero_real], [plus_real] and [times_real]
       alike.  Each value is a choice once, or the combinations of a rule
       with several dictionaries multiply by the number of roots each. *)
    List.fold_left (fun chosen root ->
        step ();
        let value = match class_of_type (type_of variable), class_of_type (type_of root) with
          | Some into, Some from -> (
              match coercion_route ~step dictionaries ~from ~into with
              | Some route -> Some (List.fold_left (fun d c -> coerce c d) root route)
              | None when admits root -> through_instance variable root
              | None -> None)
          | _ -> None in
        match value with
        | Some value when not (List.exists (fun (_, known) -> alpha_equal known value) chosen) -> (variable, value) :: chosen
        | Some _ | None -> chosen) [] roots
    |> List.rev in
  let flexible = List.filter (is_dictionary dictionaries) flexible in
  let extend partial (variable, value) =
    Seq.filter_map (fun (chosen, tyi) ->
        step ();
        match match_type (type_of variable) (type_of value) tyi with
        | tyi when List.for_all (fun (ty, v) ->
              let v = (v : type_variable :> simple_type) in
              type_equal ty v || not (List.exists (type_equal v) fixed)) tyi ->
            Some ((variable, value) :: chosen, tyi)
        | _ -> None
        | exception Match_miss _ -> None) partial in
  let combined = List.fold_left (fun partial variable ->
      match options variable with
      | [] -> partial
      | choices -> Seq.flat_map (fun choice -> extend partial choice) (List.to_seq choices)) (Seq.return ([], [])) flexible in
  if List.is_empty flexible then Seq.empty
  else Seq.filter_map (fun (chosen, tyi) ->
      if List.is_empty chosen then None
      else Some (List.rev_map (fun (variable, value) -> (value, to_variable (instantiate tyi variable))) chosen, tyi)) combined

(** The canonical route of a chain of coercions over [root]: the chain one
    step above the root is made canonical first, and then at most one
    coherence law of the root's class, the one whose left side is that
    step followed by the parent's canonical route, gives the root's own. *)
let rec canonical_route dictionaries root route whole =
  match route with
  | [] -> None
  | _ :: rest ->
      (* [whole] is the chain of [route] over [root] as it stands, so each
         level above the root is one of its subterms and nothing is rebuilt
         unless a law fires. *)
      let rec level tm k = if k = 0 then tm else level (operand tm) (k - 1) in
      let above = level whole (List.length rest) in
      let settled = canonical_route dictionaries above rest whole in
      let current = match settled with Some th -> right_side (conclusion th) | None -> whole in
      (* The law's left side at [root] is compared with [current] without
         building anything: only the one law that applies is instantiated.
         Instantiating every law of the class at every chain, or even
         building each law's left side at [root], dominated the cost of
         rewriting class-generic terms. *)
      let applies law =
        match as_forall (conclusion law) with
        | Some (d, body) ->
            let rec instance pat tm tyi = match pat, tm with
              | Variable _, _ when term_equal pat d -> if alpha_equal tm root then tyi else raise Exit
              | Constant (n, ty), Constant (n', ty') when symbol_equal n n' -> type_match ty ty' tyi
              | Application (f, x, _), Application (g, y, _) -> instance x y (instance f g tyi)
              | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> raise Exit in
            (match instance (left_side body) current (type_match (type_of d) (type_of root) []) with
             | _ -> true
             | exception (Exit | Refusal.Refused _) -> false)
        | None -> false in
      let step = List.find_map (fun law ->
          if not (applies law) then None
          else match specialise_matching root law with
            | th when alpha_equal (left_side (conclusion th)) current -> Some th
            | _ -> None
            | exception Refusal.Refused _ -> None) dictionaries.coherence in
      match settled, step with
      | None, None -> None
      | Some th, None | None, Some th -> Some th
      | Some th, Some th' -> Some (transitivity th th')

(** The results of {!canonical_route}, per domain, for the coherence laws
    and coercions last consulted: a chain's canonical route is determined
    by the laws and by which of its applications {!chain} reads as
    coercions, so each theorem is built once per chain. A coercion can be
    added without a new law, so both are compared. The same few chains
    recur in every rule instance, and every instance's walk used to
    instantiate their laws again. *)
type route_cache = { mutable laws : thm list; mutable coercions : term list; routes : thm option Term_table.t }

let route_cache_capacity = 4096

let route_cache = Domain.DLS.new_key (fun () -> { laws = []; coercions = []; routes = Term_table.create 256 })

let () = Domain_cache.register (fun () ->
    Domain.DLS.set recent_joins [];
    Domain.DLS.set last_join None;
    let cache = Domain.DLS.get route_cache in
    cache.laws <- [];
    cache.coercions <- [];
    Term_table.reset cache.routes)

let cached_route dictionaries root route whole =
  let cache = Domain.DLS.get route_cache in
  if cache.laws != dictionaries.coherence || cache.coercions != dictionaries.coercions then begin
    cache.laws <- dictionaries.coherence;
    cache.coercions <- dictionaries.coercions;
    Term_table.reset cache.routes
  end;
  (* A route is built from the coherence laws alone, so it is charged to no
     proof, whichever first wants it ({!Work_budget.uncharged}). *)
  match Term_table.find_opt cache.routes whole with
  | Some result -> result
  | None ->
      let result = Work_budget.uncharged (fun () -> canonical_route dictionaries root route whole) in
      if Term_table.length cache.routes >= route_cache_capacity then Term_table.reset cache.routes;
      Term_table.add cache.routes whole result;
      result

(** [⊢ c (… s …) = c (… r …)] for the lowest subterm [s] of a chain of
    coercions that a recorded coherence premise [s = r] of the context
    states: the premise leads from one of the sort's dictionaries to the
    route the elaborator writes. Such premises are the only recorded
    equations with free variables ({!dictionary_equation}). *)
let local_step dictionaries tm =
  match Deferred.force dictionaries.premises with
  | [] -> None
  | premises ->
      let _, route = chain dictionaries tm in
      let n = List.length route in
      let rec level t k = if k = 0 then t else level (operand t) (k - 1) in
      let rec from j = function
        | [] -> None
        | _ :: above ->
            let here = level tm (n - j) in
            match List.find_opt (fun th -> alpha_equal (left_side (conclusion th)) here) premises with
            | Some th -> Some (List.fold_left (fun th c -> apply_to_term c th) th above)
            | None -> from (j + 1) above in
      from 1 route

(* Premises of three or more dictionaries could lead round in a circle; a
   chain is rewritten by at most this many in a row. *)
let local_steps = 8

(** [None] for a term whose dictionaries are all canonical already, so that
    a term with nothing to do costs no inference. A subterm shared within
    the term is walked once for each fuel it is met with, its result kept
    in [memo], and each node walked charges the work budget a step: a term
    whose tree is exponentially larger than its graph, such as a doubling
    [x + x] nested many times, costs the size of its graph, and a walk of a
    large term is bounded and observes cancellation as any work does. *)
let rec canonical_walk ~memo ?(fuel = local_steps) ~settled dictionaries tm =
  if List.exists (fun s -> s == tm) settled then None
  else
    let known = Option.value ~default:[] (Term_nodes.find_opt memo tm) in
    match List.assoc_opt fuel known with
    | Some result -> result
    | None ->
        Work_budget.step ();
        let result = canonical_node ~memo ~fuel ~settled dictionaries tm in
        Term_nodes.replace memo tm ((fuel, result) :: known);
        result

and canonical_node ~memo ~fuel ~settled dictionaries tm =
  match tm with
  | Application (f, _, _) when is_coercion dictionaries f ->
      let root, route = chain dictionaries tm in
      let lifted = Option.map (fun th ->
          List.fold_left (fun th c -> apply_to_term c th) th route) (canonical_walk ~memo ~settled dictionaries root) in
      let current = match lifted with Some th -> right_side (conclusion th) | None -> tm in
      let root', route' = chain dictionaries current in
      let by_laws = match lifted, cached_route dictionaries root' route' current with
        | None, None -> None
        | Some th, None | None, Some th -> Some th
        | Some th, Some th' -> Some (transitivity th th') in
      (* Then the context's coherence premises, which hold only in this
         proof and so stay out of the route cache: the chain they lead to
         is made canonical in turn. *)
      if fuel = 0 then by_laws
      else
        let settled_term = match by_laws with Some th -> right_side (conclusion th) | None -> tm in
        (match local_step dictionaries settled_term with
         | None -> by_laws
         | Some step ->
             let step = match by_laws with Some th -> transitivity th step | None -> step in
             match canonical_walk ~memo ~fuel:(fuel - 1) ~settled dictionaries (right_side (conclusion step)) with
             | None -> Some step
             | Some th -> Some (transitivity step th))
  | Application (f, x, _) -> (
      match canonical_walk ~memo ~fuel ~settled dictionaries f, canonical_walk ~memo ~fuel ~settled dictionaries x with
      | None, None -> None
      | l, r -> Some (application_congruence (Option.value l ~default:(reflexive f)) (Option.value r ~default:(reflexive x))))
  | Abstraction (v, body, _) -> Option.map (abstraction_congruence (var_term v)) (canonical_walk ~memo ~fuel ~settled dictionaries body)
  | Variable _ | Constant _ -> None

let canonical_dictionaries ?(settled = []) dictionaries tm =
  if List.is_empty dictionaries.coherence then None
  else canonical_walk ~memo:(Term_nodes.create 32) ~settled dictionaries tm

let canonical_dictionaries_conversion ?settled dictionaries tm =
  match canonical_dictionaries ?settled dictionaries tm with Some th -> th | None -> reflexive tm

(** A dictionary with each superclass coercion of an instance's dictionary
    replaced by the instance it is, by the instances' recorded equations,
    innermost first: [ℤ]'s order reached through its ordered ring and
    through its own instance is then the same term, and so is the zero of
    series over a ring [r] reached through their ring, [ring_series r], and
    through their own instance at the coefficients' zero.  Only a decision is
    wanted here; a match that uses it is inverted, and its callers prove the
    agreement by normalising both sides. *)
type grounding_frame =
  | Ground_function of term * term * Term_set.t
  | Ground_argument of term * term * Term_set.t
  | Ground_body of term * term * Term_set.t
  | Ground_rewrite of term

let grounded_routes dictionaries tm =
  let memo = Term_nodes.create 32 in
  let remaining = ref Search_control.default.max_steps in
  let step () =
    Work_budget.step ();
    if !remaining = 0 then Search_control.exceeded "dictionary grounding work budget exhausted";
    decr remaining in
  let rec visit tm seen stack =
    step ();
    if Term_set.mem tm seen then Search_control.exceeded "dictionary grounding cycle";
    match Term_nodes.find_opt memo tm with
    | Some result -> deliver result stack
    | None ->
        let seen = Term_set.add tm seen in
        match tm with
        | Application (f, x, _) -> visit f Term_set.empty (Ground_function (tm, x, seen) :: stack)
        | Abstraction (v, body, _) -> visit body Term_set.empty (Ground_body (tm, var_term v, seen) :: stack)
        | Variable _ | Constant _ -> reduce tm seen tm stack
  and reduce original seen tm stack =
    match tm with
    | Application (Constant (coercion, _) as f, x, _) ->
        let rec match_side env pat target state = structural_match match_side [] env pat target state in
        let recorded = if is_coercion dictionaries f
          then Option.value ~default:[] (Stamp_table.find_opt coercion.stamp dictionaries.equations_by_operation) else [] in
        (* An instance's own superclass equation, where none recorded
           reduces the coercion. *)
        let own () = superclass_equations dictionaries f x in
        let reduced equations = List.find_map (fun th ->
             step ();
             let left, right = equation_sides th in
             match match_side [] left tm ([], []) with
             | tmi, tyi -> Some (substitute (instantiate_variables_of tyi tmi) (instantiate tyi right))
             | exception Match_miss _ -> None) equations in
        (match (match reduced recorded with None -> reduced (own ()) | found -> found) with
         | Some right when not (alpha_equal right tm) -> visit right seen (Ground_rewrite original :: stack)
         | _ -> finish original tm stack)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> finish original tm stack
  and finish original result stack =
    Term_nodes.add memo original result;
    deliver result stack
  and deliver result = function
    | [] -> result
    | Ground_function (original, x, seen) :: stack ->
        visit x Term_set.empty (Ground_argument (original, result, seen) :: stack)
    | Ground_argument (original, f', seen) :: stack ->
        (match original with
         | Application (f, x, _) -> reduce original seen (if f' == f && result == x then original else make_application (f', result)) stack
         | Variable _ | Constant _ | Abstraction _ ->
             Internal_error.violated "a dictionary grounding frame lost its application")
    | Ground_body (original, variable, seen) :: stack ->
        (match original with
         | Abstraction (_, body, _) -> reduce original seen (if result == body then original else make_abstraction (variable, result)) stack
         | Variable _ | Constant _ | Application _ ->
             Internal_error.violated "a dictionary grounding frame lost its abstraction")
    | Ground_rewrite original :: stack -> finish original result stack in
  visit tm Term_set.empty []

(** {!grounded_routes} with the routes then made canonical: an instance's
    equation projects the dictionaries of its context along the routes its
    declaration wrote, which need not be the elaborator's. *)
let grounded dictionaries tm =
  let tm = grounded_routes dictionaries tm in
  match canonical_dictionaries dictionaries tm with
  | Some th -> right_side (conclusion th)
  | None -> tm

(** The dictionaries of a type that the recorded equations without
    variables mention: an equation with variables leaves its context open,
    and no dictionary of the type is chosen from it. *)
let dictionary_instances dictionaries ty =
  List.fold_left (fun found th ->
      match conclusion th with
      | eq when is_equation eq && closed th -> (
          match left_side eq with
          | Application (_, argument, _) -> (
              match type_match_opt (type_of argument) ty [] with
              | Some tyi ->
                  let argument = instantiate tyi argument in
                  if List.exists (alpha_equal argument) found then found else found @ [ argument ]
              | None -> found)
          | Variable _ | Constant _ | Abstraction _ -> found)
      | _ -> found)
    [] dictionaries.equations

(** The dictionaries of a type that the instances with a context give over
    [root]: an equation [∀cs. op (i cs) = t] at the type, each dictionary
    [c] of the context taken to be [root] coerced to its class.  A complete
    ordered field [c] is Archimedean by the instance [i c], and a law of
    Archimedean fields meets a term over [c] at that dictionary. *)
let context_instances dictionaries ty root =
  let class_of_type ty = match ty with Type_application (s, [ _ ], _) -> Some s | Type_variable _ | Type_application _ -> None in
  let scope = List.map destruct_variable (free_variables root) in
  let over v =
    let projected = match class_of_type (type_of v), class_of_type (type_of root) with
    | Some into, Some from ->
        Option.bind (coercion_route dictionaries ~from ~into) (fun route ->
            let value = List.fold_left (fun d c -> coerce c d) root route in
            match type_match_opt (type_of v) (type_of value) [] with
            | Some tyi when List.for_all (fun (ty, w) -> type_equal ty (w : type_variable :> simple_type)) tyi -> Some value
            | Some _ -> None
            | None -> None)
    | _ -> None in
    (* An instance over a constructed carrier may require a dictionary of
       its scalar component. Resolve that context from the root's free
       dictionaries too. The caller checks the resulting projection by
       the recorded instance equations before accepting the match. *)
    match projected with
    | Some _ -> projected
    | None -> resolve_dictionary dictionaries ~scope (type_of v) in
  List.fold_left (fun found th ->
      match strip_forall (conclusion th) with
      | [], _ -> found
      | vars, body when is_equation body -> (
          match left_side body with
          | Application (_, argument, _) -> (
              match type_match_opt (type_of argument) ty [] with
              | Some tyi -> (
                  let vars = List.map (instantiate tyi) vars in
                  let values = List.map over vars in
                  if List.exists Option.is_none values then found
                  else
                    let argument = substitute (List.map2 (fun value v -> (Option.get value, to_variable v)) values vars) (instantiate tyi argument) in
                    if List.exists (alpha_equal argument) found then found else found @ [ argument ])
              | None -> found)
          | Variable _ | Constant _ | Abstraction _ -> found)
      | _ -> found)
    [] dictionaries.equations

(** Match two dictionaries of one class up to coherence: every route of
    superclass coercions from a dictionary to an ancestor denotes the same
    dictionary, by the coherence laws of the classes along the way, so two
    dictionaries of a class agree once their roots do.  A pattern rooted at
    a matchable variable takes that variable to be the target's root
    coerced to the variable's class.  [inverted] records that the answer is
    equal to the target only once both routes are made canonical. *)
let by_coherence dictionaries lconsts inverted go env pat tm (tmi, tyi) failure =
  match class_of dictionaries (type_of tm) with
  | None -> raise failure
  | Some _ ->
      let proot, proute = chain dictionaries pat and troot, troute = chain dictionaries tm in
      if List.is_empty proute && List.is_empty troute && not (is_variable proot) then raise failure;
      let tyi = try match_type (type_of pat) (type_of tm) tyi with Match_miss _ -> raise failure in
      let matchable = is_variable proot && Option.is_none (assoc_term proot env) && not (term_member proot lconsts) in
      (* A pattern none of whose variables matching may instantiate meets a
         target with the same instances, whatever variables of the context
         either is built on, as [ring_a] is. *)
      let rigid = List.for_all (fun v -> term_member v lconsts) (free_variables pat) in
      let result =
        if not matchable then
          try if List.is_empty proute && List.is_empty troute then raise failure else go env proot troot (tmi, tyi)
          with Match_miss _ when rigid && alpha_equal (grounded dictionaries pat) (grounded dictionaries tm) -> (tmi, tyi)
        else
          match replacement tmi proot with
          | Some bound ->
              let matched = substitute [ (bound, to_variable (instantiate tyi proot)) ] (instantiate tyi pat) in
              (* The variable may have been bound to an instance with a
                 context, an Archimedean field's dictionary [i c] over a
                 complete ordered field [c], whose projections reach the
                 target's root [c] by the instance's equations. *)
              let known = free_variables tm in
              if alpha_equal (fst (chain dictionaries bound)) troot
                 || (List.for_all (fun v -> term_member v known || term_member v (Lazy.force dictionaries.target_variables)) (free_variables matched)
                     && alpha_equal (grounded dictionaries matched) (grounded dictionaries tm))
              then (tmi, tyi) else raise failure
          | None when List.is_empty proute && List.is_empty troute -> raise failure
          | None -> (
              (* Bound here rather than by matching again, which would come
                 back to this very fallback on a failure. *)
              let class_of_type ty = match ty with Type_application (s, [ _ ], _) -> Some s | Type_variable _ | Type_application _ -> None in
              match class_of_type (type_of troot), class_of_type (type_of proot) with
              | Some from, Some into -> (
                  match coercion_route dictionaries ~from ~into with
                  | Some route ->
                      let value = List.fold_left (fun d c -> coerce c d) troot route in
                      let bound_targets = List.map snd env in
                      if List.exists (fun v -> term_member v bound_targets) (free_variables value) then raise failure;
                      let tyi = try match_type (type_of proot) (type_of value) tyi with Match_miss _ -> raise failure in
                      ((value, to_variable proot) :: tmi, tyi)
                  | None ->
                      (* A closed operation dictionary need not retain the
                         stronger dictionary from which the law projects it,
                         and a dictionary over a root of a class with no
                         route to the law's reaches it through an instance
                         with a context instead, as a complete ordered field
                         is Archimedean. Recover that instance only when its
                         projection agrees by the recorded instance
                         equations. *)
                      let ty = substitute_types tyi (type_of proot) in
                      let locally_closed = List.is_empty (free_variables tm) in
                      let closed = locally_closed && List.is_empty (Lazy.force dictionaries.target_variables) in
                      let bound_targets = List.map snd env in
                      let rec choose = function
                        | [] -> raise failure
                        | value :: rest ->
                            let replacement = substitute [ (value, to_variable (instantiate tyi proot)) ] (instantiate tyi pat) in
                            if (if closed then List.is_empty (free_variables value)
                                else not (List.exists (fun v -> term_member v bound_targets) (free_variables value)))
                               && alpha_equal (grounded dictionaries replacement) (grounded dictionaries tm)
                            then ((value, to_variable proot) :: tmi, tyi)
                            else choose rest in
                      if locally_closed then
                        (try choose (dictionary_instances dictionaries ty)
                         with Match_miss _ when not closed -> choose (context_instances dictionaries ty troot))
                      else choose (context_instances dictionaries ty troot))
              | _ -> raise failure) in
      inverted := true;
      result

(** Read an instance equation's right side against an operation. Its
    context may require a stronger class than the operation itself, and the
    goal may require a stronger class again. Match those scalar dictionaries
    through superclass coherence, and an operation of the right side that
    still differs from the target by the recorded equations backwards in
    turn.  An instance that provides a class the instance's context does not
    extend, as [additive_monoid α ⇒ additive_semigroup α] does, states the
    provided class's operations through the context's, and a goal at a type
    whose monoid comes from an instance with a context names only that
    instance's addition: the semigroup law's addition reaches it through the
    provided instance's equation and then the monoid instance's, both read
    backwards.  Every such inversion reads a subterm of the target, and
    [visiting] holds the operations already being inverted at each, so the
    search ends. *)
let rec coherent_match ~visiting dictionaries pat tm =
  let inverted = ref false in
  let rec go env pat tm state =
    try structural_match go [] env pat tm state
    with Match_miss _ as failure -> (
      try by_coherence dictionaries [] inverted go env pat tm state failure
      with Match_miss _ -> (
        match pat with
        | Application (f, p, _) when is_operation dictionaries f ->
            let fresh (f', t) = match f, f' with
              | Constant (s, _), Constant (s', _) -> not (symbol_equal s s' && alpha_equal t tm)
              | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> true in
            if not (List.for_all fresh visiting) then raise failure;
            let rec first = function
              | [] -> raise failure
              | argument :: rest -> (
                  match go env p argument state with
                  | result -> inverted := true; result
                  | exception Match_miss _ -> first rest) in
            first (invert ~visiting dictionaries f tm)
        | Variable _ | Constant _ | Application _ | Abstraction _ -> raise failure)) in
  let tmi, tyi = go [] pat tm ([], []) in
  let tmi = instantiate_variables_of tyi tmi in
  if not !inverted && not (eta_equal (substitute tmi (instantiate tyi pat)) tm) then
    miss "matching: the instantiated pattern differs from the target";
  (tmi, tyi)

(** The arguments [a] for which an equation says [f a = t], each at the
    instance of the equation's variables that takes it to [t]: the side [t']
    of an equation is read against [t], which is what fixes the dictionaries
    an instance with a context leaves to its variables.  [visiting] holds
    the inversions already under way, which the reading does not repeat. *)
and invert ?(visiting = []) dictionaries f t =
  match f with
  | Constant (s, _) when is_operation dictionaries f ->
      let visiting = (f, t) :: visiting in
      List.filter_map (fun th ->
          match equation_sides th with
          | Application (_, argument, _), r when not (closed th) ->
              (* A local equation's variables are fixed: it is read only
                 against its own right side. *)
              if alpha_equal r t then Some argument else None
          | Application (_, argument, _), r when invertible th -> (
              match coherent_match ~visiting dictionaries r t with
              | tmi, tyi -> Some (substitute tmi (instantiate tyi argument))
              | exception Match_miss _ -> None)
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None)
        (Option.value ~default:[] (Stamp_table.find_opt s.stamp dictionaries.equations_by_operation))
  | Variable _ | Constant _ | Application _ | Abstraction _ -> []

(** Match an application of an operation against a term by one of the
    dictionary equations, backwards, when matching it as it stands has
    failed.  [inverted] records that the answer is an equation away from
    the target. *)
let by_equation dictionaries inverted go env pat tm state failure =
  match pat with
  | Application (f, p, _) when not (List.is_empty dictionaries.equations) && is_operation dictionaries f ->
      let rec first = function
        | [] -> raise failure
        | argument :: rest -> (
            match go env p argument state with
            | result -> inverted := true; result
            | exception Match_miss _ -> first rest) in
      first (invert dictionaries f tm)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> raise failure

(** Match two dictionaries of a class that matching may not instantiate
    when they ground to the same dictionary, by the recorded equations and
    the instances' own: [super_preorder (super_order (super_linear_order
    decidable_order_nat))] meets [preorder_nat] where the theory declaring
    ℕ's linear order is not imported.  {!by_coherence} compares such
    dictionaries so where the classes have coherence laws. *)
let by_grounding dictionaries lconsts inverted pat tm (tmi, tyi) failure =
  if Option.is_none (class_of dictionaries (type_of tm))
     || not (List.for_all (fun v -> term_member v lconsts) (free_variables pat)) then raise failure;
  let tyi = try match_type (type_of pat) (type_of tm) tyi with Match_miss _ -> raise failure in
  if alpha_equal (grounded dictionaries (instantiate tyi pat)) (grounded dictionaries tm) then begin
    inverted := true;
    (tmi, tyi)
  end
  else raise failure

let by_dictionary dictionaries lconsts inverted go env pat tm state failure =
  try by_equation dictionaries inverted go env pat tm state failure
  with Match_miss _ ->
    (* A coherence attempt may miss where an instance's own superclass
       equation grounds a projection that the importing theory does not
       register. Exceptions raised by a handler do not try later handlers,
       so keep grounding as a fallback from coherence as well as equations. *)
    try
      if not (has_classes dictionaries) then raise failure;
      by_coherence dictionaries lconsts inverted go env pat tm state failure
    with Match_miss _ ->
      if Option.is_none dictionaries.unfoldings then raise failure;
      by_grounding dictionaries lconsts inverted pat tm state failure

(** The fallback through the dictionaries: an equation used backwards, or
    coherence. *)
let through dictionaries lconsts ~inverted go env pat tm state failure =
  by_dictionary dictionaries lconsts inverted go env pat tm state failure

(** An operation can omit an independent dictionary needed by its instance:
    a constructed carrier's zero may not need the index dictionary that its
    multiplication and semiring do. If the operation's own scope cannot
    resolve that context, use the free parameters of the complete matching
    target as well. Bound target variables are not added, and the coherence
    fallback still checks the resulting instance's grounded projection. *)
let with_target_scope dictionaries tm =
  if not (has_classes dictionaries) then dictionaries
  else { dictionaries with target_variables = lazy (free_variables tm) }

let term_match ?fixed ?(dictionaries = no_dictionaries) lconsts pat tm =
  let dictionaries = with_target_scope dictionaries tm in
  try first_order ?fixed ~fallback:(through dictionaries lconsts) lconsts pat tm
  with Match_miss message -> Refusal.refuse message

let term_match_opt ?fixed ?(dictionaries = no_dictionaries) lconsts pat tm =
  let dictionaries = with_target_scope dictionaries tm in
  try Some (first_order ?fixed ~fallback:(through dictionaries lconsts) lconsts pat tm) with Match_miss _ -> None

let higher_match ?fixed ?(dictionaries = no_dictionaries) lconsts pat tm =
  let dictionaries = with_target_scope dictionaries tm in
  try higher_order ?fixed ~fallback:(through dictionaries lconsts) lconsts pat tm
  with Match_miss message | Not_a_pattern message -> Refusal.refuse message

let higher_match_opt ?fixed ?(dictionaries = no_dictionaries) lconsts pat tm =
  let dictionaries = with_target_scope dictionaries tm in
  try Some (higher_order ?fixed ~fallback:(through dictionaries lconsts) lconsts pat tm)
  with Match_miss _ -> None | Not_a_pattern message -> Refusal.refuse message
