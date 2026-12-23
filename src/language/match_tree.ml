[@@@warning "+4"]

open Kernel
open Syntax

type source = Datatype of Datatype_registry.t | View of Codata_view.t

type interface = {
  source : source;
  constructors : term list;
  operator : string option;
  exhaustion : thm;
}

type tree = Leaf of int | Split of split | Test of split
and split = { scrutinee : term; interface : interface; branches : branch list }
and branch = { constructor : term; fields : term list; subtree : tree }

type leaf = {
  equation : int;
  arguments : term list;
  body : term;
  path : (term * var) list;
  guards : term list;
  variables : term list;
  presented : (term * var) list;
}

type literal = { condition : term; value : term; literal : term }

type t = {
  function_ : term;
  prefix : term list;
  columns : term list;
  names : string list;
  result : simple_type;
  tree : tree;
  leaves : leaf array;
  literals : literal list;
}

let literal_test compiled condition =
  List.find_opt (fun (test : literal) -> alpha_equal test.condition condition) compiled.literals

let type_hint ty =
  match ty with
  | Type_application (symbol, _, _) ->
      let base = Ident.basename (Ident.of_string symbol.name) in
      if base <> "" && match base.[0] with 'a' .. 'z' | 'A' .. 'Z' -> true | _ -> false then
        String.make 1 (Char.lowercase_ascii base.[0])
      else "x"
  | Type_variable _ -> "x"

(** A variable named apart from every one in [avoid] by its name alone, so that no statement shows two
    different variables alike. *)
let apart avoid name ty =
  let taken name = List.exists (fun v -> fst (destruct_variable v) = name) avoid in
  let rec go name = if taken name then go (name ^ "'") else name in
  make_variable (go name, ty)

let rec field_types count ty =
  if count = 0 then []
  else
    let domain, result = destruct_function_type ty in
    domain :: field_types (count - 1) result

let constructor_name term = fst (destruct_constant term)
let internal name = String.length name > 0 && name.[0] = '_'

let apply_path path term =
  List.fold_left (fun term (value, variable) -> substitute [ (value, variable) ] term) term path

(* The name a datatype declares for the [index]th field of [constructor], if
   it names its fields. *)
let declared_field (syntax : Syntax_context.t) constructor index =
  let name = constructor_name constructor in
  let state = syntax.datatypes in
  Option.bind (Datatype_registry.datatype_of_constructor_opt state (Ident.of_string name)) (fun datatype ->
      let key = List.find_map (fun (key, (known : Datatype_registry.t)) ->
          if type_equal known.ty datatype.Datatype_registry.ty then Some key else None) (Datatype_registry.datatypes state) in
      Option.bind (Option.bind key (Datatype_registry.field_names state)) (fun fields ->
          Option.bind (List.find_index (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name = name)
                         datatype.constructors) (fun position ->
              Option.bind (List.nth_opt fields.Datatype_registry.names position) (fun names ->
                  Option.map Ident.basename (Option.join (List.nth_opt names index))))))

(* A name without its trailing primes, unless nothing would be left. *)
let unprimed name =
  let rec bare name = if String.ends_with ~suffix:"'" name then bare (String.sub name 0 (String.length name - 1)) else name in
  match bare name with "" -> name | stripped -> stripped

let subscripts = [| "₀"; "₁"; "₂"; "₃"; "₄"; "₅"; "₆"; "₇"; "₈"; "₉" |]

(* A name without its trailing primes and subscript digits, unless nothing
   would be left. *)
let stem name =
  let rec strip name =
    let length = String.length name in
    if length > 0 && name.[length - 1] = '\'' then strip (String.sub name 0 (length - 1))
    else if length > 3 && Array.exists (fun digit -> String.ends_with ~suffix:digit name) subscripts then
      strip (String.sub name 0 (length - 3))
    else name in
  match strip name with "" -> name | stripped -> stripped

let completion_variable syntax ~written ~assigned ~path variable =
  let declared = List.find_map (fun (value, _) ->
      let head, fields = strip_applications value in
      if not (is_constant head) then None
      else Option.bind (List.find_index (term_equal variable) fields) (declared_field syntax head)) path in
  let candidate = match declared with
    | Some name -> name
    | None -> unprimed (fst (destruct_variable variable)) in
  let taken name = List.mem name written || List.exists (fun v -> fst (destruct_variable v) = name) assigned in
  let rec numbered base index =
    let name = base ^ String.concat "" (List.map (fun digit -> subscripts.(Char.code digit - Char.code '0'))
                                          (List.of_seq (String.to_seq (string_of_int index)))) in
    if taken name then numbered base (index + 1) else name in
  make_variable ((if taken candidate then numbered (stem candidate) 1 else candidate), type_of variable)

let presented_names syntax ~avoid ~fixed ~path ~bindings variables =
  let desired = List.filter_map (fun (value, variable) ->
      let value = apply_path path value in
      if is_variable value && not (internal variable.var_name) then Some (value, variable.var_name) else None) bindings in
  let wildcard v = List.exists (fun (value, variable) ->
      internal variable.var_name && term_equal (apply_path path value) v) bindings in
  let written = List.map snd desired in
  snd (List.fold_left (fun (assigned, presented) v ->
      if term_member v fixed then (assigned, presented)
      else
        let fresh = match assoc_term v desired with
          | Some name -> apart assigned name (type_of v)
          | None when wildcard v -> apart assigned (unprimed (fst (destruct_variable v))) (type_of v)
          | None -> completion_variable syntax ~written ~assigned ~path v in
        (fresh :: assigned, presented @ [ (fresh, to_variable v) ])) (avoid, []) variables)

(* Whether a term binds a variable. Only such a term can be alpha-equivalent
   to another that is not structurally equal to it. *)
let rec binds = function
  | Kernel.Abstraction _ -> true
  | Application (f, x, _) -> binds f || binds x
  | Variable _ | Constant _ -> false

module Keys = Map.Make (Int)

(* A guard [condition = value] on the way to a node, as the path of its
   guards' depth gives it, with its condition's {!Kernel.term_hash} as its
   key and its free variables in order. *)
type guard = { equation : term; condition : term; value : term; key : int; variables : term list }

(* The guards on the way to a node, latest first, under the path of length
   [depth], with an index by key. A long chain of tests, as a case by
   literals is, then finds whether a test was decided on its way by
   comparing it only with the tests of its key, and a leaf collects their
   variables without reading their conditions again. *)
type guards = { latest : guard list; by_key : guard list Keys.t; depth : int }

let no_guards = { latest = []; by_key = Keys.empty; depth = 0 }

let add_guard guard guards =
  { guards with latest = guard :: guards.latest;
                by_key = Keys.update guard.key (fun held -> Some (guard :: Option.value ~default:[] held)) guards.by_key }

(* The value a guard gives a condition alpha-equivalent to [condition]. *)
let known_value guards condition =
  let matching = List.find_map (fun guard -> if alpha_equal guard.condition condition then Some guard.value else None) in
  match matching (Option.value ~default:[] (Keys.find_opt (term_hash condition) guards.by_key)) with
  | Some _ as found -> found
  | None -> if binds condition then matching guards.latest else None

(* The variables of lists of variables, each once, in order of first
   occurrence. *)
let first_occurrences lists =
  List.fold_left (List.fold_left (fun acc v -> if term_member v acc then acc else acc @ [ v ])) [] lists

(* The case analysis of a datatype is the notation of the eliminator it
   derives, over its constructors in declared order. *)
let select_case_operator (syntax : Syntax_context.t) (datatype : Datatype_registry.t) =
  let operator = fst (destruct_constant datatype.eliminator.combinator) in
      List.find_map
        (fun d -> match Mixfix.case_constructors d with
        | Some (op, cs) when op = operator -> Some (op, cs)
           | _ -> None)
        (Notation.mixfixes syntax.notation)

let case_operator syntax constructor =
  select_case_operator syntax
    (Datatype_registry.datatype_of_constructor syntax.Syntax_context.datatypes (Ident.of_string constructor))

(* A view is analysed by its own case combinator, in the order a case
   notation over it gives, or else in declared order. *)
let view_interface (syntax : Syntax_context.t) ty (view : Codata_view.t) =
  let substitution = type_match view.ty ty [] in
  let operator = fst (destruct_constant view.case) in
  let names = Codata_view.constructor_names view in
  let order =
    Option.value ~default:names
      (List.find_map
         (fun d -> match Mixfix.case_constructors d with
            | Some (op, cs) when op = operator && List.sort compare cs = List.sort compare names -> Some cs
            | _ -> None)
         (Notation.mixfixes syntax.notation)) in
  let constructors =
    List.map (fun name -> instantiate substitution (List.find (fun c -> fst (destruct_constant c) = name) view.constructors))
      order in
  { source = View view; constructors; operator = Some operator;
    exhaustion = instantiate_type_variables substitution view.exhaust }

let interface_syntax (syntax : Syntax_context.t) ty name =
  match Codata_view.of_constructor syntax.views (Ident.of_string name) with
  | Some view -> view_interface syntax ty view
  | None ->
  let datatype = Datatype_registry.datatype_of_constructor syntax.datatypes (Ident.of_string name) in
  let substitution = type_match datatype.ty ty [] in
  let names =
    List.map (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name) datatype.constructors
  in
  let operator = select_case_operator syntax datatype in
  let order = match operator with Some (_, constructors) -> constructors | None -> names in
  let constructors =
    List.map
      (fun name ->
        let c =
          List.find
            (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name = name)
            datatype.constructors
        in
        instantiate substitution c.constant)
      order
  in
  {
    source = Datatype datatype;
    constructors;
    operator = Option.map fst operator;
    exhaustion = instantiate_type_variables substitution datatype.cases;
  }

let datatype interface = match interface.source with
  | Datatype datatype -> datatype
  | View view ->
      Refusal.refuse (Printf.sprintf "%s is codata, which has no structural recursion: define the function by cofun"
                        (Ident.to_string view.codata))

let arity interface constructor =
  let name = fst (destruct_constant constructor) in
  match interface.source with
  | Datatype datatype ->
      List.length
        (List.find (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name = name) datatype.constructors)
          .arguments
  | View view ->
      snd (List.find (fun (c, _) -> fst (destruct_constant c) = name) (List.combine view.constructors view.arities))

type case_facts = { rules : thm list; distinctness : Constructor_distinctness.t option }

let case_facts interface ty = match interface.source with
  | Datatype datatype ->
      let at = List.map (instantiate_type_variables (type_match datatype.ty ty [])) in
      (* A distinctness derived from an index stays a basis: listing its
         rules would prove all k (k - 1) of them. *)
      (match Datatype_registry.distinctness datatype with
       | Derived basis -> { rules = at (datatype.injective @ [ datatype.cases ]); distinctness = Some basis }
       | Stated rules -> { rules = at (rules @ datatype.injective @ [ datatype.cases ]); distinctness = None })
  | View view ->
      let substitution = type_match view.ty ty [] in
      { rules = List.map (instantiate_type_variables substitution) (view.distinct @ view.injective @ [ view.exhaust ]);
        distinctness = None }

let fixed_parameters ~package ~count (spec : Definition_spec.t) =
  let prefix_of (clause : Definition_spec.clause) = List.filteri (fun i _ -> i < count) clause.arguments in
  let first = prefix_of (Internal_error.head spec.clauses) in
  List.iteri
    (fun index (clause : Definition_spec.clause) ->
      List.iteri
        (fun position pattern ->
          (* Patterns of different forms are not joined. *)
          match[@warning "-4"] (pattern, Internal_error.nth first position) with
          | Definition_spec.Variable v, Definition_spec.Variable w
            when String.equal (fst v) (fst w) && type_equal (snd v) (snd w) ->
              ()
          | Definition_spec.Variable _, Definition_spec.Variable (name, _) ->
              Refusal.refuse
                (Printf.sprintf
                   "%s: equation %d names the fixed parameter %s otherwise; fixed parameters are the same \
                    variables in every equation"
                   package (index + 1) name)
          | _ ->
              Refusal.refuse
                (Printf.sprintf
                   "%s: equation %d matches a pattern where it takes fixed parameter %d; fixed parameters \
                    are variables"
                   package (index + 1) (position + 1)))
        (prefix_of clause))
    spec.clauses;
  List.map (function Definition_spec.Variable v -> make_variable v | Constructor _ -> assert false) first

(** Compile with success/failure continuations. An or-pattern commits when its own subpattern succeeds, before
    its enclosing continuation runs. *)
let compile_match (syntax : Syntax_context.t) ?control ?(fixed = []) ?(cancelled = fun () -> false)
    ?(case_expression = false) ~prefix:count ?root (spec : Match_spec.t) =
  let control = Search_control.resolve control in
  Match_validate.validate syntax ~fixed spec;
  let function_ = make_variable (Ident.to_string spec.name, spec.signature) in
  let first = Internal_error.head spec.clauses in
  if count < 0 || count > List.length first.arguments then invalid_arg "Match_tree.compile_match: fixed parameter count";
  List.iter
    (fun (clause : Match_spec.clause) ->
      List.iteri
        (fun i p ->
          if i < count then
            (* Fixed parameters must be variables. *)
            match[@warning "-4"] p with
            | Match_spec.Variable _ -> ()
            | _ -> Refusal.refuse "match: fixed parameters must be variables")
        clause.arguments)
    spec.clauses;
  let core = Match_spec.metadata spec in
  let prefix = fixed_parameters ~package:"match" ~count core in
  let columns =
    List.fold_left
      (fun cs (i, p) ->
        let hint =
          (* Only a written variable keeps its name. *)
          match[@warning "-4"] p with
          | Match_spec.Variable (name, _) when not (internal name) -> name
          | _ -> type_hint (Match_spec.type_of p)
        in
        cs
        @ [
            (if i < count then Internal_error.nth prefix i
             else apart ((function_ :: fixed) @ cs) hint (Match_spec.type_of p));
          ])
      []
      (List.mapi (fun i p -> (i, p)) first.arguments)
  in
  let result = type_of first.body in
  let leaf_count = ref 0 in
  let leaves = ref [] and used = Hashtbl.create 8 and nodes = ref 0 in
  let charge () =
    if cancelled () then raise Search_control.Cancelled;
    Work_budget.step ();
    Search_control.step control;
    incr nodes;
    if !nodes > 100000 then
      Search_control.exceeded "pattern matching exceeds 100000 decision nodes"
  in
  let subst path term = apply_path path term in
  let guard path equation =
    let equation = subst path equation in
    let condition, value = destruct_equation equation in
    { equation; condition; value; key = term_hash condition; variables = free_variables equation } in
  (* The guards under a path, whose bindings may change their conditions. *)
  let under path guards =
    let depth = List.length path in
    if guards.depth = depth then guards
    else List.fold_right (fun g guards -> add_guard (guard path g.equation) guards) guards.latest
        { no_guards with depth } in
  let boolean condition =
    let declaration =
      List.find_opt
        (fun d ->
          match Mixfix.case_constructors d with
          | Some (_, cs) when List.length cs = 2 ->
              List.for_all
                (fun c ->
                  List.mem (Ident.basename (Ident.of_string c)) [ "True"; "False" ]
                  && type_equal (constant_type syntax.signature c) (type_of condition))
                cs
          | _ -> false)
        (Notation.mixfixes syntax.notation)
    in
    (* Only a case notation with a constructor can be used. *)
    match[@warning "-4"] declaration with
    | Some { Mixfix.expansion = Cases (_, c :: _); _ } -> interface_syntax syntax (type_of condition) c
    | _ -> Refusal.refuse "match: when requires a Boolean case analysis"
  in
  let rec show term =
    match term with
    | Kernel.Variable { var_name = n; _ } -> n
    | Constant (c, _) -> Ident.short_spelling c.name
    | Application _ ->
        let f, args = strip_applications term in
        "(" ^ show f ^ " " ^ String.concat " " (List.map show args) ^ ")"
    | Abstraction _ -> "<function>"
  in
  (* The subpattern a clause gives the value [target] reached along [path],
     provided each constructor the path splits on is the one the clause writes
     there. *)
  let rec located path (clause : Match_spec.clause) target =
    match List.find_index (term_equal target) columns with
    | Some i -> List.nth_opt clause.arguments i
    | None ->
        List.find_map
          (fun (value, scrutinee) ->
            let constructor, fields = strip_applications value in
            Option.bind (List.find_index (term_equal target) fields) (fun j ->
                Option.bind (located path clause (var_term scrutinee)) (fun p ->
                    Option.bind (constructor_patterns constructor p) (fun ps -> List.nth_opt ps j))))
          path
  (* Only this constructor yields its subpatterns. *)
  and constructor_patterns constructor = function[@warning "-4"]
    | Match_spec.Constructor (c, ps) when constructor_name c = constructor_name constructor -> Some ps
    | As (p, _) | When (p, _) -> constructor_patterns constructor p
    | And (p, q) -> (
        match constructor_patterns constructor p with Some ps -> Some ps | None -> constructor_patterns constructor q)
    | _ -> None
  in
  let[@warning "-4"] written = function Match_spec.Variable (name, _) when not (internal name) -> Some name | _ -> None in
  (* The equality test of each literal type, found once. *)
  let tests = ref [] and literals = ref [] and tested = Hashtbl.create 64 in
  let equality_test ty =
    match List.find_opt (fun (t, _) -> type_equal t ty) !tests with
    | Some (_, test) -> test
    | None ->
        let test = match Literal_equality.find syntax ty with
          | Ok found -> found.Literal_equality.test
          | Error message -> Refusal.refuse ("match: " ^ message) in
        tests := (ty, test) :: !tests;
        test in
  let rec clauses index path guards avoid = function
    | [] ->
        let args = List.map (subst path) columns in
        let term = make_applications (function_, args) in
        Refusal.refuse
          ((if case_expression then "match: the case expression does not cover "
            else "match: the clauses do not cover ")
          ^ (if case_expression then show (Internal_error.head args) else show term)
          ^
          if guards.latest = [] then ""
          else " under " ^ String.concat ", " (List.rev_map (fun g -> show (subst path g.equation)) guards.latest))
    | (clause : Match_spec.clause) :: rest ->
        let fail path guards avoid = clauses (index + 1) path guards avoid rest in
        let success bindings path guards avoid =
          ignore avoid;
          Hashtbl.replace used index ();
          let arguments = List.map (subst path) columns in
          let body = subst path (substitute bindings clause.body) in
          let guards = List.rev (under path guards).latest in
          let variables =
            List.filter (fun v -> not (term_equal v function_))
              (first_occurrences (List.map free_variables arguments @ List.map (fun g -> g.variables) guards))
          in
          let guards = List.map (fun g -> g.equation) guards in
          let presented =
            presented_names syntax ~avoid:(function_ :: prefix) ~fixed:prefix ~path ~bindings variables in
          let i = !leaf_count in
          incr leaf_count;
          leaves := { equation = index; arguments; body; path; guards; variables; presented } :: !leaves;
          Leaf i
        in
        let finish bindings path guards avoid =
          match clause.guard with
          | None -> success bindings path guards avoid
          | Some guard -> test (subst path (substitute bindings guard)) bindings success fail path guards avoid
        in
        patterns (List.combine columns clause.arguments) [] finish fail path guards avoid
  and patterns ps bindings success fail path guards avoid =
    match ps with
    | [] -> success bindings path guards avoid
    | (value, p) :: ps ->
        pattern value p bindings
          (fun bindings path guards avoid -> patterns ps bindings success fail path guards avoid)
          fail path guards avoid
  and pattern value p bindings success fail path guards avoid =
    charge ();
    let value = subst path value in
    match p with
    | Match_spec.Variable v -> success ((value, to_variable (make_variable v)) :: bindings) path guards avoid
    | As (p, v) ->
        pattern value p bindings
          (fun bindings path guards avoid -> success ((value, to_variable (make_variable v)) :: bindings) path guards avoid)
          fail path guards avoid
    | And (p, q) ->
        pattern value p bindings
          (fun bindings path guards avoid -> pattern value q bindings success fail path guards avoid)
          fail path guards avoid
    | Or (p, q) ->
        pattern value p bindings success
          (fun path guards avoid -> pattern value q bindings success fail path guards avoid)
          path guards avoid
    | When (p, g) ->
        pattern value p bindings
          (fun bindings path guards avoid ->
            test (subst path (substitute bindings g)) bindings success fail path guards avoid)
          fail path guards avoid
    | Literal literal ->
        (* A literal is the test of the value against it, a Boolean case as
           [if x == l then … else …] is. *)
        let condition = make_applications (equality_test (type_of value), [ value; literal ]) in
        let same_key = Hashtbl.find_all tested (term_hash condition) in
        if not (List.exists (alpha_equal condition) same_key
                || binds condition && List.exists (fun (seen : literal) -> alpha_equal seen.condition condition) !literals)
        then begin
          Hashtbl.add tested (term_hash condition) condition;
          literals := { condition; value; literal } :: !literals
        end;
        test condition bindings success fail path guards avoid
    | Constructor (constructor, ps) ->
        let head, args = strip_applications value in
        if is_constant head then
          if constructor_name head = constructor_name constructor then
            patterns (List.combine args ps) bindings success fail path guards avoid
          else fail path guards avoid
        else
          let interface = interface_syntax syntax (type_of value) (constructor_name constructor) in
          let branches =
            List.map
              (fun c ->
                let types = field_types (arity interface c) (type_of c) in
                (* A field is named by the first clause that binds it to a written
                   variable, so a later arm, such as the second of a case
                   expression, names the fields of its own constructor. *)
                let fields =
                  List.fold_left
                    (fun fs (i, ty) ->
                      let own = if constructor_name c = constructor_name constructor then written (Internal_error.nth ps i) else None in
                      let hint =
                        match own with
                        | Some name -> name
                        | None ->
                            List.find_map
                              (fun clause ->
                                Option.bind (located path clause value) (fun p ->
                                    Option.bind (constructor_patterns c p) (fun ps -> Option.bind (List.nth_opt ps i) written)))
                              spec.clauses
                            |> Option.value ~default:(type_hint ty)
                      in
                      fs @ [ apart (fs @ avoid) hint ty ])
                    []
                    (List.mapi (fun i ty -> (i, ty)) types)
                in
                let path = path @ [ (make_applications (c, fields), to_variable value) ] in
                let guards = under path guards in
                let subtree =
                  if constructor_name c = constructor_name constructor then
                    patterns (List.combine fields ps) bindings success fail path guards (fields @ avoid)
                  else fail path guards (fields @ avoid)
                in
                { constructor = c; fields; subtree })
              interface.constructors
          in
          Split { scrutinee = value; interface; branches }
  and test condition bindings success fail path guards avoid =
    let interface = boolean condition in
    let guards = under path guards in
    let known = known_value guards condition in
    let select c path guards avoid =
      if Ident.basename (Ident.of_string (constructor_name c)) = "True" then
        success bindings path guards avoid
      else fail path guards avoid
    in
    match known with
    | Some c -> select c path guards avoid
    | None when is_constant condition && List.exists (alpha_equal condition) interface.constructors ->
        select condition path guards avoid
    | None ->
        let branches =
          List.map
            (fun constructor ->
              let guards = add_guard (guard path (make_equation (condition, constructor))) guards in
              { constructor; fields = []; subtree = select constructor path guards avoid })
            interface.constructors
        in
        Test { scrutinee = condition; interface; branches }
  in
  let tree =
    match root with
    | None -> clauses 0 [] no_guards ((function_ :: fixed) @ columns) spec.clauses
    | Some i ->
        let rec head = function
          | Match_spec.Constructor (c, _) -> Some c
          | As (p, _) | When (p, _) -> head p
          | And (p, q) | Or (p, q) -> ( match head p with Some _ as c -> c | None -> head q)
          | Variable _ | Literal _ -> None
        in
        let c = List.find_map (fun (cl : Match_spec.clause) -> head (Internal_error.nth cl.arguments i)) spec.clauses in
        let c =
          match c with Some c -> c | None -> Refusal.refuse "match: recursion argument has no constructor pattern"
        in
        let scrutinee = Internal_error.nth columns i in
        let interface = interface_syntax syntax (type_of scrutinee) (constructor_name c) in
        let branches =
          List.map
            (fun constructor ->
              let fields =
                List.fold_left
                  (fun fs ty -> fs @ [ apart (fs @ columns @ [ function_ ]) (type_hint ty) ty ])
                  []
                  (field_types (arity interface constructor) (type_of constructor))
              in
              let path = [ (make_applications (constructor, fields), to_variable scrutinee) ] in
              {
                constructor;
                fields;
                subtree = clauses 0 path (under path no_guards) (fields @ columns @ [ function_ ]) spec.clauses;
              })
            interface.constructors
        in
        Split { scrutinee; interface; branches }
  in
  List.iteri
    (fun i _ ->
      if not (Hashtbl.mem used i) then Refusal.refuse (Printf.sprintf "match: clause %d is unreachable" (i + 1)))
    spec.clauses;
  {
    function_;
    prefix;
    columns;
    names = List.map (fun c -> fst (destruct_variable c)) columns;
    result;
    tree;
    leaves = Array.of_list (List.rev !leaves);
    literals = List.rev !literals;
  }

let rec term_of_syntax (syntax : Syntax_context.t) result leaf = function
  | Leaf i -> leaf i
  | Split split | Test split ->
      let operator =
        match split.interface.operator with
        | Some op -> op
        | None -> Refusal.refuse "match: datatype has no case analysis"
      in
      let branches =
        List.map
          (fun branch -> make_abstractions (branch.fields, term_of_syntax syntax result leaf branch.subtree))
          split.branches
      in
      let arguments = branches @ [ split.scrutinee ] in
      let ty = List.fold_right (fun a ty -> make_function_type (type_of a, ty)) arguments result in
      make_applications (make_constant_at_type syntax.signature (operator, ty), arguments)

let rec map_tree f = function
  | Leaf i -> Leaf i
  | Split split ->
      Split
        {
          split with
          scrutinee = f split.scrutinee;
          branches = List.map (fun b -> { b with subtree = map_tree f b.subtree }) split.branches;
        }
  | Test split ->
      Test
        {
          split with
          scrutinee = f split.scrutinee;
          branches = List.map (fun b -> { b with subtree = map_tree f b.subtree }) split.branches;
        }

let rec map_tests path f = function
  | Leaf i -> Leaf i
  | Split split ->
      Split
        {
          split with
          branches =
            List.map
              (fun b ->
                let value = make_applications (b.constructor, b.fields) in
                { b with subtree = map_tests (path @ [ (value, to_variable split.scrutinee) ]) f b.subtree })
              split.branches;
        }
  | Test split ->
      Test
        {
          split with
          scrutinee = f path split.scrutinee;
          branches = List.map (fun b -> { b with subtree = map_tests path f b.subtree }) split.branches;
        }
