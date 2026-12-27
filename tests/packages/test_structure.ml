(* Structures: the names they refuse to generate twice, and the laws they
   derive printed as themselves. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let field name ty = { Structure_spec.name = Ident.of_string name; ty }

let declare name parameters fields =
  Structure_package.define_structure environment { Structure_spec.name = Ident.of_string name; parameters; fields }

(* The options carry a signature snapshot, so they must be taken after the
   declarations they are meant to print. *)
let show th = Printer.string_of_thm (Printer.options (Environment.syntax environment)) th

(* A structure over a type variable and a fixed type: the shape a class
   dictionary takes, one field standing for each operation. *)
let point = declare "Test.point" [ "α" ] [ field "Test.x" (make_type_variable "α"); field "Test.y" nat_type ]

let () =
  run "every generated name is checked before anything is declared" (fun () ->
      let declared name = match constant_type_opt (Environment.signature environment) name with
        | Some _ -> true | None -> false in
      refused_with "a field named like the representation"
        "structure: Test.rep_account is both the representation generated for structure Test.account and a field of structure Test.account"
        (fun () -> declare "Test.account" [] [ field "Test.rep_account" nat_type; field "Test.balance" nat_type ]);
      refused_with "a field named like another field's update"
        "structure: Test.with_u is both a field of structure Test.pair and the update generated for field Test.u"
        (fun () -> declare "Test.pair" [] [ field "Test.u" nat_type; field "Test.with_u" nat_type ]);
      refused_with "a field named like the constructor"
        "structure: Test.mk_box is both the constructor generated for structure Test.box and a field of structure Test.box"
        (fun () -> declare "Test.box" [] [ field "Test.mk_box" nat_type ]);
      let before = Environment.snapshot environment in
      refused_with "a field named like the case analysis"
        "structure: Test.case_packet is both the case analysis generated for structure Test.packet and a field of structure Test.packet"
        (fun () -> declare "Test.packet" [] [ field "Test.case_packet" nat_type ]);
      check "rejection preserves signature, constructor registry and notation"
        (Environment.snapshot environment == before);
      refused_with "a field that is already a constant"
        "structure: the constant Test.x (a field of structure Test.other) is already declared"
        (fun () -> declare "Test.other" [] [ field "Test.x" nat_type ]);
      refused_with "an update that is already a constant"
        "structure: the constant Test.with_x (the update generated for field Other.x) is already declared"
        (fun () -> declare "Test.again" [] [ field "Other.x" nat_type ]);
      check "a rejected structure declares nothing"
        (not (List.exists declared [ "Test.rep_account"; "Test.mk_account"; "Test.rep_pair"; "Test.rep_other"; "Test.rep_again" ]));
      refused_with "fields that share a basename"
        "structure: the fields must have distinct basenames, but x names more than one"
        (fun () -> declare "Test.shared" [] [ field "A.x" nat_type; field "B.x" nat_type ]);
      refused_with "a structure named like a declared type"
        "structure: the type Test.point is already declared"
        (fun () -> declare "Test.point" [] [ field "Test.z" nat_type ]));
  run "structures print as themselves" (fun () ->
      (* The printer re-parses everything it prints and falls back to explicit
         [@c(...)] syntax, silently, whenever the round trip fails.  A law
         that printed that way would be unreadable in every goal and hover. *)
      let printed =
        List.map show
          (point.Structure.eta :: point.Structure.injective :: point.Structure.cases
          :: point.Structure.simps)
      in
      check "no derived law falls back to explicit constant syntax"
        (not (List.exists (fun text -> contains text "@c(") printed));
      check "nor to explicit type syntax" (not (List.exists (fun text -> contains text "@ty(") printed)));
  run "phantom structures keep constructor and selector laws over empty indices" (fun () ->
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "Test.phantom_empty";
            representation = Ident.of_string "Test.phantom_empty_rep"; parameters = [];
            predicate = make_abstraction (make_variable ("p", prop_type), falsity_term) }) in
      let view = declare "Test.view" ["β"; "α"] [field "Test.index" nat_type] in
      check "both phantom indices retain the declared order"
        (type_equal view.ty (make_type (Environment.signature environment)
           ("Test.view", [make_type_variable "β"; make_type_variable "α"])));
      let theta = [empty.ty, to_type_variable (make_type_variable "α");
                   prop_type, to_type_variable (make_type_variable "β")] in
      let construct = instantiate theta view.construct in
      let instance = substitute_types theta view.ty in
      let inhabitant = Logic.exists (make_exists (make_variable ("value", instance), truth_term))
          (make_application (construct, zero_term)) Logic.truth in
      let projection = Logic.specialise zero_term
          (instantiate_type_variables theta (List.hd view.simps)) in
      check "a phantom empty index needs no fabricated value"
        (closed_constructive inhabitant && is_exists (conclusion inhabitant));
      check "all projection and reconstruction laws keep their constructive certificates"
        (List.for_all (fun theorem -> closed_constructive (instantiate_type_variables theta theorem))
           (view.eta :: view.injective :: view.cases :: view.simps));
      let select = instantiate theta (Structure.select view (Ident.of_string "Test.index")) in
      check "the actual selected value survives at an empty index"
        (alpha_equal (conclusion projection)
           (make_equation (make_application (select, make_application (construct, zero_term)), zero_term))));
  run "structure matching certificates admit empty fields and independent empty results" (fun () ->
      let empty = Environment.declare environment (fun signature -> Subtype.define signature
          { Subtype_spec.name = Ident.of_string "Test.empty";
            representation = Ident.of_string "Test.rep_empty"; parameters = [];
            predicate = make_abstraction (make_variable ("n", nat_type), falsity_term) }) in
      let box = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
          declare "Test.empty_box" ["γ"]
            [field "Test.absent" empty.ty; field "Test.parameter" (make_type_variable "γ")]) in
      let metadata = Datatype_registry.datatype (Environment.datatypes environment) box.name in
      check "all matching laws are closed and constructive"
        (List.for_all closed_constructive
           (metadata.induct :: metadata.cases :: metadata.recursion :: metadata.injective));
      check "all fields are nonrecursive" (List.for_all (function
          | Datatype_registry.Field _ -> true | Datatype_registry.Rec | Datatype_registry.Nested _ -> false)
          (List.hd metadata.constructors).arguments);
      check "recursion result is independent of structure parameters"
        (not (type_member metadata.result_ty (type_variables box.ty)));
      check "recursion remains certified at an empty result type"
        (closed_constructive (instantiate_type_variables [empty.ty, to_type_variable metadata.result_ty] metadata.recursion)));
  run "invalid structure patterns roll back and leave a usable constructor" (fun () ->
      let before = Environment.snapshot environment in
      let invalid = { Definition_spec.name = Ident.of_string "Test.invalid";
          context = []; signature = make_function_type (point.ty, nat_type);
          clauses = [{ Definition_spec.quantified = [];
              arguments = [Definition_spec.Constructor (point.construct, [])]; body = make_variable ("n", nat_type) }] } in
      (match Definition.define_function environment invalid with
       | _ -> check "partial constructor was accepted" false
       | exception Refusal.Refused _ -> check "failed matching preserves all environment state"
           (Environment.snapshot environment == before));
      check "the constructor stays registered after failure"
        (Datatype_registry.is_constructor (Environment.datatypes environment) "Test.mk_point"));
  run "a selector of an update is computed by the simplifier" (fun () ->
      (* The laws are derived where the simplifier meets a selector of an
         update, as Isabelle's record package derives them, not stored one
         for each ordered pair of fields. *)
      let ss = (Environment.snapshot environment).simplifier in
      let x = List.nth point.Structure.fields 0 and y = List.nth point.Structure.fields 1 in
      let update = Option.get x.update in
      let e = make_variable ("e", make_type_variable "α") and p = make_variable ("p", point.Structure.ty) in
      let updated = make_applications (update, [ e; p ]) in
      let normal term = right_side (conclusion (Simp.simp_conversion ss term)) in
      check "the updated field is the new value" (alpha_equal (normal (make_application (x.select, updated))) e);
      check "another field is the old one"
        (alpha_equal (normal (make_application (y.select, updated))) (make_application (y.select, p)));
      let instance = [ (nat_type, to_type_variable (make_type_variable "α")) ] in
      let n = make_variable ("n", nat_type) and q = make_variable ("q", substitute_types instance point.Structure.ty) in
      check "and so at an instance of the parameters"
        (alpha_equal (normal (make_application (instantiate instance x.select,
                                                 make_applications (instantiate instance update, [ n; q ])))) n));
  run "a later update overwrites the same field" (fun () ->
      let ss = (Environment.snapshot environment).simplifier in
      let x = List.nth point.Structure.fields 0 and y = List.nth point.Structure.fields 1 in
      let with_x = Option.get x.update and with_y = Option.get y.update in
      let e = make_variable ("e", make_type_variable "α")
      and f = make_variable ("f", make_type_variable "α")
      and n = make_variable ("n", nat_type)
      and p = make_variable ("p", point.Structure.ty) in
      let apply update value record = make_applications (update, [ value; record ]) in
      let nested = apply with_x e (apply with_x f p) in
      let th = Simp.simp_conversion ss nested in
      check "the outer value wins with a constructive derivation"
        (List.is_empty (hypotheses th) && is_constructive th && alpha_equal (right_side (conclusion th)) (apply with_x e p));
      let triple = apply with_x e (apply with_x f (apply with_x e p)) in
      check "repeated overwrites normalize to one update"
        (alpha_equal (right_side (conclusion (Simp.simp_conversion ss triple))) (apply with_x e p));
      let different = apply with_x e (apply with_y n p) in
      check "updates to different fields are not discarded"
        (alpha_equal (right_side (conclusion (Simp.simp_conversion ss different))) different);
      let theta = [ (nat_type, to_type_variable (make_type_variable "α")) ] in
      let concrete_update = instantiate theta with_x in
      let q = make_variable ("q", substitute_types theta point.Structure.ty) in
      let result = Simp.simp_conversion ss (apply concrete_update n (apply concrete_update n q)) in
      check "the law works at a concrete type instance"
        (List.is_empty (hypotheses result) && is_constructive result && alpha_equal (right_side (conclusion result)) (apply concrete_update n q)));
  run "a structure of two hundred fields is declared in a bounded amount of work" (fun () ->
      (* Each law costs the size of the construction: the selector laws are
         taken in one walk along the tuple, the constructor by one unique
         choice over it, and the laws of updates are left to the
         simplifier.  Stored and derived by rewriting, the laws of updates
         alone took on the order of the fourth power of the fields. *)
      let fields = List.init 200 (fun i -> field (Printf.sprintf "Test.wide_%d" i) prop_type) in
      let wide = Work_budget.with_limit ~steps:300_000_000 ~poll:(fun () -> ()) (fun () -> declare "Test.wide" [] fields) in
      check "every selector has its law" (List.length wide.Structure.simps = 200);
      let update = Option.get (List.hd wide.fields).update in
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type)
      and record = make_variable ("record", wide.ty) in
      let set value p = make_applications (update, [ value; p ]) in
      let th = Work_budget.with_limit ~steps:300_000_000 ~poll:(fun () -> ()) (fun () ->
          Simp.simp_conversion (Environment.snapshot environment).simplifier (set x (set y record))) in
      check "a wide overwrite is derived within the budget"
        (is_constructive th && List.is_empty (hypotheses th) && alpha_equal (right_side (conclusion th)) (set x record)));
  (* The laws a structure states are as many as its fields and each the
     size of its construction, so declaring one costs work quadratic in
     its fields; and the law relating a selector to an update, which the
     simplifier proves when it meets one, costs a walk of the
     construction. Specialising the eliminator's equation for each field
     in turn, and proving each such law by cases on the structure, cost
     their cube or more: here a fourfold widening cost some forty times
     the work, and the State of the Arm specification, of 377 fields,
     over twenty minutes. *)
  run "a wide structure and its update laws cost work quadratic in its fields" (fun () ->
      let measured fields =
        let declared = String.concat ",\n" (List.init fields (fun index -> Printf.sprintf "  f%d : α" index)) in
        let text = Printf.sprintf {|theory Wide%d where

structure wide α =
%s

lemma written_back:
  fixes s : wide α
  shows with_f3 (f3 s) s = s
  by (subst add: wide.eta[symmetric, of (with_f3 (f3 s) s)] wide.eta[symmetric, of s]; simp)

lemma written_twice:
  fixes s : wide α
  shows with_f3 x (with_f3 y s) = with_f3 x s
  by (subst add: wide.eta[symmetric, of (with_f3 x (with_f3 y s))] wide.eta[symmetric, of (with_f3 x s)]; simp)
|} fields declared in
        let result, steps = work (fun () -> check_document Fixture.theory text) in
        check_ok (Printf.sprintf "a structure of %d fields" fields) result;
        steps in
      let narrow = measured 50 and wide = measured 200 in
      check (Printf.sprintf "four times the fields cost %d units of work against %d, within 24 times" wide narrow)
        (wide <= 24 * narrow));
  run "a derivation that reaches another term than its goal says which two terms part" (fun () ->
      let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
      refused_with "the refusal quotes the term expected and the term reached"
        "structure: a derived law did not reduce to its field: expected x, but reached y"
        (fun () -> Package_diagnostic.mismatch "structure: a derived law did not reduce to its field" ~expected:x ~reached:y));
  finish ()
