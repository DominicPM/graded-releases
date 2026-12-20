(** Array descriptors admit only their actual source update laws and read them back exactly. *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Data.Boolean.Basic"; "Data.Boolean.Equality"; "Data.Nat.Equality"; "Function.Basic"; "Function.Update"] end)
let theory = Fixture.theory
let signature = Theory.signature theory
let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
    (Theory.scope theory) ["Data.Boolean.Basic"; "Data.Boolean.Equality"; "Function.Update"]
let parse = Parser.parse_term (Theory.syntax theory) ~scope
let control () = Search_control.start Search_control.default
let fact name = Fixture.fact ("Function.Update." ^ name)
let raw_update = make_constant signature ("Function.Update.update", [])
let same = fact "update_same" and other = fact "update_other"
let carrier =
  let theorem = Logic.specialise_all same in
  let read = Syntax.left_side (conclusion theorem) in
  let _, arguments = Syntax.strip_applications read in
  type_of (List.nth arguments (List.length arguments - 4))

(* A closed generic procedure is admitted independently of the adapter roles.
   The array adapter's authority is exactly its actual read/write role laws. *)
let p = make_variable ("p", prop_type) and c = make_variable ("c", prop_type)
let checker = make_abstraction (p, make_abstraction (c, p))
let interpretation = make_abstraction (p, p)
let soundness =
  let expected = Syntax.make_iterated_forall ([p; c], Syntax.make_implication
      (Syntax.make_applications (checker, [p; c]), make_application (interpretation, p))) in
  let normalized = Conversion.beta_normalise_conversion expected in
  let theorem = Logic.generalise_list [p; c] (Logic.discharge p (Conversion.assumption p)) in
  equality_modus_ponens (Conversion.sym normalized) theorem

let entry ?(handler = "arrays") ?(update = raw_update) ?(read_same = same) ?(read_other = other) ?(carrier = carrier)
    ?(extra_terms = []) ?(extra_facts = []) ?origin () =
  Reflection_registry.entry signature ~name:(Ident.of_string "Fixture.arrays") ~handler ~carrier
    ~checker ~interpretation ~soundness ~terms:(("update", update) :: extra_terms)
    ~facts:(["read_same", read_same; "read_other", read_other] @ extra_facts) ?origin ()
let actual_carrier = type_of (parse "(f : bool → prop)")
let types = Matching.match_type carrier actual_carrier []
let descriptor () = Array_solver.create ~instantiation:types ~control:(control ()) ~signature (entry ())

let () =
  run "wrong law roles and receiving signatures refuse before native search" (fun () ->
      refused_with "a handler cannot impersonate arrays"
        "smt arrays: the interface has another handler" (fun () ->
          Array_solver.create ~control:(control ()) ~signature (entry ~handler:"another" ()));
      refused_with "ReadOther cannot be replaced by unguarded ReadSame"
        "smt arrays: ReadOther must be guarded by the read-index/store-index disequality" (fun () ->
          Array_solver.create ~control:(control ()) ~signature (entry ~read_other:same ()));
      refused_with "ReadSame cannot name another source operation"
        "smt arrays: a law uses another nominal or typed update operation" (fun () ->
          Array_solver.create ~control:(control ()) ~signature (entry ~update:(parse "True") ()));
      refused_with "same-spelled foreign evidence is never admitted"
        "reflection interface: a term is foreign to this signature" (fun () ->
          Array_solver.create ~control:(control ()) ~signature:Signature.initial (entry ())) );
  run "compact shared types are bounded before substituted evidence expands" (fun () ->
      let rec shared remaining ty = if remaining = 0 then ty
        else shared (remaining - 1) (Syntax.make_function_type (ty, ty)) in
      let replacement = shared 12 prop_type in
      let index, _ = Syntax.destruct_function_type carrier in
      let limits = {Array_solver.default_limits with syntax = 20_000} in
      refused_with "substitution expansion is checked before constructing kernel instances"
        "smt arrays: syntax exceeds the expanded work bound" (fun () ->
            Array_solver.create ~limits ~instantiation:[replacement, to_type_variable index]
              ~control:(control ()) ~signature (entry ())));
  run "the constant role reads back its value and the reader recognises only bound operations" (fun () ->
      let constant = parse "(Function.Basic.constant : prop → bool → prop)" in
      let read_constant = Fixture.fact "Function.Basic.constant_apply" in
      let with_constant ?(constant = constant) ?(read_constant = read_constant) () =
        Array_solver.create ~instantiation:types ~control:(control ()) ~signature
          (entry ~extra_terms:["constant", constant] ~extra_facts:["read_constant", read_constant] ()) in
      let descriptor = with_constant () and plain = descriptor () in
      let control = control () in
      let constant_value = parse "(v : prop)" in
      let array = make_application (constant, constant_value) in
      check "a constant array of the bound role gives its entry"
        (match Array_solver.constant_array ~control descriptor array with
         | Some entry -> Kernel.alpha_equal entry constant_value | None -> false);
      check "without the role no term is a constant array"
        (Option.is_none (Array_solver.constant_array ~control plain array));
      check "the bare constant operation is no constant array"
        (Option.is_none (Array_solver.constant_array ~control descriptor constant));
      let read = make_application (array, parse "(j : bool)") in
      let law = Array_solver.read_constant ~control descriptor read in
      check "the read of a constant array is its entry by the source law"
        (Kernel.alpha_equal (conclusion law) (Syntax.make_equation (read, constant_value)));
      check "the constant law is closed apart from the read's own variables"
        (hypotheses law = [] && List.for_all (fun v -> Syntax.term_member v (free_variables read)) (context law));
      refused_with "a read of a constant array needs the role" "smt arrays: the interface binds no constant role"
        (fun () -> Array_solver.read_constant ~control plain read);
      let store = parse "(f : bool → prop)(i := v)" in
      check "a complete store gives its array, index and entry"
        (match Array_solver.store ~control descriptor store with
         | Some (f, i, v) ->
             List.for_all2 Kernel.alpha_equal [f; i; v] [parse "(f : bool → prop)"; parse "(i : bool)"; constant_value]
         | None -> false);
      check "a read is not a store" (Option.is_none (Array_solver.store ~control descriptor (parse "(f : bool → prop) i")));
      let same_read = parse "(f : bool → prop)(i := v) i" in
      check "the same-index read is the stored entry by the source law"
        (Kernel.alpha_equal (conclusion (Array_solver.read_same ~control descriptor same_read))
           (Syntax.make_equation (same_read, constant_value)));
      let other_read = parse "(f : bool → prop)(i := v) j" in
      check "another read keeps the source guard, the read index apart from the store index"
        (Kernel.alpha_equal (conclusion (Array_solver.read_other ~control descriptor other_read))
           (Syntax.make_implication (Syntax.make_negation (parse "(j : bool) = i"),
                                     Syntax.make_equation (other_read, parse "(f : bool → prop) j"))));
      refused_with "a same-index law needs the stored index" "smt arrays: ReadSame reads a store at another index"
        (fun () -> Array_solver.read_same ~control descriptor other_read);
      refused_with "a constant role without its law"
        "smt arrays: the constant role and its read_constant law are bound together" (fun () ->
          Array_solver.create ~instantiation:types ~control ~signature (entry ~extra_terms:["constant", constant] ()));
      refused_with "a constant law without its role"
        "smt arrays: the constant role and its read_constant law are bound together" (fun () ->
          Array_solver.create ~instantiation:types ~control ~signature
            (entry ~extra_facts:["read_constant", read_constant] ()));
      refused_with "a read law in place of the constant law"
        "smt arrays: ReadConstant uses another nominal or typed constant operation"
        (fun () -> with_constant ~read_constant:same ());
      refused_with "a constant at another entry type"
        "smt arrays: bound constant has another index or entry type" (fun () ->
          with_constant ~constant:(parse "(Function.Basic.constant : bool → bool → bool)") ()));
  (* A registration over natural indices names its entry type by a type
     variable, which may share its spelling with a variable of the laws'
     own schemes: the laws are instantiated from the actual operands, never
     by the registration's substitution. *)
  run "an entry type spelled as a variable of the laws is instantiated apart from them" (fun () ->
      List.iter (fun entry_type ->
          let natural = Printf.sprintf "(ℕ → %s)" entry_type in
          let update = parse (Printf.sprintf "(Function.Update.update : %s → ℕ → %s → %s)" natural entry_type natural) in
          let carrier = type_of (parse ("(f : " ^ natural ^ ")")) in
          let types = Matching.match_type carrier (type_of (parse "(f : ℕ → prop)")) [] in
          let control = control () in
          let descriptor = Array_solver.create ~instantiation:types ~control ~signature (entry ~update ~carrier ()) in
          let read = parse "(f : ℕ → prop)(i := v) i" in
          check (Printf.sprintf "the same-index read at the caller's entry type, from a registration over %s" entry_type)
            (Kernel.alpha_equal (conclusion (Array_solver.read_same ~control descriptor read))
               (Syntax.make_equation (read, parse "(v : prop)"))))
        ["α"; "β"; "ε"]);
  run "retained descriptors contain no registry origin or request closure" (fun () ->
      let weak = Weak.create 1 and retained = ref None in
      let populate () =
        let source = Source.make ~uri:"memory:///old-array-registration" ~version:1 (String.make 65536 'a') in
        Weak.set weak 0 (Some source);
        retained := Some (Array_solver.create ~instantiation:types ~control:(control ()) ~signature
            (entry ~origin:(Source.whole source) ())) in
      populate ();
      Gc.full_major (); Gc.full_major ();
      check "the descriptor stays alive after its registration source is collected"
        (Option.is_some !retained && not (Weak.check weak 0)));
  finish ()
