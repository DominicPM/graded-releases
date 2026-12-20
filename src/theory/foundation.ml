[@@@warning "+4"]

(** Named, checked facts from the representation theories used to bootstrap
    declaration packages. Source clients share this explicit foundation. *)
let create (bootstrap : Bootstrap.t) =
  let module N = (val bootstrap.nat_representation) in
  let module O = (val bootstrap.unit_representation) in
  let module P = (val bootstrap.product_representation) in
  let theory = Theory.create ~codata:bootstrap.codata ~nesting:bootstrap.nesting ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state
      ~name:(Theory_name.of_string "Foundation") in
  let facts = [
    "Prelude.Unit.unit.cases", [O.unit_unique];
    "Prelude.Unit.Unit.spec", [O.unit_rep];
    "nat.induct", [Schemas.nat_induction_ax];
    "nat.recursion", [Schemas.nat_recursion_ax];
    "nat.cases", [N.cases];
    "nat.case.simps", N.case_simps;
    "Prelude.Unit.unit.case.simps", O.case_simps;
    "Prelude.Product.product.induct", [P.induction];
    "Prelude.Product.product.cases", [P.cases];

    "Prelude.Nat.suc_inj", [N.suc_inj];
    "Prelude.Nat.suc_not_zero", [N.suc_not_zero];
    "Prelude.Nat.suc_inj_eq", [N.suc_inj_eq];
    "Prelude.Nat.suc_not_zero_eq", [N.suc_not_zero_eq];
    "Prelude.Nat.zero_not_suc_eq", [N.zero_not_suc_eq];
    "Prelude.Nat.peano_rewrites", N.peano_rewrites;
    "Prelude.Product.pair_rep", [P.pair_rep];
    "Prelude.Product.fst_spec", [P.fst_spec];
    "Prelude.Product.snd_spec", [P.snd_spec];
    "Prelude.Product.fst_pair", [P.fst_pair];
    "Prelude.Product.snd_pair", [P.snd_pair];
    "Prelude.Product.pair_eta", [P.pair_eta];
    "Prelude.Product.pair_inj_eq", [P.pair_inj_eq];
    "Prelude.Product.uncurry_pair", [P.uncurry_pair];

  ] in
  List.fold_left (fun theory (name, theorems) ->
      Theory.publish theory (Ident.of_string name) theorems) theory facts

type provenance = Logic | Bootstrap

let initial = Kernel.Signature.initial

(* A statement of the kernel's own: one of its foundational schemas or of
   the definitions of its connectives, exactly as the kernel records it. *)
let foundational theorem =
  Kernel.hypotheses theorem = []
  && List.exists (fun (_, recorded) ->
      World.equal (Kernel.grade recorded) (Kernel.grade theorem)
      && Kernel.term_equal (Kernel.conclusion recorded) (Kernel.conclusion theorem))
    (Kernel.axioms initial @ Kernel.definitions initial)

let logical theory (entity : Documentation.entity) =
  let name = Ident.to_string entity.name in
  match entity.kind with
  | Type -> Syntax.declares_type initial name
  | Constant -> Syntax.declares_constant initial name
  | Notation -> Option.is_some (Notation.find Logical_syntax.initial.notation name)
  | Fact -> (match Theory.find_fact theory entity.name with
      | Some fact -> fact.theorems <> [] && List.for_all foundational fact.theorems
      | None -> false)
  | Class | Bundle | Locale | Interpretation | Theory | Module | Method | Mapping | Derivation | Registration | Reflection
    | Rule_set
    -> false

let provenance ~base (entity : Documentation.entity) =
  if logical base entity then Some Logic else
  let name = Ident.to_string entity.name in
  let supplied = match entity.kind with
    | Type -> Syntax.declares_type (Theory.signature base) name
    | Constant -> Syntax.declares_constant (Theory.signature base) name
    | Notation -> Option.is_some (Notation.find (Theory.syntax base).notation name)
    | Fact -> Option.is_some (Theory.find_fact base entity.name)
    | Class | Bundle | Locale | Interpretation | Theory | Module | Method | Mapping | Derivation | Registration | Reflection
    | Rule_set
    -> false in
  if supplied then Some Bootstrap else None
