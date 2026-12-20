(** See the interface. *)
open Graded

type formal =
  | Define of { name : string; ty : Kernel.simple_type; body : Kernel.term }
  | Specify of { name : string; ty : Kernel.simple_type; predicate : Kernel.term; level : World.t }
  | Define_type of { name : string; rep : string; params : Kernel.simple_type list;
                     host : Kernel.simple_type; predicate : Kernel.term }

type declaration = { formal : formal; support : World.t; laws : Kernel.thm list }

type t = {
  signature : Kernel.signature;
  declarations : declaration list;
  terms : (string * Kernel.term) list;
  types : (string * Kernel.simple_type) list;
}

let problem fmt = Printf.ksprintf failwith fmt

(* {1 The scenario} *)

let world_code (world : World.t) =
  let level = function
    | World.I -> "I" | Kp -> "Kp" | W -> "W" | D -> "D" | Sm -> "Sm" | C -> "C" | C_bpi -> "Cb" in
  let choice = function World.Plain -> "" | Cc -> "_Cc" | Dc -> "_Dc" in
  match world with World.Ch -> "Ch" | Below (l, c) -> level l ^ choice c

let x = Kernel.make_variable ("x", Kernel.prop_type)

let y = Kernel.make_variable ("y", Kernel.prop_type)

(* The theorem |- ?x. x = t, for a proposition t, from reflexivity. *)
let unique_equal_to t =
  let existence = Logic.exists (Syntax.make_exists (x, Syntax.make_equation (x, t))) t (Conversion.reflexive t) in
  let hypothesis = Syntax.make_conjunction (Syntax.make_equation (x, t), Syntax.make_equation (y, t)) in
  let a, b = Logic.conjunct_pair (Conversion.assumption hypothesis) in
  let uniqueness =
    Logic.generalise_list [ x; y ] (Logic.discharge hypothesis (Kernel.transitivity a (Conversion.sym b))) in
  Logic.uexists_intro existence uniqueness

let scenario () =
  let signature = ref Kernel.Signature.initial in
  let declarations = ref [] in
  let alpha = Kernel.to_type_variable Kernel.alpha_type and beta = Kernel.to_type_variable Kernel.beta_type in
  let constant name = Kernel.make_constant !signature (name, []) in
  let instance name replacements = Kernel.make_constant !signature (name, replacements) in
  let type_ name arguments = Kernel.make_type !signature (name, arguments) in
  let s world = constant ("s_" ^ world_code world) in
  let function_type a b = Kernel.make_type !signature ("fun", [ a; b ]) in
  let specify name witness level =
    let theorem = Kernel.lift level (unique_equal_to witness) in
    let predicate = match Kernel.conclusion theorem with
      | Kernel.Application (_, predicate, _) -> predicate
      | _ -> problem "Kernel_cases: the unique existence is not an application" in
    let next, law = Kernel.new_specification !signature name theorem in
    signature := next;
    declarations := (Specify { name; ty = Kernel.prop_type; predicate; level }, name, [ law ]) :: !declarations in
  let define name ty body =
    let next, law = Kernel.new_basic_definition !signature (Syntax.make_equation (Kernel.make_variable (name, ty), body)) in
    signature := next;
    declarations := (Define { name; ty; body }, name, [ law ]) :: !declarations in
  let define_type name params predicate =
    let rep = name ^ "_rep" in
    let host = match Kernel.type_of predicate with
      | Kernel.Type_application (_, [ host; _ ], _) -> host
      | _ -> problem "Kernel_cases: the predicate is not a function" in
    let next, (injectivity, range) =
      Kernel.new_basic_type_definition !signature ~type_name:name ~rep_name:rep
        ~parameters:params predicate in
    signature := next;
    declarations := (Define_type { name; rep; params; host; predicate }, name, [ injectivity; range ]) :: !declarations in
  (* A specification at each world, with a constructive witness. *)
  List.iter (fun world -> specify ("s_" ^ world_code world) Syntax.truth_term world) World.all;
  (* Specifications whose witness has a support below, equal to and incomparable with the grade. *)
  specify "sp_below" (s (World.Below (World.Kp, World.Plain))) (World.Below (World.Sm, World.Cc));
  specify "sp_equal" (s (World.Below (World.I, World.Cc))) (World.Below (World.I, World.Cc));
  specify "sp_join" (s (World.Below (World.I, World.Dc))) (World.Below (World.C, World.Dc));
  specify "sp_top" (s World.Ch) World.Ch;
  (* Comprehension types of several worlds, with no parameter. *)
  let carved =
    [ World.Below (World.C, World.Plain); Below (I, Cc); Below (I, Dc); Ch; Below (Kp, Cc); Below (Sm, Dc) ] in
  List.iter (fun world ->
      define_type ("ty_" ^ world_code world) []
        (Kernel.make_abstraction (x, Syntax.make_equation (x, s world)))) carved;
  (* Comprehension types with parameters, in both orders. *)
  let on_alpha = Kernel.make_variable ("x", Kernel.alpha_type) in
  define_type "pt_kp" [ Kernel.alpha_type ]
    (Kernel.make_abstraction (on_alpha, Syntax.make_equation (s (World.Below (World.Kp, World.Plain)), s (World.Below (World.Kp, World.Plain)))));
  let on_map = Kernel.make_variable ("f", function_type Kernel.alpha_type Kernel.beta_type) in
  let map_predicate =
    Kernel.make_abstraction (on_map, Syntax.make_equation (s (World.Below (World.I, World.Cc)), s (World.Below (World.I, World.Cc)))) in
  define_type "pt2" [ Kernel.alpha_type; Kernel.beta_type ] map_predicate;
  define_type "pt2r" [ Kernel.beta_type; Kernel.alpha_type ] map_predicate;
  (* Definitions whose supports come from constants, binder types and type instances. *)
  let kp = World.Below (World.Kp, World.Plain) and cc = World.Below (World.I, World.Cc)
  and dc = World.Below (World.I, World.Dc) and c = World.Below (World.C, World.Plain) in
  define "d_and" Kernel.prop_type (Syntax.make_conjunction (s kp, s cc));
  define "d_lam" (function_type Kernel.prop_type Kernel.prop_type)
    (Kernel.make_abstraction (x, Syntax.make_conjunction (x, s dc)));
  define "d_poly" (function_type Kernel.alpha_type Kernel.prop_type)
    (Kernel.make_abstraction (on_alpha, Syntax.make_equation (s c, s c)));
  let ty_cc = type_ ("ty_" ^ world_code cc) [] and ty_dc = type_ ("ty_" ^ world_code dc) []
  and ty_c = type_ ("ty_" ^ world_code c) [] and ty_ch = type_ "ty_Ch" [] in
  define "d_inst" (function_type ty_cc Kernel.prop_type) (instance "d_poly" [ ty_cc, alpha ]);
  define "d_binder" (function_type ty_dc Kernel.prop_type)
    (Kernel.make_abstraction (Kernel.make_variable ("x", ty_dc), Syntax.truth_term));
  let pt_kp_cc = type_ "pt_kp" [ ty_cc ] in
  define "d_rep" (function_type pt_kp_cc ty_cc) (instance "pt_kp_rep" [ ty_cc, alpha ]);
  let pt2_c_ch = type_ "pt2" [ ty_c; ty_ch ] in
  define "d_map" (function_type pt2_c_ch (function_type ty_c ty_ch))
    (instance "pt2_rep" [ ty_c, alpha; ty_ch, beta ]);
  (* Terms and types over the final signature. *)
  let final = !signature in
  let terms =
    [ "constant", constant ("s_" ^ world_code c);
      "application", Kernel.make_application (constant "d_lam", s cc);
      "binder type", Kernel.make_abstraction (Kernel.make_variable ("x", ty_c), Kernel.make_variable ("x", ty_c));
      "polymorphic instance", instance "d_poly" [ ty_ch, alpha ];
      "representation instance", instance "pt2r_rep" [ ty_dc, alpha; ty_cc, beta ];
      "defined constant", constant "d_and";
      "free variable type", Kernel.make_variable ("y", ty_c) ] in
  let types =
    [ "carved", ty_c; "applied", pt2_c_ch; "function", function_type ty_dc (function_type ty_cc ty_ch);
      "nested", type_ "pt_kp" [ type_ "pt_kp" [ ty_dc ] ]; "variable", Kernel.alpha_type ] in
  let measured = List.rev_map (fun (formal, name, laws) ->
      let support = match formal with
        | Define_type _ ->
            let types = (Kernel.type_constructor_support final name)
            and rep = (Kernel.constant_support final (name ^ "_rep")) in
            if not (World.equal types rep) then problem "Kernel_cases: %s and its representation differ in support" name;
            types
        | Define _ | Specify _ -> (Kernel.constant_support final name) in
      { formal; support; laws }) !declarations in
  { signature = final; declarations = measured; terms; types }

let label d =
  match d.formal with
  | Define { name; _ } -> "definition " ^ name
  | Specify { name; _ } -> "specification " ^ name
  | Define_type { name; _ } -> "comprehension type " ^ name

(* {1 Graded text} *)

let identifier text =
  String.map (fun c -> if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') then c else '_') text

(* The variables of the injectivity and range laws, numbered as in [Provided.grd]; [r] is [2] there and in
   the table of the initial theory. *)
let law_variables = [ "a", 0; "b", 1; "s", 3 ] @ Kernel_export.variable_numbers

let render_declaration naming formal =
  let ty = Kernel_export.render_type naming and term = Kernel_export.render_term naming in
  match formal with
  | Define { name; ty = t; body } ->
      Printf.sprintf "DefineConstant %d %s %s" (Kernel_export.constant_number naming name) (ty t) (term body)
  | Specify { name; ty = t; predicate; level } ->
      Printf.sprintf "SpecifyConstant %d %s %s %s" (Kernel_export.constant_number naming name) (ty t) (term predicate)
        (Kernel_export.render_world level)
  | Define_type { name; rep; params; host; predicate } ->
      Printf.sprintf "DefineType %d %d [%s] %s %s" (Kernel_export.type_number naming name)
        (Kernel_export.constant_number naming rep)
        (String.concat "; " (List.map (function
             | Kernel.Type_variable v -> string_of_int (Kernel_export.type_variable_number v)
             | _ -> problem "Kernel_cases: a parameter is not a type variable") params))
        (ty host) (term predicate)

let header ~name =
  String.concat "\n"
    [ "theory " ^ name ^ " where"; ""; "import Arithmetic.Natural.Addition"; "open import Arithmetic.Natural.Basic";
      "open import Arithmetic.Natural.Comparison"; "open import Data.Boolean.Basic"; "open import Data.Empty";
      "open import Data.List.Basic"; "open import Data.Maybe.Basic"; "open import Data.Nat.Equality";
      "open import Foundations.DecidableEquality"; "open import Function.Basic"; "open import Function.Update";
      "open import Logic.Binding.Simultaneous.Function";
      "open import Logic.Binding.Term as Named"; "open import Logic.Graded.Declarations.Basic";
      "open import Logic.Graded.Declarations.Extension"; "open import Logic.Graded.Declarations.Initial.Names"; "open import Logic.Graded.Declarations.Initial.Terms";
      "open import Logic.Graded.Declarations.Initial.Theory"; "open import Logic.Graded.Declarations.Support";
      "open import Logic.Graded.Derivation.Initial.Constructive"; "open import Logic.Graded.Derivation.Provided";
      "open import Logic.Graded.Worlds.Basic"; "open import Logic.Graded.Worlds.Lattice";
      "open import Logic.Graded.Worlds.Order"; "open import Logic.HigherOrder.Syntax.Substitution.Substitution";
      "open import Logic.HigherOrder.Syntax.Term"; "open import Logic.HigherOrder.Syntax.Type";
      "open import Order.Lattice.Basic"; "open import Order.Linear"; ""; "" ]

(* The lemmas that compute the join of two worlds and decide their order on the numerals. *)
let helpers =
  String.concat "\n"
    [ "/// The maximum of two logical levels is the one of larger index.";
      "lemma logic_max_left [simp]:\n  assumes logic_level.index a ≤ logic_level.index b\n    shows max a b = b\n  using assms max.spec[of a b] by (simp add: logic_le_iff)\n";
      "/// The maximum of two logical levels is the one of larger index.";
      "lemma logic_max_right [simp]:\n  assumes logic_level.index b ≤ logic_level.index a\n    shows max a b = a\n  using assms max.spec[of a b] by (simp add: logic_le_iff)\n";
      "/// The maximum of two choice levels is the one of larger index.";
      "lemma choice_max_left [simp]:\n  assumes choice_level.index a ≤ choice_level.index b\n    shows max a b = b\n  using assms max.spec[of a b] by (simp add: choice_le_iff)\n";
      "/// The maximum of two choice levels is the one of larger index.";
      "lemma choice_max_right [simp]:\n  assumes choice_level.index b ≤ choice_level.index a\n    shows max a b = a\n  using assms max.spec[of a b] by (simp add: choice_le_iff)\n";
      "/// A declaration that names one symbol gives its value there and leaves the others.";
      "lemma declared_or_if [simp]:\n  fixes a n : ℕ\n  shows declared_or (if a == n then Just e else Nothing) new old = (if a == n then new else old)\nproof (cases (a == n))\n  case True\n  show ?thesis\n    using True by (simp add: declared_or.simps)\nnext\n  case False\n  show ?thesis\n    using False by (simp add: declared_or.simps)\nqed\n";
      "/// The extension payload: every payload is supported constructively, and the theory has none.";
      "def drift_ext : empty → world where\n  drift_ext e = intuitionistic_world\n";
      "/// The tables of the initial theory are constructive.";
      "lemma base_tables:\n  shows (∀n. type_symbol_support (theory_tables drift_ext (initial_theory : list (declaration world empty))) n = intuitionistic_world) ∧\n    (∀n. constant_symbol_support (theory_tables drift_ext (initial_theory : list (declaration world empty))) n = intuitionistic_world)\nproof -\n  have c: constructive_theory (initial_theory : list (declaration world empty))\n    by (rule constructive_initial_theory; simp)\n  show ?thesis\n    by (rule theory_tables_constructive[OF c])\nqed\n";
      "/// The support of a constant of the initial theory.";
      "lemma base_constant [simp]:\n  shows constant_symbol_support (theory_tables drift_ext (initial_theory : list (declaration world empty))) n = intuitionistic_world\n  using base_tables by blast\n";
      "/// The support of a type constructor of the initial theory.";
      "lemma base_type [simp]:\n  shows type_symbol_support (theory_tables drift_ext (initial_theory : list (declaration world empty))) n = intuitionistic_world\n  using base_tables by blast\n";
      "" ]

(* The definitions that unfold the formal laws of a comprehension type to raw constructors. *)
let law_unfolding =
  "injectivity_law.def range_law.def representation.def comprehension_type.def application.def applied.simps for_all.def \
   there_exists.def quantifier.def quantifier_constant.def implication.def logical_operation.def equals.def \
   app2.def universal_symbol.def existential_symbol.def implication_symbol.def equality_symbol.def"

let rank_simps = "logic_level.index.simps choice_level.index.simps"

(* {1 Worlds} *)

let world_rows () =
  let render = Kernel_export.render_world in
  let rows = ref [] in
  List.iteri (fun i a ->
      let leq = String.concat " ∧ " (List.map (fun b ->
          let fact = Printf.sprintf "%s ≤ %s" (render a) (render b) in
          if World.leq a b then "(" ^ fact ^ ")" else "¬(" ^ fact ^ ")") World.all) in
      let join = String.concat " ∧ " (List.map (fun b ->
          Printf.sprintf "(%s ⊔ %s = %s)" (render a) (render b) (render (World.join a b))) World.all) in
      rows :=
        Printf.sprintf "/// The order of the kernel's worlds, from %s.\nlemma world_leq_%d:\n  shows %s\n  by (simp add: below_le_below logic_le_iff choice_le_iff %s)\n"
          (world_code a) i leq rank_simps
        :: Printf.sprintf "/// The join of the kernel's worlds, from %s.\nlemma world_join_%d:\n  shows %s\n  by (simp add: lattice_world.unfoldings %s)\n"
          (world_code a) i join rank_simps
        :: !rows) World.all;
  List.rev !rows

(* {1 Supports and laws} *)

let theory_text ?(rows = true) ?prefix ~name scenario =
  let scenario = match prefix with
    | None -> scenario
    | Some n -> { scenario with declarations = List.filteri (fun i _ -> i < n) scenario.declarations; terms = []; types = [] } in
  let naming = Kernel_export.naming scenario.signature in
  let count = List.length scenario.declarations in
  let ds i = Printf.sprintf "ds_%d" i and cs i = Printf.sprintf "cs_%d" i and ts i = Printf.sprintf "ts_%d" i in
  (* The definitions of the support tables up to the theory [j], which evaluate a lookup at a numeral. *)
  let through j =
    String.concat " " (List.concat (List.init (j + 1) (fun i -> [ cs i ^ ".def"; ts i ^ ".def" ])))
    ^ " intuitionistic_world.def " ^ rank_simps in
  let evaluation = through count in
  (* The symbols a declaration introduces: constants and type constructors. *)
  let introduced d =
    match d.formal with
    | Define { name; _ } | Specify { name; _ } -> [ Kernel_export.constant_number naming name ], []
    | Define_type { name; rep; _ } ->
        [ Kernel_export.constant_number naming rep ], [ Kernel_export.type_number naming name ] in
  let theory_defs =
    "/// The initial theory.\ndef ds_0 : list (declaration world empty) where\n  ds_0 = initial_theory\n"
    :: "/// The support of each constant of the initial theory.\ndef cs_0 : ℕ → world where\n  cs_0 n = intuitionistic_world\n"
    :: "/// The support of each type constructor of the initial theory.\ndef ts_0 : ℕ → world where\n  ts_0 n = intuitionistic_world\n"
    :: "/// The tables of the initial theory.\nlemma tables_0:\n  shows (∀n. constant_symbol_support (theory_tables drift_ext ds_0) n = cs_0 n) ∧\n    (∀n. type_symbol_support (theory_tables drift_ext ds_0) n = ts_0 n)\n  by (simp add: ds_0.def cs_0.def ts_0.def)\n"
    :: "/// The support of a constant of the initial theory.\nlemma tablec_0 [simp]:\n  shows constant_symbol_support (theory_tables drift_ext ds_0) n = cs_0 n\n  using tables_0 by blast\n"
    :: "/// The support of a type constructor of the initial theory.\nlemma tablet_0 [simp]:\n  shows type_symbol_support (theory_tables drift_ext ds_0) n = ts_0 n\n  using tables_0 by blast\n"
    :: List.concat (List.mapi (fun i d ->
        let k = i + 1 in
        let constants, types = introduced d in
        let chain table previous symbols =
          List.fold_right (fun symbol rest -> Printf.sprintf "(if %d == n then %s else %s)" symbol
              (Kernel_export.render_world d.support) rest) symbols (Printf.sprintf "%s n" (table previous)) in
        [ Printf.sprintf "/// The theory after %s.\ndef %s : list (declaration world empty) where\n  %s = (%s) # %s\n"
            (label d) (ds k) (ds k) (render_declaration naming d.formal) (ds (k - 1));
          Printf.sprintf "/// The support of each constant after %s.\ndef %s : ℕ → world where\n  %s n = %s\n"
            (label d) (cs k) (cs k) (chain cs (k - 1) constants);
          Printf.sprintf "/// The support of each type constructor after %s.\ndef %s : ℕ → world where\n  %s n = %s\n"
            (label d) (ts k) (ts k) (chain ts (k - 1) types);
          Printf.sprintf "/// The support of the %s, as the tables of the theory before it compute it.\nlemma supported_%d_%s:\n  shows declaration_support_with drift_ext (type_symbol_support (theory_tables drift_ext %s))\n    (constant_symbol_support (theory_tables drift_ext %s)) (%s) = %s\n  by (simp add: declaration_support_with.simps %s)\n"
            (label d) k (identifier (label d)) (ds (k - 1)) (ds (k - 1)) (render_declaration naming d.formal)
            (Kernel_export.render_world d.support) (through (k - 1));
          Printf.sprintf "/// The tables after %s.\nlemma tables_%d_%s:\n  shows (∀n. constant_symbol_support (theory_tables drift_ext %s) n = %s n) ∧\n    (∀n. type_symbol_support (theory_tables drift_ext %s) n = %s n)\n  by (simp only: %s theory_tables.simps constant_symbol_support_extend_tables type_symbol_support_extend_tables declaration_constant.simps declaration_arity.simps declared_or_if declared_or.simps;\n    simp add: supported_%d_%s %s.def %s.def)\n"
            (label d) k (identifier (label d)) (ds k) (cs k) (ds k) (ts k) (ds k ^ ".def") k (identifier (label d)) (cs k) (ts k);
          Printf.sprintf "/// The support of a constant after %s.\nlemma tablec_%d [simp]:\n  shows constant_symbol_support (theory_tables drift_ext %s) n = %s n\n  using tables_%d_%s by blast\n"
            (label d) k (ds k) (cs k) k (identifier (label d));
          Printf.sprintf "/// The support of a type constructor after %s.\nlemma tablet_%d [simp]:\n  shows type_symbol_support (theory_tables drift_ext %s) n = %s n\n  using tables_%d_%s by blast\n"
            (label d) k (ds k) (ts k) k (identifier (label d)) ]) scenario.declarations) in
  let declaration_lemmas = List.mapi (fun i d ->
      let tag = Printf.sprintf "%d_%s" (i + 1) (identifier (label d)) in
      let support =
        Printf.sprintf "/// The support of the %s.\nlemma support_%s:\n  shows declaration_support drift_ext %s (%s) = %s\n  by (simp add: declaration_support.def declaration_support_with.simps %s)\n"
          (label d) tag (ds i) (render_declaration naming d.formal) (Kernel_export.render_world d.support) (through i) in
      let rendered thm = Kernel_export.render_term ~variables:law_variables naming (Kernel.conclusion thm) in
      let law =
        match d.formal, d.laws with
        | Define { name; ty; _ }, [ thm ] ->
            let t = Kernel_export.render_type naming ty and constant = Printf.sprintf "(declared %d %s)" (Kernel_export.constant_number naming name) (Kernel_export.render_type naming ty) in
            let body = match d.formal with Define { body; _ } -> Kernel_export.render_term naming body | _ -> "" in
            Printf.sprintf "/// The defining equation of the %s.\nlemma law_%s:\n  shows equals %s %s %s = %s\n  by (simp add: equals.def app2.def equality_symbol.def)\n"
              (label d) tag t constant body (rendered thm)
        | Specify { name; ty; predicate; _ }, [ thm ] ->
            let witness = Printf.sprintf "(declared %d %s)" (Kernel_export.constant_number naming name)
                (Kernel_export.render_type naming ty) in
            let binder, body = match predicate with
              | Kernel.Abstraction (v, body, _) ->
                  Kernel_export.render_term naming (Kernel.var_term v), Kernel_export.render_term naming body
              | _ -> problem "Kernel_cases: the predicate of %s is not an abstraction" (label d) in
            let variable = String.sub binder 5 (String.length binder - 6) in
            Printf.sprintf "/// The law of the %s.\nlemma law_%s:\n  shows specification_law %s %s %s\nproof -\n  have h: specification_law %s %s (substitute_all (var(%s := %s)) %s)\n    by (rule specification_law.intros(1))\n  show ?thesis\n    using h by simp\nqed\n"
              (label d) tag (Kernel_export.render_term naming predicate) witness (rendered thm)
              (Kernel_export.render_term naming predicate) witness variable witness body
        | Define_type { name; rep; params; host; predicate }, [ injectivity; range ] ->
            let parameters = String.concat "; " (List.map (function
                | Kernel.Type_variable v -> string_of_int (Kernel_export.type_variable_number v)
                | _ -> "") params) in
            let new_type = Printf.sprintf "(comprehension_type %d [%s])" (Kernel_export.type_number naming name) parameters in
            let representation = Printf.sprintf "(representation %d %d [%s] %s)" (Kernel_export.type_number naming name)
                (Kernel_export.constant_number naming rep) parameters (Kernel_export.render_type naming host) in
            ignore predicate;
            Printf.sprintf "/// The injectivity law of the %s.\nlemma injectivity_%s:\n  shows injectivity_law %s %s %s = %s\n  by (simp add: %s)\n"
              (label d) tag representation new_type (Kernel_export.render_type naming host) (rendered injectivity) law_unfolding
            ^ Printf.sprintf "/// The range law of the %s.\nlemma range_%s:\n  shows range_law %s %s %s %s = %s\n  by (simp add: %s)\n"
              (label d) tag (Kernel_export.render_term naming predicate) representation new_type
              (Kernel_export.render_type naming host) (rendered range) law_unfolding
        | _ -> problem "Kernel_cases: %s returned an unexpected number of laws" (label d) in
      support ^ "\n" ^ law) scenario.declarations in
  let last = ds count in
  (* The numbers that follow [key] in a rendered term or type. *)
  let numbers_after key text =
    let n = String.length text and k = String.length key in
    let rec scan i found =
      if i + k > n then found
      else if String.equal (String.sub text i k) key then begin
        let j = ref (i + k) in
        while !j < n && text.[!j] >= '0' && text.[!j] <= '9' do incr j done;
        scan !j (if !j > i + k then int_of_string (String.sub text (i + k) (!j - i - k)) :: found else found)
      end else scan (i + 1) found in
    scan 0 [] in
  (* A free variable is supported by its type in the kernel; the formalisation leaves that to the typing of the
     variable (Logic.Graded.Derivation), so only terms that are not variables are compared as terms. *)
  let rendered_terms =
    List.filter_map (fun (label, tm) -> match tm with
      | Kernel.Variable _ -> None
      | _ -> Some (label, Kernel_export.render_term naming tm, tm)) scenario.terms in
  let rendered_types = List.map (fun (label, ty) -> label, Kernel_export.render_type naming ty, ty) scenario.types in
  let texts = List.map (fun (_, t, _) -> t) rendered_terms @ List.map (fun (_, t, _) -> t) rendered_types in
  let used key = List.sort_uniq compare (List.concat_map (numbers_after key) texts) in
  (* The support of each symbol a term or type mentions, looked up once at the last theory. *)
  let supports_of selection =
    List.concat_map (fun d ->
        let constants, types = introduced d in
        List.map (fun symbol -> symbol, Kernel_export.render_world d.support) (selection (constants, types))) scenario.declarations in
  let constant_supports = supports_of fst and type_supports = supports_of snd in
  let lookup table prefix symbols known =
    List.map (fun symbol ->
        let world = match List.assoc_opt symbol known with Some w -> w | None -> "intuitionistic_world" in
        Printf.sprintf "/// The support of symbol %d, looked up once.\nlemma %s_%d [simp]:\n  shows %s %d = %s\n  by (simp add: %s)\n"
          symbol prefix symbol table symbol world evaluation) symbols in
  let lookups =
    lookup (cs count) "constant_lookup" (used "declared ") constant_supports
    @ lookup (ts count) "type_lookup" (used "Constructor ") type_supports in
  let evaluation_of_terms = "intuitionistic_world.def " ^ rank_simps in
  let term_lemmas = List.mapi (fun i (label, text, tm) ->
      Printf.sprintf "/// The support of a term: %s.\nlemma term_%d_%s:\n  shows term_support drift_ext %s (%s) = %s\n  by (simp add: term_support.def %s)\n"
        label i (identifier label) last text
        (Kernel_export.render_world (Kernel.term_support tm)) evaluation_of_terms) rendered_terms in
  let type_lemmas = List.mapi (fun i (label, text, ty) ->
      Printf.sprintf "/// The support of a type: %s.\nlemma type_%d_%s:\n  shows type_support drift_ext %s (%s) = %s\n  by (simp add: type_support.def %s)\n"
        label i (identifier label) last text
        (Kernel_export.render_world (Kernel.type_support ty)) evaluation_of_terms) rendered_types in
  header ~name ^ helpers ^ (if rows then String.concat "\n" (world_rows ()) ^ "\n" else "") ^ String.concat "\n" theory_defs ^ "\n"
  ^ String.concat "\n" declaration_lemmas ^ "\n" ^ String.concat "\n" lookups ^ "\n" ^ String.concat "\n" term_lemmas ^ "\n" ^ String.concat "\n" type_lemmas

let support_theory_text = theory_text
