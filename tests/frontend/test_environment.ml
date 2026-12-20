(* A builder environment: domain ownership, transactions that roll back
   every table, and declarations that fail before declaring anything. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Sets.Set.Basic"] end)
open Fixture

(* The declarations of the environment's signature, table by table. *)
let snapshot () =
  let signature = Environment.signature environment in
  types signature, constants signature, axioms signature, definitions signature, type_definitions signature

let same_snapshot (types, constants, axioms, definitions, type_definitions)
    (types', constants', axioms', definitions', type_definitions') =
  let named equal (name, value) (name', value') = String.equal name name' && equal value value' in
  let laws (representation, abstraction, range) (representation', abstraction', range') =
    String.equal representation representation' && equal_thm abstraction abstraction' && equal_thm range range' in
  List.equal (named Int.equal) types types'
  && List.equal (named equal_type) constants constants'
  && List.equal (named equal_thm) axioms axioms'
  && List.equal (named equal_thm) definitions definitions'
  && List.equal (named laws) type_definitions type_definitions'

let () =
  run "local builder domain ownership" (fun () ->
      let before = snapshot () in
      let attempt () =
        try ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("race", prop_type), truth_term)))); false
        with Invalid_argument msg -> msg = "environment: operation outside the owning domain" in
      let a = Domain.spawn attempt and b = Domain.spawn attempt in
      check "both foreign domains rejected" (Domain.join a && Domain.join b);
      let c = make_variable ("racing_definition", prop_type) in
      let left = make_equation (c, truth_term) and right = make_equation (c, falsity_term) in
      let define eq () =
        try ignore (Environment.declare environment (fun signature -> new_basic_definition signature eq)); false
        with Invalid_argument msg -> msg = "environment: operation outside the owning domain" in
      let a = Domain.spawn (define left) and b = Domain.spawn (define right) in
      check "conflicting definitions both rejected" (Domain.join a && Domain.join b);
      check "no mutation" (same_snapshot (snapshot ()) before));
  run "rollback and escaped values" (fun () ->
      let before = snapshot () in
      let escaped = ref None and escaped_tm = ref None and escaped_ty = ref None in
      fails_with "abort" "abort" (fun () -> Environment.transaction environment (fun () ->
          let th = Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("rollback_c", prop_type), truth_term))) in
          escaped := Some th;
          escaped_tm := Some (make_constant (Environment.signature environment) ("rollback_c", []));
          Environment.declare environment (fun signature -> empty_type signature ("rollback_ty", 0), ());
          escaped_ty := Some (make_type (Environment.signature environment) ("rollback_ty", []));
          let p = make_variable ("p", prop_type) in
          ignore (Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"rollback_subtype" ~rep_name:"rollback_rep" ~parameters:[] (make_abstraction (p, p))));
          failwith "abort"));
      check "all tables restored" (same_snapshot (snapshot ()) before);
      ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("rollback_c", prop_type), falsity_term))));
      Environment.declare environment (fun signature -> empty_type signature ("rollback_ty", 0), ());
      Gc.full_major ();
      let signature = Environment.signature environment in
      check "escaped proof rejected" (not (Signature.admits signature (Option.get !escaped)));
      check "escaped constant rejected" (not (Signature.admits_term signature (Option.get !escaped_tm)));
      check "escaped type rejected" (not (Signature.admits_type signature (Option.get !escaped_ty)));
      let before = snapshot () in
      fails_with "outer abort" "outer" (fun () -> Environment.transaction environment (fun () ->
          Environment.transaction environment (fun () -> ignore (Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (make_variable ("nested", prop_type), truth_term)))));
          failwith "outer"));
      check "nested commit rolled back by outer" (same_snapshot (snapshot ()) before));
  run "primitive type definition preflights both names" (fun () ->
      let before = snapshot () in
      let p = make_variable ("p", prop_type) in
      refused_by_kernel "empty representation name" "new_basic_type_definition: the representation name is empty"
        (fun () -> Environment.declare environment (fun signature -> new_basic_type_definition signature ~type_name:"empty_rep_name" ~rep_name:"" ~parameters:[] (make_abstraction (p, p))));
      check "nothing is declared" (same_snapshot (snapshot ()) before));
  run "executable presentations survive snapshots, imports and rollback" (fun () ->
      let base = Numeral_prelude.fresh () in
      let checked = success (Check.check_document ~uri:"file:///Executable.grd" ~version:1 base
          "theory Executable where\ndata bit = Zero | One\nfun flip : bit → bit where flip Zero = One | flip One = Zero\ndef twice : bit → bit where twice x = flip (flip x)\n") in
      let theory = checked.theory in
      let state = Theory.environment theory in
      let find name = Option.get (Code_registry.find state.code
          (constant_symbol (Theory.signature theory) ("Executable." ^ name))) in
      check "plain definition retained" ((find "twice").kind = Code_registry.Plain);
      check "pattern presentation retained" (List.length (find "flip").presentation.clauses = 2);
      check "retained equations checked" (List.for_all (fun (entry : Code_registry.entry) ->
          Signature.admits (Theory.signature theory) entry.equations) (Code_registry.entries state.code));
      let fresh = Environment.create state in
      let count code = List.length (Code_registry.entries code) in
      fails_with "transaction abort" "abort executable" (fun () ->
          Environment.transaction fresh (fun () ->
              let next, _ = Theory.execute theory "def extra : bit → bit where extra x = x" in
              let entry = Option.get (Code_registry.find (Theory.environment next).code
                  (constant_symbol (Theory.signature next) "Executable.extra")) in
              Environment.declare fresh (fun _ -> Theory.signature next, ());
              Environment.register_code fresh entry;
              failwith "abort executable"));
      check "registry rolled back" (count (Environment.snapshot fresh).code = count state.code);
      let joined = Environment.merge [state; state] in
      check "import diamonds coalesce" (count joined.code = count state.code);
      let private_part = Environment.difference state (Theory.environment base) in
      check "private implementation dependencies retained" (count private_part.code = count state.code));
  run "a registration refused by one of its tables changes none of them" (fun () ->
      let prop text = Parser.parse_prop ~scope:Namespace.empty (Environment.syntax environment) text in
      let rule = Conversion.assumption (prop "(f:α → α) (a:α) = (b:α)") in
      let before = Environment.snapshot environment in
      (* The rule rewrites, but states no container law: the simplifier
         takes it before the recursion laws refuse it. *)
      refused_reporting "refused as a recursion law" "recursion: expected the naturality"
        (fun () -> Environment.register ~unusable:Ignore_unusable environment [Simp; Recursion] [rule]);
      check "the builder is as it was" (Environment.snapshot environment == before);
      Environment.register ~unusable:Ignore_unusable environment [Simp] [rule];
      let registered = Environment.snapshot environment in
      check "registered alone, it is recorded once"
        (List.length (Environment.log registered) = List.length (Environment.log before) + 1
         && registered.simplifier != before.simplifier);
      let replayed = Environment.create before in
      refused_reporting "a replay refusing its last operation" "recursion: expected the naturality"
        (fun () -> Environment.replay ~resolve:(fun _ _ -> assert false) replayed
            [Simps [rule]; Registered {unusable = Ignore_unusable; attributes = [Recursion]; theorems = [rule]}]);
      check "leaves the builder as it was before the first" (Environment.snapshot replayed == before));
  run "forgetting a snapshot's caches releases its rewrite indexes and established laws" (fun () ->
      let prop text = Parser.parse_prop ~scope:Namespace.empty (Environment.syntax environment) text in
      (* More rules under one head than are tried whole, so that rewriting
         by them builds and keeps that head's index. *)
      let rules = List.init 8 (fun i -> Conversion.assumption (prop (Printf.sprintf "(f:α → α) (a%d:α) = (b:α)" i))) in
      let state = Environment.refine (Environment.snapshot environment)
          ~simplifier:(Simp.addsimps Simp.empty_ss rules) ~established:(Algebra_laws.cache ()) in
      let words () = Obj.reachable_words (Obj.repr state) in
      let redex = Parser.parse_term ~scope:Namespace.empty (Environment.syntax environment) "(f:α → α) (a5:α)" in
      let rewrite () = conclusion (Simp.simp_conversion state.simplifier redex) in
      let control = Search_control.start Search_control.default in
      let laws = {(Theory.algebra theory ~control ~show:(fun _ -> "")) with Algebra_laws.established = state.established} in
      let statement = prop "(c:α) = c" in
      let proofs = ref 0 in
      let establish () = Algebra_laws.recall laws ~bound:World.intuitionistic statement (fun () ->
          incr proofs; Some (reflexivity (make_variable ("c", alpha_type)))) in
      let initial = words () in
      let rewritten = rewrite () in
      let indexed = words () in
      ignore (establish ());
      ignore (establish ());
      check "rewriting indexed the head and the law was proved once and kept"
        (indexed > initial && words () > indexed && !proofs = 1);
      Environment.forget_caches state;
      check "forgetting releases the index and the law" (words () <= initial);
      check "rewriting by the same rules is unchanged" (alpha_equal (rewrite ()) rewritten);
      ignore (establish ());
      check "a forgotten law is proved again" (!proofs = 2));
  finish ()
