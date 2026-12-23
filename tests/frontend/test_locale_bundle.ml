(** Bundles transport checked declarations without activating them or losing
    the distinction between hypothetical, global and proof-local contexts. *)
open Graded
open Check

let base = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Arithmetic.Natural.Addition"
let id = Ident.of_string
let theory_name = Theory_name.of_string
let document name body =
  Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0 ("theory " ^ name ^ " where\n" ^ body ^ "\n")
  |> parse_theory |> success
let build name imports body =
  let initial = Theory.import ~name:(theory_name name) base imports in
  (Theory_document.check initial (document name body) |> success).theory
let rules theory = Simp.simp_rules (Theory.environment theory).simplifier
(* Lists of rules compared by the structure of their theorems, in order or
   as sets ordered by the kernel's order of theorems. *)
let same_rules = List.equal (fun left right -> Syntax.compare_thm left right = 0)
let same_rule_sets left right = same_rules (List.sort Syntax.compare_thm left) (List.sort Syntax.compare_thm right)
let theorem theory name = List.hd (Theory.fact theory (id name)).theorems

let offset = {|
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  bundle Equations where declare successor.def [simp] end
end
|}

let () =
  run "closed locale statements do not capture quantified parameters through notation" (fun () ->
      let initial = Theory.import ~name:(theory_name "PrintCapture") base [] in
      let checked = Theory_document.check initial (document "PrintCapture" {|
locale Point = fixes n : nat where
  notation point_word : "point_word" at 1001 = n
  lemma same: shows Suc n = Suc n by refl
end
|}) |> success in
      let result = List.find (fun (result : Theory_document.result) -> Option.is_some result.theorem) checked.results in
      let term = Kernel.conclusion (Option.get result.theorem) in
      let syntax = Theory.syntax result.theory and scope = Theory.scope result.theory in
      let shown = Printer.string_of_term_in (Printer.options syntax) scope term in
      check ("readable closed statement: " ^ shown)
        (not (List.exists (contains shown) ["@c("; "@v("; "@abs("; "point_word"]));
      check "the parameter remains bound on read-back"
        (Kernel.alpha_equal term (Parser.parse_prop ~scope syntax shown)));
  run "locale bundles remain dormant and specialise when included" (fun () ->
      let original = build "Example" [] offset in
      let interpreted = build "Client" [original] "interpretation One: Example.Offset Zero by truth" in
      check "neither definition nor interpretation activates a bundle"
        (same_rule_sets (rules original) (rules interpreted));
      let active = Theory.include_bundles interpreted [id "One.Equations"] in
      let repeated = Theory.include_bundles active [id "One.Equations"] in
      check "repeated inclusion is idempotent" (same_rules (rules active) (rules repeated));
      (* Use opens the locale Example declares, so it imports Example too:
         Client imports it privately. *)
      let checked = build "Use" [original; interpreted] {|
context Example.Offset where
  lemma local: shows successor = Suc n
  proof include Equations show ?thesis by (simp (no_asm); refl) qed
end
lemma concrete: shows Client.One.successor = Suc Zero
proof include Client.One.Equations show ?thesis by (simp (no_asm); refl) qed
|} in
      List.iter (fun name ->
          let th = theorem checked name in
          check (name ^ ": bundle automation reconstructs closed constructive proofs")
            (Kernel.context th = [] && Kernel.hypotheses th = [] && Kernel.grade th = World.intuitionistic))
        ["Example.Offset.local"; "concrete"];
      check "proof inclusion leaves the outer automation unchanged"
        (same_rule_sets (rules checked) (rules interpreted));
      check "bundle operations add no logical declarations"
        (Kernel.Signature.same_declarations (Theory.signature checked) (Theory.signature interpreted)));
  run "bundle definitions added later propagate across import joins" (fun () ->
      let origin = build "Origin" [] {|
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
end
|} in
      let one = build "One" [origin] {|
locale Wrapped = View: Origin.Offset n + fixes n : nat
interpretation ZeroView: Wrapped Zero by truth
|} in
      let two = build "Two" [origin] {|
context Origin.Offset where
  bundle Equations where declare successor.def [simp] end
end
|} in
      let use = {|
bundle Combined where include One.ZeroView.View.Equations end
context includes Combined One.ZeroView.View.Equations where
  lemma result: shows One.ZeroView.View.successor = Suc Zero by (simp (no_asm); refl)
end
|} in
      let left = build "Joined" [one; two] use and right = build "Joined" [two; one; two] use in
      check "import order and duplication preserve resulting proofs"
        (Syntax.compare_thm (theorem left "result") (theorem right "result") = 0);
      check "a scoped inclusion leaves the same registrations whatever its repetition" (same_rules (rules left) (rules right)));
  run "bundle scope and grade failures occur at their intended commands" (fun () ->
      let rejected expected ~code ~message body =
        let initial = Theory.import ~name:(theory_name "Example") base [] in
        let failed = ref None in
        let result = Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> failed := Some prefix.failed_command)}
            initial (document "Example" body) in
        Check.rejected ("the command is rejected: " ^ expected) ~code ~message result;
        check ("earlier declarations checked successfully before " ^ expected) (Option.fold ~none:false
            ~some:(fun range -> String.starts_with ~prefix:expected (Source.slice range)) !failed) in
      rejected "context includes Offset.Equations" ~code:"declaration.failed"
        ~message:"bundle Example.Offset.Equations requires locale Example.Offset; open that context or include a bundle from a checked interpretation" (offset ^ "context includes Offset.Equations where\nend");
      rejected "lemma dormant:" ~code:"proof.failed" ~message:"simp: nothing to simplify" (offset ^ {|
interpretation One: Offset Zero by truth
lemma dormant: shows One.successor = Suc Zero by (simp (no_asm); refl)
|});
      rejected "lemma leaked:" ~code:"proof.failed" ~message:"simp: nothing to simplify" (offset ^ {|
context Offset where
  lemma private: shows successor = Suc n
  proof include Equations show ?thesis by (simp (no_asm); refl) qed
end
context Offset where
  lemma leaked: shows successor = Suc n by (simp (no_asm); refl)
end
|});
      rejected "lemma (at grade I) forged:" ~code:"proof.failed" ~message:"simp: grade C exceeds the goal's grade I" {|
locale Classical = fixes p : prop where
  lemma (at grade C) excluded: shows p ∨ ¬p by blast
  bundle ClassicalRules where declare excluded [simp] end
end
context Classical where
  lemma (at grade I) forged: shows p ∨ ¬p
  proof include ClassicalRules show ?thesis by simp (no_asm) qed
end
|};
      rejected "include ProofOnly" ~code:"declaration.failed" ~message:"unknown declaration bundle ProofOnly" {|
locale Assumed = fixes p : prop where
  lemma private: shows p = p
  proof - bundle ProofOnly where declare Arithmetic.Natural.Addition.add_zero [simp] end show ?thesis by refl qed
  include ProofOnly
end
|});
  run "malformed transported calculation rules fail atomically on inclusion" (fun () ->
      let dormant = build "Example" [] {|
def origin : nat where origin = Zero
bundle Good where declare origin.def [simp] end
locale Chain = fixes p q r : prop where
  lemma compose: shows (p ⇒ q) ⇒ (q ⇒ r) ⇒ (p ⇒ r) by iprover
  bundle Rules where declare compose [trans] end
end
interpretation Trivial: Chain (⊤) (⊤) (⊤) by truth
|} in
      let before = rules dormant in
      refused_reporting "specialisation may make calculation endpoints ambiguous" "more than one pair"
        (fun () -> Theory.include_bundles dormant [id "Good"; id "Trivial.Rules"]);
      check "earlier items of a failed inclusion do not activate" (same_rules (rules dormant) before);
      let active = Theory.include_bundles dormant [id "Good"] in
      check "the valid bundle remains usable after a failed attempt" (not (same_rules (rules active) before)));
  run "theory API cannot publish or import proof-local bundle hypotheses" (fun () ->
      let initial = Theory.import ~name:(theory_name "Example") base [] in
      let before = rules initial in
      let p = Kernel.make_variable ("p", Kernel.prop_type) and q = Kernel.make_variable ("q", Kernel.prop_type) in
      let local = Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) (Syntax.make_equation (p, q)) in
      let declarations = [Command.Attributes {name = id "hypothesis"; attributes = [Attribute.Simp]}] in
      let resolve _ = Some [local] in
      refused_with "persistent bundles reject uncaptured dependencies" "bundle Example.Bad has an unexported proof dependency"
        (fun () -> Theory.define_bundle ~resolve initial (id "Bad") declarations);
      let proof = Theory.define_bundle ~local:true ~resolve initial (id "Local") declarations in
      ignore (Theory.include_bundles ~local:true proof [id "Local"]);
      refused_with "proof bundles cannot be included persistently" "bundle Example.Local is proof-local and cannot be included into a theory context" (fun () -> Theory.include_bundles proof [id "Local"]);
      refused_with "proof bundles cannot be imported" "a proof-local bundle cannot be exported or imported" (fun () -> Theory.import ~name:(theory_name "Client") base [proof]);
      check "the initial automation is unchanged"
        (same_rule_sets (rules initial) before));
  run "bundle origins relocate with reused proofs and merge independently of identity" (fun () ->
      let initial = Theory.import ~name:(theory_name "Example") base [] in
      let old = document "Example" (offset ^ {|
interpretation One: Offset Zero by truth
lemma uses: shows One.successor = Suc Zero
proof
  bundle Local where include One.Equations end
  include Local
  show ?thesis by (simp (no_asm); refl)
qed
|}) in
      let previous = Theory_document.check initial old |> success in
      let source = Source.make ~uri:"file:///Example.grd" ~version:1
          ("/// Revised overview.\n\n" ^ Source.text old.source) in
      let next = parse_theory source |> success in
      let current = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some previous} initial next |> success in
      check "the complete unchanged command prefix is reused" (current.reused = List.length old.commands);
      let info theory = Theory.find_bundle theory (id "Example.One.Equations") |> Option.get in
      let original = info previous.theory and moved = info current.theory in
      check "interpreted navigation follows the relocated source bundle" (match moved.bundle_origins with
          | [range] -> range.source == source && String.starts_with ~prefix:"bundle Equations" (Source.slice range)
          | _ -> false);
      check "the old snapshot remains unchanged" ((List.hd original.bundle_origins).source == old.source);
      let local_origins = current.results |> List.concat_map (fun result ->
          (Theory_document.snapshots result.Theory_document.proof) |> List.filter_map (fun (snapshot : Proof_check.snapshot) ->
              Option.bind snapshot.context (fun context ->
                  Theory.find_bundle context.language (id "Example.Local")))) in
      check "reused proof snapshots relocate their lexical bundle origins"
        (local_origins <> [] && List.for_all (fun (info : Theory.bundle_info) ->
            match info.bundle_origins with [range] -> range.source == source | _ -> false) local_origins);
      let merged = Theory.import ~name:(theory_name "Joined") base [previous.theory; current.theory] in
      check "provenance differences do not conflict with equal bundle definitions"
        (List.length (info merged).bundle_origins = 2));
  run "parameter notation transports terms and definition views through bundles" (fun () ->
      let origin = build "NotationOrigin" [] {|
locale Point = fixes n : nat where
  def successor : nat where successor = Suc n
end
|} in
      let instances = build "Instances" [origin] {|
locale Wrapped = View: NotationOrigin.Point m + fixes m : nat
interpretation One: Wrapped Zero by truth
interpretation Two: NotationOrigin.Point (Suc Zero) by truth
|} in
      let declarations = build "Declarations" [origin] {|
context NotationOrigin.Point where
  bundle Words where
    notation point_word : "point_word" at 1001 = n
    notation successor_word : "successor_word" at 1001 = successor
    declare successor.def [simp]
  end
  lemma local: shows successor = Suc n
  proof include Words show successor_word = Suc point_word by (simp (no_asm); refl) qed
end
|} in
      let body = {|
context Instances.Wrapped where
  lemma inherited: shows View.successor = Suc m
  proof include View.Words show successor_word = Suc point_word by (simp (no_asm); refl) qed
end
lemma concrete: shows Instances.One.View.successor = Suc Zero
proof include Instances.One.View.Words show successor_word = Suc point_word by (simp (no_asm); refl) qed
|} in
      let left = build "Joined" [instances; declarations] body
      and right = build "Joined" [declarations; instances; declarations] body in
      check "transitive transport is independent of import order" (Syntax.compare_thm (theorem left "concrete") (theorem right "concrete") = 0);
      check "notation does not change the logical signature"
        (Kernel.Signature.same_declarations (Theory.signature left) (Theory.signature origin));
      let one = Theory.include_bundles left [id "Instances.One.View.Words"] in
      let two = Theory.include_bundles left [id "Instances.Two.Words"] in
      check "separate views substitute their own parameters"
        (Kernel.term_equal (Theory.parse_term one "point_word") (Theory.parse_term left "Zero")
         && Kernel.term_equal (Theory.parse_term two "point_word") (Theory.parse_term left "Suc Zero"));
      let both = Theory.include_bundles one [id "Instances.Two.Words"] in
      refused_at "distinct well-typed instances retain ambiguity" ~at:"1:1" "multiple well-typed readings of overloaded notation (reading 1 reads through Instances.One.View.point_word; reading 2 reads through Instances.Two.point_word); add a type annotation or use the underlying qualified constants [elaboration.ambiguous]" (fun () -> Theory.parse_term both "point_word");
      check "interpretation alone leaves notation dormant"
        (match Theory.parse_term left "point_word" with Kernel.Variable _ -> true | _ -> false));
  run "captured notation cannot export unbound parameters" (fun () ->
      let initial = build "CaptureScope" [] {|
locale Point = fixes n : nat where
  bundle Words where notation point_word : "point_word" at 1001 = n end
end
|} in
      let source = document "CaptureScope" "interpretation Unbound: Point (k:nat) by truth" in
      (match Theory_document.check initial source with
       | Ok _ -> check "open global capture rejected" false
       | Error diagnostic -> check ("diagnostic explains the missing binding: " ^ Diagnostic.to_string diagnostic)
           (String.starts_with ~prefix:"notation CaptureScope.Unbound.point_word has an unbound parameter" diagnostic.message));
      let term = Kernel.make_variable ("unbound", Kernel.prop_type) in
      let notation = Mixfix.make ~name:(id "CaptureScope.unbound") ~precedence:1001
          ~pattern:[Literal ["unbound_word"]] ~expansion:(Mixfix.term_expansion (Captured (Mixfix.scoped_capture term))) () in
      refused_with "global API rejects an open capture" "notation CaptureScope.unbound has an unbound parameter; interpret its captured parameters with closed terms or inside a locale that fixes them" (fun () ->
          Theory.define_bundle initial (id "Bad") [Command.Notation notation]);
      let sibling = build "ForeignCapture" [] "def foreign : nat where foreign = Zero" in
      let foreign = Mixfix.make ~name:(id "CaptureScope.foreign") ~precedence:1001
          ~pattern:[Literal ["foreign_word"]] ~expansion:(Mixfix.term_expansion (Captured (Mixfix.scoped_capture (Theory.parse_term sibling "foreign")))) () in
      refused_with "notation API rejects a foreign signature" "notation CaptureScope.foreign requires a different signature" (fun () -> Theory.apply initial (Command.Notation foreign));
      check "failed interpretation preserves the input bundle" (Option.is_some (Theory.find_bundle initial (id "Point.Words"))));
  run "captured notation transports types and higher-order parameters" (fun () ->
      let checked = build "TypedNotation" [] {|
locale Applied = fixes f : α → α and x : α where
  bundle Words where
    notation image_word : "image_word" at 1001 = f x
  end
end
interpretation Natural: Applied Suc Zero by truth
interpretation Propositional: Applied (λp:prop. p) (⊤) by truth
context includes Natural.Words Propositional.Words where
  lemma natural: shows (image_word:nat) = Suc Zero by refl
  lemma propositional: shows (image_word:prop) = ⊤ by (simp (no_asm); refl)
end
|} in
      check "parameter type substitution disambiguates competing captures"
        (Kernel.term_equal (Kernel.conclusion (theorem checked "natural")) (Theory.parse_term checked "Suc Zero = Suc Zero"));
      check "higher-order substitutions reconstruct constructive proofs"
        (Kernel.grade (theorem checked "propositional") = World.intuitionistic));
  run "specialising a locale leaves equality inside nested notation polymorphic" (fun () ->
      let checked = build "ScopedEquality" [] {|
locale Point = fixes x : α where
  bundle Words where
    notation point_test : "point_test" y:1001 at 999 = (x = y) = (y = x)
  end
end
interpretation Natural: Point Zero by truth
context includes Natural.Words where
  lemma checked: shows point_test Zero by refl
end
|} in
      check "the outer equality compares propositions after specialisation"
        (Kernel.alpha_equal (Kernel.conclusion (theorem checked "checked"))
           (Theory.parse_term checked "(Zero = Zero) = (Zero = Zero)")));
  finish ()
