(* The validation of a certified answer about an SMT-LIB script's text
   (src/smtlib/smtlib_validation.mli): the proposer's statement is checked
   against the meaning the library computes from the script's bytes, so a
   statement that misreads the script fails the validation's last step even
   when smt refutes it. *)
open Graded_research
open Check

let base = Graded.Foundation.create (Graded.Bootstrap.create ())
let root = "../src/mathematics"
let workspace = Graded_editor.Workspace.create root
let authority = Graded.Theory_loader.authority ?verifier:(Library_fixture.verifier ())
    ~source_exists:(Graded_editor.Workspace.readable workspace) base
let environment = Research_environment.create ~jobs:2 ~authority ~before_install:ignore ~build:"test" ~workspace:(Graded_editor.Workspace.create root) base

let vocabulary =
  match Smtlib_validation.read_vocabulary workspace "Logic.SMT.SMTLIB.Statement" with
  | Ok vocabulary -> vocabulary
  | Error reason -> failwith reason

(* The context every certificate extends, opened from the vocabulary's
   imports, as the command opens it. Certificates extend it functionally,
   so one context serves them all. *)
let budget = {Research_budget.steps = Research_budget.max_steps; seconds = 3600; trace = false}

let within_request work = fst (Research_environment.with_request budget (fun _ -> work ()))

let context = lazy (within_request (fun () ->
    Research_branches.open_context environment ~imports:vocabulary.imports ()))

(* The proposer's statement of a script, under the engine's work control. *)
let statement text =
  match Smt_solve.monitored ~deadline:Float.infinity (fun () -> Smtlib_statement.of_script text) with
  | Some (Ok statement), _, _ -> statement
  | Some (Error reason), _, _ -> failwith ("no statement: " ^ reason)
  | None, _, _ -> failwith "no statement within the deadline"

(* The certificate of a script, with the proposer's statement passed
   through [tamper] first. *)
let certify ?(tamper = Fun.id) text =
  let context = Lazy.force context in
  within_request (fun () ->
      Smtlib_validation.certify environment context vocabulary ~work:Graded.Smt_route.default_work
        ~validate:true ~text (tamper (statement text)))

(* The statement with its text rewritten, as a defective proposer would
   write it. *)
let rewrite ~old ~replacement (statement : Smtlib_statement.statement) =
  match Graded.Text.find statement.declaration old with
  | None -> failwith ("the statement does not write " ^ old ^ ": " ^ statement.declaration)
  | Some index ->
      let declaration = String.sub statement.declaration 0 index ^ replacement
                        ^ String.sub statement.declaration (index + String.length old)
                            (String.length statement.declaration - index - String.length old) in
      {statement with declaration}

let bridge = "the translation is not validated: the proof is refused"

let refused_at_the_bridge name outcome =
  match outcome with
  | Ok _ -> check (name ^ " (validated)") false
  | Error reason ->
      check (name ^ ": " ^ reason) (String.starts_with ~prefix:bridge reason
                                    && Graded.Text.find reason "Blast: no proof found" <> None)

let lines = String.concat "\n"

let word_refutation assertion =
  lines ["(set-logic QF_BV)"; "(declare-const x (_ BitVec 4))"; "(assert " ^ assertion ^ ")"; "(check-sat)"]

let cycle = lines ["(set-logic QF_LIA)"; "(declare-const x Int)"; "(declare-const y Int)";
                   "(assert (< x y))"; "(assert (< y x))"; "(check-sat)"]

(* Scripts over different constructs, each validated. *)
let validated = [
  "propositional connectives of Boolean constants",
  lines ["(set-logic QF_UF)"; "(declare-const p Bool)"; "(declare-const q Bool)";
         "(assert (xor p q))"; "(assert (=> p q))"; "(assert (or p (not q)))"; "(check-sat)"];
  "linear integer arithmetic",
  lines ["(set-logic QF_LIA)"; "(declare-const x Int)"; "(declare-const y Int)";
         "(assert (< (+ x 1) y))"; "(assert (not (< x (- y 2))))"; "(assert (distinct x 0 y))";
         "(assert (= y 2))"; "(check-sat)"];
  "conditionals of terms and formulas",
  lines ["(set-logic QF_LIA)"; "(declare-const p Bool)"; "(declare-const x Int)";
         "(assert (< (ite p x 0) 1))"; "(assert (> x 5))"; "(assert (ite (> x 3) p (not p)))";
         "(check-sat)"];
  "a defined function and a let",
  lines ["(set-logic QF_LIA)"; "(define-fun g ((a Int)) Int (+ a 1))"; "(declare-const x Int)";
         "(assert (let ((z (g x))) (and (> z 3) (< z x))))"; "(check-sat)"];
  "linear real arithmetic",
  lines ["(set-logic QF_LRA)"; "(declare-const x Real)"; "(declare-const y Real)";
         "(assert (< x y))"; "(assert (< y x))"; "(check-sat)"];
  "decimals and real numerals",
  lines ["(set-logic QF_LRA)"; "(declare-const x Real)"; "(declare-const y Real)";
         "(assert (< x (+ y 1.5)))"; "(assert (> (- x y) 2.0))"; "(assert (> x 0))"; "(check-sat)"];
  "an uninterpreted function at a declared sort",
  lines ["(set-logic QF_UF)"; "(declare-sort U 0)"; "(declare-fun f (U) U)"; "(declare-const a U)";
         "(declare-const b U)"; "(assert (= (f a) b))"; "(assert (= a b))"; "(assert (not (= (f b) b)))";
         "(check-sat)"];
  "bit-vectors",
  lines ["(set-logic QF_BV)"; "(declare-const x (_ BitVec 4))"; "(declare-const y (_ BitVec 4))";
         "(declare-fun f ((_ BitVec 4)) (_ BitVec 2))"; "(assert (= (bvand x #x3) (bvxor y y)))";
         "(assert (not (= (bvurem x #x4) #x0)))"; "(assert (= (f (bvshl x #x1)) (f (bvmul x #x2))))";
         "(check-sat)"];
  "bit-vector comparisons",
  lines ["(set-logic QF_BV)"; "(declare-const x (_ BitVec 4))"; "(declare-const y (_ BitVec 4))";
         "(assert (bvult x y))"; "(assert (bvsle y x))"; "(assert (bvslt x #x0))"; "(check-sat)"];
  (* The first comparison is decided by preprocessing. Negating either
     non-strict comparison has to agree with its strict complement when
     the kernel reads the original script. *)
  "a preprocessed unsigned comparison", word_refutation "(bvult x #x0)";
  "a negated unsigned comparison", word_refutation "(not (bvule #x0 x))";
  "a negated signed comparison", word_refutation "(not (bvsle x x))";
  "bit-vector width changes",
  lines ["(set-logic QF_BV)"; "(declare-const a (_ BitVec 4))"; "(declare-const b (_ BitVec 4))";
         "(declare-const z (_ BitVec 8))"; "(assert (= a #x8))";
         "(assert (= z (concat a ((_ rotate_left 1) b))))";
         "(assert (= ((_ extract 3 0) z) ((_ extract 7 4) ((_ sign_extend 4) a))))";
         "(assert (bvult ((_ zero_extend 4) a) z))";
         "(assert (not (= (bvashr ((_ repeat 2) b) #x04) #xff)))"; "(check-sat)"];
  "bit-vector quotients",
  (* Four bits suffice for the zero divisors, signed quotients and
     nonzero signed remainder. The smaller width keeps the test focused
     on the translation and its certificate within the default allowance. *)
  lines ["(set-logic QF_BV)"; "(declare-const x (_ BitVec 4))";
         "(assert (or (not (= (bvudiv x #x0) #xf)) (not (= (bvudiv x #x1) x))";
         "            (not (= (bvsmod x #x0) x)) (not (= (bvsmod x #x1) #x0))";
         "            (not (= (bvsdiv #x9 #x0) #x1)) (not (= (bvsdiv #x7 #x0) #xf))";
         "            (not (= (bvsdiv #x9 #x3) #xe)) (not (= (bvsmod #x9 #x3) #x2))))";
         "(check-sat)"]]

(* The certificate of a script the engine satisfies, from the engine's
   model with its entries passed through [tamper] first. *)
let certify_satisfiable ?(tamper = Fun.id) text =
  let run = Smt_solve.run ~steps:1_000_000 ~deadline:Float.infinity text in
  match run.model with
  | None -> Error ("no model: the answer is " ^ Smt_solve.answer_text run.answer)
  | Some entries ->
      let context = Lazy.force context in
      within_request (fun () ->
          Smtlib_validation.certify_satisfiable environment context vocabulary ~text (tamper entries))

(* Satisfiable scripts over different constructs, each validated. *)
let satisfiable = [
  "Boolean constants",
  lines ["(set-logic QF_UF)"; "(declare-const p Bool)"; "(declare-const q Bool)";
         "(assert (xor p q))"; "(assert (=> p q))"; "(check-sat)"];
  "an integer function's table",
  lines ["(set-logic QF_UFLIA)"; "(declare-fun f (Int) Int)"; "(declare-const x Int)";
         "(assert (> (f x) (+ x 2)))"; "(assert (< (f (+ x 1)) x))"; "(check-sat)"];
  "decimals",
  lines ["(set-logic QF_LRA)"; "(declare-const x Real)"; "(declare-const y Real)";
         "(assert (< x (+ y 1.5)))"; "(assert (> (- x y) 1.0))"; "(check-sat)"];
  "bit-vectors",
  lines ["(set-logic QF_BV)"; "(declare-const a (_ BitVec 4))"; "(declare-const b (_ BitVec 4))";
         "(assert (= (bvadd a b) #x3))"; "(assert (bvult a b))"; "(check-sat)"];
  "a declared sort",
  lines ["(set-logic QF_UF)"; "(declare-sort U 0)"; "(declare-fun f (U) U)"; "(declare-const a U)";
         "(declare-const b U)"; "(assert (= (f a) b))"; "(assert (not (= a b)))"; "(assert (= (f b) a))";
         "(check-sat)"]]

(* The entries with the values of those that [chosen] picks replaced. *)
let replace chosen replacement entries =
  List.map (fun (entry : Smt_solve.Model.entry) ->
      if chosen entry then {entry with result = replacement entry.result} else entry) entries

let refused_model name outcome =
  match outcome with
  | Ok _ -> check (name ^ " (validated)") false
  | Error reason ->
      check (name ^ ": " ^ reason)
        (String.starts_with ~prefix:"the model is not validated: the proof is refused" reason)

let () =
  (* The source: the vocabulary's imports, each opened, in order; the sorts
     and renamed symbols, as comments; and the declaration. A quoted symbol
     may hold a line break, which would end its comment and put text that
     nothing checked into the source, so a name is written as a literal. *)
  run "a statement's source names its sorts and symbols in comments" (fun () ->
      let statement = statement (lines ["(set-logic QF_UF)"; "(declare-sort U 0)"; "(declare-const |a b| U)";
                                        "(declare-const c U)"; "(assert (not (= |a b| c)))"; "(check-sat)"]) in
      let declaration = ["lemma script:"; "    fixes s_a_b s_c : α"; "  assumes (¬(s_a_b = s_c))"; "    shows ⊥"; ""] in
      let comments = ["// α is the declared sort \"U\""; "// s_a_b is the declared symbol \"a b\""; ""] in
      check "with imports" (Smtlib_validation.statement_source ~imports:["Z.Vocabulary"; "A.Vocabulary"] statement
                            = lines (["open import Z.Vocabulary"; "open import A.Vocabulary"; ""]
                                     @ comments @ declaration));
      check "without imports" (Smtlib_validation.statement_source ~imports:[] statement
                               = lines (comments @ declaration)));

  run "a symbol's line break cannot end its comment" (fun () ->
      let statement = statement (lines ["(set-logic QF_UF)"; "(declare-const |p"; "theorem forged: ⊥|  Bool)";
                                        "(assert (not |p"; "theorem forged: ⊥|))"; "(check-sat)"]) in
      let source = Smtlib_validation.statement_source ~imports:[] statement in
      check "no line of the source begins with the symbol's second line"
        (not (List.exists (String.starts_with ~prefix:"theorem forged") (String.split_on_char '\n' source)));
      check "the comment escapes the line break"
        (List.exists (fun comment -> Graded.Text.find comment "\\ntheorem forged" <> None)
           (Smtlib_validation.statement_comments statement)));

  List.iter (fun (name, text) ->
      run name (fun () ->
          match certify text with
          | Ok certificate ->
              check "the theorem is about the script's text"
                (Graded.Text.find certificate.source "shows Validation.unsatisfiable_text o script_text" <> None)
          | Error reason -> check ("validated: " ^ reason) false))
    validated;

  run "an invented assertion fails the validation" (fun () ->
      (* smt refutes the tampered lemma by the impossible [s_x < s_x] alone,
         which the script never says, and the script's meaning does not
         imply it. *)
      refused_at_the_bridge "an assertion the script does not make"
        (certify cycle ~tamper:(rewrite ~old:"(s_y < s_x)" ~replacement:"(s_x < s_x)")));

  run "a misread decimal fails the validation" (fun () ->
      (* [x < y + 1.5] and [x - y > 1.0] hold at x = 1.25, y = 0; read with
         [0.5] for [1.5], the lemma is refutable, but it is not what the
         script means. *)
      let satisfiable = lines ["(set-logic QF_LRA)"; "(declare-const x Real)"; "(declare-const y Real)";
                               "(assert (< x (+ y 1.5)))"; "(assert (> (- x y) 1.0))"; "(check-sat)"] in
      refused_at_the_bridge "a misread decimal"
        (certify satisfiable ~tamper:(rewrite ~old:"(3 / 2 : ℝ)" ~replacement:"(1 / 2 : ℝ)")));

  run "a misread comparison of a satisfiable script fails the validation" (fun () ->
      (* [x < y] and [y < x + 2] hold at x = 0, y = 1; read without the
         [+ 2], the lemma is refutable, but it is not what the script means. *)
      let satisfiable = lines ["(set-logic QF_LIA)"; "(declare-const x Int)"; "(declare-const y Int)";
                               "(assert (< x y))"; "(assert (< y (+ x 2)))"; "(check-sat)"] in
      refused_at_the_bridge "a dropped summand"
        (certify satisfiable ~tamper:(rewrite ~old:"(s_x + (2 : ℤ))" ~replacement:"s_x")));

  run "a misread bit-vector sum fails the validation" (fun () ->
      (* [x + 1 = y] holds at x = 0, y = 1; read with [y] for [x], the
         lemma is refutable, but it is not what the script means. *)
      let satisfiable = lines ["(set-logic QF_BV)"; "(declare-const x (_ BitVec 8))";
                               "(declare-const y (_ BitVec 8))"; "(assert (= (bvadd x #x01) y))"; "(check-sat)"] in
      refused_at_the_bridge "a misread summand"
        (certify satisfiable ~tamper:(rewrite ~old:"(s_x + (1 : word 8))" ~replacement:"(s_y + (1 : word 8))")));

  List.iter (fun (name, text) ->
      run ("sat: " ^ name) (fun () ->
          match certify_satisfiable text with
          | Ok certificate ->
              check "the theorem is about the script's text"
                (Graded.Text.find certificate.source "shows Validation.satisfiable_text o script_text" <> None)
          | Error reason -> check ("validated: " ^ reason) false))
    satisfiable;

  run "a wrong constant fails the model's validation" (fun () ->
      refused_model "a flipped truth value"
        (certify_satisfiable (List.assoc "Boolean constants" satisfiable)
           ~tamper:(replace (fun (entry : Smt_solve.Model.entry) -> entry.symbol = "p")
                      (function Smt_solve.Model.Truth b -> Smt_solve.Model.Truth (not b) | value -> value))));

  run "a wrong function entry fails the model's validation" (fun () ->
      (* The constant [x] keeps its value; only the function's table lies. *)
      refused_model "a function's value below its bound"
        (certify_satisfiable (List.assoc "an integer function's table" satisfiable)
           ~tamper:(replace (fun (entry : Smt_solve.Model.entry) -> entry.symbol = "f")
                      (function
                        | Smt_solve.Model.Integer n -> Smt_solve.Model.Integer (Z.sub n (Z.of_int 1000))
                        | value -> value))));

  run "a function of reals is out of the validation's scope" (fun () ->
      let text = lines ["(set-logic QF_UFLRA)"; "(declare-fun g (Real) Real)"; "(declare-const x Real)";
                        "(assert (> (g x) x))"; "(check-sat)"] in
      let run = Smt_solve.run ~steps:1_000_000 ~deadline:Float.infinity text in
      match Smtlib_validation.satisfiable_reason ~size_limit:Smtlib_validation.default_size_limit text run.model with
      | Some reason -> check reason (String.starts_with ~prefix:"a function is applied to a real" reason)
      | None -> check "the reason for a function of reals" false);

  finish ()
