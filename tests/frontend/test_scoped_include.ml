(** [context includes B where … end] activates bundles for a scope that closes
    itself, and qualifies nothing declared inside it. *)
open Graded
open Check

let base = Library_fixture.load (Foundation.create (Bootstrap.create ())) "Arithmetic.Natural.Addition"
let id = Ident.of_string
let theory_name = Theory_name.of_string
let document name body =
  Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0 ("theory " ^ name ^ " where\n" ^ body ^ "\n")
  |> parse_theory

(* The checked theory, or the diagnostic that stopped it. *)
let check_body body =
  match document "Scoped" body with
  | Error diagnostic -> Error diagnostic
  | Ok parsed -> Result.map (fun (checked : Theory_document.checked) -> checked.theory)
                   (Theory_document.check (Theory.import ~name:(theory_name "Scoped") base []) parsed)

let accepted body = Result.is_ok (check_body body)

let definitions = {|
def ident : nat → nat where
  ident n = n

def double : nat → nat where
  double n = Suc (Suc n)

bundle Unfolding where
  declare ident.def [simp]
end

bundle Doubling where
  notation doubled : prefix "dbl" at 999 = double
end
|}

let () =
  run "hiding a scope's notation inside it ends it there" (fun () ->
      check "hide removes it for the rest of the scope"
        (not (accepted (definitions ^ {|
context includes Doubling where
  hide notation doubled

  lemma inside:
    shows dbl n = double n
  by auto
end
|})));
      check "hide inside a locale context within the scope"
        (accepted (definitions ^ {|
locale Offset = fixes k : nat where
  def shifted : nat where shifted = Suc k
end

context includes Doubling where
  context Offset where
    hide notation doubled

    lemma inside:
      shows shifted = Suc k
    by (simp add: shifted.def)
  end

  lemma outside:
    shows dbl n = double n
  by auto
end
|}));
      check "hide inside a namespace within the scope"
        (accepted (definitions ^ {|
context includes Doubling where
  namespace Inner where
    hide notation doubled
  end

  lemma outside:
    shows dbl n = double n
  by auto
end
|})));
  run "everything the block activated is gone after end" (fun () ->
      check "the rules are not active afterwards"
        (not (accepted (definitions ^ {|
context includes Unfolding where
  lemma inside:
    shows ident n = n
  by simp
end

lemma outside:
  shows ident n = n
by simp
|})));
      check "the notation is not active afterwards"
        (not (accepted (definitions ^ {|
context includes Doubling where
  lemma inside:
    shows dbl n = double n
  by auto
end

lemma outside:
  shows dbl n = double n
by auto
|}))));
  run "scopes nest, and the inner one closes" (fun () ->
      check "nested scopes each close"
        (accepted (definitions ^ {|
context includes Doubling where
  context includes Unfolding where
    lemma both:
      shows ident (dbl n) = double n
    by simp
  end
  lemma notation_remains:
    shows dbl n = double n
  by auto
end
|}));
      check "the inner scope's rules do not outlive it"
        (not (accepted (definitions ^ {|
context includes Doubling where
  context includes Unfolding where
    lemma inner:
      shows ident n = n
    by simp
  end
  lemma outer:
    shows ident n = n
  by simp
end
|}))));
  run "a theory-level include is refused" (fun () ->
      check "it names the scoped form"
        (match check_body (definitions ^ "\ninclude Unfolding\n") with
         | Error diagnostic -> contains (Diagnostic.to_string diagnostic) "context includes"
         | Ok _ -> false);
      check "an include inside a namespace is still accepted"
        (accepted (definitions ^ {|
namespace Inner where
  include Unfolding

  lemma inside:
    shows ident n = n
  by simp
end
|})));
  run "a scope needs its end and at least one bundle" (fun () ->
      check "an unclosed scope is refused"
        (not (accepted (definitions ^ "\ncontext includes Unfolding where\n")));
      check "a scope with no bundle is refused"
        (not (accepted (definitions ^ "\ncontext includes where\nend\n"))));
  run "a scope's syntax is built once, not at every request" (fun () ->
      (* Elaboration, display and every proof step ask the theory for its
         syntax and environment; the caches that key a notation table by its
         identity only help if the scope hands them one table. *)
      let checked = Result.get_ok (check_body definitions) in
      let inside, _ = Theory.apply checked (Command.Include_scope [id "Doubling"]) in
      (* The names in force outside every namespace: the activated ones. *)
      let in_force theory = List.map (fun (declaration : Mixfix.t) -> Ident.to_string declaration.name)
          (Notation.mixfixes (Notation.in_scope Namespace.empty (Theory.syntax theory).notation)) in
      check "the bundle's notation is in force in the scope and not outside it"
        (List.mem "Scoped.doubled" (in_force inside) && not (List.mem "Scoped.doubled" (in_force checked)));
      check "the syntax of a scope is one table"
        ((Theory.syntax inside).notation == (Theory.syntax inside).notation);
      check "the environment of a scope shares that table"
        ((Theory.environment inside).syntax.notation == (Theory.syntax inside).notation));
  run "a table takes a bundle's notation in one pass as it would one by one" (fun () ->
      let notation name spelling constant = Mixfix.make ~name:(id name) ~precedence:1001
          ~pattern:[Literal [spelling]] ~expansion:(Mixfix.term_expansion (Constant constant)) () in
      let names table = List.map (fun (declaration : Mixfix.t) -> Ident.to_string declaration.name) (Notation.mixfixes table) in
      let spellings table = List.sort compare (Notation.literals table) in
      let base = List.fold_left Notation.add_mixfix Notation.empty [notation "Lib.beta" "bb" "T"; notation "Lib.delta" "dd" "T"] in
      let fresh = [notation "Lib.gamma" "gg" "T"; notation "Lib.alpha" "aa" "T"; notation "Lib.epsilon" "ee" "T"] in
      let sequential = List.fold_left Notation.activate_mixfix base fresh in
      let together = Notation.activate_mixfixes base fresh in
      check "the declarations come out in canonical name order"
        (names together = ["Lib.alpha"; "Lib.beta"; "Lib.delta"; "Lib.epsilon"; "Lib.gamma"]);
      check "they are those that one-by-one activation gives"
        (names together = names sequential && Notation.mixfixes together = Notation.mixfixes sequential);
      check "their literals are read" (spellings together = spellings sequential);
      let in_force table = names (Notation.in_scope Namespace.empty table) in
      check "those activated are in force outside their namespace, the others are not"
        (in_force together = ["Lib.alpha"; "Lib.epsilon"; "Lib.gamma"]);
      check "an identical activation is harmless, in the table or in the bundle"
        (names (Notation.activate_mixfixes together (fresh @ fresh)) = names together);
      refused_with "a different declaration of an activated name is refused"
        "conflicting activated notation Lib.gamma"
        (fun () -> Notation.activate_mixfixes together [notation "Lib.gamma" "gg" "F"]);
      refused_with "two different declarations in one bundle are refused"
        "conflicting activated notation Lib.zeta"
        (fun () -> Notation.activate_mixfixes base [notation "Lib.zeta" "zz" "T"; notation "Lib.zeta" "zz" "F"]);
      refused_with "a name already declared is refused when declaring"
        "notation Lib.beta is already declared"
        (fun () -> Notation.add_mixfixes base [notation "Lib.alpha" "aa" "T"; notation "Lib.beta" "bb" "T"]));
  finish ()
