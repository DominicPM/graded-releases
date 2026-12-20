[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module Engine = Graded_solvers.Smt_engine
module Table = Engine.Logic.SMT.Terms.Table
module Operator = Engine.Logic.SMT.Terms.Operator
module Str = Engine.Logic.SMT.Strings.Theory.Operator
module Regex = Engine.Computability.FormalLanguage.Regular.Expression.Extended.Basic
module Lemma = Engine.Logic.SMT.Strings.Theory.Certificate

let refuse message = Refusal.refuse ("smt: " ^ message)

type t = {
  control : Search_control.t;
  context : term list;
  bound : World.t;
  strings : Reflective_strings.t;
  coding : term;
  language : term;
  member : term;
  normaliser : Computation.evaluator Lazy.t;
  decider : Computation.evaluator Lazy.t;
}

(* The membership laws, by role. *)
let laws =
  ["empty_language"; "epsilon_language"; "no_characters_language"; "characters_letters_language";
   "characters_append_language"; "interval_halves_language"; "interval_point_language"; "char_of_code";
   "derivatives_cover_word"; "pair_injective"; "derivatives_step_word"; "nullable_language";
   "regex_language_word_over"]

(* The laws of words that meet themselves again, by role. *)
let loop_laws =
  ["concat_drop_agree"; "reverse_concat"; "append_nil"; "map_append"; "reverse_map"; "code_char_of";
   "loop_member"; "unicode_language"]

(* Why the interface lacks the coding and membership roles or one of the
   laws, if it does. *)
let lacking strings laws =
  match Reflective_strings.coding strings, Reflective_strings.membership strings with
  | None, _ | _, None -> Some "the strings interface binds no memberships"
  | Some _, Some _ ->
      Option.map (fun role -> "the strings interface binds no law " ^ role)
        (List.find_opt (fun role -> Option.is_none (Reflective_strings.law strings role)) laws)

let missing strings = lacking strings laws

(* The variable of a law named so, as the library states it. *)
let variable law name =
  List.find_opt (fun binder -> fst (Syntax.destruct_variable binder) = name)
    (fst (Syntax.strip_forall (conclusion law)))

let loop_missing strings ~constructors =
  match lacking strings loop_laws with
  | Some reason -> Some reason
  | None ->
      match Reflective_strings.letters strings, Reflective_strings.empty_word strings,
            Reflective_strings.source_length strings with
      | Some (Constant _, _), Constant _, Constant _ ->
          (match Option.bind (Reflective_strings.law strings "loop_member") (fun law -> variable law "d") with
           | None -> Some "the strings interface's law loop_member has no side d"
           | Some d ->
               match constructors (type_of d) with
               | Some [_; _] -> None
               | Some _ | None -> Some "the side of the strings interface's law loop_member is no datatype of two sides")
      | _, _, (Variable _ | Constant _ | Application _ | Abstraction _) -> Some "a loop needs the strings interface's words, letters and length as constants"

let alphabet_laws = ["outside_language"; "accepts_every_word_language"; "word_over_append"; "take_drop"]


let rec covered ~node ~asserted x =
  List.exists (fun a -> match[@warning "-4"] node a with
      | Some {Table.operator = Operator.Text Str.Member; arguments = [w; _]; _} -> Smt_terms.index w = Smt_terms.index x
      | Some _ | None -> false) asserted
  || match[@warning "-4"] node x with
     | Some {Table.operator = Operator.Text (Str.Substring | Str.Prefix | Str.Suffix | Str.At);
             arguments = w :: _; _} -> covered ~node ~asserted w
     | Some {Table.operator = Operator.Text Str.Concatenate; arguments = _ :: _ as words; _} ->
         List.for_all (covered ~node ~asserted) words
     | Some _ | None -> false

(* The membership node's word and expression. *)
let operands ~node m =
  match[@warning "-4"] node m with
  | Some {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} ->
      (match[@warning "-4"] node l with
       | Some {Table.operator = Operator.Text (Str.Regex r); _} -> Some (x, r)
       | Some _ | None -> None)
  | Some _ | None -> None

let unfolding_missing strings ~node ~truth m k =
  match[@warning "-4"] operands ~node m with
  | Some (_, (Regex.Empty | Regex.Epsilon)) | None -> missing strings
  | Some _ when truth || Graded_rational.natural_index k <> Some 0 -> missing strings
  | Some _ -> lacking strings (laws @ alphabet_laws)

type exclusion = Shape of string | Alphabet of string

let refusal ~node ?(asserted = []) ~truth m k =
  match[@warning "-4"] operands ~node m with
  | None -> Some (Shape "an unfolding names no membership in the language of an expression")
  | Some (_, (Regex.Empty | Regex.Epsilon)) -> None
  | Some _ when truth || Graded_rational.natural_index k <> Some 0 -> None
  | Some (x, _) when covered ~node ~asserted x -> None
  | Some (_, Regex.Characters _) ->
      Some (Alphabet "the outside clause of a denied membership in a class is not replayed for a word that no \
                      asserted membership puts over the alphabet: a source word may hold a character beyond \
                      U+2FFFF, which no class holds")
  | Some _ ->
      Some (Alphabet "the first clause of the unfolding of a denied membership, its cover or the clause of every \
                      word, is not replayed for a word that no asserted membership puts over the alphabet: a \
                      source word may hold a character beyond U+2FFFF, which no class holds")

let create ~control ~computation ~context ~bound strings =
  match Reflective_strings.coding strings, Reflective_strings.membership strings with
  | Some coding, Some (language, member) ->
      let goal = Tactics.mk_goal ~bound ~ctx:context Syntax.falsity_term in
      {control; context; bound; strings; coding; language; member;
       normaliser = lazy (Computation.evaluator ~opaque:[language; member] computation goal []);
       decider = lazy (Computation.evaluator computation goal [])}
  | _ -> refuse "string replay needs the strings interface's coding and membership roles"

let interface t = t.strings

(* The law the interface binds to a role. *)
let law t role = match Reflective_strings.law t.strings role with
  | Some law -> law
  | None -> refuse ("string replay needs the strings interface's law " ^ role)

(* The law the interface binds to a role, at the terms given for its
   universally bound variables, which are named as the library states it. *)
let at t role bindings =
  let law = law t role in
  let binders, _ = Syntax.strip_forall (conclusion law) in
  let argument binder =
    let name, _ = Syntax.destruct_variable binder in
    match List.assoc_opt name bindings with
    | Some term -> term
    | None -> refuse (Printf.sprintf "the strings interface's law %s has a variable %s that replay does not bind"
                        role name) in
  Logic.specialise_matching_list (List.map argument binders) law

(* [⊢ t = t'], with [t'] the term's computation, under binders as well,
   that leaves memberships in the languages of expressions as they are:
   the expressions, the coding, the numbers and the closed words within
   them are computed, so that a law's instance and a clause's literal that
   name one membership differently name it alike. *)
let rec normal t term =
  Search_control.step t.control;
  let evaluated = Computation.evaluate ~allow_unchanged:true (Lazy.force t.normaliser) term in
  transitivity evaluated (inside t (Syntax.right_side (conclusion evaluated)))

and inside t term =
  let rec abstracts = function
    | Abstraction _ -> true
    | Application (f, a, _) -> abstracts f || abstracts a
    | Variable _ | Constant _ -> false in
  if not (abstracts term) then reflexivity term
  else match term with
    | Abstraction (v, body, _) -> abstraction_congruence (var_term v) (normal t body)
    | Application (f, a, _) -> application_congruence (inside t f) (inside t a)
    | Variable _ | Constant _ -> reflexivity term

(* A theorem whose statement is [normal]; the theorem itself when its
   statement computes to falsity, which computation refuses to state. *)
let normalised t theorem =
  match normal t (conclusion theorem) with
  | conversion -> equality_modus_ponens conversion theorem
  | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> theorem

(* [⊢ p] for a closed proposition that computes to truth. *)
let decided t proposition =
  let evaluated = Computation.evaluate (Lazy.force t.decider) proposition in
  if alpha_equal (Syntax.right_side (conclusion evaluated)) Syntax.truth_term then Logic.from_equals_truth evaluated
  else refuse "a closed premise of a membership law does not compute to truth"

(* A law with its leading closed premises discharged by computation. *)
let rec settled t law =
  let statement = conclusion law in
  if not (Syntax.is_implication statement) then law
  else
    let premise, _ = Syntax.destruct_implication statement in
    if free_variables premise <> [] then law else settled t (Logic.modus_ponens law (decided t premise))

(* A statement from the hypotheses of the literals given and the facts,
   once each is [normalised], by intuitionistic search; the statement is
   computed too, unless it is falsity. [Error] holds what follows a
   refusal: nothing when the search leaves goals, and the reason when it
   fails. *)
let search t statement literals facts =
  let given = List.map (normalised t)
      (List.map (fun literal -> Conversion.assumption (Clause.hypothesis literal)) literals @ facts) in
  let sought = if alpha_equal statement Syntax.falsity_term then reflexivity statement
    else try normal t statement with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> reflexivity statement in
  let computed = Syntax.right_side (conclusion sought) in
  let statements = computed :: List.concat_map (fun theorem -> conclusion theorem :: hypotheses theorem) given in
  let ctx = List.sort_uniq alpha_compare (t.context @ free_variables_of_list statements) in
  let goal = {(Tactics.mk_goal ~bound:t.bound ~ctx computed) with asl = List.map (fun fact -> "", fact) given} in
  match Iprover.iprover ~control:t.control [] goal with
  | [], justify -> Ok (equality_modus_ponens (Conversion.sym sought) (justify []))
  | _ :: _, _ -> Error ""
  | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> Error (": " ^ message)

(* Falsity from the hypotheses of a clause's literals and the facts given,
   by [search]; given a [target], the atom of a positive literal, the
   target from the hypotheses of the other literals instead where search
   proves it. *)
let close ?target t what clause facts =
  let targeted = Option.bind target (fun statement ->
      let others = List.filter (fun (literal : Clause.literal) ->
          not (literal.sign && alpha_equal literal.atom statement)) clause in
      if List.compare_lengths others clause = 0 then None
      else Result.to_option (search t statement others facts)) in
  match targeted with
  | Some theorem -> theorem
  | None ->
      match search t Syntax.falsity_term clause facts with
      | Ok theorem -> theorem
      | Error reason -> refuse (what ^ " is not refuted by its laws" ^ reason)

(* The word and expression of a membership in the language of an
   expression at the coding. *)
let membership t term =
  match Syntax.strip_applications term with
  | member, [word; language] when alpha_equal member t.member ->
      (match Syntax.strip_applications language with
       | head, [coding; expression] when alpha_equal head t.language && alpha_equal coding t.coding ->
           Some (word, expression)
       | _ -> None)
  | _ -> None

(* The codes of a class of letters, [Characters c]. *)
let class_codes expression =
  match Syntax.strip_applications expression with
  | _, [codes] -> codes
  | _ -> refuse "an unfolding's class of letters has no codes"

(* The ends of the single interval of a computed class [[Interval lo hi]],
   if it is one. *)
let single_interval codes =
  match Syntax.strip_applications codes with
  | _, [interval; rest] when snd (Syntax.strip_applications rest) = [] ->
      (match Syntax.strip_applications interval with
       | _, [lo; hi] -> Some (lo, hi)
       | _ -> None)
  | _ -> None

(* [⊢ m ⇒ x = [char_of lo]] for the membership [m] of [x] in the class of
   the one code [lo]: the letter of [x] has code [lo], and is the character
   of that code ([char_of_code]). *)
let point t word lo =
  let law = at t "interval_point_language" ["k", t.coding; "w", word; "c", lo] in
  let member = Syntax.left_side (conclusion law) in
  let found = equality_modus_ponens law (Conversion.assumption member) in
  let avoid = t.context @ free_variables member in
  let letter = Logic.choose_chain_fresh avoid 1 found (fun letters body ->
      match letters, Logic.conj_parts 3 body with
      | [a], [spelled; _; encoded] ->
          let encode = normal t (Syntax.left_side (conclusion encoded)) in
          let coded = transitivity (Conversion.sym encode) encoded in
          let named = Rewrite.pure_rewrite_rule [coded] (at t "char_of_code" ["c", a]) in
          Conversion.substitution_rule [Conversion.sym named] spelled
      | _ -> refuse "the point law of a class does not name one letter") in
  Logic.discharge member letter

(* [⊢ x = ε ⇒ (m ⇔ m')] for the membership [m] of [x] and the membership
   [m'] of the empty word in the same language. *)
let emptied t word membership =
  let equation = Syntax.make_equation (word, Reflective_strings.empty_word t.strings) in
  Logic.discharge equation
    (Rewrite.pure_rewrite_conversion ~control:t.control [Conversion.assumption equation] membership)

(* [⊢ word_over (alphabet k) w] at the coding [k] for a word [w] that the
   theorems [memberships] of asserted memberships put over the alphabet:
   the word of one ([regex_language_word_over]), a slice of such a word,
   whose cut it is one side of ([take_drop], [word_over_append]), or a
   concatenation of such words ([word_over_append]). *)
let rec over t memberships word =
  let direct = List.find_map (fun theorem ->
      match membership t (conclusion theorem) with
      | Some (w, expression) when alpha_equal w word ->
          Some (Logic.modus_ponens (at t "regex_language_word_over" ["k", t.coding; "w", word; "r", expression])
                  theorem)
      | Some _ | None -> None) memberships in
  let parts alphabet u v = at t "word_over_append" ["alphabet", alphabet; "u", u; "v", v] in
  let alphabet fact = match Syntax.strip_applications (conclusion fact) with
    | holds, [alphabet; _] -> holds, alphabet
    | _ -> refuse "a word's alphabet fact is not of the form word_over A w" in
  let sliced = Option.bind (Reflective_strings.slices t.strings) (fun (take, drop) ->
      match Syntax.strip_applications word with
      | head, [n; w] when alpha_equal head take -> Some (true, n, w)
      | head, [n; w] when alpha_equal head drop -> Some (false, n, w)
      | _ -> None) in
  match direct, sliced, Syntax.strip_applications word with
  | Some fact, _, _ -> fact
  | None, Some (prefix, n, w), _ ->
      let whole = over t memberships w in
      let holds, letters = alphabet whole in
      let split = at t "take_drop" ["n", n; "xs", w] in
      let u, v = match Syntax.strip_applications (Syntax.left_side (conclusion split)) with
        | _, [u; v] -> u, v
        | _ -> refuse "the strings interface's law take_drop does not append a prefix to a suffix" in
      let rewritten = application_congruence (reflexivity (make_application (holds, letters))) (Conversion.sym split) in
      let both =
        Logic.conjunct_pair (equality_modus_ponens (parts letters u v) (equality_modus_ponens rewritten whole)) in
      if prefix then fst both else snd both
  | None, None, (append, [u; v]) when alpha_equal append (Reflective_strings.source_append t.strings) ->
      let first = over t memberships u in
      let _, letters = alphabet first in
      equality_modus_ponens (Conversion.sym (parts letters u v)) (Logic.conj first (over t memberships v))
  | None, None, _ -> refuse "a word of a denied membership is put over the alphabet by no asserted membership"

let unfold t ~term ~node ?(memberships = []) ~truth m k clause =
  let m = Smt_terms.index m and k = Smt_terms.index k in
  let x, l = match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} -> Smt_terms.index x, Smt_terms.index l
    | _ -> refuse "an unfolding names a node that is not a membership" in
  let r = match[@warning "-4"] node l with
    | {Table.operator = Operator.Text (Str.Regex r); _} -> r
    | _ -> refuse "an unfolding's membership is not in the language of an expression" in
  let word = term x and expression = term l in
  let what = if truth then "an unfolding of a membership" else "an unfolding of a denied membership" in
  let base = ["k", t.coding; "w", word] and with_r = ["k", t.coding; "w", word; "r", expression] in
  let close facts = close t what clause facts in
  let count = List.length clause in
  (* The expression of each literal of the clause, of the sign given when
     one is, that is a membership of a word that [select] accepts. *)
  let members ?sign select = List.filter_map (fun (literal : Clause.literal) ->
      if Option.fold ~none:false ~some:(fun sign -> sign <> literal.sign) sign then None
      else Option.bind (membership t literal.atom) (fun (w, e) -> if select w then Some e else None)) clause in
  let slice operation w = match Reflective_strings.slices t.strings with
    | None -> false
    | Some (take, drop) ->
        match Syntax.strip_applications w with
        | head, [_; y] -> alpha_equal head (operation (take, drop)) && alpha_equal y word
        | _ -> false in
  match r with
  | Regex.Empty | Regex.Epsilon | Regex.Characters _ when k <> 0 ->
      refuse "an unfolding of the empty word, no word or a class names a clause beyond its first"
  | Regex.Empty when truth -> close [at t "empty_language" base]
  | Regex.Empty -> refuse "a denied membership in no word has no unfolding"
  | Regex.Epsilon -> close [at t "epsilon_language" base]
  | Regex.Characters _ when truth ->
      let codes = class_codes expression in
      let letters = at t "characters_letters_language" (("c", codes) :: base) in
      let computed = match membership t (Syntax.left_side (conclusion letters)) with
        | Some (_, inside) -> Syntax.right_side (conclusion (normal t (class_codes inside)))
        | None -> refuse "a class law names no membership" in
      (match count, single_interval computed with
       | 1, _ -> close [letters; at t "no_characters_language" base]
       | 2, Some (lo, _) -> close [letters; point t word lo]
       | 3, Some (lo, hi) -> close [letters; at t "interval_halves_language" (("lo", lo) :: ("hi", hi) :: base)]
       | 3, None ->
           (match members ~sign:true (alpha_equal word) with
            | [first; rest] ->
                close [letters; at t "characters_append_language"
                                  (("s", class_codes first) :: ("t", class_codes rest) :: base)]
            | _ -> refuse "the split of a class names not two classes")
       | _ -> refuse "the unfolding of a class has a clause of another shape")
  | Regex.Characters _ ->
      close [Logic.modus_ponens (at t "outside_language" (("c", class_codes expression) :: base))
               (over t memberships word)]
  | Regex.Concatenate _ | Regex.Union _ | Regex.Intersect _ | Regex.Complement _ | Regex.Star _
  | Regex.Repeat _ ->
      if k = 0 && not truth && count = 1 then
        close [over t memberships word; at t "accepts_every_word_language" with_r]
      else if k = 0 && not truth then
        close [over t memberships word;
               Rewrite.pure_rewrite_rule [law t "pair_injective"] (normalised t (at t "derivatives_cover_word" with_r))]
      else if k = 0 then
        close [at t "regex_language_word_over" with_r;
               Rewrite.pure_rewrite_rule [law t "pair_injective"] (normalised t (at t "derivatives_cover_word" with_r))]
      else if count = 4 then
        match members (slice fst), members (slice snd) with
        | [head], [rest] ->
            close [settled t (at t "derivatives_step_word"
                                (("p", class_codes head) :: ("e", rest) :: with_r))]
        | _ -> refuse "a derivative step names not one first letter and one rest"
      else if count = 2 then
        close [at t "nullable_language" ["k", t.coding; "r", expression]; emptied t word (term m)]
      else refuse "the unfolding by derivatives has a clause of another shape"

(* The laws of the prefixes and suffixes of words of the stars of classes. *)
let star_slice_laws = ["star_characters_take"; "star_characters_drop"]

let star_slice_missing strings =
  match lacking strings star_slice_laws, Reflective_strings.slices strings with
  | Some reason, _ -> Some reason
  | None, None -> Some "the strings interface binds no slices"
  | None, Some _ -> None

let star_slice_refusal ~node m s =
  match[@warning "-4"] operands ~node m, node s with
  | Some (x, Regex.Star (Regex.Characters _)),
    Some {Table.operator = Operator.Text (Str.At | Str.Substring); arguments = y :: _; _}
    when Smt_terms.index y = Smt_terms.index x -> None
  | Some (_, Regex.Star (Regex.Characters _)), _ ->
      Some "a slice of a star of a class names no slice of its membership's word"
  | Some _, _ | None, _ ->
      Some "a slice of a star of a class names no membership in the star of a class"

let star_slice t ~term ~node m s clause =
  let m = Smt_terms.index m and s = Smt_terms.index s in
  let x, l = match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} ->
        Smt_terms.index x, Smt_terms.index l
    | _ -> refuse "a slice of a star names a node that is not a membership" in
  let word = term x and expression = term l in
  let codes = match Syntax.strip_applications expression with
    | _, [inside] -> class_codes inside
    | _ -> refuse "a slice of a star names no star of a class" in
  let take, drop = match Reflective_strings.slices t.strings with
    | Some slices -> slices
    | None -> refuse "a slice of a star needs the strings interface's slices" in
  let member = term m in
  (* [m ⊢ w ∈ C*] for the membership's word and each prefix or suffix of a
     word that it holds. *)
  let rec sliced w =
    if alpha_equal w word then Conversion.assumption member
    else
      let law role n v =
        Logic.modus_ponens (at t role ["k", t.coding; "c", codes; "w", v; "n", n]) (sliced v) in
      match Syntax.strip_applications w with
      | head, [n; v] when alpha_equal head take -> law "star_characters_take" n v
      | head, [n; v] when alpha_equal head drop -> law "star_characters_drop" n v
      | _ -> refuse "a slice of a star is no prefix or suffix of its membership's word" in
  close t "a slice of a star of a class" clause [Logic.discharge member (sliced (term s))]

(* The law of the concatenations of words of the stars of classes. *)
let star_append_laws = ["star_characters_append"]

let star_append_missing strings = lacking strings star_append_laws

let star_append_refusal ~node m =
  match[@warning "-4"] operands ~node m with
  | Some (x, Regex.Star (Regex.Characters _)) ->
      (match[@warning "-4"] node x with
       | Some {Table.operator = Operator.Text Str.Concatenate; _} -> None
       | Some _ | None ->
           Some "an append in a star of a class names no membership of a concatenation")
  | Some _ | None ->
      Some "an append in a star of a class names no membership in the star of a class"

let star_append t ~term ~node m clause =
  let m = Smt_terms.index m in
  let x, l = match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} ->
        Smt_terms.index x, Smt_terms.index l
    | _ -> refuse "an append in a star names a node that is not a membership" in
  let word = term x and expression = term l in
  let codes = match Syntax.strip_applications expression with
    | _, [inside] -> class_codes inside
    | _ -> refuse "an append in a star names no star of a class" in
  let append = Reflective_strings.source_append t.strings in
  (* [⊢ w ∈ C*] for the word [w] of the membership [statement], from the
     assumed memberships in [C*] of the parts of [w] that are no
     concatenations, joined by [star_characters_append]. *)
  let rec joined w statement =
    match Syntax.strip_applications w with
    | head, [u; v] when alpha_equal head append ->
        let law = at t "star_characters_append" ["k", t.coding; "c", codes; "u", u; "v", v] in
        (match Syntax.as_conjunction (Syntax.right_side (conclusion law)) with
         | Some (first, second) ->
             let parts = Logic.conj (joined u first) (joined v second) in
             equality_modus_ponens (Conversion.sym law) parts
         | None -> refuse "the strings interface's law star_characters_append splits no word in two")
    | _ -> Conversion.assumption statement in
  close t "an append in a star of a class" clause [joined word (term m)]

(* [⊢ code (char_of n) = n] for each closed [n] that the term names so,
   by [code_char_of] with its scalar premise computed. *)
let coded t term =
  let _, statement = Syntax.strip_forall (conclusion (law t "code_char_of")) in
  let code, character = match Syntax.left_side (snd (Syntax.destruct_implication statement)) with
    | Application (code, Application (character, _, _), _) -> code, character
    | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "the strings interface's law code_char_of does not state the code of a character" in
  let rec named found = function
    | Application (f, (Application (g, n, _) as inner), _) when alpha_equal f code && alpha_equal g character
                                                               && free_variables n = [] ->
        named (if List.exists (alpha_equal n) found then found else n :: found) inner
    | Application (f, a, _) -> named (named found f) a
    | Abstraction (_, body, _) -> named found body
    | Variable _ | Constant _ -> found in
  List.map (fun n -> settled t (at t "code_char_of" ["n", n])) (named [] term)

(* [⊢ s = s'], with [s'] the term's computation and rewriting by the laws
   given and the codes of its closed characters, repeated until neither
   changes it. *)
let rec reduced t laws term =
  let evaluated = normal t term in
  let middle = Syntax.right_side (conclusion evaluated) in
  let rewritten = Rewrite.pure_rewrite_conversion ~control:t.control (laws @ coded t middle) middle in
  let result = Syntax.right_side (conclusion rewritten) in
  let step = transitivity evaluated rewritten in
  if alpha_equal result middle then step else transitivity step (reduced t laws result)

(* [⊢ a = b] when the two are [reduced] to one term. *)
let equate t laws what a b =
  let left = reduced t laws a and right = reduced t laws b in
  if alpha_equal (Syntax.right_side (conclusion left)) (Syntax.right_side (conclusion right)) then
    transitivity left (Conversion.sym right)
  else refuse (what ^ " does not compute to one word")

(* [⊢ a = b] from the hypothesis of a denied equation of the clause between
   the two, in either order, or by reflexivity when they are one term. *)
let equation clause a b =
  if alpha_equal a b then reflexivity a
  else
    let denied (literal : Clause.literal) =
      not literal.sign && Syntax.is_equation literal.atom
      && (let l, r = Syntax.destruct_equation literal.atom in
          (alpha_equal l a && alpha_equal r b) || (alpha_equal l b && alpha_equal r a)) in
    match List.find_opt denied clause with
    | Some literal ->
        let hypothesis = Conversion.assumption literal.atom in
        if alpha_equal (Syntax.left_side literal.atom) a then hypothesis else Conversion.sym hypothesis
    | None -> refuse "a comparison's clause denies no equation of the words it compares"

(* The law of the concatenations of words of the stars of classes, whose
   forward half takes a part of such a word into the star. *)
let star_factor_laws = star_append_laws

let star_factor_missing strings = lacking strings star_factor_laws

let star_factor_refusal ~node m y =
  match[@warning "-4"] operands ~node m, node y with
  | Some (_, Regex.Star (Regex.Characters _)), Some {Table.operator = Operator.Text Str.Concatenate; _} ->
      None
  | Some (_, Regex.Star (Regex.Characters _)), _ ->
      Some "a factor of a star of a class names no concatenation"
  | Some _, _ | None, _ ->
      Some "a factor of a star of a class names no membership in the star of a class"

let star_factor t ~term ~node m y k clause =
  let m = Smt_terms.index m and y = Smt_terms.index y and k = Smt_terms.index k in
  let x, l = match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} ->
        Smt_terms.index x, Smt_terms.index l
    | _ -> refuse "a factor of a star names a node that is not a membership" in
  let part = match[@warning "-4"] node y with
    | {Table.operator = Operator.Text Str.Concatenate; arguments; _} ->
        (match List.nth_opt arguments k with
         | Some z -> term (Smt_terms.index z)
         | None -> refuse "a factor of a star names no part of its concatenation")
    | _ -> refuse "a factor of a star names no concatenation" in
  let word = term x and whole = term y and expression = term l in
  let codes = match Syntax.strip_applications expression with
    | _, [inside] -> class_codes inside
    | _ -> refuse "a factor of a star names no star of a class" in
  let append = Reflective_strings.source_append t.strings in
  let member = term m in
  (* [m, x = y ⊢ y ∈ C*]: the word of [m] rewritten by the clause's denied
     equation, or by reflexivity when the concatenation is the word. *)
  let held = match Syntax.strip_applications member with
    | head, [_; language] ->
        let congruence =
          application_congruence (application_congruence (reflexivity head) (equation clause word whole))
            (reflexivity language) in
        equality_modus_ponens congruence (Conversion.assumption member)
    | _ -> refuse "a factor of a star names no membership of a word" in
  (* [⊢ v ∈ C*] for the part [v] of a word [w] whose membership in [C*] the
     theorem gives, by the forward half of [star_characters_append]. *)
  let rec factor w theorem =
    if alpha_equal w part then Some theorem
    else match Syntax.strip_applications w with
      | head, [u; v] when alpha_equal head append ->
          let law = at t "star_characters_append" ["k", t.coding; "c", codes; "u", u; "v", v] in
          let first, second = Logic.conjunct_pair (equality_modus_ponens law theorem) in
          (match factor u first with
           | Some found -> Some found
           | None -> factor v second)
      | _ -> None in
  match factor whole held with
  | Some found -> close t "a factor of a word of a star of a class" clause [found]
  | None -> refuse "a factor of a star is no part of its concatenation's word"

(* The kernel list of the terms, of the type given, by the constructors of
   the interface's words. *)
let listed t ty terms =
  match Reflective_strings.letters t.strings, Reflective_strings.empty_word t.strings with
  | Some (Constant (cons, _), _), Constant (nil, _) ->
      List.fold_right (fun x rest -> Syntax.make_applications (constant_at cons ty, [x; rest])) terms
        (constant_at nil ty)
  | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> refuse "a loop needs the strings interface's words built by constructors"

(* The law of the derivatives of expressions by the codes of literals. *)
let derivation_laws = ["literal_derivative_language"]

let derivation_missing strings = lacking strings derivation_laws

let derivation_refusal ~node m =
  match operands ~node m with
  | None -> Some "a derivation names no membership in the language of an expression"
  | Some (x, _) ->
      match[@warning "-4"] node x with
      | Some {Table.operator = Operator.Text Str.Concatenate; arguments = p :: _; _} ->
          (match[@warning "-4"] node p with
           | Some {Table.operator = Operator.Text (Str.Literal (_ :: _)); _} -> None
           | Some _ | None -> Some "a derivation names no concatenation after a nonempty literal")
      | Some _ | None -> Some "a derivation names no membership of a concatenation"

let derive t ~term ~node m clause =
  let m = Smt_terms.index m in
  let x, l = match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [x; l]; _} ->
        Smt_terms.index x, Smt_terms.index l
    | _ -> refuse "a derivation names a node that is not a membership" in
  let literal = match[@warning "-4"] node x with
    | {Table.operator = Operator.Text Str.Concatenate; arguments = p :: _; _} ->
        term (Smt_terms.index p)
    | _ -> refuse "a derivation names no membership of a concatenation" in
  let cons, character = match Reflective_strings.letters t.strings with
    | Some letters -> letters
    | None -> refuse "a derivation needs the strings interface's letters" in
  (* The codes [n₀; …] of the literal [char_of n₀ :: …] that begins the
     word of [m], as the letter roles write it. *)
  let rec codes word = match Syntax.strip_applications word with
    | head, [letter; rest] when alpha_equal head cons ->
        (match Syntax.strip_applications letter with
         | named, [n] when alpha_equal named character -> n :: codes rest
         | _ -> refuse "a derivation's literal holds a letter that is not the character of a code")
    | _ -> [] in
  let u = match codes literal with
    | n :: _ as ns -> listed t (type_of n) ns
    | [] -> refuse "a derivation's literal has no letter" in
  (* The word of the membership of the clause other than [m]: the rest of
     the word of [m] after the literal. *)
  let statement = term m in
  let rest = List.find_map (fun (literal : Clause.literal) ->
      if alpha_equal literal.atom statement then None
      else Option.map fst (membership t literal.atom)) clause in
  let rest = match rest with
    | Some w -> w
    | None -> refuse "a derivation's clause names no membership of the rest of its word" in
  (* Both premises, that the codes lie in the alphabet and are scalar
     values, by computation. *)
  let law = settled t (at t "literal_derivative_language" ["u", u; "w", rest; "r", term l]) in
  close t "a derivation of a membership" clause [law]

(* The laws of the memberships of one word that have no word in common, by
   role: of the alphabet of a true membership's word, of the expression
   that accepts every word over it, of normal intersections, and of the
   search that finds no word; and the law of the normal negation of a
   denied membership. *)
let common_word_laws =
  ["regex_language_word_over"; "everything_member"; "intersection_language"; "witness_no_word_language"]

let common_word_denial_laws = ["negation_outside_language"]

(* The memberships of a combination by their nodes, with their truths: the
   membership, its word and its expression. *)
let combination ~node ms =
  List.map (fun (m, truth) -> Option.map (fun (y, r) -> m, y, r, truth) (operands ~node m)) ms

(* Whether a combination is one true membership in the language of no word
   or of a class, which the membership laws alone deny. *)
let single = function[@warning "-4"]
  | [Some (_, _, (Regex.Empty | Regex.Characters _), true)] -> true
  | _ -> false

let no_common_word_missing strings ~node ms =
  let members = combination ~node ms in
  if single members then missing strings
  else
    let truths = List.filter_map (Option.map (fun (_, _, _, truth) -> truth)) members in
    lacking strings
      (common_word_laws
       @ (if List.for_all Fun.id truths then [] else common_word_denial_laws)
       @ (if List.exists Fun.id truths then [] else alphabet_laws))

let no_common_word_refusal ~node ?(asserted = []) x ms =
  let members = combination ~node ms in
  if List.exists Option.is_none members then
    Some (Shape "a combination of memberships names a node that is no membership in the language of an expression")
  else if List.exists (function Some (_, _, _, truth) -> truth | None -> false) members
       || covered ~node ~asserted x then None
  else
    Some (Alphabet "a combination of denied memberships is not replayed for a word that no asserted membership \
                    puts over the alphabet: a source word may hold a character beyond U+2FFFF, which no class \
                    holds")

(* The conclusion of a statement after its premises. *)
let rec consequent statement =
  if Syntax.is_implication statement then consequent (snd (Syntax.destruct_implication statement))
  else statement

(* A law with its first [n] premises, which are closed, discharged by
   computation. *)
let rec premised t n law =
  if n = 0 then law
  else
    let premise, _ = Syntax.destruct_implication (conclusion law) in
    premised t (n - 1) (Logic.modus_ponens law (decided t premise))

let no_common_word t ~term ~node ?(memberships = []) x ms fuel clause =
  let word = term (Smt_terms.index x) in
  let what = "a combination of memberships with no common word" in
  let read (m, truth) =
    let m = Smt_terms.index m in
    match[@warning "-4"] node m with
    | {Table.operator = Operator.Text Str.Member; arguments = [y; l]; _} ->
        let l = Smt_terms.index l in
        (match[@warning "-4"] node l with
         | {Table.operator = Operator.Text (Str.Regex r); _} -> term m, term (Smt_terms.index y), term l, r, truth
         | _ -> refuse "a combination of memberships names a membership in no expression")
    | _ -> refuse "a combination of memberships names a node that is not a membership" in
  let base w = ["k", t.coding; "w", w] in
  match[@warning "-4"] List.map read ms with
  | [_, y, _, Regex.Empty, true] -> close t what clause [at t "empty_language" (base y)]
  | [_, y, expression, Regex.Characters _, true] ->
      (* The class's letters in the alphabet compute to none. *)
      close t what clause
        [at t "characters_letters_language" (("c", class_codes expression) :: base y);
         at t "no_characters_language" (base y)]
  | members ->
      (* [y = x ⇒ (m ⇔ m')] for the membership [m] of a word [y] other than
         [x], [m'] being that of [x], from the clause's equation of the two
         words, in either orientation. *)
      let equated y statement =
        let found = List.find_map (fun (literal : Clause.literal) ->
            if literal.sign || not (Syntax.is_equation literal.atom) then None
            else
              let a, b = Syntax.destruct_equation literal.atom in
              if alpha_equal a y && alpha_equal b word then Some (literal.atom, false)
              else if alpha_equal a word && alpha_equal b y then Some (literal.atom, true)
              else None) clause in
        match found with
        | None -> refuse "a combination of memberships of another word names no equation of the two words"
        | Some (equation, reversed) ->
            let assumed = Conversion.assumption equation in
            let rule = if reversed then Conversion.sym assumed else assumed in
            Logic.discharge equation (Rewrite.pure_rewrite_conversion ~control:t.control [rule] statement) in
      let transported = List.filter_map (fun (statement, y, _, _, _) ->
          if alpha_equal y word then None else Some (equated y statement)) members in
      (* [x] is over the alphabet: the word of a true membership, or one
         that the asserted memberships put over it. *)
      let alphabet = match List.find_opt (fun (_, _, _, _, truth) -> truth) members with
        | Some (_, _, expression, _, _) -> at t "regex_language_word_over" ["k", t.coding; "w", word; "r", expression]
        | None -> over t memberships word in
      let everything = at t "everything_member" (base word) in
      let named role law = match membership t law with
        | Some (_, expression) -> expression
        | None -> refuse ("the strings interface's law " ^ role ^ " names no membership") in
      (* The common language, from the expression of every word over the
         alphabet, met with the expression of each true membership and the
         normal negation of each denied one, as the engine meets them. *)
      let met (common, facts) (_, _, expression, _, truth) =
        let part, denial =
          if truth then expression, []
          else
            let law = at t "negation_outside_language" ["k", t.coding; "r", expression; "w", word] in
            named "negation_outside_language" (consequent (conclusion law)), [law] in
        let law = at t "intersection_language" ["k", t.coding; "r", common; "t", part; "w", word] in
        named "intersection_language" (Syntax.left_side (conclusion law)), (law :: denial) @ facts in
      let common, facts =
        List.fold_left met (named "everything_member" (Syntax.left_side (conclusion everything)), []) members in
      let numerals = match Computation.numerals (Lazy.force t.decider) with
        | Some numerals -> numerals
        | None -> refuse "a combination of memberships needs the numerals of the search's fuel" in
      let fuel = Evaluation.natural_machine_term numerals (Smt_terms.index fuel) in
      (* The search finds no word of the common language, both premises,
         that the letters' intervals are nonempty and that the search ends
         so, by computation. *)
      let empty = premised t 2
          (at t "witness_no_word_language" ["k", t.coding; "r", common; "fuel", fuel; "u", word]) in
      close t what clause ((empty :: alphabet :: everything :: transported) @ facts)

(* [⊢ ¬(a = b)] for two closed lists whose lengths compute to different
   numbers, by the length of the interface's words at their letters. *)
let lengths_differ t denial =
  let equation = Syntax.destruct_negation denial in
  let a, _ = Syntax.destruct_equation equation in
  let length = match Reflective_strings.source_length t.strings, type_of a with
    | Constant (length, _), Type_application (_, [letter], _) -> constant_at length letter
    | (Variable _ | Constant _ | Application _ | Abstraction _), (Type_variable _ | Type_application _) -> refuse "a loop needs the strings interface's length as a constant" in
  let lengths = application_congruence (reflexivity length) (Conversion.assumption equation) in
  let apart = decided t (Syntax.make_negation (conclusion lengths)) in
  Logic.not_intro (Logic.discharge equation (Logic.modus_ponens (Logic.not_elim apart) lengths))

(* [⊢ [a₀; …] = [b₀; …]] from [⊢ aₖ = bₖ] for each [k], the lists of the
   type given. *)
let listed_equal t ty equations =
  match Reflective_strings.letters t.strings, Reflective_strings.empty_word t.strings with
  | Some (Constant (cons, _), _), Constant (nil, _) ->
      List.fold_right (fun equation rest ->
          application_congruence (application_congruence (reflexivity (constant_at cons ty)) equation) rest)
        equations (reflexivity (constant_at nil ty))
  | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> refuse "a loop needs the strings interface's words built by constructors"

(* The comparison of the nodes [s] and [u] of a clause from a side, as the
   engine reads them: their components in the side's order, and the kernel
   lists of the words that the side reads of them, the components' words
   from the front, and from the back their reversals in reverse order,
   [⊢ reverse (concat ws) = concat vs] ([reverse_concat]), with [reverse]
   the reversal of words. [compared] proves a law's premise
   [concat vs = concat vs'] from the clause's hypothesis [s = u]. *)
type comparison = {
  xs : int list;
  ys : int list;
  read_s : term;
  read_u : term;
  reverse : term option;
  compared : term -> thm;
}

(* An equation of words, as the side of a comparison reads them. *)
let under c equation = match c.reverse with
  | Some reverse -> application_congruence (reflexivity reverse) equation
  | None -> equation

(* The word that the side of a comparison reads of a word. *)
let side_word c word = match c.reverse with
  | Some reverse -> make_application (reverse, word)
  | None -> word

(* The first [k] entries of a list. *)
let first k = List.filteri (fun at _ -> at < k)

let comparison t ~term ~node direction s u clause =
  let s = Smt_terms.index s and u = Smt_terms.index u in
  let back = match direction with Engine.Front -> false | Engine.Back -> true in
  let order xs = if back then List.rev xs else xs in
  let components p = match[@warning "-4"] node p with
    | {Table.operator = Operator.Text Str.Concatenate; arguments; _} -> List.map Smt_terms.index arguments
    | _ -> [p] in
  let carrier = Reflective_strings.carrier t.strings in
  let words p = listed t carrier (List.map term (components p)) in
  let sides p =
    if not back then words p, None
    else
      let reversal = at t "reverse_concat" ["xss", words p] in
      match Syntax.right_side (conclusion reversal), Syntax.left_side (conclusion reversal) with
      | Application (_, read, _), Application (reverse, _, _) -> read, Some (reversal, reverse)
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> refuse "the strings interface's law reverse_concat does not concatenate reversals" in
  let read_s, reversal_s = sides s and read_u, reversal_u = sides u in
  let c = {xs = order (components s); ys = order (components u); read_s; read_u;
           reverse = Option.map snd reversal_s; compared = (fun _ -> refuse "unreachable")} in
  let joins = [law t "append_nil"] in
  (* [⊢ concat vs = p'] for the list [vs] that the side reads of the node
     [p], with [p'] its term, or the reversal of its term. *)
  let joined concatenation p = function
    | None -> equate t joins "a compared word" concatenation (term p)
    | Some (reversal, reverse) ->
        (match Syntax.left_side (conclusion reversal) with
         | Application (_, concatenated, _) ->
             transitivity (Conversion.sym reversal)
               (application_congruence (reflexivity reverse) (equate t joins "a compared word" concatenated (term p)))
         | Variable _ | Constant _ | Abstraction _ -> refuse "the strings interface's law reverse_concat reverses no concatenation") in
  let compared equal =
    transitivity (joined (Syntax.left_side equal) s reversal_s)
      (transitivity (under c (equation clause (term s) (term u)))
         (Conversion.sym (joined (Syntax.right_side equal) u reversal_u))) in
  {c with compared}

(* [length [w₀; …; wₖ₋₁]] for the words of the first [k] nodes, which
   computes to [k], so that no numeral need be written. *)
let count t ~term k nodes =
  let carrier = Reflective_strings.carrier t.strings in
  match Reflective_strings.source_length t.strings with
  | Constant (length, _) -> make_application (constant_at length carrier, listed t carrier (List.map term (first k nodes)))
  | Variable _ | Application _ | Abstraction _ -> refuse "a comparison needs the strings interface's length as a constant"

(* [⊢ take n vs = take n vs'], a law's premise that the first [k]
   components of a comparison agree, from the clause's equations of them,
   each as the side reads it. *)
let agreed t ~term c clause k initial =
  if List.length c.xs < k || List.length c.ys < k then refuse "a comparison agrees on components it does not have";
  let prefix = listed_equal t (Reflective_strings.carrier t.strings)
      (List.map2 (fun a b -> under c (equation clause (term a) (term b))) (first k c.xs) (first k c.ys)) in
  let side_of statement = Syntax.right_side (conclusion statement) in
  transitivity (equate t [] "the agreed components" (Syntax.left_side initial) (Syntax.left_side (conclusion prefix)))
    (transitivity prefix
       (Conversion.sym (equate t [] "the agreed components" (Syntax.right_side initial) (side_of prefix))))

(* The conclusion of a law's instance whose premises, in order, the
   functions given prove from their statements. *)
let discharged what instance provers =
  List.fold_left (fun instance prove ->
      if not (Syntax.is_implication (conclusion instance)) then refuse (what ^ " has a law with fewer premises");
      let premise, _ = Syntax.destruct_implication (conclusion instance) in
      let proof = prove premise in
      if not (alpha_equal (conclusion proof) premise) then refuse (what ^ " does not meet a premise of its law");
      Logic.modus_ponens instance proof) instance provers

(* [⊢ a = b] for an equation whose sides compute to one term. *)
let computes t what statement =
  let a, b = Syntax.destruct_equation statement in
  let left = normal t a and right = normal t b in
  if not (alpha_equal (Syntax.right_side (conclusion left)) (Syntax.right_side (conclusion right))) then
    refuse (what ^ " does not compute to one term");
  transitivity left (Conversion.sym right)

(* [⊢ a = b] from [⊢ a' = b'], with [a'] the word that the side of the
   comparison reads of [a]: from the back, [a = reverse (reverse a) =
   reverse b'], which is [b] by [reverse_reverse] when [b'] is the
   reversal of [b], and its computation otherwise. *)
let unreversed t c met =
  match c.reverse with
  | None -> met
  | Some reverse ->
      let a = match Syntax.left_side (conclusion met) with
        | Application (_, a, _) -> a
        | Variable _ | Constant _ | Abstraction _ -> refuse "a comparison from the back concludes no equation of reversals" in
      let involution word = at t "reverse_reverse" ["xs", word] in
      let reversed = transitivity (Conversion.sym (involution a)) (application_congruence (reflexivity reverse) met) in
      match Syntax.right_side (conclusion reversed) with
      | Application (_, Application (f, b, _), _) when alpha_equal f reverse -> transitivity reversed (involution b)
      | (Variable _ | Constant _ | Application _ | Abstraction _) as right -> transitivity reversed (normal t right)

let loop t ~term ~node ~constructors direction s u i j clause =
  let natural what n = match Graded_rational.natural_index n with
    | Some n -> n
    | None -> refuse ("a loop's " ^ what ^ " is out of range") in
  let i = natural "first position" i and j = natural "second position" j in
  let back = match direction with Engine.Front -> false | Engine.Back -> true in
  let read xs = if back then List.rev xs else xs in
  let c = comparison t ~term ~node direction s u clause in
  let xs = c.xs and ys = c.ys and read_s = c.read_s and read_u = c.read_u in
  let x = match List.nth_opt xs i, List.nth_opt ys j with
    | Some x, Some y when x = y && i < j -> term x
    | _ -> refuse "a loop names no component that comes again later" in
  (* The concatenations of what the side reads agree after the first [i]
     components ([concat_drop_agree], at the length of a list of [i]). *)
  let count k nodes = count t ~term k nodes in
  let agreement = at t "concat_drop_agree" ["as", read_s; "bs", read_u; "n", count i xs] in
  let remainders = discharged "a loop" agreement [c.compared; agreed t ~term c clause i] in
  let side_of statement = Syntax.right_side (conclusion statement) in
  (* Through the codes of the letters, by [map code], which
     [unicode_language] names, the word of [x] read from the side meets
     itself again after the codes [w] of the literals between, in their
     order in [u]. *)
  let transport = law t "unicode_language" in
  let encode = match Syntax.strip_applications (snd (Syntax.strip_forall (conclusion transport))) with
    | _, [coded; _] ->
        (match Syntax.strip_applications coded with
         | _, [Application (encode, _, _); _] -> encode
         | _, ([] | (Variable _ | Constant _ | Application _ | Abstraction _) :: _) -> refuse "the strings interface's law unicode_language reads no word through its codes")
    | _ -> refuse "the strings interface's law unicode_language relates no two memberships" in
  let laws = [law t "map_append"; law t "reverse_map"] in
  let met = application_congruence (reflexivity encode) remainders in
  let left = reduced t laws (Syntax.left_side (conclusion met))
  and right = reduced t laws (Syntax.right_side (conclusion met)) in
  let spelled = read (List.filteri (fun k _ -> i <= k && k < j) ys) in
  let word = List.fold_right (fun y rest -> Syntax.make_applications (Reflective_strings.source_append t.strings, [term y; rest]))
      spelled (Reflective_strings.empty_word t.strings) in
  let w = side_of (reduced t laws (make_application (encode, word))) in
  (* The remainders after [x] in [s] and after its later place in [u]. *)
  let concat, drop = match Syntax.left_side (conclusion remainders) with
    | Application (concat, Application (Application (drop, _, _), _, _), _) -> concat, drop
    | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "the strings interface's law concat_drop_agree concatenates no remainder" in
  let remainder list k nodes =
    make_application (encode, make_application (concat, Syntax.make_applications (drop, [count k nodes; list]))) in
  let loop_law = law t "loop_member" in
  let side = match Option.bind (variable loop_law "d") (fun d -> constructors (type_of d)) with
    | Some [front; back'] -> if back then back' else front
    | Some _ | None -> refuse "the side of the strings interface's law loop_member is no datatype of two sides" in
  (* Its first premise, that [w] lies in the alphabet, by computation, and
     its second, that [w] is not empty, by its length. *)
  let instance = at t "loop_member" ["d", side; "w", w; "z", make_application (encode, x);
                                     "q", remainder read_s (i + 1) xs; "q'", remainder read_u (j + 1) ys] in
  let premise_of instance = fst (Syntax.destruct_implication (conclusion instance)) in
  let instance = Logic.modus_ponens instance (decided t (premise_of instance)) in
  let instance = Logic.modus_ponens instance (lengths_differ t (premise_of instance)) in
  let premise, _ = Syntax.destruct_implication (conclusion instance) in
  let premise_left = reduced t laws (Syntax.left_side premise)
  and premise_right = reduced t laws (Syntax.right_side premise) in
  if not (alpha_equal (side_of premise_left) (side_of left) && alpha_equal (side_of premise_right) (side_of right)) then
    refuse "a loop's word does not meet itself again as loop_member states it";
  let member = Logic.modus_ponens instance
      (transitivity premise_left
         (transitivity (Conversion.sym left) (transitivity met (transitivity right (Conversion.sym premise_right))))) in
  let expression = match Syntax.strip_applications (conclusion member) with
    | _, [_; language] ->
        (match Syntax.strip_applications language with
         | _, [_; expression] -> expression
         | _ -> refuse "the strings interface's law loop_member names no language of an expression")
    | _ -> refuse "the strings interface's law loop_member names no membership" in
  close t "a loop" clause [member; at t "unicode_language" ["x", x; "r", expression]]

(* The laws of lengths, by role. *)
let length_laws = ["length_append"; "length_zero"]

let length_missing strings = lacking strings length_laws

(* [length (a ++ b) = length a + length b] by [length_append] down the
   right of the word [x₀ ++ (x₁ ++ ⋯)] of [k] components, once for each
   component but the last. *)
let rec appended t k word =
  if k <= 1 then []
  else match Syntax.strip_applications word with
    | head, [a; b] when alpha_equal head (Reflective_strings.source_append t.strings) ->
        at t "length_append" ["xs", a; "ys", b] :: appended t (k - 1) b
    | _ -> refuse "the term of a concatenation does not append its components"

(* The components of a node, its arguments when it is a concatenation. *)
let components ~node p = match[@warning "-4"] node p with
  | {Table.operator = Operator.Text Str.Concatenate; arguments; _} -> List.map Smt_terms.index arguments
  | _ -> [p]

(* The position of a component, as a count. *)
let position what n = match Graded_rational.natural_index n with
  | Some n -> n
  | None -> refuse (what ^ " names a position out of range")

let length_facts t ~arithmetic ~term ~node lemma clause =
  let length_of word = make_application (Reflective_strings.source_length t.strings, word) in
  match[@warning "-4"] lemma with
  | Lemma.LengthNonnegative x ->
      Linear_arithmetic.nonnegative arithmetic ~context:t.context ~bound:t.bound
        [length_of (term (Smt_terms.index x))]
  | Lemma.LengthConcatenation u ->
      let u = Smt_terms.index u in
      let count = match[@warning "-4"] node u with
        | {Table.operator = Operator.Text Str.Concatenate; arguments; _} -> List.length arguments
        | _ -> refuse "the length of a concatenation names a node that is not one" in
      (match count, clause with
       | 0, [{Clause.sign = true; atom}] -> [decided t atom]
       | 0, _ -> refuse "the length of an empty concatenation has a clause of another shape"
       | _ -> appended t count (term u))
  | Lemma.Cycle (s, i, j) ->
      (* [ℓ(s) = ℓ(xᵢ)] from [s = xᵢ], the lengths of the components of [s]
         along it, each nonnegative, and [¬(ℓ(xⱼ) = 0)] from [¬(xⱼ = ε)] by
         [length_zero]. *)
      let s = Smt_terms.index s in
      let parts = components ~node s in
      let i = position "a cycle" i and j = position "a cycle" j in
      (match List.nth_opt parts i, List.nth_opt parts j, clause with
       | Some x, Some y, [_; {Clause.sign = true; atom = empty}] when i <> j ->
           let x = term x and y = term y in
           let length = Reflective_strings.source_length t.strings in
           let lengths = application_congruence (reflexivity length) (equation clause (term s) x) in
           let law = at t "length_zero" ["xs", y] in
           let measured, emptied = Syntax.destruct_equation (conclusion law) in
           if not (alpha_equal emptied empty) then refuse "a cycle's empty word is not that of length_zero";
           let nonzero = Logic.not_intro (Logic.discharge measured
               (Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Syntax.make_negation empty)))
                  (equality_modus_ponens law (Conversion.assumption measured)))) in
           appended t (List.length parts) (term s) @ [lengths; nonzero]
           @ Linear_arithmetic.nonnegative arithmetic ~context:t.context ~bound:t.bound
               (List.map (fun k -> length_of (term k)) parts)
       | _ -> refuse "a cycle names no two components of its word")
  | _ -> refuse "a length lemma that arithmetic refutes names a lemma of another kind"

(* The proof of the atom of a positive literal of a clause, in either
   orientation of an equation: itself when that atom is the target, and
   otherwise falsity from the literal's hypothesis, the atom's denial.
   Computation would read that denial as falsity, so the clause is closed
   without it. *)
let affirmed ?target what clause proof =
  let oriented (literal : Clause.literal) =
    if not literal.sign then None
    else if alpha_equal literal.atom (conclusion proof) then Some proof
    else if Syntax.is_equation (conclusion proof) && alpha_equal literal.atom (conclusion (Conversion.sym proof))
    then Some (Conversion.sym proof)
    else None in
  match List.find_map (fun literal -> Option.map (fun proof -> literal, proof) (oriented literal)) clause with
  | Some ({Clause.atom; _}, proof) when Option.fold ~none:false ~some:(alpha_equal atom) target -> proof
  | Some (literal, proof) -> Logic.modus_ponens (Logic.not_elim (Conversion.assumption (Clause.hypothesis literal))) proof
  | None -> refuse (what ^ " concludes no atom of its clause")

let length ?target t ~term lemma clause =
  match[@warning "-4"] lemma, clause with
  | Lemma.LengthLiteral _, [{Clause.atom; _}] -> affirmed ?target "the length of a literal" clause (decided t atom)
  | Lemma.LengthLiteral _, _ -> refuse "the length of a literal has a clause of another shape"
  | Lemma.EmptyLength x, _ ->
      close ?target t "the empty word's length" clause [at t "length_zero" ["xs", term (Smt_terms.index x)]]
  | _ -> refuse "a length lemma that its laws close names a lemma of another kind"

(* The laws of evaluations, by role. *)
let evaluation_laws = ["accepts_language"]

let evaluation_missing strings = lacking strings evaluation_laws

let evaluation_refusal ~node u =
  match[@warning "-4"] node u with
  | None -> Some "an evaluation names an absent node"
  | Some {Table.operator = Operator.Text (Str.Length | Str.Substring | Str.At | Str.Prefix | Str.Suffix | Str.Member); _} ->
      None
  | Some _ -> Some "an evaluation of a string operation that quotation does not read is not replayed"

let evaluate ?target t clause =
  match clause with
  | [{Clause.sign = true; atom}] when Syntax.is_equation atom ->
      let a, b = Syntax.destruct_equation atom in
      let left = normal t a and right = normal t b in
      if not (alpha_equal (Syntax.right_side (conclusion left)) (Syntax.right_side (conclusion right))) then
        refuse "an evaluation does not compute to its value";
      affirmed ?target "an evaluation" clause (transitivity left (Conversion.sym right))
  | [{Clause.atom; _}] ->
      (match membership t atom with
       | Some (word, expression) ->
           close ?target t "an evaluation" clause
             [at t "accepts_language" ["k", t.coding; "u", word; "r", expression]]
       | None -> refuse "an evaluation has a clause of another shape")
  | _ -> refuse "an evaluation has a clause of another shape"

(* The laws of the comparisons of components, by role. *)
let comparison_laws =
  ["append_assoc"; "reverse_concat"; "append_nil"; "code_char_of"; "reverse_reverse"; "length_reverse";
   "agreeing_factors_equal"; "factors_beyond"]

let comparison_missing strings =
  match lacking strings comparison_laws with
  | Some reason -> Some reason
  | None ->
      match Reflective_strings.letters strings, Reflective_strings.empty_word strings,
            Reflective_strings.source_length strings with
      | Some (Constant _, _), Constant _, Constant _ -> None
      | _, _, (Variable _ | Constant _ | Application _ | Abstraction _) -> Some "a comparison needs the strings interface's words, letters and length as constants"

(* The laws of the comparisons that split a component or meet its
   letters, by role, beyond those of {!comparison_laws}. *)
let split_laws = ["agreeing_factors_extend"; "agreeing_factors_letters"; "agreeing_factors_letter"]

let split_missing strings =
  match comparison_missing strings with
  | Some reason -> Some reason
  | None -> lacking strings split_laws

let split_refusal = function[@warning "-4"]
  | Lemma.AtomSplit (Engine.Back, _, _, _) | Lemma.LetterSplit (Engine.Back, _, _, _) ->
      Some "a split of a component from the back, which the engine does not send, is not replayed"
  | _ -> None

(* The first letter and the rest of the nonempty literal that a word
   computes to. *)
let letter t word =
  match Reflective_strings.letters t.strings,
        Syntax.strip_applications (Syntax.right_side (conclusion (normal t word))) with
  | Some (Constant (cons, _), _), (Constant (head, _), [c; rest]) when head = cons -> Some (c, rest)
  | _, ((Variable _ | Constant _ | Application _ | Abstraction _), _) -> None

let compare ?target t ~term ~node lemma clause =
  match[@warning "-4"] lemma with
  | Lemma.Associate (u, v) ->
      let laws = [law t "append_assoc"; law t "append_nil"] in
      affirmed ?target "an association" clause
        (equate t laws "an association" (term (Smt_terms.index u)) (term (Smt_terms.index v)))
  | Lemma.Unify (direction, s, u, i) ->
      let i = position "a unification" i in
      let c = comparison t ~term ~node direction s u clause in
      let x, y = match List.nth_opt c.xs i, List.nth_opt c.ys i with
        | Some x, Some y -> term x, term y
        | _ -> refuse "a unification names no components at its position" in
      let length_of word = make_application (Reflective_strings.source_length t.strings, word) in
      let lengths = equation clause (length_of x) (length_of y) in
      let same = match c.reverse with
        | None -> lengths
        | Some _ ->
            transitivity (at t "length_reverse" ["xs", x])
              (transitivity lengths (Conversion.sym (at t "length_reverse" ["xs", y]))) in
      let instance = at t "agreeing_factors_equal"
          ["as", c.read_s; "bs", c.read_u; "i", count t ~term i c.xs; "a", side_word c x; "b", side_word c y] in
      let met = discharged "a unification" instance
          [c.compared; agreed t ~term c clause i; computes t "a component"; computes t "a component"; (fun _ -> same)] in
      affirmed ?target "a unification" clause (unreversed t c met)
  | Lemma.EndpointEmpty (direction, s, u, j) | Lemma.EndpointConflict (direction, s, u, j) ->
      let what = "an endpoint" in
      let j = position what j in
      let c = comparison t ~term ~node direction s u clause in
      let n = List.length c.xs in
      if j < n then refuse (what ^ " names a component before the end of its other word");
      let y = match List.nth_opt c.ys j with
        | Some y -> term y
        | None -> refuse (what ^ " names no component at its position") in
      let instance = at t "factors_beyond" ["as", c.read_s; "bs", c.read_u; "j", count t ~term j c.ys; "b", side_word c y] in
      let empty = discharged what instance [c.compared; agreed t ~term c clause n; computes t "a component"; decided t] in
      (match[@warning "-4"] lemma with
       | Lemma.EndpointConflict _ ->
           Logic.modus_ponens (Logic.not_elim (lengths_differ t (Syntax.make_negation (conclusion empty)))) empty
       | _ -> affirmed ?target what clause (unreversed t c empty))
  | Lemma.LetterConflict (direction, s, u, i) ->
      (* The end letters of two literals at one position agree by
         [agreeing_factors_letters], and so their codes, which compute to
         different numbers ([code_char_of]). *)
      let what = "a letter conflict" in
      let i = position what i in
      let c = comparison t ~term ~node direction s u clause in
      let x, y = match List.nth_opt c.xs i, List.nth_opt c.ys i with
        | Some x, Some y -> side_word c (term x), side_word c (term y)
        | _ -> refuse (what ^ " names no components at its position") in
      (match letter t x, letter t y with
       | Some (first, rest), Some (other, rest') ->
           let instance = at t "agreeing_factors_letters"
               ["as", c.read_s; "bs", c.read_u; "i", count t ~term i c.xs; "c", first; "a", rest; "d", other; "b", rest'] in
           let same = discharged what instance
               [c.compared; agreed t ~term c clause i; computes t "a component"; computes t "a component"] in
           let _, statement = Syntax.strip_forall (conclusion (law t "code_char_of")) in
           let code = match Syntax.left_side (snd (Syntax.destruct_implication statement)) with
             | Application (code, _, _) -> code
             | _ -> refuse "the strings interface's law code_char_of does not state the code of a character" in
           let codes = application_congruence (reflexivity code) same in
           let numbers = transitivity (Conversion.sym (reduced t [] (Syntax.left_side (conclusion codes))))
               (transitivity codes (reduced t [] (Syntax.right_side (conclusion codes)))) in
           let apart = decided t (Syntax.make_negation (conclusion numbers)) in
           Logic.modus_ponens (Logic.not_elim apart) numbers
       | _ -> refuse (what ^ " names components that are not nonempty literals"))
  | Lemma.AtomSplit (Engine.Front, s, u, i) ->
      let what = "an atom split" in
      let i = position what i in
      let c = comparison t ~term ~node Engine.Front s u clause in
      let x, y = match List.nth_opt c.xs i, List.nth_opt c.ys i with
        | Some x, Some y -> term x, term y
        | _ -> refuse (what ^ " names no components at its position") in
      let instance = at t "agreeing_factors_extend"
          ["as", c.read_s; "bs", c.read_u; "i", count t ~term i c.xs; "a", x; "b", y] in
      let extended = discharged what instance
          [c.compared; agreed t ~term c clause i; computes t "a component"; computes t "a component"] in
      close ?target t what clause [extended]
  | Lemma.LetterSplit (Engine.Front, s, u, i) ->
      let what = "a letter split" in
      let i = position what i in
      let c = comparison t ~term ~node Engine.Front s u clause in
      let x, y = match List.nth_opt c.xs i, List.nth_opt c.ys i with
        | Some x, Some y -> term x, term y
        | _ -> refuse (what ^ " names no components at its position") in
      (match letter t y with
       | Some (first, _) ->
           let instance = at t "agreeing_factors_letter"
               ["as", c.read_s; "bs", c.read_u; "i", count t ~term i c.xs; "a", x; "c", first] in
           let split = discharged what instance
               [c.compared; agreed t ~term c clause i; computes t "a component"; computes t "a component"] in
           close ?target t what clause [split]
       | None -> refuse (what ^ " names a component that is not a literal"))
  | _ -> refuse "a comparison names a lemma of another kind"
