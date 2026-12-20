[@@@warning "+4"]

(** Source words reach theorem authority only through checked transport. *)
open Kernel
open Syntax

type reversal = { operation : term; append_law : thm; involution : thm }
type slicing = { take : term; drop : term }
type letters = { cons : term; character : term }
type membership = { language : term; member : term }

type t = {
  entry : Reflection_registry.entry;
  carrier : simple_type;
  source_append : term; source_length : term; empty_word : term;
  reversal : reversal option;
  slicing : slicing option;
  coding : term option;
  first_difference : term option;
  letters : letters option;
  membership : membership option;
}

let refuse message = Refusal.refuse ("string reflection: " ^ message)
let require condition message = if not condition then refuse message
let arrow arguments result = List.fold_right (fun argument result -> make_function_type (argument, result)) arguments result

type limits = { max_nodes : int; max_depth : int }
let default_limits = {max_nodes = 50_000; max_depth = 64}
exception Refused of string
let unsupported message = raise (Refused message)

type syntax = Term of term | Type of simple_type
let preflight ~step limits terms =
  let remaining = ref limits.max_nodes and todo = ref [] in
  let add depth node =
    step ();
    if depth > limits.max_depth || !remaining = 0 then unsupported "input syntax exceeds the quotation bound";
    decr remaining; todo := (depth, node) :: !todo in
  List.iter (fun term -> add 0 (Term term)) terms;
  while !todo <> [] do
    match !todo with
    | [] -> ()
    | (depth, node) :: rest ->
        todo := rest;
        let add node = add (depth + 1) node in
        (match node with
         | Term (Variable { var_ty = ty; _ } | Constant (_, ty)) -> add (Type ty)
         | Term (Application (left, right, _)) -> add (Term left); add (Term right)
         | Term (Abstraction (left, right, _)) -> add (Term (var_term left)); add (Term right)
         | Type (Type_variable _) -> ()
         | Type (Type_application (_, arguments, _)) -> List.iter (fun ty -> add (Type ty)) arguments)
  done

let create ?control signature entry =
  let control = Search_control.resolve control in
  Reflection_registry.validate ~control signature entry;
  require (entry.Reflection_registry.handler = "string") "expected the string adapter handler";
  let carrier = entry.carrier in
  let term name = Search_control.step control; Reflection_registry.term entry name in
  let typed name ty = let value = term name in
    require (type_equal (type_of value) ty) ("wrong type for role " ^ name); value in
  let source_append = typed "source_append" (arrow [carrier; carrier] carrier)
  and source_length = typed "source_length" (arrow [carrier] nat_type)
  and empty_word = typed "empty_word" carrier in
  let check_source_law role expected theorem =
    require (context theorem = [] && hypotheses theorem = [] && free_variables (conclusion theorem) = [])
      (role ^ " must be a closed unconditional theorem");
    (try preflight ~step:(fun () -> Search_control.step control) default_limits [expected; conclusion theorem]
     with Refused message -> refuse (role ^ ": " ^ message));
    let arguments, body = strip_forall expected in
    let quantified, _ = strip_forall (conclusion theorem) in
    require (List.length quantified = List.length arguments) (role ^ " has another universal operand count");
    let operands, specialised = Logic.specialise_all_variables [] theorem in
    let terms, types = try Matching.first_order [] (conclusion specialised) body
      with Matching.Match_miss _ -> refuse (role ^ " has another source operation or law scheme") in
    require (List.length terms = List.length arguments
             && List.for_all (fun (value, (variable : var)) ->
                  List.exists (term_equal value) arguments
                  && List.exists (fun bound -> term_equal (var_term variable) bound
                       || term_equal (var_term variable) (instantiate types bound)) operands) terms)
      (role ^ " must quantify exactly the actual word operands");
    let theorem = Conversion.instantiate_substitution (terms, types) specialised
        |> Logic.generalise_list arguments in
    require (alpha_equal (conclusion theorem) expected) (role ^ " has another exact law scheme");
    require (Signature.admits signature theorem) (role ^ " is outside the receiving signature");
    theorem in

  let reversal =
    match List.assoc_opt "source_reverse" entry.terms,
          List.assoc_opt "reverse_append" entry.facts, List.assoc_opt "reverse_reverse" entry.facts with
    | None, None, None -> None
    | Some operation, Some append_law, Some involution ->
        require (type_equal (type_of operation) (arrow [carrier] carrier)) "wrong type for role source_reverse";
        let left = make_variable ("reverse_left", carrier) and right = make_variable ("reverse_right", carrier) in
        let reverse value = make_application (operation, value)
        and append left right = make_applications (source_append, [left; right]) in
        let append_law = check_source_law "reverse_append"
            (make_iterated_forall ([left; right], make_equation (reverse (append left right), append (reverse right) (reverse left))))
            append_law in
        let involution = check_source_law "reverse_reverse"
            (make_forall (left, make_equation (reverse (reverse left), left))) involution in
        Some {operation; append_law; involution}
    | _ -> refuse "right cancellation needs source_reverse, reverse_append and reverse_reverse together" in
  (match List.assoc_opt "natural_add" entry.terms, List.assoc_opt "length_append" entry.facts with
    | None, None -> ()
    | Some addition, Some law ->
        require (type_equal (type_of addition) (arrow [nat_type; nat_type] nat_type))
          "wrong type for role natural_add";
        let left = make_variable ("length_left", carrier) and right = make_variable ("length_right", carrier) in
        let length value = make_application (source_length, value) in
        let expected = make_iterated_forall ([left; right], make_equation
            (length (make_applications (source_append, [left; right])),
             make_applications (addition, [length left; length right]))) in
        ignore (check_source_law "length_append" expected law)
    | _ -> refuse "symbolic append lengths need natural_add and length_append together");
  let slicing =
    let whole_take = List.assoc_opt "take_length" entry.facts
    and whole_drop = List.assoc_opt "drop_length" entry.facts in
    let length_roles = List.exists (fun name -> List.mem_assoc name entry.terms) ["natural_le"; "natural_subtract"]
        || List.exists (fun name -> List.mem_assoc name entry.facts) ["length_take"; "length_take_le"; "length_drop"] in
    match List.assoc_opt "source_take" entry.terms, List.assoc_opt "source_drop" entry.terms,
          List.assoc_opt "take_drop" entry.facts, List.assoc_opt "take_append_length" entry.facts,
          List.assoc_opt "drop_append_length" entry.facts with
    | None, None, None, None, None ->
        require (Option.is_none whole_take && Option.is_none whole_drop && not length_roles)
          "slice length and whole-word laws require the source slicing capability";
        None
    | Some take, Some drop, Some reconstruct, Some prefix, Some suffix ->
        require (type_equal (type_of take) (arrow [nat_type; carrier] carrier)) "wrong type for role source_take";
        require (type_equal (type_of drop) (arrow [nat_type; carrier] carrier)) "wrong type for role source_drop";
        let amount = make_variable ("slice_count", nat_type)
        and word = make_variable ("slice_word", carrier)
        and left = make_variable ("slice_left", carrier)
        and right = make_variable ("slice_right", carrier) in
        let slice operation amount word = make_applications (operation, [amount; word])
        and append left right = make_applications (source_append, [left; right]) in
        ignore (check_source_law "take_drop"
            (make_iterated_forall ([amount; word], make_equation
                (append (slice take amount word) (slice drop amount word), word))) reconstruct);
        let count = make_application (source_length, left) and joined = append left right in
        ignore (check_source_law "take_append_length"
            (make_iterated_forall ([left; right], make_equation (slice take count joined, left))) prefix);
        ignore (check_source_law "drop_append_length"
            (make_iterated_forall ([left; right], make_equation (slice drop count joined, right))) suffix);
        (match whole_take, whole_drop with
          | None, None -> ()
          | Some first, Some second ->
              let count = make_application (source_length, word) in
              ignore (check_source_law "take_length"
                  (make_forall (word, make_equation (slice take count word, word))) first);
              ignore (check_source_law "drop_length"
                  (make_forall (word, make_equation (slice drop count word, empty_word))) second)
          | _ -> refuse "whole-word cuts need take_length and drop_length together");
        (match List.assoc_opt "natural_le" entry.terms, List.assoc_opt "natural_subtract" entry.terms,
                List.assoc_opt "length_take" entry.facts, List.assoc_opt "length_take_le" entry.facts,
                List.assoc_opt "length_drop" entry.facts with
          | None, None, None, None, None -> ()
          | Some less_equal, Some subtract, Some take_bounded, Some take_bound, Some drop_length ->
              require (type_equal (type_of less_equal) (arrow [nat_type; nat_type] prop_type)) "wrong type for role natural_le";
              require (type_equal (type_of subtract) (arrow [nat_type; nat_type] nat_type)) "wrong type for role natural_subtract";
              let length value = make_application (source_length, value)
              and le left right = make_applications (less_equal, [left; right]) in
              let take_length = length (slice take amount word) in
              ignore (check_source_law "length_take"
                  (make_iterated_forall ([amount; word], make_implication
                      (le amount (length word), make_equation (take_length, amount)))) take_bounded);
              ignore (check_source_law "length_take_le"
                  (make_iterated_forall ([amount; word], le take_length amount)) take_bound);
              ignore (check_source_law "length_drop"
                  (make_iterated_forall ([amount; word], make_equation (length (slice drop amount word),
                      make_applications (subtract, [length word; amount])))) drop_length)
          | _ -> refuse "slice lengths need natural_le, natural_subtract, length_take, length_take_le and length_drop together");
        Some {take; drop}
    | _ -> refuse "slicing needs source_take, source_drop, take_drop, take_append_length and drop_append_length together" in
  (* The coding of the carrier's letters is read by alpha-equality alone; its
     type must apply one constructor to exactly the carrier's letter type. *)
  let coding = Option.map (fun coding ->
      require (free_variables coding = []) "role coding must be closed";
      require (match type_of coding, carrier with
          | Type_application (_, [letter], _), Type_application (_, [element], _) ->
              type_equal letter element && not (type_equal (type_of coding) carrier)
          | (Type_variable _ | Type_application _), _ -> false) "wrong type for role coding";
      coding) (List.assoc_opt "coding" entry.terms) in
  let closed role value = require (free_variables value = []) ("role " ^ role ^ " must be closed") in
  (* The first difference of two words is read by alpha-equality alone and
     carries no law; its replay states its own. *)
  let first_difference = Option.map (fun difference ->
      closed "first_difference" difference;
      require (type_equal (type_of difference) (arrow [carrier; carrier] nat_type))
        "wrong type for role first_difference";
      difference) (List.assoc_opt "first_difference" entry.terms) in
  (* The letters of literal words, and memberships in the languages of the
     coding, are read by alpha-equality alone and carry no law. *)
  let letters = match List.assoc_opt "word_cons" entry.terms, List.assoc_opt "character" entry.terms with
    | None, None -> None
    | Some cons, Some character ->
        closed "word_cons" cons;
        closed "character" character;
        (match carrier with
         | Type_application (_, [letter], _) ->
             require (type_equal (type_of cons) (arrow [letter; carrier] carrier)) "wrong type for role word_cons";
             require (type_equal (type_of character) (arrow [nat_type] letter)) "wrong type for role character"
         | Type_variable _ | Type_application _ -> refuse "literal words need a carrier of letters");
        Some {cons; character}
    | _ -> refuse "literal words need word_cons and character together" in
  let membership = match List.assoc_opt "regex_language" entry.terms, List.assoc_opt "word_member" entry.terms with
    | None, None -> None
    | Some language, Some member ->
        let coding = match coding with
          | Some coding -> coding
          | None -> refuse "memberships need the coding role" in
        closed "regex_language" language;
        closed "word_member" member;
        let expression, words =
          try
            let from, rest = destruct_function_type (type_of language) in
            require (type_equal from (type_of coding)) "wrong type for role regex_language";
            destruct_function_type rest
          with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "wrong type for role regex_language" in
        require (type_variables expression = []) "role regex_language must read expressions of a closed type";
        require (type_equal (type_of member) (arrow [carrier; words] prop_type)) "wrong type for role word_member";
        Some {language; member}
    | _ -> refuse "memberships need regex_language and word_member together" in
  {entry; carrier; source_append; source_length; empty_word; reversal; slicing; coding; first_difference;
   letters; membership}

let coding descriptor = descriptor.coding
let carrier descriptor = descriptor.carrier
let source_append descriptor = descriptor.source_append
let source_length descriptor = descriptor.source_length
let empty_word descriptor = descriptor.empty_word
let slices descriptor = Option.map (fun slicing -> slicing.take, slicing.drop) descriptor.slicing
let first_difference descriptor = descriptor.first_difference
let letters descriptor = Option.map (fun letters -> letters.cons, letters.character) descriptor.letters
let membership descriptor =
  Option.map (fun membership -> membership.language, membership.member) descriptor.membership
let law descriptor role = List.assoc_opt role descriptor.entry.facts

let application role arity value =
  let head, arguments = strip_applications value in
  if alpha_equal head role && List.length arguments = arity then Some arguments else None
let pair role value = match application role 2 value with Some [a; b] -> Some (a, b) | _ -> None
let unary role value = match application role 1 value with Some [a] -> Some a | _ -> None

(* The reversal laws at the words [t] of the reversals [reverse t] outside
   binders that are not themselves reversals, first in the statements, then
   in the instances' own reversals of the parts of an append. *)
let reversal_instances descriptor statements =
  match descriptor.reversal with
  | None -> []
  | Some reversal ->
      let reversed term = unary reversal.operation term in
      let rec found words = function
        | Application (f, a, _) as term ->
            let words = match reversed term with
              | Some word when Option.is_none (reversed word) && not (List.exists (alpha_equal word) words) ->
                  word :: words
              | Some _ | None -> words in
            found (found words f) a
        | Abstraction _ | Variable _ | Constant _ -> words in
      let length = law descriptor "length_reverse" in
      let at terms law = Logic.specialise_matching_list terms law in
      let rec visit seen instances = function
        | [] -> List.rev instances
        | word :: rest when List.exists (alpha_equal word) seen -> visit seen instances rest
        | word :: rest ->
            let split, parts = match pair descriptor.source_append word with
              | Some (a, b) -> [at [a; b] reversal.append_law], List.filter (fun w -> Option.is_none (reversed w)) [b; a]
              | None -> [], [] in
            let own = at [word] reversal.involution :: Option.to_list (Option.map (at [word]) length) @ split in
            visit (word :: seen) (List.rev_append own instances) (rest @ parts) in
      visit [] [] (List.rev (List.fold_left found [] statements))
