[@@@warning "+4"]

open Kernel
open Parse_types
open Parse_session
open Parse_inference
open Parse_terms

let name st =
  match word_text (peek st) with
  | Some s -> advance st; Ident.of_string s
  | _ -> wanted st "an identifier"

(** The class named at the cursor. *)
let written_class session st =
  let range = cursor st in
  class_at session st range (name st)

let claimed st block =
  List.exists (fun claimed -> claimed == block) st.claimed_blocks

(** A member about to be read claims the pragmas at the cursor, which it
    moves past, and the documentation immediately before them or it, or
    before the separator that introduced it, so both [/// Doc.\n| Cons …]
    and [| /// Doc.\n Cons …] document [Cons], as a line before or after an
    [and] documents the member of a group that it introduces. A pragma is read only
    here, so [#] elsewhere in a declaration is the term's own. *)
let member st =
  let first = st.consumed in
  let rec pragmas acc =
    if not (Pragma.starts st.lexed.tokens st.consumed) then List.rev acc
    else match Pragma.read st.lexed.tokens st.consumed with
      | Error diagnostic -> raise (Rejected diagnostic)
      | Ok (pragma, after) ->
          List.iter (fun lint -> if Option.is_some (Pragma.allows lint acc) then
                        raise (Rejected (Diagnostic.error ~code:Diagnostic.Pragma_syntax ~phase:Diagnostic.Parsing pragma.range
                                           (Pragma.spelling lint ^ " is already allowed by a pragma before this one")))) pragma.allowed;
          st.consumed <- after;
          pragmas (pragma :: acc) in
  let pragmas = pragmas [] in
  let here = st.consumed in
  let separator index =
    index >= 0
    && (let token = token_at st index in
        match symbol_text token, word_text token with
        | Some ("=" | "|" | "("), _ | _, Some ("and" | "where" | "satisfying") -> true
        | _ -> false) in
  let documentation = match List.find_opt (fun (index, _) ->
      index = first || index = here || (index = first - 1 && separator index)) st.lexed.blocks with
    | Some (_, block) when not (claimed st block) -> Some block
    | _ -> None in
  (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
  ((match peek st, pragmas with
  | Ident written, _ ->
      Option.iter (fun block -> st.claimed_blocks <- block :: st.claimed_blocks) documentation;
      let range = cursor st in
      fun entity -> st.members <- {entity = entity written; range; documentation; pragmas} :: st.members
  | _, pragma :: _ ->
      raise (Rejected (Diagnostic.error ~code:Diagnostic.Pragma_member ~phase:Diagnostic.Parsing pragma.Pragma.range
                         "This pragma allows nothing: a constructor, field, method or law must follow it."))
  | _, [] -> fun _ -> ()) [@warning "-4"])

(** Documentation no member claimed documents nothing. *)
let members st =
  List.iter (fun (_, block) ->
      if not (claimed st block) then
        raise (Rejected (Diagnostic.error ~code:Diagnostic.Documentation_member ~phase:Diagnostic.Parsing (Documentation.span block)
                           "Documentation inside a declaration must precede a constructor, field, method, law or later member of a group declared together.")))
    st.lexed.blocks;
  List.rev st.members

let read_attributes st =
  expect st (Sym "[");
  let rec attributes seen =
    let attribute = Attribute.of_name (name st) in
    if List.mem attribute seen then refused (previous st) ("duplicate theorem attribute " ^ Attribute.to_string attribute);
    if peek st = Ident "del" then
      malformed (cursor st)
        "a registration cannot be withdrawn; [simp del] is written after a fun's name, to keep its equations out of the simplifier";
    let seen = attribute :: seen in
    match symbol_text (peek st) with
    | Some "," -> advance st; attributes seen
    | Some "]" -> advance st; List.rev seen
    | _ -> wanted st "“,” or “]” after a theorem attribute" in
  attributes []

(* A package names its facts after the declaration they came from, as
   [twice.def] or [flip.simps]. The lexer only carries a dotted name through
   uppercase components, because a lowercase one is a binder's variable in
   [∀x.P x], so the member components arrive as separate tokens and the
   grammar rejoins them, exactly as a proof script's fact argument does. *)
let member_name st =
  let rec extend id =
    if peek st <> Sym "." then id
    else (advance st;
          match word_text (peek st) with
          | Some component ->
              advance st;
              extend (Ident.make (Ident.components id @ Ident.components (Ident.of_string component)))
          | _ -> wanted st "a name after “.”") in
  extend (name st)

let read_registration session ?lexed ?scope ?(registered = fun _ -> None) text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
      expect st (Ident "declare");
      let first = cursor st in
      let name = member_name st in
      Option.iter (fun fact ->
          occurrence session (Source.range st.source first.start (location st (st.consumed - 1)).stop) (Fact (Ident.to_string fact)))
        (registered name);
      let attributes = read_attributes st in
      expect st Eof;
      Command.Attributes {name; attributes})

let read_include session ?lexed ?scope text =
  let st = state_of session ?lexed ?scope text in
  diagnose st (fun () ->
      expect st (Ident "include");
      let rec names acc = if peek st = Eof then List.rev acc else names (member_name st :: acc) in
      let names = names [] in
      if names = [] then malformed (cursor st) "include expects at least one bundle name";
      Command.Include names)

(** A class context, [(eq α, order β) ⇒ …]: the constraints a declaration
    carries ahead of whatever follows, each at the type variable it
    constrains.

    The arrow is the term language's, and no type contains one, so a
    context announces itself: the reader looks ahead for an arrow before
    the signature ends and reads nothing where there is none. A constraint
    is written at a type variable and only at one — a constraint at a type
    that is already built has an instance to answer it, and asking for it
    as a parameter would be asking for a second. *)
let read_class_context session st stops =
  let arrow tok = tok = Sym "⇒" || tok = Sym "==>" in
  let rec announced depth index =
    let tok = token_at st index in
    tok <> Eof
    && (if depth = 0 && arrow tok then true
        else if depth = 0 && List.mem tok stops then false
        else announced (match symbol_text tok with
            | Some symbol when Keywords.bracket [] symbol <> Keywords.Plain ->
                if Keywords.bracket [] symbol = Keywords.Closes then depth - 1 else depth + 1
            | _ -> depth) (index + 1)) in
  if not (announced 0 st.consumed) then []
  else (
    let grouped = peek st = Sym "(" in
    if grouped then advance st;
    let rec more acc =
      let class_ = written_class session st in
      let variable = match type_variable_text (peek st) with
        | Some variable -> advance st; variable
        | _ -> malformed (cursor st) ("write a type variable after the class " ^ Ident.to_string class_) in
      let acc = (class_, variable) :: acc in
      match symbol_text (peek st) with
      | Some "," ->
          if not grouped then
            malformed (cursor st) "multiple class constraints require parentheses: (C α, D β) ⇒ …";
          advance st; more acc
      | Some ")" when grouped ->
          advance st;
          if not (arrow (peek st)) then wanted st "“⇒” after the class context";
          advance st; List.rev acc
      | _ when arrow (peek st) && not grouped -> advance st; List.rev acc
      | _ -> wanted st (if grouped then "“,” or “)” after a class constraint"
                      else "“⇒” after a class constraint") in
    more [])

(** [α β : {c, d}]: the dictionaries the sort's constraints on the type
    variables become. What a sort fixes is not the type variable, which is
    no term, but the dictionary its constraint becomes. The name is the
    canonical one, so a proof that never writes it reads as though the
    constraint were absent. *)
let sorted session st =
  let rec variables acc =
    let token = peek st in
    match type_variable_text token, symbol_text token with
    | Some variable, _ -> advance st; variables (variable :: acc)
    | None, Some ":" -> advance st; List.rev acc
    | None, _ -> wanted st "“:” after the type variables a sort constrains" in
  let variables = variables [] in
  if variables = [] then wanted st "a type variable";
  let sort =
    if peek st <> Sym "{" then [ written_class session st ]
    else (
      advance st;
      let rec more acc =
        let acc = written_class session st :: acc in
        match symbol_text (peek st) with
        | Some "," -> advance st; more acc
        | Some "}" -> advance st; List.rev acc
        | _ -> wanted st "“,” or “}” within a sort" in
      more []) in
  let before = st.frees in
  List.iter (fun variable ->
      List.iter (sorted_dictionary session st variable) (sort_basis session sort)) variables;
  List.rev (List.filter (fun entry -> not (List.memq entry before)) st.frees)

(** [α : {c} and β : {d}], the class constraints of an interpretation:
    the dictionary variables they become. *)
let read_sorts session ?scope text =
  let st = state_of session ?scope text in
  diagnose st (fun () ->
      let rec more acc =
        let acc = acc @ sorted session st in
        if peek st = Ident "and" then (advance st; more acc) else acc in
      let dictionaries = more [] in
      expect st Eof;
      List.map (fun (variable, ty) -> make_variable (variable, to_type session (namer session []) ty)) dictionaries)

type header =
  | Inferring
  | Declaring
  | Assuming of term list option

(* A locale's parameters are what it fixes, and its interpretations supply
   them in that order: a name of a header read for itself that is neither
   fixed nor in scope names nothing, and is refused where it is first
   written rather than becoming a parameter of its own. *)
let refuse_unfixed session ~fixed ~written assumptions =
  List.iter (fun (label, assumption) ->
      match List.find_opt (fun v -> not (Syntax.term_member v fixed)) (free_variables assumption) with
      | None -> ()
      | Some variable ->
          let name = fst (Syntax.destruct_variable variable) in
          let within : Source.range = List.assoc label written in
          let written (leaf : leaf) = leaf.variable && Source.slice leaf.written = name
            && within.start <= leaf.written.start && leaf.written.stop <= within.stop in
          let first = List.fold_left (fun found (leaf : leaf) ->
              if not (written leaf) then found else match found with
                | Some (earlier : Source.range) when earlier.start <= leaf.written.start -> found
                | Some _ | None -> Some leaf.written) None !(session.leaves) in
          raise (Rejected (Diagnostic.error ~code:Diagnostic.Elaboration_unknown ~phase:Diagnostic.Elaboration
                             (Option.value ~default:within first)
                             (Printf.sprintf "the locale assumption %s uses %s, which is neither a fixed parameter \
                                              nor a constant in scope; declare it with fixes" label name))))
    assumptions

(** [fixes α : {order} and x : α assumes first: le x y shows le y x].

    [fixes] says what the proof may name. A term variable is written with
    its type after [:], or without one, as in [fixes m n], to take the type
    inference gives it from the whole statement, or from a locale's own
    clauses; what they leave open is generalised, as for a variable of
    [shows] alone. A group without a type ends at [and], [assumes],
    [shows], [obtains] or the end of the text. A type variable is written
    with a sort, and the dictionary the constraint becomes is fixed in its
    place, under the canonical name a sort always introduces. [assumes] names the antecedents, in the order
    they are implied. Both clauses are optional, and a lemma that presents
    only what it shows keeps the goal it has always had. *)
let read_lemma session ?scope ?(fixed = []) ?header text =
  let context_only = Option.is_some header in
  let st = state_of session ?scope text in
  diagnose st (fun () ->
      let stops = [ Ident "and"; Ident "assumes"; Ident "shows"; Ident "obtains" ] in
      let clause keyword read =
        if peek st <> Ident keyword then []
        else (
          advance st;
          let rec more acc =
            let acc = read () :: acc in
            match word_text (peek st) with
            | Some "and" -> advance st; more acc
            | _ -> List.rev acc in
          more []) in
      let unqualified what written =
        if List.length (Ident.components written) <> 1 then
          malformed (previous st) (what ^ " must be unqualified");
        Ident.basename written in
      (* A Greek letter fixed with a type, as in [fixes χ : ℕ → β], rather
         than a sort, braced or one class name ending the entry, was meant
         as a term variable. *)
      let typed_greek () =
        let rec past index =
          let token = token_at st index in
          match type_variable_text token, symbol_text token with
          | Some _, _ -> past (index + 1)
          | None, Some ":" -> Some (index + 1)
          | None, _ -> None in
        match past st.consumed with
        | None -> false
        | Some index ->
            let token = token_at st index in
            (match word_text token, symbol_text token with
             | _, Some "{" -> false
             | Some _, _ -> not (List.mem (token_at st (index + 1)) (Eof :: stops))
             | None, _ -> true) in
      let fixed_at =
        List.concat (clause "fixes" (fun () ->
            let first = st.consumed in
            let entries = match type_variable_text (peek st) with
            | Some _ when typed_greek () ->
                raise (Rejected (Diagnostic.error ~code:Diagnostic.Parse_greek_term_variable ~phase:Diagnostic.Parsing
                                   (cursor st) Syntax_error.greek_term_variable))
            | Some _ -> sorted session st
            | _ ->
                (* The names run to a [:] and the type they share, or, where
                   inference is left to give each its type, to the word that
                   ends the group. *)
                let rec variables acc =
                  let variable = unqualified "a fixed variable" (name st) in
                  if List.mem variable Keywords.reserved then malformed (previous st) (Keywords.misuse variable "name a fixed variable");
                  let acc = variable :: acc in
                  let next = peek st in
                  if next = Sym ":" then (advance st; List.rev acc, true)
                  else if List.mem next (Eof :: stops) then (List.rev acc, false)
                  else if Option.is_some (word_text next) then variables acc
                  else malformed (cursor st)
                      (Printf.sprintf "write the type of %s after “:”, or end the fixed variables with %s; found %s"
                         (String.concat " " (List.rev acc))
                         (Syntax_error.listing (List.map Syntax_error.quoted (List.filter_map word_text stops)))
                         (Syntax_error.found (found st))) in
                let variables, typed = variables [] in
                let typed_as = if typed then Some (type_fragment session st Math_syntax.Type (take_until session st stops)) else None in
                List.map (fun variable -> (variable, match typed_as with Some ty -> ty | None -> fresh session ())) variables in
            let written = read_since st first in
            List.map (fun entry -> (entry, written)) entries)) in
      (* A header read again, in the context its parents make, keeps the
         types the first reading gave its parameters. *)
      let fixes = match header with
        | Some (Assuming (Some parameters)) ->
            List.map (fun ((variable, ty), _) ->
                match List.find_opt (fun v -> fst (Syntax.destruct_variable v) = variable) parameters with
                | Some parameter -> variable, of_type (type_of parameter)
                | None -> variable, ty) fixed_at
        | Some (Inferring | Declaring | Assuming None) | None -> List.map fst fixed_at in
      (* A variable fixed again is refused at the entry that fixes it again. *)
      ignore (List.fold_left (fun seen ((variable, _), written) ->
          if List.mem variable seen then refused written (variable ^ " is fixed twice");
          variable :: seen) [] fixed_at);
      let inherited = List.map (fun v ->
          if not (Signature.admits_term session.signature v) then
            invalid_arg "Parse_statements.read_lemma: a fixed parameter of another signature";
          let name, ty = Syntax.destruct_variable v in name, of_type ty) fixed in
      List.iter (fun ((name, _), written) -> if List.mem_assoc name inherited then
          refused written (name ^ " is already fixed by the context")) fixed_at;
      st.bound <- fixes @ inherited;
      let skipped = match header with
        | Some Declaring when peek st = Ident "assumes" -> ignore (take_until session st []); true
        | Some (Declaring | Inferring | Assuming _) | None -> false in
      let assumptions = if skipped then [] else clause "assumes" (fun () ->
          let first = st.consumed in
          (* Lookahead at the tokens that follow: only these shapes decide anything here. *)
          let label = (match ahead st 2 with
            | Ident _ :: Sym ":" :: _ ->
                let written = unqualified "an assumption's name" (name st) in
                if Keywords.reserved_label written then malformed (previous st) (Keywords.misuse written "label an assumption");
                if written = Lemma_presentation.assumptions_bundle then
                  refused (previous st) "assms names all of the assumptions together and cannot name one of them";
                expect st (Sym ":"); Some written
            | _ -> None) [@warning "-4"] in
          let range = take_until session st stops in
          let whole = Source.range st.source (location st first).start range.Source.stop in
          session.assumption_ranges := whole :: !(session.assumption_ranges);
          (label, whole, term_fragment session st ~expected:(Ptycon ("prop", [])) ~default:false range)) in
      (* An assumption the author did not name is still a local fact, and
         the automatic methods read it out of the context either way; the
         name is what lets a script cite it. One is [assms], as there is
         nothing to tell it apart from; several are [assms_1], [assms_2], ….
         Whatever their names, all of them together are also [assms], which
         is why no single assumption may be given that name. *)
      let single = List.length assumptions = 1 in
      let labelled = List.mapi (fun index (label, written, body) ->
          let label = match label with
            | Some label -> label
            | None when single -> "assms"
            | None -> Printf.sprintf "assms_%d" (index + 1) in
          (label, written, body)) assumptions in
      (* A name given again is refused at the assumption that gives it again. *)
      ignore (List.fold_left (fun seen (label, written, _) ->
          if List.mem label seen then refused written (label ^ " assumes twice");
          label :: seen) [] labelled);
      let written_assumptions = List.map (fun (label, written, _) -> (label, written)) labelled in
      let assumptions = List.map (fun (label, _, body) -> (label, body)) labelled in
      let obtains_first = st.consumed in
      let obtains = if context_only || peek st <> Ident "obtains" then None else (
        advance st;
        let outer = st.bound in
        let rec branches index result =
          let group_ranges = ref [] and fact_ranges = ref [] in
          let label = if peek st = Sym "(" then (
              advance st; let label = unqualified "an obtains case's name" (name st) in
              if Keywords.reserved_label label then malformed (previous st) (Keywords.misuse label "name an obtains case");
              expect st (Sym ")"); Some label) else None in
          let rec groups separator parameters =
            if peek st = Ident "where" then List.rev parameters else (
              let group_first = st.consumed in
              let rec variables names =
                let variable = unqualified "an obtained parameter" (name st) in
                if List.mem variable Keywords.reserved then malformed (previous st) (Keywords.misuse variable "name an obtained parameter");
                let names = variable :: names in
                if List.mem (peek st) [Sym ":"; Ident "and"; Ident "where"] then List.rev names
                else variables names in
              let variables = variables [] in
              let annotation, annotation_range = if peek st = Sym ":" then (
                  advance st;
                  let range = take_until session st [Ident "and"; Ident "where"] in
                  Some (type_fragment session st Math_syntax.Type range), Some range)
                else None, None in
              group_ranges := {range = Source.range st.source (location st group_first).start
                  (location st (st.consumed - 1)).stop; annotation = annotation_range; separator} :: !group_ranges;
              let parameters = List.rev_append (List.map (fun variable ->
                  variable, (match annotation with Some ty -> ty | None -> fresh session ())) variables) parameters in
              if peek st = Ident "and" then (
                let separator = cursor st in advance st; groups (Some separator) parameters)
              else List.rev parameters) in
          let parameters_first = st.consumed in
          let parameters = groups None [] in
          let names = List.map fst parameters in
          if List.length names <> List.length (List.sort_uniq String.compare names)
             || List.exists (fun name -> List.mem_assoc name outer || List.mem_assoc name st.frees) names then
            refused (read_since st parameters_first) "obtained parameters must have fresh, distinct names";
          expect st (Ident "where");
          st.bound <- parameters @ outer;
          (* Conditions are separated by and, as in a local claim; each
             becomes its own premise of the continuation. *)
          let rec conditions separator acc =
            let first = st.consumed in
            let condition = parse_term session st ~expected:(Ptycon ("prop", [])) ~rest:(obtains_rest session st) ~stops:[Ident "and"] ~default:false () in
            fact_ranges := {range = Source.range st.source (location st first).start
                (location st (st.consumed - 1)).stop; separator} :: !fact_ranges;
            if peek st = Ident "and" then (
              let separator = cursor st in advance st; conditions (Some separator) (condition :: acc))
            else List.rev (condition :: acc) in
          let premises = conditions None [] in
          session.obtained_cases := {groups = List.rev !group_ranges; facts = List.rev !fact_ranges} :: !(session.obtained_cases);
          st.bound <- outer;
          let result = (label, index, parameters, premises) :: result in
          if peek st = Sym "|" then (advance st; branches (index + 1) result) else List.rev result in
        Some (branches 1 [])) in
      let obtains_range = if Option.is_some obtains then Some (read_since st obtains_first) else None in
      let conclusion = if context_only || Option.is_some obtains then None else (
        expect st (Ident "shows");
        Some (term_fragment session st ~expected:(Ptycon ("prop", [])) ~default:false (take_until session st []))) in
      expect st Eof;
      (* The statement is typed as a whole: a type one assumption leaves
         open is settled by the conclusion or another assumption before the
         dictionaries in scope are offered, so [assumes 0 < n shows … H n]
         reads [n] at the type [H] takes, not at the class's carrier. *)
      List.iter (fun (_, pt) -> default_dictionaries session st pt) assumptions;
      Option.iter (List.iter (fun (_, _, _, premises) -> List.iter (default_dictionaries session st) premises)) obtains;
      Option.iter (default_dictionaries session st) conclusion;
      (* Type defaults also wait until every clause has contributed its
         constraints, before any of their shared types are made concrete. *)
      List.iter (fun (_, pt) -> take_type_defaults session pt) assumptions;
      Option.iter (List.iter (fun (_, _, _, premises) -> List.iter (take_type_defaults session) premises)) obtains;
      Option.iter (take_type_defaults session) conclusion;
      let used = List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc) [] (fixes @ inherited) in
      let used = List.fold_left (fun acc (_, pt) -> preterm_tyvars session pt acc) used assumptions in
      let used = List.fold_left (fun acc (_, _, parameters, premises) ->
          List.fold_left (fun acc (_, ty) -> user_tyvars session ty acc)
            (List.fold_left (fun acc premise -> preterm_tyvars session premise acc) acc premises) parameters)
          used (Option.value ~default:[] obtains) in
      let names = namer session (Option.fold ~none:used ~some:(fun p -> preterm_tyvars session p used) conclusion) in
      let context = fixed in
      let fixed = fixed @ List.map (fun (variable, ty) -> make_variable (variable, to_type session names ty)) fixes in
      let assumptions = List.map (fun (label, pt) -> (label, to_term session ~state:st names pt)) assumptions in
      let conclusion = Option.map (to_term session ~state:st names) conclusion in
      let obtains = Option.map (List.map (fun (label, index, parameters, premises) ->
          label, index, List.map (fun (variable, ty) -> make_variable (variable, to_type session names ty)) parameters,
          List.map (to_term session ~state:st names) premises)) obtains in
      (* A sort's dictionaries agree where the statement says they do. *)
      let coherence = Dictionary.coherence session.context
          (fixed @ free_variables_of_list (List.map snd assumptions @ Option.to_list conclusion
                                           @ List.concat_map (fun (_, _, _, premises) -> premises) (Option.value ~default:[] obtains))) in
      match header with
      | Some (Inferring | Declaring) ->
          (* The parameters were asked for, and whether there is anything
             to read again: the assumptions say nothing more here. *)
          Lemma_presentation.{fixed; coherence = []; assumptions; conclusion = Syntax.truth_term; case_names = None}
      | Some (Assuming _) | None ->
      if Option.is_some header then refuse_unfixed session ~fixed ~written:written_assumptions assumptions;
      match obtains with
      | None when fixes = [] && assumptions = [] && coherence = [] ->
          (* Presenting nothing fixes nothing but the context's own
             parameters: every other variable stays quantified in the goal. *)
          let body = Option.value ~default:Syntax.truth_term conclusion in
          Lemma_presentation.{fixed = context; coherence = []; assumptions = []; case_names = None;
                     conclusion = Statement.conclusion (Statement.make ~fixed:context body)}
      | None -> Lemma_presentation.make ~fixed ~coherence ~assumptions
          (Option.value ~default:Syntax.truth_term conclusion)
      | Some branches ->
          let single = List.length branches = 1 in
          let branches = List.map (fun (label, index, parameters, premises) ->
              let label = Option.value ~default:(if single then "that" else "case" ^ string_of_int index) label in
              label, parameters, premises) branches in
          let labels = List.map fst assumptions @ List.map (fun (label, _, _) -> label) branches in
          if List.length labels <> List.length (List.sort_uniq String.compare labels) then
            refused (Option.get obtains_range) "assumptions and obtains cases must have distinct names";
          let avoid = fixed @ free_variables_of_list (List.map snd assumptions)
              @ List.concat_map (fun (_, parameters, premises) -> parameters @ free_variables_of_list premises) branches in
          let avoid = List.map (fun variable -> make_variable (fst (Syntax.destruct_variable variable), prop_type)) avoid in
          let thesis = variant avoid (make_variable ("thesis", prop_type)) in
          let continuations = List.map (fun (label, parameters, premises) ->
              label, Syntax.make_iterated_forall (parameters,
                List.fold_right (fun premise body -> Syntax.make_implication (premise, body)) premises thesis)) branches in
          (* The result is quantified last, after the parameters the
             statement leaves implicit, so that instantiating the rule
             positionally names the parameters in the order they are read. *)
          let presentation = Lemma_presentation.make ~case_names:(List.map (fun (label, _, _) -> label) branches)
              ~fixed ~coherence ~assumptions:(assumptions @ continuations) thesis in
          {presentation with fixed = List.filter (fun v -> not (Kernel.alpha_equal v thesis)) presentation.fixed @ [thesis]})
